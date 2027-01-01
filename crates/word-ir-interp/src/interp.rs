use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::io::{BufRead, BufReader, Read, Write};
use word_ir::stdio::CAPACITY;

use word_ir::ir::{
    canonical_int, eval_cast, BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrFunc,
    IrModule, IrParam, IrRetTy, IrType, IrUnOp, MemWidth, Terminator, ValueId,
};

const GUARD_END: i64 = 16;
const MAX_STACK_BYTES: usize = 8 * 1024 * 1024;
const MAX_HEAP_BYTES: usize = 256 * 1024 * 1024;
const DEFAULT_STEP_LIMIT: u64 = 2_000_000_000;
const HEAP_GAP: i64 = 16;
const FUNC_TAG: i64 = 0x4657_0000_0000_0000;
const MAX_ENV_KEY_LEN: i64 = 255;
const MAX_CALL_DEPTH: usize = 512;

/// Memory and stdout as seen by a registered host function.
pub struct HostCtx<'m> {
    mem: &'m mut LinearMem,
    stdout: &'m mut Vec<u8>,
}

impl HostCtx<'_> {
    pub fn read(&self, addr: i64, len: usize) -> Result<Vec<u8>, String> {
        self.mem.read_bytes(addr, len)
    }

    pub fn write(&mut self, addr: i64, bytes: &[u8]) -> Result<(), String> {
        self.mem.write_bytes(addr, bytes)
    }

    pub fn print(&mut self, bytes: &[u8]) {
        self.stdout.extend_from_slice(bytes);
    }
}

/// Raw register arguments in, raw register result out (floats as bits). The
/// result is canonicalised to the call's return type; it is ignored for `void`.
pub type HostFn = Box<dyn Fn(&mut HostCtx<'_>, &[i64]) -> Result<i64, String>>;

/// Host implementations of `extern "C"` symbols. Registered functions take
/// precedence over the built-ins `abs labs sqrt sin cos fabs pow`.
pub struct HostRegistry {
    fns: BTreeMap<String, HostFn>,
    env: BTreeMap<Vec<u8>, Vec<u8>>,
    stdin: Option<RefCell<BufReader<Box<dyn Read>>>>,
    stdout: Option<RefCell<Box<dyn Write>>>,
    line_buffered: bool,
    cwd: Option<Vec<u8>>,
    step_limit: Option<u64>,
    call_depth: usize,
}

impl Default for HostRegistry {
    fn default() -> Self {
        Self {
            fns: BTreeMap::new(),
            env: BTreeMap::new(),
            stdin: None,
            stdout: None,
            line_buffered: false,
            cwd: None,
            step_limit: None,
            call_depth: MAX_CALL_DEPTH,
        }
    }
}

impl HostRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register<F>(&mut self, name: &str, f: F)
    where
        F: Fn(&mut HostCtx<'_>, &[i64]) -> Result<i64, String> + 'static,
    {
        self.fns.insert(name.to_string(), Box::new(f));
    }

    /// Makes `key` visible to `os.env`/`os.env_len`. Keys not set are missing;
    /// the process environment is never read.
    pub fn set_env(&mut self, key: &[u8], value: &[u8]) {
        self.env.insert(key.to_vec(), value.to_vec());
    }

    pub fn set_stdin(&mut self, input: impl Read + 'static) {
        self.stdin = Some(RefCell::new(BufReader::with_capacity(
            CAPACITY,
            Box::new(input),
        )));
    }

    pub fn set_stdout(&mut self, output: impl Write + 'static, line_buffered: bool) {
        self.stdout = Some(RefCell::new(Box::new(output)));
        self.line_buffered = line_buffered;
    }

    pub fn set_cwd(&mut self, path: &[u8]) {
        self.cwd = Some(path.to_vec());
    }

    /// Instructions plus terminators after which execution fails (default 2e9).
    pub fn set_step_limit(&mut self, limit: u64) {
        self.step_limit = Some(limit);
    }

    pub fn set_call_depth(&mut self, depth: usize) {
        self.call_depth = depth;
    }

    pub fn call_depth(&self) -> usize {
        self.call_depth
    }
}

fn builtin_extern(
    name: &str,
    args: &[i64],
    arg_tys: &[IrType],
    ret_ty: IrType,
) -> Result<i64, String> {
    let ints = |bits: u32| {
        arg_tys.len() == 1
            && args.len() == 1
            && !arg_tys[0].is_float()
            && arg_tys[0].bits() == bits
            && ret_ty.bits() == bits
    };
    let doubles = |n: usize| {
        args.len() == n && ret_ty == IrType::F64 && arg_tys.iter().all(|&t| t == IrType::F64)
    };
    let f = |i: usize| f64::from_bits(args[i] as u64);
    let out = |v: f64| Ok(v.to_bits() as i64);
    match name {
        "abs" if ints(32) => Ok((args[0] as i32).wrapping_abs() as i64),
        "labs" if ints(64) => Ok(args[0].wrapping_abs()),
        "sqrt" if doubles(1) => out(f(0).sqrt()),
        "sin" if doubles(1) => out(f(0).sin()),
        "cos" if doubles(1) => out(f(0).cos()),
        "fabs" if doubles(1) => out(f(0).abs()),
        "pow" if doubles(2) => out(f(0).powf(f(1))),
        "abs" | "labs" | "sqrt" | "sin" | "cos" | "fabs" | "pow" => Err(format!(
            "interpreter: extern '{}' declared with a signature unlike its C prototype",
            name
        )),
        _ => Err(format!(
            "interpreter: no host function registered for extern '{}'",
            name
        )),
    }
}

/// `Scalar` holds the raw register: canonical integers, float bits.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InterpVal {
    Unit,
    Scalar(i64),
    Slice { ptr: i64, len: i64 },
    Bytes(Vec<u8>),
}

#[derive(Debug, Clone)]
pub struct InterpResult {
    pub ret: InterpVal,
    pub stdout: Vec<u8>,
    /// Heap blocks still allocated when the program ended.
    pub live_heap_blocks: usize,
}

struct HeapAlloc {
    size: usize,
    data: Option<Vec<u8>>,
}

struct LinearMem {
    rodata: Vec<u8>,
    str_addrs: Vec<i64>,
    argv0_ptr: i64,
    argv0_len: i64,
    stack_base: i64,
    stack: Vec<u8>,
    env_addrs: BTreeMap<Vec<u8>, (i64, i64)>,
    heap_base: i64,
    heap_next: i64,
    live_bytes: usize,
    live_blocks: usize,
    heap_allocs: BTreeMap<i64, HeapAlloc>,
}

fn align_up_usize(val: usize, align: usize) -> Result<usize, String> {
    if align <= 1 {
        return Ok(val);
    }
    let rem = val % align;
    if rem == 0 {
        Ok(val)
    } else {
        val.checked_add(align - rem)
            .ok_or_else(|| "interpreter: alignment overflow".to_string())
    }
}

impl LinearMem {
    fn new(
        strings: &[word_ir::IrLiteral],
        env: &BTreeMap<Vec<u8>, Vec<u8>>,
    ) -> Result<Self, String> {
        let mut rodata = vec![0u8; GUARD_END as usize];
        let mut str_addrs = Vec::with_capacity(strings.len());
        for s in strings {
            let addr = i64::try_from(rodata.len())
                .map_err(|_| "interpreter: .rodata address overflow".to_string())?;
            str_addrs.push(addr);
            rodata.extend_from_slice(s.as_bytes());
            rodata.push(0);
        }
        let argv0 = b"word";
        let argv0_ptr = i64::try_from(rodata.len())
            .map_err(|_| "interpreter: .rodata address overflow".to_string())?;
        let argv0_len = argv0.len() as i64;
        rodata.extend_from_slice(argv0);
        rodata.push(0);

        let mut env_addrs = BTreeMap::new();
        for (key, value) in env {
            let addr = i64::try_from(rodata.len())
                .map_err(|_| "interpreter: .rodata address overflow".to_string())?;
            env_addrs.insert(key.clone(), (addr, value.len() as i64));
            rodata.extend_from_slice(value);
            rodata.push(0);
        }

        let rodata_aligned = align_up_usize(rodata.len(), 16)?;
        let stack_base_usize = rodata_aligned.max(0x10_0000);
        let stack_base = i64::try_from(stack_base_usize)
            .map_err(|_| "interpreter: stack base overflow".to_string())?;
        let heap_base = stack_base
            .checked_add(MAX_STACK_BYTES as i64)
            .ok_or_else(|| "interpreter: heap base overflow".to_string())?;

        Ok(Self {
            rodata,
            str_addrs,
            argv0_ptr,
            argv0_len,
            stack_base,
            stack: Vec::new(),
            env_addrs,
            heap_base,
            heap_next: heap_base,
            live_bytes: 0,
            live_blocks: 0,
            heap_allocs: BTreeMap::new(),
        })
    }

    fn stack_len(&self) -> usize {
        self.stack.len()
    }

    fn pop_stack(&mut self, prev_len: usize) {
        self.stack.truncate(prev_len);
    }

    fn push_stack_region(&mut self, size: usize, align: usize) -> Result<i64, String> {
        let off = align_up_usize(self.stack.len(), align.max(1))?;
        let new_len = off
            .checked_add(size)
            .ok_or_else(|| "interpreter: stack size overflow".to_string())?;
        if new_len > MAX_STACK_BYTES {
            return Err(format!(
                "interpreter: stack overflow ({new_len} bytes exceeds 8 MiB stack limit)"
            ));
        }
        self.stack.resize(new_len, 0);
        self.stack_base
            .checked_add(off as i64)
            .ok_or_else(|| "interpreter: stack address overflow".to_string())
    }

    fn alloc_heap(&mut self, size: i64, previous: Option<(i64, i64)>) -> Result<i64, String> {
        let op = if previous.is_some() {
            "MemRealloc"
        } else {
            "MemAlloc"
        };
        if size <= 0 {
            return Err(format!(
                "interpreter: {op} size must be positive, got {}",
                size
            ));
        }
        let size_usize =
            usize::try_from(size).map_err(|_| format!("interpreter: {op} size overflow"))?;
        let old = if let Some((ptr, bytes)) = previous {
            Some(self.live_allocation(ptr, bytes, op)?)
        } else {
            None
        };
        let remaining = self.live_bytes - old.map_or(0, |a| a.size);
        let live_bytes = remaining
            .checked_add(size_usize)
            .filter(|&n| n <= MAX_HEAP_BYTES)
            .ok_or_else(|| "interpreter: heap limit exceeded".to_string())?;
        let ptr = self.heap_next;
        let span = i64::try_from(align_up_usize(size_usize, 16)?)
            .map_err(|_| "interpreter: heap address overflow".to_string())?;
        let next = ptr
            .checked_add(span)
            .and_then(|end| end.checked_add(HEAP_GAP))
            .filter(|&next| next < FUNC_TAG)
            .ok_or_else(|| "interpreter: heap address overflow".to_string())?;
        let mut data = if let Some((addr, _)) = previous {
            let block = self.heap_allocs.get_mut(&addr).unwrap();
            let bytes = block.data.as_mut().unwrap();
            bytes
                .try_reserve(size_usize.saturating_sub(bytes.len()))
                .map_err(|_| "interpreter: heap allocation failed".to_string())?;
            block.data.take().unwrap()
        } else {
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(size_usize)
                .map_err(|_| "interpreter: heap allocation failed".to_string())?;
            self.live_blocks += 1;
            bytes
        };
        data.resize(size_usize, 0);
        self.heap_next = next;
        self.live_bytes = live_bytes;
        self.heap_allocs.insert(
            ptr,
            HeapAlloc {
                size: size_usize,
                data: Some(data),
            },
        );
        Ok(ptr)
    }

    fn live_allocation(&self, ptr: i64, size: i64, op: &str) -> Result<&HeapAlloc, String> {
        if size <= 0 {
            return Err(format!(
                "interpreter: {op} size must be positive, got {}",
                size
            ));
        }
        let alloc = self
            .heap_allocs
            .get(&ptr)
            .ok_or_else(|| format!("interpreter: {op} on unallocated pointer {}", ptr))?;
        if alloc.data.is_none() {
            return Err(format!("interpreter: double {op} on pointer {}", ptr));
        }
        if usize::try_from(size) != Ok(alloc.size) {
            return Err(format!(
                "interpreter: {op} size mismatch for pointer {}: expected {}, got {}",
                ptr, alloc.size, size
            ));
        }
        Ok(alloc)
    }

    fn free_heap(&mut self, ptr: i64, size: i64) -> Result<(), String> {
        self.live_bytes -= self.live_allocation(ptr, size, "MemFree")?.size;
        self.heap_allocs.get_mut(&ptr).unwrap().data = None;
        self.live_blocks -= 1;
        Ok(())
    }

    fn end_addr(addr: i64, len: usize) -> Result<i64, String> {
        let len_i64 = i64::try_from(len)
            .map_err(|_| "interpreter: memory access length overflow".to_string())?;
        addr.checked_add(len_i64)
            .ok_or_else(|| "interpreter: address overflow".to_string())
    }

    fn read_slice(&self, addr: i64, len: usize) -> Result<&[u8], String> {
        if len == 0 {
            return Ok(&[]);
        }
        if addr < GUARD_END {
            return Err(format!("null/guard dereference at address {}", addr));
        }
        let end = Self::end_addr(addr, len)?;
        let rodata_end = self.rodata.len() as i64;
        if addr < rodata_end {
            if end > rodata_end {
                return Err(format!(
                    "interpreter: .rodata read out of bounds [{}..{})",
                    addr, end
                ));
            }
            return Ok(&self.rodata[addr as usize..end as usize]);
        }
        let stack_limit = self.stack_base + MAX_STACK_BYTES as i64;
        if addr >= self.stack_base && addr < stack_limit {
            let live_end = self.stack_base + self.stack.len() as i64;
            if end > live_end {
                return Err(format!(
                    "interpreter: stack read out of bounds [{}..{}) (live end {})",
                    addr, end, live_end
                ));
            }
            let off = (addr - self.stack_base) as usize;
            return Ok(&self.stack[off..off + len]);
        }
        if addr >= self.heap_base {
            let (&base, alloc) = self
                .heap_allocs
                .range(..=addr)
                .next_back()
                .ok_or_else(|| format!("interpreter: unallocated heap read at {}", addr))?;
            let data = alloc
                .data
                .as_ref()
                .ok_or_else(|| format!("interpreter: heap use-after-free read at {}", addr))?;
            let alloc_end = base + alloc.size as i64;
            if end > alloc_end {
                return Err(format!(
                    "interpreter: heap read out of bounds [{}..{}) (alloc [{}..{}))",
                    addr, end, base, alloc_end
                ));
            }
            let off = (addr - base) as usize;
            return Ok(&data[off..off + len]);
        }
        Err(format!("interpreter: unmapped memory read at {}", addr))
    }

    fn write_slice_mut(&mut self, addr: i64, len: usize) -> Result<&mut [u8], String> {
        if len == 0 {
            return Ok(&mut []);
        }
        if addr < GUARD_END {
            return Err(format!("null/guard dereference at address {}", addr));
        }
        let end = Self::end_addr(addr, len)?;
        let rodata_end = self.rodata.len() as i64;
        if addr < rodata_end {
            return Err(format!(
                "interpreter: write to read-only .rodata at address {}",
                addr
            ));
        }
        let stack_limit = self.stack_base + MAX_STACK_BYTES as i64;
        if addr >= self.stack_base && addr < stack_limit {
            let live_end = self.stack_base + self.stack.len() as i64;
            if end > live_end {
                return Err(format!(
                    "interpreter: stack write out of bounds [{}..{}) (live end {})",
                    addr, end, live_end
                ));
            }
            let off = (addr - self.stack_base) as usize;
            return Ok(&mut self.stack[off..off + len]);
        }
        if addr >= self.heap_base {
            let (&base, alloc) = self
                .heap_allocs
                .range_mut(..=addr)
                .next_back()
                .ok_or_else(|| format!("interpreter: unallocated heap write at {}", addr))?;
            let data = alloc
                .data
                .as_mut()
                .ok_or_else(|| format!("interpreter: heap use-after-free write at {}", addr))?;
            let alloc_end = base + alloc.size as i64;
            if end > alloc_end {
                return Err(format!(
                    "interpreter: heap write out of bounds [{}..{}) (alloc [{}..{}))",
                    addr, end, base, alloc_end
                ));
            }
            let off = (addr - base) as usize;
            return Ok(&mut data[off..off + len]);
        }
        Err(format!("interpreter: unmapped memory write at {}", addr))
    }

    fn read_bytes(&self, addr: i64, len: usize) -> Result<Vec<u8>, String> {
        Ok(self.read_slice(addr, len)?.to_vec())
    }

    fn write_bytes(&mut self, addr: i64, bytes: &[u8]) -> Result<(), String> {
        let dst = self.write_slice_mut(addr, bytes.len())?;
        dst.copy_from_slice(bytes);
        Ok(())
    }

    fn zero_bytes(&mut self, addr: i64, len: usize) -> Result<(), String> {
        let dst = self.write_slice_mut(addr, len)?;
        dst.fill(0);
        Ok(())
    }
}

enum CallReturn {
    Exit(i64),
    Unit,
    Scalar(i64),
    Slice(i64, i64),
}

struct Frame<'a> {
    func: &'a IrFunc,
    cur_bb: BlockId,
    inst_idx: usize,
    vals: Vec<Option<i64>>,
    slot_addrs: Vec<Option<i64>>,
    sret_addr: Option<i64>,
    frame_prev_stack: usize,
    ret_dst: Option<ValueId>,
    ret_dst_len: Option<ValueId>,
    thread: Option<i64>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Wait {
    Address(i64),
    Join(i64),
}

struct Suspended<'a> {
    frames: Vec<Frame<'a>>,
    stack: Vec<u8>,
    wait: Option<Wait>,
}

enum Step<'a> {
    Next,
    Call(Frame<'a>),
    Spawn(Vec<i64>, Option<ValueId>),
    Block(Wait),
    Wake(i64),
}

struct Interpreter<'a> {
    module: &'a IrModule,
    hosts: Option<&'a HostRegistry>,
    mem: LinearMem,
    stdout: Vec<u8>,
    steps: u64,
    step_limit: u64,
    clock_ns: i64,
    threads: BTreeMap<i64, Option<i64>>,
    next_thread: i64,
    exit_code: Option<i64>,
}

impl<'a> Interpreter<'a> {
    fn new(module: &'a IrModule, hosts: &'a HostRegistry) -> Result<Self, String> {
        Ok(Self {
            module,
            hosts: Some(hosts),
            mem: LinearMem::new(&module.strings, &hosts.env)?,
            stdout: Vec::new(),
            steps: 0,
            step_limit: hosts.step_limit.unwrap_or(DEFAULT_STEP_LIMIT),
            threads: BTreeMap::new(),
            next_thread: 1,
            exit_code: None,
            clock_ns: 1000,
        })
    }

    fn tick(&mut self) -> Result<(), String> {
        self.steps += 1;
        if self.steps > self.step_limit {
            return Err(format!(
                "interpreter: step budget ({}) exceeded",
                self.step_limit
            ));
        }
        Ok(())
    }

    fn resolve_func(&self, id: FuncId) -> Result<&'a IrFunc, String> {
        self.module
            .functions
            .get(id.0 as usize)
            .filter(|f| f.id == id)
            .or_else(|| self.module.functions.iter().find(|f| f.id == id))
            .ok_or_else(|| format!("interpreter: unknown FuncId({})", id.0))
    }

    fn resolve_block(func: &IrFunc, id: BlockId) -> Result<&BasicBlock, String> {
        func.blocks
            .get(id.0 as usize)
            .filter(|b| b.id == id)
            .or_else(|| func.blocks.iter().find(|b| b.id == id))
            .ok_or_else(|| {
                format!(
                    "interpreter: unknown BlockId({}) in function '{}'",
                    id.0, func.name
                )
            })
    }

    fn execute_root(&mut self, func: &'a IrFunc, args: &[i64]) -> Result<InterpVal, String> {
        let prev_stack = self.mem.stack_len();
        let (sret_addr, sret_size) = match func.ret_ty {
            IrRetTy::SRet(sz) => {
                if sz < 0 {
                    return Err(format!(
                        "interpreter: negative SRet size {} in function '{}'",
                        sz, func.name
                    ));
                }
                let addr = self.mem.push_stack_region(sz as usize, 8)?;
                (Some(addr), sz as usize)
            }
            _ => (None, 0),
        };

        let call_ret = self.exec_iterative(func, args, sret_addr)?;

        if let CallReturn::Exit(code) = call_ret {
            return Ok(InterpVal::Scalar(code));
        }

        let ret = match func.ret_ty {
            IrRetTy::Unit => InterpVal::Unit,
            IrRetTy::Scalar(_) => match call_ret {
                CallReturn::Scalar(v) => InterpVal::Scalar(v),
                CallReturn::Unit => InterpVal::Scalar(0),
                CallReturn::Exit(code) => InterpVal::Scalar(code),
                CallReturn::Slice(_, _) => {
                    return Err(format!(
                        "interpreter: scalar function '{}' returned slice",
                        func.name
                    ));
                }
            },
            IrRetTy::Slice => match call_ret {
                CallReturn::Slice(ptr, len) => InterpVal::Slice { ptr, len },
                _ => {
                    return Err(format!(
                        "interpreter: slice function '{}' did not return slice",
                        func.name
                    ));
                }
            },
            IrRetTy::SRet(_) => {
                let addr = sret_addr.ok_or_else(|| {
                    format!(
                        "interpreter: missing sret buffer for function '{}'",
                        func.name
                    )
                })?;
                let bytes = self.mem.read_bytes(addr, sret_size)?;
                InterpVal::Bytes(bytes)
            }
        };

        self.mem.pop_stack(prev_stack);

        Ok(ret)
    }

    fn flush_stdout(&mut self) -> Result<(), String> {
        if let Some(output) = self.hosts.and_then(|h| h.stdout.as_ref()) {
            drain_stdout(output, &mut self.stdout)?;
        }
        Ok(())
    }

    fn run_root(&mut self, func: &'a IrFunc, args: &[i64]) -> Result<InterpResult, String> {
        let result = self.execute_root(func, args);
        let flushed = self.flush_stdout();
        let ret = result?;
        flushed?;
        Ok(InterpResult {
            ret,
            stdout: std::mem::take(&mut self.stdout),
            live_heap_blocks: self.mem.live_blocks,
        })
    }

    fn build_frame(
        &mut self,
        func: &'a IrFunc,
        args: &[i64],
        sret_addr: Option<i64>,
        ret_dst: Option<ValueId>,
        ret_dst_len: Option<ValueId>,
        depth: usize,
    ) -> Result<Frame<'a>, String> {
        let max_call_depth = self.hosts.map_or(MAX_CALL_DEPTH, HostRegistry::call_depth);
        if depth >= max_call_depth {
            return Err(format!(
                "interpreter: call depth limit ({}) exceeded calling '{}'",
                max_call_depth, func.name
            ));
        }

        let expected_args: usize = func
            .params
            .iter()
            .map(|p| match p {
                IrParam::Slice { .. } => 2,
                IrParam::Scalar { .. } | IrParam::AggPtr { .. } => 1,
            })
            .sum();
        if args.len() != expected_args {
            return Err(format!(
                "interpreter: function '{}' expects {} args, got {}",
                func.name,
                expected_args,
                args.len()
            ));
        }

        let mut vals: Vec<Option<i64>> = vec![None; func.value_types.len()];
        let mut arg_idx = 0usize;
        for p in &func.params {
            match p {
                IrParam::Scalar { val, .. } => {
                    set_val(&mut vals, *val, args[arg_idx]);
                    arg_idx += 1;
                }
                IrParam::Slice { ptr, len, .. } => {
                    set_val(&mut vals, *ptr, args[arg_idx]);
                    set_val(&mut vals, *len, args[arg_idx + 1]);
                    arg_idx += 2;
                }
                IrParam::AggPtr { ptr, .. } => {
                    set_val(&mut vals, *ptr, args[arg_idx]);
                    arg_idx += 1;
                }
            }
        }

        let frame_prev_stack = self.mem.stack_len();
        let max_slot_id = func
            .slots
            .iter()
            .map(|s| s.id.0 as usize)
            .max()
            .map(|m| m + 1)
            .unwrap_or(0);
        let mut slot_addrs: Vec<Option<i64>> = vec![None; max_slot_id];
        for slot in &func.slots {
            if slot.size < 0 {
                self.mem.pop_stack(frame_prev_stack);
                return Err(format!(
                    "interpreter: negative slot size {} in function '{}'",
                    slot.size, func.name
                ));
            }
            let align = slot.align.max(1) as usize;
            let addr = match self.mem.push_stack_region(slot.size as usize, align) {
                Ok(a) => a,
                Err(e) => {
                    self.mem.pop_stack(frame_prev_stack);
                    return Err(format!("{e} in function '{}'", func.name));
                }
            };
            slot_addrs[slot.id.0 as usize] = Some(addr);
        }

        Ok(Frame {
            func,
            cur_bb: BlockId(0),
            inst_idx: 0,
            vals,
            slot_addrs,
            sret_addr,
            frame_prev_stack,
            ret_dst,
            ret_dst_len,
            thread: None,
        })
    }

    fn resume(&mut self, tasks: &mut VecDeque<Suspended<'a>>) -> Result<Vec<Frame<'a>>, String> {
        let index = tasks
            .iter()
            .position(|task| task.wait.is_none())
            .ok_or_else(|| {
                "interpreter: trap: sync.wait would block (no runnable threads)".to_string()
            })?;
        let task = tasks.remove(index).expect("runnable thread");
        self.mem.stack = task.stack;
        Ok(task.frames)
    }

    fn exec_iterative(
        &mut self,
        root_func: &'a IrFunc,
        root_args: &[i64],
        root_sret: Option<i64>,
    ) -> Result<CallReturn, String> {
        let mut tasks: VecDeque<Suspended> = VecDeque::new();
        let mut frames = Vec::with_capacity(16);
        frames.push(self.build_frame(root_func, root_args, root_sret, None, None, 0)?);

        loop {
            let depth = frames.len();
            let (func, cur_bb, inst_idx) = {
                let top = frames.last().expect("non-empty frame stack");
                (top.func, top.cur_bb, top.inst_idx)
            };
            let bb = Self::resolve_block(func, cur_bb)?;

            if inst_idx < bb.insts.len() {
                let inst = &bb.insts[inst_idx];
                frames.last_mut().expect("non-empty frame stack").inst_idx = inst_idx + 1;
                if matches!(inst, Inst::Debug(_) | Inst::SourceLine(_)) {
                    continue;
                }
                self.tick()?;
                match self.exec_inst(
                    inst,
                    frames.last_mut().expect("non-empty frame stack"),
                    depth,
                )? {
                    Step::Next => {}
                    Step::Call(frame) => frames.push(frame),
                    Step::Spawn(args, dst) => {
                        let stack = std::mem::take(&mut self.mem.stack);
                        let child = self.spawn_thread(&args)?;
                        if let Some(dst) = dst {
                            let parent = frames.last_mut().expect("spawning frame");
                            set_val(&mut parent.vals, dst, child.thread.expect("thread handle"));
                        }
                        tasks.push_front(Suspended {
                            frames,
                            stack,
                            wait: None,
                        });
                        frames = vec![child];
                    }
                    Step::Block(wait) => {
                        if matches!(wait, Wait::Join(_)) {
                            frames.last_mut().expect("joining frame").inst_idx -= 1;
                        }
                        let stack = std::mem::take(&mut self.mem.stack);
                        tasks.push_back(Suspended {
                            frames,
                            stack,
                            wait: Some(wait),
                        });
                        frames = self.resume(&mut tasks)?;
                    }
                    Step::Wake(ptr) => {
                        if let Some(task) = tasks
                            .iter_mut()
                            .find(|task| task.wait == Some(Wait::Address(ptr)))
                        {
                            task.wait = None;
                        }
                    }
                }
                if let Some(code) = self.exit_code {
                    return Ok(CallReturn::Exit(code));
                }
                continue;
            }

            self.tick()?;
            match &bb.term {
                Terminator::Jump { target, args } => {
                    let top = frames.last_mut().expect("non-empty frame stack");
                    self.transfer_edge(func, *target, args, &mut top.vals)?;
                    top.cur_bb = *target;
                    top.inst_idx = 0;
                }
                Terminator::Branch {
                    cond,
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                } => {
                    let top = frames.last_mut().expect("non-empty frame stack");
                    let c = get_val(&top.vals, *cond, &func.name)?;
                    let (target, edge_args) = if c != 0 {
                        (*then_bb, then_args)
                    } else {
                        (*else_bb, else_args)
                    };
                    self.transfer_edge(func, target, edge_args, &mut top.vals)?;
                    top.cur_bb = target;
                    top.inst_idx = 0;
                }
                Terminator::Return { val, len } => {
                    let popped = frames.pop().expect("non-empty frame stack");
                    let call_ret = match func.ret_ty {
                        IrRetTy::Unit | IrRetTy::SRet(_) => CallReturn::Unit,
                        IrRetTy::Scalar(IrType::Unit) => {
                            let v = match val {
                                Some(vid) => get_val(&popped.vals, *vid, &func.name)?,
                                None => 0,
                            };
                            CallReturn::Scalar(v)
                        }
                        IrRetTy::Scalar(_) => {
                            let vid = val.ok_or_else(|| {
                                format!(
                                    "interpreter: scalar function '{}' returned without value",
                                    func.name
                                )
                            })?;
                            CallReturn::Scalar(get_val(&popped.vals, vid, &func.name)?)
                        }
                        IrRetTy::Slice => {
                            let p = val.ok_or_else(|| {
                                format!(
                                    "interpreter: slice function '{}' returned without ptr",
                                    func.name
                                )
                            })?;
                            let l = len.ok_or_else(|| {
                                format!(
                                    "interpreter: slice function '{}' returned without len",
                                    func.name
                                )
                            })?;
                            CallReturn::Slice(
                                get_val(&popped.vals, p, &func.name)?,
                                get_val(&popped.vals, l, &func.name)?,
                            )
                        }
                    };
                    self.mem.pop_stack(popped.frame_prev_stack);

                    if let (Some(handle), CallReturn::Scalar(v)) = (popped.thread, &call_ret) {
                        self.threads.insert(handle, Some(*v));
                        for task in &mut tasks {
                            if task.wait == Some(Wait::Join(handle)) {
                                task.wait = None;
                            }
                        }
                        frames = self.resume(&mut tasks)?;
                        continue;
                    }

                    if let Some(caller) = frames.last_mut() {
                        match call_ret {
                            CallReturn::Exit(_) => {}
                            CallReturn::Unit => {
                                if let Some(d) = popped.ret_dst {
                                    set_val(&mut caller.vals, d, 0);
                                }
                            }
                            CallReturn::Scalar(v) => {
                                if let Some(d) = popped.ret_dst {
                                    set_val(&mut caller.vals, d, v);
                                }
                            }
                            CallReturn::Slice(p, l) => {
                                if let Some(d) = popped.ret_dst {
                                    set_val(&mut caller.vals, d, p);
                                }
                                if let Some(dl) = popped.ret_dst_len {
                                    set_val(&mut caller.vals, dl, l);
                                }
                            }
                        }
                    } else {
                        return Ok(call_ret);
                    }
                }
                Terminator::Unreachable => {
                    return Err(format!(
                        "interpreter: reached Unreachable in function '{}' bb{}",
                        func.name, bb.id.0
                    ));
                }
            }
        }
    }

    fn transfer_edge(
        &self,
        func: &IrFunc,
        target: BlockId,
        args: &[ValueId],
        vals: &mut Vec<Option<i64>>,
    ) -> Result<(), String> {
        let target_bb = Self::resolve_block(func, target)?;
        if args.len() != target_bb.params.len() {
            return Err(format!(
                "interpreter: block bb{} in '{}' expects {} params, got {}",
                target.0,
                func.name,
                target_bb.params.len(),
                args.len()
            ));
        }
        let mut snapshot = Vec::with_capacity(args.len());
        for &arg in args {
            snapshot.push(get_val(vals, arg, &func.name)?);
        }
        for ((param_vid, _), v) in target_bb.params.iter().zip(snapshot) {
            set_val(vals, *param_vid, v);
        }
        Ok(())
    }

    fn exec_inst(
        &mut self,
        inst: &Inst,
        frame: &mut Frame<'a>,
        depth: usize,
    ) -> Result<Step<'a>, String> {
        let func_name = &frame.func.name;
        let vals = &mut frame.vals;
        match inst {
            Inst::Debug(_) | Inst::SourceLine(_) => {}
            Inst::FuncAddr { dst, func } => {
                self.resolve_func(*func)?;
                set_val(vals, *dst, FUNC_TAG | i64::from(func.0));
            }
            Inst::ConstInt { dst, val, .. } => {
                set_val(vals, *dst, *val);
            }
            Inst::StrPtr { dst, str_id } => {
                let addr = *self
                    .mem
                    .str_addrs
                    .get(str_id.0 as usize)
                    .ok_or_else(|| format!("interpreter: invalid StrId({})", str_id.0))?;
                set_val(vals, *dst, addr);
            }
            Inst::BinOp { dst, op, lhs, rhs } => {
                let a = get_val(vals, *lhs, func_name)?;
                let b = get_val(vals, *rhs, func_name)?;
                let ty = frame
                    .func
                    .value_types
                    .get(lhs.0 as usize)
                    .copied()
                    .unwrap_or(IrType::I64);
                let res = eval_typed_binop(*op, ty, a, b)?;
                set_val(vals, *dst, res);
            }
            Inst::UnOp { dst, op, val } => {
                let v = get_val(vals, *val, func_name)?;
                let res = if *op == IrUnOp::FNeg {
                    let f32_op = frame.func.value_types.get(val.0 as usize) == Some(&IrType::F32);
                    v ^ if f32_op { 1i64 << 31 } else { i64::MIN }
                } else {
                    eval_unop(*op, v)?
                };
                set_val(vals, *dst, res);
            }
            Inst::ConstFloat { dst, bits, .. } => {
                set_val(vals, *dst, *bits as i64);
            }
            Inst::Cast { dst, val, from, to } => {
                let v = get_val(vals, *val, func_name)?;
                set_val(vals, *dst, eval_cast(v, *from, *to));
            }
            Inst::ExternCall {
                dst,
                name,
                args,
                arg_tys,
                ret_ty,
            } => {
                let mut argv = Vec::with_capacity(args.len());
                for &a in args {
                    argv.push(get_val(vals, a, func_name)?);
                }
                let raw = match self.hosts.and_then(|h| h.fns.get(name)) {
                    Some(host) => {
                        let mut ctx = HostCtx {
                            mem: &mut self.mem,
                            stdout: &mut self.stdout,
                        };
                        host(&mut ctx, &argv)?
                    }
                    None => builtin_extern(name, &argv, arg_tys, *ret_ty)?,
                };
                if let Some(d) = dst {
                    let v = match *ret_ty {
                        IrType::Bool => (raw as u8 != 0) as i64,
                        IrType::F32 => raw as u32 as i64,
                        t => canonical_int(raw, t),
                    };
                    set_val(vals, *d, v);
                }
            }
            Inst::MaskU8 { dst, val } => {
                let v = get_val(vals, *val, func_name)?;
                set_val(vals, *dst, v & 0xFF);
            }
            Inst::SlotAddr { dst, slot } => {
                let addr = frame
                    .slot_addrs
                    .get(slot.0 as usize)
                    .and_then(|o| *o)
                    .ok_or_else(|| {
                        format!(
                            "interpreter: invalid SlotId({}) in function '{}'",
                            slot.0, func_name
                        )
                    })?;
                set_val(vals, *dst, addr);
            }
            Inst::SRetAddr { dst } => {
                let addr = frame.sret_addr.ok_or_else(|| {
                    format!(
                        "interpreter: SRetAddr used in function '{}' without SRet",
                        func_name
                    )
                })?;
                set_val(vals, *dst, addr);
            }
            Inst::Load {
                dst,
                addr,
                offset,
                width,
            } => {
                let base = get_val(vals, *addr, func_name)?;
                let ea = base
                    .checked_add(*offset as i64)
                    .ok_or_else(|| "interpreter: load address overflow".to_string())?;
                let size = width.bytes();
                let mut raw = [0u8; 8];
                raw[..size].copy_from_slice(self.mem.read_slice(ea, size)?);
                let bits = u64::from_le_bytes(raw);
                let loaded = match width {
                    MemWidth::I8 => bits as i8 as i64,
                    MemWidth::I16 => bits as i16 as i64,
                    MemWidth::I32 => bits as i32 as i64,
                    _ => bits as i64,
                };
                set_val(vals, *dst, loaded);
            }
            Inst::Store {
                addr,
                offset,
                val,
                width,
            } => {
                let base = get_val(vals, *addr, func_name)?;
                let v = get_val(vals, *val, func_name)?;
                let ea = base
                    .checked_add(*offset as i64)
                    .ok_or_else(|| "interpreter: store address overflow".to_string())?;
                self.mem
                    .write_bytes(ea, &v.to_le_bytes()[..width.bytes()])?;
            }
            Inst::MemCopy { dst, src, size } => {
                if *size < 0 {
                    return Err(format!("interpreter: negative MemCopy size {}", size));
                }
                let dst_addr = get_val(vals, *dst, func_name)?;
                let src_addr = get_val(vals, *src, func_name)?;
                if *size > 0 {
                    let tmp = self.mem.read_bytes(src_addr, *size as usize)?;
                    self.mem.write_bytes(dst_addr, &tmp)?;
                }
            }
            Inst::MemZero { dst, size } => {
                if *size < 0 {
                    return Err(format!("interpreter: negative MemZero size {}", size));
                }
                let dst_addr = get_val(vals, *dst, func_name)?;
                if *size > 0 {
                    self.mem.zero_bytes(dst_addr, *size as usize)?;
                }
            }
            Inst::Call {
                dst,
                dst_len,
                args,
                sret,
                ..
            }
            | Inst::CallTable {
                dst,
                dst_len,
                args,
                sret,
                ..
            } => {
                let index = if let Inst::CallTable { index, .. } = inst {
                    get_val(vals, *index, func_name)?
                } else {
                    0
                };
                let callee = usize::try_from(index)
                    .ok()
                    .and_then(|i| inst.callees().get(i))
                    .ok_or_else(|| {
                        format!("interpreter: trap: call table index {index} out of bounds")
                    })?;
                let callee_fn = self.resolve_func(*callee)?;
                let mut arg_vals = Vec::with_capacity(args.len());
                for &a in args {
                    arg_vals.push(get_val(vals, a, func_name)?);
                }
                let callee_sret = match sret {
                    Some(sv) => Some(get_val(vals, *sv, func_name)?),
                    None => None,
                };
                match (callee_fn.ret_ty, callee_sret) {
                    (IrRetTy::SRet(_), None) => {
                        return Err(format!(
                            "interpreter: call to SRet function '{}' missing sret pointer",
                            callee_fn.name
                        ));
                    }
                    (IrRetTy::SRet(_), Some(_)) => {}
                    (_, Some(_)) => {
                        return Err(format!(
                            "interpreter: unexpected sret pointer in call to non-SRet function '{}'",
                            callee_fn.name
                        ));
                    }
                    (_, None) => {}
                }
                let new_frame =
                    self.build_frame(callee_fn, &arg_vals, callee_sret, *dst, *dst_len, depth)?;
                return Ok(Step::Call(new_frame));
            }
            Inst::Intrinsic {
                dst,
                dst_len,
                kind,
                args,
            } => {
                let mut arg_vals = Vec::with_capacity(args.len());
                for &a in args {
                    arg_vals.push(get_val(vals, a, func_name)?);
                }
                match kind {
                    IntrinsicKind::ThreadSpawn => return Ok(Step::Spawn(arg_vals, *dst)),
                    IntrinsicKind::SyncWait => {
                        let [ptr, expected] = expect_args::<2>("SyncWait", &arg_vals)?;
                        if self.atomic_read(ptr)? as u32 == expected as u32 {
                            return Ok(Step::Block(Wait::Address(ptr)));
                        }
                        return Ok(Step::Next);
                    }
                    IntrinsicKind::SyncWakeOne => {
                        let [ptr] = expect_args::<1>("SyncWakeOne", &arg_vals)?;
                        check_atomic_align(ptr)?;
                        return Ok(Step::Wake(ptr));
                    }
                    IntrinsicKind::ThreadJoin => {
                        let [handle] = expect_args::<1>("ThreadJoin", &arg_vals)?;
                        if self.threads.get(&handle) == Some(&None) {
                            return Ok(Step::Block(Wait::Join(handle)));
                        }
                    }
                    _ => {}
                }
                self.exec_intrinsic(*kind, &arg_vals, *dst, *dst_len, vals)?;
            }
        }
        Ok(Step::Next)
    }

    fn spawn_thread(&mut self, args: &[i64]) -> Result<Frame<'a>, String> {
        let [fn_ptr, cell] = expect_args::<2>("ThreadSpawn", args)?;
        let id = u32::try_from(fn_ptr ^ FUNC_TAG)
            .map_err(|_| format!("interpreter: ThreadSpawn of non-function value {}", fn_ptr))?;
        let target = self.resolve_func(FuncId(id))?;
        if target.params.len() != 1
            || !matches!(target.params[0], IrParam::Scalar { .. })
            || target.ret_ty != IrRetTy::Scalar(IrType::I64)
        {
            return Err(format!(
                "interpreter: ThreadSpawn target '{}' must have signature (Ptr) -> I64",
                target.name
            ));
        }
        let handle = self.next_thread;
        self.next_thread += 1;
        self.threads.insert(handle, None);
        let mut frame = self.build_frame(target, &[cell], None, None, None, 0)?;
        frame.thread = Some(handle);
        Ok(frame)
    }

    fn atomic_read(&self, addr: i64) -> Result<i64, String> {
        check_atomic_align(addr)?;
        let mut raw = [0u8; 8];
        raw.copy_from_slice(self.mem.read_slice(addr, 8)?);
        Ok(i64::from_le_bytes(raw))
    }

    fn atomic_write(&mut self, addr: i64, val: i64) -> Result<(), String> {
        check_atomic_align(addr)?;
        self.mem.write_bytes(addr, &val.to_le_bytes())
    }

    fn exec_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        args: &[i64],
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        vals: &mut Vec<Option<i64>>,
    ) -> Result<(), String> {
        match kind {
            IntrinsicKind::IoWrite | IntrinsicKind::FsWrite if matches!(args, [1 | 2, _, _]) => {
                let [fd, ptr, len] = expect_args::<3>("write", args)?;
                if fd == 1 || kind == IntrinsicKind::IoWrite {
                    self.flush_stdout()?;
                }
                let bytes = self.mem.read_slice(ptr, checked_io_len(len, "write")?)?;
                let result = if fd == 2 {
                    write_descriptor(&mut std::io::stderr().lock(), bytes)
                } else if let Some(output) = self.hosts.and_then(|h| h.stdout.as_ref()) {
                    write_descriptor(&mut *output.borrow_mut(), bytes)
                } else {
                    self.stdout.extend_from_slice(bytes);
                    len
                };
                if let Some(d) = dst {
                    set_val(vals, d, result);
                }
                Ok(())
            }
            IntrinsicKind::IoWriteStr
            | IntrinsicKind::IoWriteFloat
            | IntrinsicKind::IoPrintln
            | IntrinsicKind::IoPrintI64
            | IntrinsicKind::IoWrite => {
                use IntrinsicKind::{IoPrintI64, IoPrintln, IoWrite, IoWriteFloat, IoWriteStr};
                let number;
                let bytes = match (kind, args) {
                    (IoPrintI64 | IoPrintln | IoWrite, [val]) | (IoPrintI64, [val, _]) => {
                        number = val.to_string();
                        number.as_bytes()
                    }
                    (IoWrite, [fd, _, _]) => {
                        return Err(format!("interpreter: unsupported IoWrite descriptor {fd}"))
                    }
                    (IoWriteStr | IoWriteFloat | IoPrintln | IoWrite, [ptr, len]) => {
                        self.mem.read_slice(*ptr, checked_io_len(*len, "stdout")?)?
                    }
                    _ => {
                        return Err(format!(
                            "interpreter: invalid {kind:?} argument count {}",
                            args.len()
                        ))
                    }
                };
                let newline = kind == IoPrintln
                    || (kind == IoPrintI64 && args.get(1).is_some_and(|v| *v != 0));
                write_console(self.hosts, &mut self.stdout, bytes)?;
                if newline {
                    write_console(self.hosts, &mut self.stdout, b"\n")?;
                }
                if let Some(d) = dst {
                    set_val(vals, d, bytes.len() as i64 + i64::from(newline));
                }
                Ok(())
            }
            IntrinsicKind::IoRead | IntrinsicKind::FsRead
                if kind == IntrinsicKind::IoRead || args.first() == Some(&0) =>
            {
                if self.hosts.is_some_and(|h| h.line_buffered) {
                    self.flush_stdout()?;
                }
                let [ptr, len, line] = if kind == IntrinsicKind::IoRead {
                    expect_args::<3>("IoRead", args)?
                } else {
                    let [_, ptr, len] = expect_args::<3>("FsRead", args)?;
                    [ptr, len, 0]
                };
                let bytes = self
                    .mem
                    .write_slice_mut(ptr, checked_io_len(len, "stdin")?)?;
                let n = if bytes.is_empty() {
                    0
                } else {
                    let input = self
                        .hosts
                        .and_then(|h| h.stdin.as_ref())
                        .ok_or_else(|| "interpreter: no standard input provided".to_string())?;
                    let mut input = input.borrow_mut();
                    let result = if kind == IntrinsicKind::FsRead {
                        input.get_mut().read(bytes)
                    } else {
                        read_console(&mut *input, bytes, line != 0)
                    };
                    match result {
                        Ok(n) if n <= bytes.len() => n as i64,
                        Ok(_) => return Err("interpreter: input exceeded buffer".into()),
                        Err(e) => -i64::from(
                            e.raw_os_error()
                                .filter(|n| (1..=4095).contains(n))
                                .unwrap_or(5),
                        ),
                    }
                };
                if let Some(d) = dst {
                    set_val(vals, d, n);
                }
                Ok(())
            }
            IntrinsicKind::IoState | IntrinsicKind::IoIsTty | IntrinsicKind::IoRead => {
                Err("interpreter: invalid console intrinsic".into())
            }
            IntrinsicKind::OsCwd => {
                let [ptr, len] = expect_args::<2>("OsCwd", args)?;
                let path = self.hosts.and_then(|h| h.cwd.as_deref());
                let n = match path {
                    Some(path) if (path.len() as i64) <= len => {
                        self.mem.write_bytes(ptr, path)?;
                        path.len() as i64
                    }
                    Some(_) => -34,
                    None => -2,
                };
                if let Some(d) = dst {
                    set_val(vals, d, n);
                }
                Ok(())
            }
            IntrinsicKind::TimeSleepMs => {
                let [ms] = expect_args::<1>("TimeSleepMs", args)?;
                let valid = (0..=i64::from(i32::MAX)).contains(&ms);
                if valid {
                    self.clock_ns = self.clock_ns.saturating_add(ms * 1_000_000);
                }
                if let Some(d) = dst {
                    set_val(vals, d, if valid { 0 } else { -22 });
                }
                Ok(())
            }
            IntrinsicKind::MemTryAlloc => {
                let [size] = expect_args::<1>("MemTryAlloc", args)?;
                let ptr = self.mem.alloc_heap(size, None).unwrap_or(0);
                if let Some(d) = dst {
                    set_val(vals, d, ptr);
                }
                Ok(())
            }
            IntrinsicKind::MemAlloc => {
                if args.len() != 1 {
                    return Err(format!(
                        "interpreter: MemAlloc expects 1 arg, got {}",
                        args.len()
                    ));
                }
                let ptr = self.mem.alloc_heap(args[0], None)?;
                if let Some(d) = dst {
                    set_val(vals, d, ptr);
                }
                Ok(())
            }
            IntrinsicKind::MemRealloc => {
                let [ptr, old, new] = args else {
                    return Err(format!(
                        "interpreter: MemRealloc expects 3 args, got {}",
                        args.len()
                    ));
                };
                let ptr = self.mem.alloc_heap(*new, Some((*ptr, *old)))?;
                if let Some(d) = dst {
                    set_val(vals, d, ptr);
                }
                Ok(())
            }
            IntrinsicKind::MemFree => {
                if args.len() != 2 {
                    return Err(format!(
                        "interpreter: MemFree expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.mem.free_heap(args[0], args[1])?;
                if let Some(d) = dst {
                    set_val(vals, d, 0);
                }
                Ok(())
            }
            IntrinsicKind::ClockNowNs => {
                if !args.is_empty() {
                    return Err(format!(
                        "interpreter: ClockNowNs expects 0 args, got {}",
                        args.len()
                    ));
                }
                let now = self.clock_ns;
                self.clock_ns = self.clock_ns.saturating_add(1000);
                if let Some(d) = dst {
                    set_val(vals, d, now);
                }
                Ok(())
            }
            IntrinsicKind::OsArgc => {
                if !args.is_empty() {
                    return Err(format!(
                        "interpreter: OsArgc expects 0 args, got {}",
                        args.len()
                    ));
                }
                if let Some(d) = dst {
                    set_val(vals, d, 1);
                }
                Ok(())
            }
            IntrinsicKind::OsArgv => {
                if args.len() != 1 {
                    return Err(format!(
                        "interpreter: OsArgv expects 1 arg, got {}",
                        args.len()
                    ));
                }
                if args[0] != 0 {
                    return Err(format!(
                        "interpreter: OsArgv index {} out of bounds (argc = 1)",
                        args[0]
                    ));
                }
                if let Some(d) = dst {
                    set_val(vals, d, self.mem.argv0_ptr);
                }
                if let Some(dl) = dst_len {
                    set_val(vals, dl, self.mem.argv0_len);
                }
                Ok(())
            }
            IntrinsicKind::MemMove => {
                let [to, from, len] = expect_args::<3>("MemMove", args)?;
                let len = checked_io_len(len, "MemMove")?;
                let tmp = self.mem.read_bytes(from, len)?;
                self.mem.write_bytes(to, &tmp)
            }
            IntrinsicKind::Trap => {
                self.flush_stdout()?;
                Err("interpreter: trap: rt.trap() executed".to_string())
            }
            IntrinsicKind::AtomicLoad => {
                let [ptr] = expect_args::<1>("AtomicLoad", args)?;
                let v = self.atomic_read(ptr)?;
                if let Some(d) = dst {
                    set_val(vals, d, v);
                }
                Ok(())
            }
            IntrinsicKind::AtomicStore => {
                let [ptr, v] = expect_args::<2>("AtomicStore", args)?;
                self.atomic_write(ptr, v)
            }
            IntrinsicKind::AtomicCas => {
                let [ptr, expected, new] = expect_args::<3>("AtomicCas", args)?;
                let old = self.atomic_read(ptr)?;
                self.atomic_write(ptr, if old == expected { new } else { old })?;
                if let Some(d) = dst {
                    set_val(vals, d, old);
                }
                Ok(())
            }
            IntrinsicKind::AtomicFetchAdd => {
                let [ptr, delta] = expect_args::<2>("AtomicFetchAdd", args)?;
                let old = self.atomic_read(ptr)?;
                self.atomic_write(ptr, old.wrapping_add(delta))?;
                if let Some(d) = dst {
                    set_val(vals, d, old);
                }
                Ok(())
            }
            IntrinsicKind::SyncWait | IntrinsicKind::SyncWakeOne | IntrinsicKind::ThreadSpawn => {
                Err(format!(
                    "interpreter: {kind:?} outside an instruction frame"
                ))
            }
            IntrinsicKind::ThreadJoin => {
                let [handle] = expect_args::<1>("ThreadJoin", args)?;
                let v = self.threads.remove(&handle).flatten().ok_or_else(|| {
                    format!(
                        "interpreter: ThreadJoin of unknown or already joined handle {}",
                        handle
                    )
                })?;
                if let Some(d) = dst {
                    set_val(vals, d, v);
                }
                Ok(())
            }
            IntrinsicKind::OsExit => {
                let [code] = expect_args::<1>("OsExit", args)?;
                self.exit_code = Some(code);
                Ok(())
            }
            IntrinsicKind::OsEnvLen | IntrinsicKind::OsEnv => {
                let [ptr, len] = expect_args::<2>("OsEnv", args)?;
                if !(1..=MAX_ENV_KEY_LEN).contains(&len) {
                    return Err(format!(
                        "interpreter: env key length {} outside 1..=255",
                        len
                    ));
                }
                let found = self
                    .mem
                    .env_addrs
                    .get(self.mem.read_slice(ptr, len as usize)?)
                    .copied();
                if kind == IntrinsicKind::OsEnvLen {
                    if let Some(d) = dst {
                        set_val(vals, d, found.map_or(-1, |(_, n)| n));
                    }
                } else {
                    let (at, n) = found.unwrap_or((GUARD_END, 0));
                    if let Some(d) = dst {
                        set_val(vals, d, at);
                    }
                    if let Some(dl) = dst_len {
                        set_val(vals, dl, n);
                    }
                }
                Ok(())
            }
            IntrinsicKind::OsSyscall6
            | IntrinsicKind::FsSeek
            | IntrinsicKind::FsRemoveFile
            | IntrinsicKind::FsStat
            | IntrinsicKind::FsReadDir
            | IntrinsicKind::NetSetReadTimeout
            | IntrinsicKind::NetSetWriteTimeout
            | IntrinsicKind::NetPollReadable
            | IntrinsicKind::OsExecSh
            | IntrinsicKind::FsOpen
            | IntrinsicKind::FsRead
            | IntrinsicKind::FsWrite
            | IntrinsicKind::FsClose
            | IntrinsicKind::NetTcpListen
            | IntrinsicKind::NetTcpAccept
            | IntrinsicKind::NetTcpConnect
            | IntrinsicKind::NetSend
            | IntrinsicKind::NetRecv
            | IntrinsicKind::NetClose
            | IntrinsicKind::HwOut
            | IntrinsicKind::HwIn => Err(format!(
                "interpreter: OS intrinsic {:?} unsupported in pure interpreter",
                kind
            )),
        }
    }
}

fn expect_args<const N: usize>(name: &str, args: &[i64]) -> Result<[i64; N], String> {
    args.try_into().map_err(|_| {
        format!(
            "interpreter: {} expects {} args, got {}",
            name,
            N,
            args.len()
        )
    })
}

fn check_atomic_align(addr: i64) -> Result<(), String> {
    if addr % 8 != 0 {
        return Err(format!("interpreter: unaligned atomic access at {}", addr));
    }
    Ok(())
}

fn write_descriptor(output: &mut dyn Write, bytes: &[u8]) -> i64 {
    output.write(bytes).map_or(-1, |n| n as i64)
}

fn drain_stdout(output: &RefCell<Box<dyn Write>>, buf: &mut Vec<u8>) -> Result<(), String> {
    if !buf.is_empty() {
        let mut output = output.borrow_mut();
        output
            .write_all(buf)
            .and_then(|()| output.flush())
            .map_err(|e| format!("interpreter: stdout: {e}"))?;
        buf.clear();
    }
    Ok(())
}

fn write_console(
    hosts: Option<&HostRegistry>,
    buf: &mut Vec<u8>,
    mut bytes: &[u8],
) -> Result<(), String> {
    let Some((output, tty)) = hosts.and_then(|h| h.stdout.as_ref().map(|s| (s, h.line_buffered)))
    else {
        buf.extend_from_slice(bytes);
        return Ok(());
    };
    while !bytes.is_empty() {
        if buf.len() >= CAPACITY {
            drain_stdout(output, buf)?;
        }
        let chunk = &bytes[..bytes.len().min(CAPACITY - buf.len())];
        let newline = tty
            .then(|| chunk.iter().position(|&b| b == b'\n'))
            .flatten();
        let n = newline.map_or(chunk.len(), |i| i + 1);
        buf.extend_from_slice(&chunk[..n]);
        if buf.len() == CAPACITY || newline.is_some() {
            drain_stdout(output, buf)?;
        }
        bytes = &bytes[n..];
    }
    Ok(())
}

fn read_console(input: &mut impl BufRead, bytes: &mut [u8], line: bool) -> std::io::Result<usize> {
    let mut pos = 0;
    while pos < bytes.len() {
        let available = match input.fill_buf() {
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) if pos != 0 => break,
            other => other?,
        };
        let chunk = &available[..available.len().min(bytes.len() - pos)];
        if chunk.is_empty() {
            break;
        }
        let end = if line {
            chunk.iter().position(|&b| b == b'\n')
        } else {
            None
        };
        let n = end.map_or(chunk.len(), |i| i + 1);
        bytes[pos..pos + n].copy_from_slice(&chunk[..n]);
        input.consume(n);
        pos += n;
        if !line || end.is_some() {
            break;
        }
    }
    Ok(pos)
}

fn checked_io_len(len: i64, name: &str) -> Result<usize, String> {
    if len < 0 {
        return Err(format!("interpreter: {} negative length {}", name, len));
    }
    usize::try_from(len).map_err(|_| format!("interpreter: {} length overflow", name))
}

fn get_val(vals: &[Option<i64>], id: ValueId, fn_name: &str) -> Result<i64, String> {
    vals.get(id.0 as usize)
        .and_then(|v| *v)
        .ok_or_else(|| format!("interpreter: undefined value v{} in '{}'", id.0, fn_name))
}

fn set_val(vals: &mut Vec<Option<i64>>, id: ValueId, val: i64) {
    let idx = id.0 as usize;
    if idx >= vals.len() {
        vals.resize(idx + 1, None);
    }
    vals[idx] = Some(val);
}

fn eval_binop(op: IrBinOp, lhs: i64, rhs: i64) -> Result<i64, String> {
    match op {
        IrBinOp::Add => lhs
            .checked_add(rhs)
            .ok_or_else(|| "interpreter: integer overflow in Add".to_string()),
        IrBinOp::Sub => lhs
            .checked_sub(rhs)
            .ok_or_else(|| "interpreter: integer overflow in Sub".to_string()),
        IrBinOp::Mul => lhs
            .checked_mul(rhs)
            .ok_or_else(|| "interpreter: integer overflow in Mul".to_string()),
        IrBinOp::Div => {
            if rhs == 0 {
                return Err("interpreter: division by zero".to_string());
            }
            lhs.checked_div(rhs)
                .ok_or_else(|| "interpreter: integer overflow in Div".to_string())
        }
        IrBinOp::Mod => {
            if rhs == 0 {
                return Err("interpreter: modulo by zero".to_string());
            }
            lhs.checked_rem(rhs)
                .ok_or_else(|| "interpreter: integer overflow in Mod".to_string())
        }
        IrBinOp::BitAnd => Ok(lhs & rhs),
        IrBinOp::BitOr => Ok(lhs | rhs),
        IrBinOp::BitXor => Ok(lhs ^ rhs),
        IrBinOp::Shl => {
            if !(0..64).contains(&rhs) {
                return Err(format!(
                    "interpreter: Shl amount {} out of range 0..64",
                    rhs
                ));
            }
            Ok(((lhs as u64) << (rhs as u32)) as i64)
        }
        IrBinOp::Shr => {
            if !(0..64).contains(&rhs) {
                return Err(format!(
                    "interpreter: Shr amount {} out of range 0..64",
                    rhs
                ));
            }
            Ok(lhs >> rhs)
        }
        IrBinOp::Eq => Ok(if lhs == rhs { 1 } else { 0 }),
        IrBinOp::Ne => Ok(if lhs != rhs { 1 } else { 0 }),
        IrBinOp::Lt => Ok(if lhs < rhs { 1 } else { 0 }),
        IrBinOp::Le => Ok(if lhs <= rhs { 1 } else { 0 }),
        IrBinOp::Gt => Ok(if lhs > rhs { 1 } else { 0 }),
        IrBinOp::Ge => Ok(if lhs >= rhs { 1 } else { 0 }),
        IrBinOp::Min => Ok(lhs.min(rhs)),
        IrBinOp::Max => Ok(lhs.max(rhs)),
        IrBinOp::SatSub => Ok(lhs.saturating_sub(rhs).max(0)),
        IrBinOp::WrappingAdd => Ok(lhs.wrapping_add(rhs)),
        IrBinOp::WrappingSub => Ok(lhs.wrapping_sub(rhs)),
        IrBinOp::WrappingMul => Ok(lhs.wrapping_mul(rhs)),
        IrBinOp::FAdd
        | IrBinOp::FSub
        | IrBinOp::FMul
        | IrBinOp::FDiv
        | IrBinOp::FEq
        | IrBinOp::FNe
        | IrBinOp::FLt
        | IrBinOp::FLe
        | IrBinOp::FGt
        | IrBinOp::FGe => Err(format!("interpreter: float op {:?} on integers", op)),
    }
}

fn eval_typed_binop(op: IrBinOp, ty: IrType, lhs: i64, rhs: i64) -> Result<i64, String> {
    if op.is_float() {
        return eval_float_binop(op, ty, lhs, rhs);
    }
    if !ty.is_unsigned64() {
        return eval_binop(op, lhs, rhs);
    }
    let (a, b) = (lhs as u64, rhs as u64);
    let overflow = || {
        format!(
            "interpreter: unsigned overflow or division by zero in {:?}",
            op
        )
    };
    let v = match op {
        IrBinOp::Add => a.checked_add(b).ok_or_else(overflow)?,
        IrBinOp::Sub => a.checked_sub(b).ok_or_else(overflow)?,
        IrBinOp::Mul => a.checked_mul(b).ok_or_else(overflow)?,
        IrBinOp::Div => a.checked_div(b).ok_or_else(overflow)?,
        IrBinOp::Mod => a.checked_rem(b).ok_or_else(overflow)?,
        IrBinOp::Shr if b < 64 => a >> b,
        IrBinOp::Lt => (a < b) as u64,
        IrBinOp::Le => (a <= b) as u64,
        IrBinOp::Gt => (a > b) as u64,
        IrBinOp::Ge => (a >= b) as u64,
        IrBinOp::Min => a.min(b),
        IrBinOp::Max => a.max(b),
        IrBinOp::SatSub => a.saturating_sub(b),
        _ => return eval_binop(op, lhs, rhs),
    };
    Ok(v as i64)
}

fn eval_float_binop(op: IrBinOp, ty: IrType, lhs: i64, rhs: i64) -> Result<i64, String> {
    macro_rules! eval {
        ($x:expr, $y:expr) => {{
            let (x, y) = ($x, $y);
            Ok(match op {
                IrBinOp::FAdd => (x + y).to_bits() as i64,
                IrBinOp::FSub => (x - y).to_bits() as i64,
                IrBinOp::FMul => (x * y).to_bits() as i64,
                IrBinOp::FDiv => (x / y).to_bits() as i64,
                IrBinOp::FEq => (x == y) as i64,
                IrBinOp::FNe => (x != y) as i64,
                IrBinOp::FLt => (x < y) as i64,
                IrBinOp::FLe => (x <= y) as i64,
                IrBinOp::FGt => (x > y) as i64,
                IrBinOp::FGe => (x >= y) as i64,
                _ => return Err(format!("interpreter: {:?} is not a float op", op)),
            })
        }};
    }
    match ty {
        IrType::F32 => eval!(f32::from_bits(lhs as u32), f32::from_bits(rhs as u32)),
        IrType::F64 => eval!(f64::from_bits(lhs as u64), f64::from_bits(rhs as u64)),
        _ => Err(format!("interpreter: float op {:?} on {:?}", op, ty)),
    }
}

fn eval_unop(op: IrUnOp, val: i64) -> Result<i64, String> {
    match op {
        IrUnOp::Neg => val
            .checked_neg()
            .ok_or_else(|| "interpreter: integer overflow in Neg".to_string()),
        IrUnOp::Not => Ok(if val == 0 { 1 } else { 0 }),
        IrUnOp::FNeg => Err("interpreter: FNeg needs an operand type".to_string()),
        IrUnOp::SqrtF64 => Ok(f64::from_bits(val as u64).sqrt().to_bits() as i64),
        IrUnOp::Popcount => Ok(i64::from(val.count_ones())),
        IrUnOp::Clz => Ok(i64::from(val.leading_zeros())),
        IrUnOp::Ctz => Ok(i64::from(val.trailing_zeros())),
    }
}

pub fn interpret_entry(module: &IrModule) -> Result<InterpResult, String> {
    interpret_entry_with_hosts(module, &HostRegistry::default())
}

pub fn interpret_entry_with_hosts(
    module: &IrModule,
    hosts: &HostRegistry,
) -> Result<InterpResult, String> {
    let entry_id = module
        .entry
        .ok_or_else(|| "interpreter: module has no entry function".to_string())?;
    let mut interp = Interpreter::new(module, hosts)?;
    let func = interp.resolve_func(entry_id)?;
    interp.run_root(func, &[])
}

pub fn interpret_fn(
    module: &IrModule,
    fn_name: &str,
    args: &[i64],
) -> Result<InterpResult, String> {
    interpret_fn_with_hosts(module, fn_name, args, &HostRegistry::default())
}

pub fn interpret_fn_with_hosts(
    module: &IrModule,
    fn_name: &str,
    args: &[i64],
    hosts: &HostRegistry,
) -> Result<InterpResult, String> {
    let mut interp = Interpreter::new(module, hosts)?;
    let func = if let Some(&id) = module.fn_index.get(fn_name) {
        interp.resolve_func(id)?
    } else {
        module
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .ok_or_else(|| format!("interpreter: unknown function '{}'", fn_name))?
    };
    interp.run_root(func, args)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use word_ir::ir::{SlotId, StackSlot, StrId};
    use word_ir::layout::{ConstEnv, TypeLayouts};

    fn make_module(
        functions: Vec<IrFunc>,
        entry: Option<FuncId>,
        strings: Vec<String>,
    ) -> IrModule {
        let mut fn_index = BTreeMap::new();
        for f in &functions {
            fn_index.insert(f.name.clone(), f.id);
        }
        IrModule {
            functions,
            fn_index,
            entry,
            strings: strings.iter().map(|s| s.as_str().into()).collect(),
            layouts: TypeLayouts::default(),
            consts: ConstEnv::default(),
            used_intrinsics: BTreeSet::new(),
            externs: Vec::new(),
        }
    }

    fn base_fn(
        id: u32,
        name: &str,
        params: Vec<IrParam>,
        ret_ty: IrRetTy,
        blocks: Vec<BasicBlock>,
    ) -> IrFunc {
        IrFunc {
            id: FuncId(id),
            name: name.to_string(),
            is_pub: true,
            crate_name: "test".to_string(),
            params,
            ret_ty,
            slots: Vec::new(),
            blocks,
            value_types: Vec::new(),
            leaf_const_ret: None,
            is_extern_c: false,
            export_name: None,
        }
    }

    #[test]
    fn typed_shr_matches_rust_for_all_ir_shift_counts() {
        macro_rules! check {
            ($ty:ident, $values:expr) => {{
                let ty = IrType::$ty;
                for value in $values {
                    for count in 0..64 {
                        assert_eq!(
                            eval_typed_binop(IrBinOp::Shr, ty, value as i64, i64::from(count)),
                            Ok(value.unbounded_shr(count) as i64),
                            "{ty:?}: {value} >> {count}"
                        );
                    }
                }
                for count in [-1, 64] {
                    assert!(
                        eval_typed_binop(IrBinOp::Shr, ty, 1, count).is_err(),
                        "{ty:?}: 1 >> {count}"
                    );
                }
            }};
        }

        check!(I8, i8::MIN..=i8::MAX);
        check!(U8, u8::MIN..=u8::MAX);
        check!(I16, [i16::MIN, -3, -1, 0, 1, 0x5aa5, i16::MAX]);
        check!(U16, [u16::MIN, 1, 1 << 15, 0xa55a, u16::MAX]);
        check!(I32, [i32::MIN, -3, -1, 0, 1, 0x5aa5_3cc3, i32::MAX]);
        check!(U32, [u32::MIN, 1, 1 << 31, 0xa55a_c33c, u32::MAX]);
        check!(
            I64,
            [i64::MIN, -3, -1, 0, 1, 0x5aa5_3cc3_f00f_9696, i64::MAX]
        );
        check!(U64, [u64::MIN, 1, 1 << 63, 0xa55a_c33c_0ff0_6969, u64::MAX]);
    }

    #[test]
    fn test_binop_unop_mask_and_edge_cases() {
        assert_eq!(eval_binop(IrBinOp::Add, 3, 4).unwrap(), 7);
        assert!(eval_binop(IrBinOp::Add, i64::MAX, 1).is_err());
        assert_eq!(eval_binop(IrBinOp::Sub, 3, 10).unwrap(), -7);
        assert!(eval_binop(IrBinOp::Sub, i64::MIN, 1).is_err());
        assert_eq!(eval_binop(IrBinOp::Mul, -6, 7).unwrap(), -42);
        assert!(eval_binop(IrBinOp::Mul, i64::MAX, 2).is_err());
        assert_eq!(eval_binop(IrBinOp::Div, -7, 2).unwrap(), -3);
        assert!(eval_binop(IrBinOp::Div, 1, 0).is_err());
        assert!(eval_binop(IrBinOp::Div, i64::MIN, -1).is_err());
        assert_eq!(eval_binop(IrBinOp::Mod, -7, 2).unwrap(), -1);
        assert!(eval_binop(IrBinOp::Mod, 1, 0).is_err());
        assert!(eval_binop(IrBinOp::Mod, i64::MIN, -1).is_err());
        assert_eq!(eval_binop(IrBinOp::BitAnd, 0b1100, 0b1010).unwrap(), 0b1000);
        assert_eq!(eval_binop(IrBinOp::BitOr, 0b1100, 0b1010).unwrap(), 0b1110);
        assert_eq!(eval_binop(IrBinOp::BitXor, 0b1100, 0b1010).unwrap(), 0b0110);
        assert_eq!(eval_binop(IrBinOp::Shl, 1, 63).unwrap(), i64::MIN);
        assert_eq!(eval_binop(IrBinOp::Shr, i64::MIN, 63).unwrap(), -1);
        assert!(eval_binop(IrBinOp::Shl, 1, 64).is_err());
        assert!(eval_binop(IrBinOp::Shr, 1, -1).is_err());
        assert_eq!(eval_binop(IrBinOp::Eq, 5, 5).unwrap(), 1);
        assert_eq!(eval_binop(IrBinOp::Ne, 5, 5).unwrap(), 0);
        assert_eq!(eval_binop(IrBinOp::Lt, -1, 0).unwrap(), 1);
        assert_eq!(eval_binop(IrBinOp::Le, 5, 5).unwrap(), 1);
        assert_eq!(eval_binop(IrBinOp::Gt, 5, 6).unwrap(), 0);
        assert_eq!(eval_binop(IrBinOp::Ge, 6, 6).unwrap(), 1);
        assert_eq!(eval_binop(IrBinOp::Min, 3, -5).unwrap(), -5);
        assert_eq!(eval_binop(IrBinOp::Max, 3, -5).unwrap(), 3);
        assert_eq!(eval_binop(IrBinOp::SatSub, 3, 10).unwrap(), 0);
        assert_eq!(eval_binop(IrBinOp::SatSub, 10, 3).unwrap(), 7);
        assert_eq!(
            eval_binop(IrBinOp::WrappingAdd, i64::MAX, 1).unwrap(),
            i64::MIN
        );
        assert_eq!(
            eval_binop(IrBinOp::WrappingSub, i64::MIN, 1).unwrap(),
            i64::MAX
        );
        assert_eq!(eval_binop(IrBinOp::WrappingMul, i64::MAX, 2).unwrap(), -2);
        assert_eq!(eval_unop(IrUnOp::Neg, 42).unwrap(), -42);
        assert!(eval_unop(IrUnOp::Neg, i64::MIN).is_err());
        assert_eq!(eval_unop(IrUnOp::Not, 0).unwrap(), 1);
        assert_eq!(eval_unop(IrUnOp::Not, 7).unwrap(), 0);
    }

    #[test]
    fn test_parallel_copy_loop_swap_and_mask_u8() {
        let f = base_fn(
            0,
            "swap_loop",
            vec![
                IrParam::Scalar {
                    name: "n".to_string(),
                    val: ValueId(0),
                    ty: IrType::I64,
                },
                IrParam::Scalar {
                    name: "a".to_string(),
                    val: ValueId(1),
                    ty: IrType::I64,
                },
                IrParam::Scalar {
                    name: "b".to_string(),
                    val: ValueId(2),
                    ty: IrType::I64,
                },
            ],
            IrRetTy::Scalar(IrType::I64),
            vec![
                BasicBlock {
                    id: BlockId(0),
                    params: Vec::new(),
                    insts: Vec::new(),
                    term: Terminator::Jump {
                        target: BlockId(1),
                        args: vec![ValueId(0), ValueId(1), ValueId(2)],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    params: vec![
                        (ValueId(3), IrType::I64),
                        (ValueId(4), IrType::I64),
                        (ValueId(5), IrType::I64),
                    ],
                    insts: vec![
                        Inst::ConstInt {
                            dst: ValueId(6),
                            val: 0,
                            ty: IrType::I64,
                        },
                        Inst::BinOp {
                            dst: ValueId(7),
                            op: IrBinOp::Gt,
                            lhs: ValueId(3),
                            rhs: ValueId(6),
                        },
                    ],
                    term: Terminator::Branch {
                        cond: ValueId(7),
                        then_bb: BlockId(2),
                        then_args: Vec::new(),
                        else_bb: BlockId(3),
                        else_args: Vec::new(),
                    },
                },
                BasicBlock {
                    id: BlockId(2),
                    params: Vec::new(),
                    insts: vec![
                        Inst::ConstInt {
                            dst: ValueId(8),
                            val: 1,
                            ty: IrType::I64,
                        },
                        Inst::BinOp {
                            dst: ValueId(9),
                            op: IrBinOp::Sub,
                            lhs: ValueId(3),
                            rhs: ValueId(8),
                        },
                    ],
                    term: Terminator::Jump {
                        target: BlockId(1),
                        args: vec![ValueId(9), ValueId(5), ValueId(4)],
                    },
                },
                BasicBlock {
                    id: BlockId(3),
                    params: Vec::new(),
                    insts: vec![Inst::MaskU8 {
                        dst: ValueId(10),
                        val: ValueId(4),
                    }],
                    term: Terminator::Return {
                        val: Some(ValueId(10)),
                        len: None,
                    },
                },
            ],
        );
        let m = make_module(vec![f], Some(FuncId(0)), Vec::new());
        let r1 = interpret_fn(&m, "swap_loop", &[3, 0x1122, 0x3344]).unwrap();
        assert_eq!(r1.ret, InterpVal::Scalar(0x44));
        let r2 = interpret_fn(&m, "swap_loop", &[4, 0x1122, 0x3344]).unwrap();
        assert_eq!(r2.ret, InterpVal::Scalar(0x22));
    }

    #[test]
    fn test_overlap_memcopy_memzero_and_sret() {
        let mut f = base_fn(
            0,
            "make_bytes",
            Vec::new(),
            IrRetTy::SRet(8),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::SlotAddr {
                        dst: ValueId(0),
                        slot: SlotId(0),
                    },
                    Inst::ConstInt {
                        dst: ValueId(1),
                        val: 0x0807_0605_0403_0201u64 as i64,
                        ty: IrType::I64,
                    },
                    Inst::Store {
                        addr: ValueId(0),
                        offset: 0,
                        val: ValueId(1),
                        width: MemWidth::I64,
                    },
                    Inst::ConstInt {
                        dst: ValueId(2),
                        val: 2,
                        ty: IrType::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(3),
                        op: IrBinOp::Add,
                        lhs: ValueId(0),
                        rhs: ValueId(2),
                    },
                    Inst::MemCopy {
                        dst: ValueId(3),
                        src: ValueId(0),
                        size: 4,
                    },
                    Inst::SRetAddr { dst: ValueId(4) },
                    Inst::MemZero {
                        dst: ValueId(4),
                        size: 8,
                    },
                    Inst::MemCopy {
                        dst: ValueId(4),
                        src: ValueId(0),
                        size: 8,
                    },
                ],
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
        );
        f.slots.push(StackSlot {
            id: SlotId(0),
            size: 8,
            align: 8,
        });
        let m = make_module(vec![f], Some(FuncId(0)), Vec::new());
        let res = interpret_fn(&m, "make_bytes", &[]).unwrap();
        assert_eq!(res.ret, InterpVal::Bytes(vec![1, 2, 1, 2, 3, 4, 7, 8]));
    }

    #[test]
    fn test_slice_call_and_io_intrinsics() {
        let callee = base_fn(
            1,
            "make_slice",
            Vec::new(),
            IrRetTy::Slice,
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::StrPtr {
                        dst: ValueId(0),
                        str_id: StrId(0),
                    },
                    Inst::ConstInt {
                        dst: ValueId(1),
                        val: 5,
                        ty: IrType::I64,
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(0)),
                    len: Some(ValueId(1)),
                },
            }],
        );
        let entry = base_fn(
            0,
            "main",
            Vec::new(),
            IrRetTy::Scalar(IrType::I64),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::Call {
                        dst: Some(ValueId(0)),
                        dst_len: Some(ValueId(1)),
                        callee: FuncId(1),
                        args: Vec::new(),
                        sret: None,
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(2)),
                        dst_len: None,
                        kind: IntrinsicKind::IoPrintln,
                        args: vec![ValueId(0), ValueId(1)],
                    },
                    Inst::ConstInt {
                        dst: ValueId(3),
                        val: -42,
                        ty: IrType::I64,
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(4)),
                        dst_len: None,
                        kind: IntrinsicKind::IoPrintI64,
                        args: vec![ValueId(3)],
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(5)),
                        dst_len: None,
                        kind: IntrinsicKind::OsArgc,
                        args: Vec::new(),
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(6)),
                        dst_len: None,
                        kind: IntrinsicKind::ClockNowNs,
                        args: Vec::new(),
                    },
                    Inst::BinOp {
                        dst: ValueId(7),
                        op: IrBinOp::Add,
                        lhs: ValueId(2),
                        rhs: ValueId(4),
                    },
                    Inst::BinOp {
                        dst: ValueId(8),
                        op: IrBinOp::Add,
                        lhs: ValueId(7),
                        rhs: ValueId(5),
                    },
                    Inst::BinOp {
                        dst: ValueId(9),
                        op: IrBinOp::Add,
                        lhs: ValueId(8),
                        rhs: ValueId(6),
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(9)),
                    len: None,
                },
            }],
        );
        let m = make_module(
            vec![entry, callee],
            Some(FuncId(0)),
            vec!["hello".to_string()],
        );
        let res = interpret_entry(&m).unwrap();
        assert_eq!(res.stdout, b"hello\n-42");
        assert_eq!(res.ret, InterpVal::Scalar(6 + 3 + 1 + 1000));
    }

    #[test]
    fn test_heap_bounds_uaf_double_free_and_guard() {
        let alloc_uaf = base_fn(
            0,
            "uaf",
            Vec::new(),
            IrRetTy::Scalar(IrType::I64),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 16,
                        ty: IrType::I64,
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(1)),
                        dst_len: None,
                        kind: IntrinsicKind::MemAlloc,
                        args: vec![ValueId(0)],
                    },
                    Inst::Intrinsic {
                        dst: None,
                        dst_len: None,
                        kind: IntrinsicKind::MemFree,
                        args: vec![ValueId(1), ValueId(0)],
                    },
                    Inst::Load {
                        dst: ValueId(2),
                        addr: ValueId(1),
                        offset: 0,
                        width: MemWidth::U8,
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(2)),
                    len: None,
                },
            }],
        );
        let m = make_module(vec![alloc_uaf], Some(FuncId(0)), Vec::new());
        let err = interpret_entry(&m).unwrap_err();
        assert!(err.contains("use-after-free"), "unexpected err: {}", err);

        let guard_fn = base_fn(
            0,
            "null_deref",
            Vec::new(),
            IrRetTy::Scalar(IrType::I64),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 8,
                        ty: IrType::Ptr,
                    },
                    Inst::Load {
                        dst: ValueId(1),
                        addr: ValueId(0),
                        offset: 0,
                        width: MemWidth::U8,
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(1)),
                    len: None,
                },
            }],
        );
        let m2 = make_module(vec![guard_fn], Some(FuncId(0)), Vec::new());
        let err2 = interpret_entry(&m2).unwrap_err();
        assert!(
            err2.contains("null/guard dereference"),
            "unexpected err: {}",
            err2
        );
    }

    #[test]
    fn debug_metadata_does_not_consume_step_budget() {
        let function = base_fn(
            0,
            "main",
            vec![],
            IrRetTy::Unit,
            vec![BasicBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    Inst::Debug(Box::new(word_ir::debug::DebugEvent::Scope(vec![]))),
                    Inst::SourceLine(word_ir::debug::SourceLocation {
                        file_id: 0,
                        line: 1,
                    }),
                ],
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
        );
        let module = make_module(vec![function], Some(FuncId(0)), vec![]);
        let mut hosts = HostRegistry::new();
        hosts.set_step_limit(1);
        assert_eq!(
            interpret_entry_with_hosts(&module, &hosts).unwrap().ret,
            InterpVal::Unit
        );
    }

    #[test]
    fn test_step_budget_and_unsupported_os_intrinsic() {
        let inf = base_fn(
            0,
            "inf",
            Vec::new(),
            IrRetTy::Unit,
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Jump {
                    target: BlockId(0),
                    args: Vec::new(),
                },
            }],
        );
        let m = make_module(vec![inf], Some(FuncId(0)), Vec::new());
        let mut hosts = HostRegistry::new();
        hosts.set_step_limit(10_000);
        let err = interpret_entry_with_hosts(&m, &hosts).unwrap_err();
        assert!(err.contains("step budget"), "unexpected err: {}", err);

        let os = base_fn(
            0,
            "os",
            Vec::new(),
            IrRetTy::Unit,
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![Inst::Intrinsic {
                    dst: None,
                    dst_len: None,
                    kind: IntrinsicKind::FsClose,
                    args: Vec::new(),
                }],
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
        );
        let m2 = make_module(vec![os], Some(FuncId(0)), Vec::new());
        let err2 = interpret_entry(&m2).unwrap_err();
        assert!(
            err2.contains("unsupported in pure interpreter"),
            "unexpected err: {}",
            err2
        );
    }

    #[test]
    fn test_call_depth_limit_and_unreachable_and_no_entry() {
        let rec = base_fn(
            0,
            "rec",
            Vec::new(),
            IrRetTy::Unit,
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![Inst::Call {
                    dst: None,
                    dst_len: None,
                    callee: FuncId(0),
                    args: Vec::new(),
                    sret: None,
                }],
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
        );
        let m = make_module(vec![rec], Some(FuncId(0)), Vec::new());
        let err = interpret_entry(&m).unwrap_err();
        assert!(err.contains("call depth limit"), "unexpected err: {}", err);
        let mut hosts = HostRegistry::new();
        assert_eq!(hosts.call_depth(), 512);
        hosts.set_call_depth(3);
        let err = interpret_entry_with_hosts(&m, &hosts).unwrap_err();
        assert!(err.contains("call depth limit (3)"), "{err}");

        let unr = base_fn(
            0,
            "unr",
            Vec::new(),
            IrRetTy::Unit,
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Unreachable,
            }],
        );
        let m_no_entry = make_module(vec![unr], None, Vec::new());
        assert!(interpret_entry(&m_no_entry).is_err());
        let err_unr = interpret_fn(&m_no_entry, "unr", &[]).unwrap_err();
        assert!(
            err_unr.contains("Unreachable"),
            "unexpected err: {}",
            err_unr
        );
    }

    #[test]
    fn test_rodata_nul_write_reject_stack_uar_and_heap_edges() {
        let ro_fn = base_fn(
            0,
            "ro",
            Vec::new(),
            IrRetTy::Scalar(IrType::I64),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::StrPtr {
                        dst: ValueId(0),
                        str_id: StrId(0),
                    },
                    Inst::Load {
                        dst: ValueId(1),
                        addr: ValueId(0),
                        offset: 2,
                        width: MemWidth::U8,
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(1)),
                    len: None,
                },
            }],
        );
        let m = make_module(vec![ro_fn], Some(FuncId(0)), vec!["hi".to_string()]);
        assert_eq!(interpret_entry(&m).unwrap().ret, InterpVal::Scalar(0));

        let ro_write = base_fn(
            0,
            "ro_w",
            Vec::new(),
            IrRetTy::Unit,
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::StrPtr {
                        dst: ValueId(0),
                        str_id: StrId(0),
                    },
                    Inst::ConstInt {
                        dst: ValueId(1),
                        val: 65,
                        ty: IrType::U8,
                    },
                    Inst::Store {
                        addr: ValueId(0),
                        offset: 0,
                        val: ValueId(1),
                        width: MemWidth::U8,
                    },
                ],
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
        );
        let m_rw = make_module(vec![ro_write], Some(FuncId(0)), vec!["hi".to_string()]);
        assert!(interpret_entry(&m_rw)
            .unwrap_err()
            .contains("read-only .rodata"));

        let mut leak_slot = base_fn(
            1,
            "leak",
            Vec::new(),
            IrRetTy::Scalar(IrType::Ptr),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![Inst::SlotAddr {
                    dst: ValueId(0),
                    slot: SlotId(0),
                }],
                term: Terminator::Return {
                    val: Some(ValueId(0)),
                    len: None,
                },
            }],
        );
        leak_slot.slots.push(StackSlot {
            id: SlotId(0),
            size: 8,
            align: 8,
        });
        let uar_main = base_fn(
            0,
            "main",
            Vec::new(),
            IrRetTy::Scalar(IrType::I64),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::Call {
                        dst: Some(ValueId(0)),
                        dst_len: None,
                        callee: FuncId(1),
                        args: Vec::new(),
                        sret: None,
                    },
                    Inst::Load {
                        dst: ValueId(1),
                        addr: ValueId(0),
                        offset: 0,
                        width: MemWidth::I64,
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(1)),
                    len: None,
                },
            }],
        );
        let m_uar = make_module(vec![uar_main, leak_slot], Some(FuncId(0)), Vec::new());
        assert!(interpret_entry(&m_uar)
            .unwrap_err()
            .contains("stack read out of bounds"));

        let double_free = base_fn(
            0,
            "df",
            Vec::new(),
            IrRetTy::Unit,
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 8,
                        ty: IrType::I64,
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(1)),
                        dst_len: None,
                        kind: IntrinsicKind::MemAlloc,
                        args: vec![ValueId(0)],
                    },
                    Inst::Intrinsic {
                        dst: None,
                        dst_len: None,
                        kind: IntrinsicKind::MemFree,
                        args: vec![ValueId(1), ValueId(0)],
                    },
                    Inst::Intrinsic {
                        dst: None,
                        dst_len: None,
                        kind: IntrinsicKind::MemFree,
                        args: vec![ValueId(1), ValueId(0)],
                    },
                ],
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
        );
        let m_df = make_module(vec![double_free], Some(FuncId(0)), Vec::new());
        assert!(interpret_entry(&m_df)
            .unwrap_err()
            .contains("double MemFree"));

        let heap_oob = base_fn(
            0,
            "oob",
            Vec::new(),
            IrRetTy::Scalar(IrType::I64),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 8,
                        ty: IrType::I64,
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(1)),
                        dst_len: None,
                        kind: IntrinsicKind::MemAlloc,
                        args: vec![ValueId(0)],
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(2)),
                        dst_len: None,
                        kind: IntrinsicKind::MemAlloc,
                        args: vec![ValueId(0)],
                    },
                    Inst::Load {
                        dst: ValueId(3),
                        addr: ValueId(1),
                        offset: 4,
                        width: MemWidth::I64,
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(3)),
                    len: None,
                },
            }],
        );
        let m_oob = make_module(vec![heap_oob], Some(FuncId(0)), Vec::new());
        assert!(interpret_entry(&m_oob)
            .unwrap_err()
            .contains("heap read out of bounds"));
    }

    #[test]
    fn test_sret_callee_aggptr_and_os_argv() {
        let fill = base_fn(
            1,
            "fill",
            vec![IrParam::AggPtr {
                name: "in_p".to_string(),
                ptr: ValueId(0),
                size: 8,
            }],
            IrRetTy::SRet(8),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::Load {
                        dst: ValueId(1),
                        addr: ValueId(0),
                        offset: 0,
                        width: MemWidth::I64,
                    },
                    Inst::ConstInt {
                        dst: ValueId(2),
                        val: 1,
                        ty: IrType::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(3),
                        op: IrBinOp::Add,
                        lhs: ValueId(1),
                        rhs: ValueId(2),
                    },
                    Inst::SRetAddr { dst: ValueId(4) },
                    Inst::Store {
                        addr: ValueId(4),
                        offset: 0,
                        val: ValueId(3),
                        width: MemWidth::I64,
                    },
                ],
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
        );
        let mut caller = base_fn(
            0,
            "main",
            Vec::new(),
            IrRetTy::Scalar(IrType::I64),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::SlotAddr {
                        dst: ValueId(0),
                        slot: SlotId(0),
                    },
                    Inst::SlotAddr {
                        dst: ValueId(1),
                        slot: SlotId(1),
                    },
                    Inst::ConstInt {
                        dst: ValueId(2),
                        val: 99,
                        ty: IrType::I64,
                    },
                    Inst::Store {
                        addr: ValueId(0),
                        offset: 0,
                        val: ValueId(2),
                        width: MemWidth::I64,
                    },
                    Inst::Call {
                        dst: None,
                        dst_len: None,
                        callee: FuncId(1),
                        args: vec![ValueId(0)],
                        sret: Some(ValueId(1)),
                    },
                    Inst::ConstInt {
                        dst: ValueId(3),
                        val: 0,
                        ty: IrType::I64,
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(4)),
                        dst_len: Some(ValueId(5)),
                        kind: IntrinsicKind::OsArgv,
                        args: vec![ValueId(3)],
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(6)),
                        dst_len: None,
                        kind: IntrinsicKind::IoWriteStr,
                        args: vec![ValueId(4), ValueId(5)],
                    },
                    Inst::Load {
                        dst: ValueId(7),
                        addr: ValueId(1),
                        offset: 0,
                        width: MemWidth::I64,
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(7)),
                    len: None,
                },
            }],
        );
        caller.slots.push(StackSlot {
            id: SlotId(0),
            size: 8,
            align: 8,
        });
        caller.slots.push(StackSlot {
            id: SlotId(1),
            size: 8,
            align: 8,
        });
        let m = make_module(vec![caller, fill], Some(FuncId(0)), Vec::new());
        let res = interpret_entry(&m).unwrap();
        assert_eq!(res.ret, InterpVal::Scalar(100));
        assert_eq!(res.stdout, b"word");
    }

    fn konst(dst: u32, val: i64) -> Inst {
        Inst::ConstInt {
            dst: ValueId(dst),
            ty: IrType::I64,
            val,
        }
    }

    fn intr(dst: Option<u32>, kind: IntrinsicKind, args: &[u32]) -> Inst {
        Inst::Intrinsic {
            dst: dst.map(ValueId),
            dst_len: None,
            kind,
            args: args.iter().map(|&a| ValueId(a)).collect(),
        }
    }

    fn main_fn(insts: Vec<Inst>, ret: u32) -> IrFunc {
        base_fn(
            0,
            "main",
            Vec::new(),
            IrRetTy::Scalar(IrType::I64),
            vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts,
                term: Terminator::Return {
                    val: Some(ValueId(ret)),
                    len: None,
                },
            }],
        )
    }

    #[test]
    fn oversized_stack_slots_trap_before_execution() {
        for size in [8 * 1024 * 1024 + 1, 3_000_000 * 8, 150_994_944 * 8] {
            let mut main = main_fn(vec![konst(0, 0)], 0);
            main.slots.push(StackSlot {
                id: SlotId(0),
                size,
                align: 8,
            });
            let module = make_module(vec![main], Some(FuncId(0)), vec![]);
            let error = interpret_entry(&module).unwrap_err();
            assert!(
                error.contains("stack overflow")
                    && error.contains("8 MiB")
                    && error.contains("main"),
                "{error}"
            );
        }
    }

    #[test]
    fn stack_limit_counts_active_frames_and_releases_returned_slots() {
        let call = |id, dst| Inst::Call {
            dst: Some(ValueId(dst)),
            dst_len: None,
            callee: FuncId(id),
            args: vec![],
            sret: None,
        };
        let slot = StackSlot {
            id: SlotId(0),
            size: 4 * 1024 * 1024,
            align: 8,
        };
        let mut main = main_fn(vec![call(1, 0), call(1, 1)], 1);
        main.slots.push(slot);
        let mut leaf = main_fn(vec![konst(0, 37)], 0);
        leaf.id = FuncId(1);
        leaf.name = "leaf".into();
        leaf.slots.push(slot);
        let mut module = make_module(vec![main, leaf], Some(FuncId(0)), vec![]);
        assert_eq!(interpret_entry(&module).unwrap().ret, InterpVal::Scalar(37));
        module.functions[0].slots[0].size += 1;
        let error = interpret_entry(&module).unwrap_err();
        assert!(
            error.contains("stack overflow") && error.contains("leaf"),
            "{error}"
        );
        module.functions[0].slots.clear();
        module.functions[1].blocks[0].insts = vec![call(1, 0)];
        let error = interpret_entry(&module).unwrap_err();
        assert!(
            error.contains("stack overflow") && error.contains("leaf"),
            "{error}"
        );
    }

    fn run(insts: Vec<Inst>, ret: u32) -> Result<InterpResult, String> {
        interpret_entry(&make_module(
            vec![main_fn(insts, ret)],
            Some(FuncId(0)),
            Vec::new(),
        ))
    }

    fn fails(insts: Vec<Inst>, needle: &str) {
        let err = run(insts, 0).unwrap_err();
        assert!(err.contains(needle), "expected '{}' in: {}", needle, err);
    }

    #[test]
    fn buffered_stdout_survives_a_step_error_in_both_entry_points() {
        use std::rc::Rc;
        struct Sink(Rc<RefCell<Vec<u8>>>);
        impl Write for Sink {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0.borrow_mut().write(bytes)
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let module = make_module(
            vec![main_fn(
                vec![konst(0, 42), intr(Some(1), IntrinsicKind::IoPrintI64, &[0])],
                1,
            )],
            Some(FuncId(0)),
            Vec::new(),
        );
        let bytes = Rc::new(RefCell::new(Vec::new()));
        let mut hosts = HostRegistry::new();
        hosts.set_stdout(Sink(bytes.clone()), false);
        hosts.set_step_limit(2);
        for result in [
            interpret_entry_with_hosts(&module, &hosts),
            interpret_fn_with_hosts(&module, "main", &[], &hosts),
        ] {
            let err = result.unwrap_err();
            assert!(err.contains("step budget"), "{err}");
        }
        assert_eq!(&*bytes.borrow(), b"4242");
    }

    #[test]
    fn raw_stdout_returns_the_count_after_the_console_prefix() {
        let module = make_module(
            vec![main_fn(
                vec![
                    Inst::StrPtr {
                        dst: ValueId(0),
                        str_id: StrId(0),
                    },
                    konst(1, 1),
                    konst(2, 3),
                    intr(None, IntrinsicKind::IoWriteStr, &[0, 1]),
                    intr(Some(3), IntrinsicKind::FsWrite, &[1, 0, 2]),
                ],
                3,
            )],
            Some(FuncId(0)),
            vec!["abc".into()],
        );
        let captured = interpret_entry(&module).unwrap();
        assert_eq!(captured.stdout, b"aabc");
        assert_eq!(captured.ret, InterpVal::Scalar(3));

        let mut hosts = HostRegistry::new();
        hosts.set_stdout(std::io::Cursor::new([0u8; 3]), false);
        let streamed = interpret_entry_with_hosts(&module, &hosts).unwrap();
        assert_eq!(streamed.ret, InterpVal::Scalar(2));
        assert!(streamed.stdout.is_empty());
    }

    #[test]
    fn console_batches_short_reads_and_flushes_at_line_or_capacity() {
        use std::rc::Rc;
        struct Chunks {
            calls: Rc<RefCell<Vec<usize>>>,
        }
        impl Read for Chunks {
            fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
                let mut calls = self.calls.borrow_mut();
                let bytes = match calls.len() {
                    0 => b"a".as_slice(),
                    1 => b"bc\nZ",
                    _ => b"",
                };
                calls.push(buf.len());
                buf[..bytes.len()].copy_from_slice(bytes);
                Ok(bytes.len())
            }
        }
        struct Sink(Rc<RefCell<Vec<usize>>>);
        impl Write for Sink {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0.borrow_mut().push(bytes.len());
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let calls = Rc::new(RefCell::new(vec![]));
        let mut hosts = HostRegistry::new();
        hosts.set_stdin(Chunks {
            calls: calls.clone(),
        });
        let mut reader = hosts.stdin.as_ref().unwrap().borrow_mut();
        let mut buf = [0; 16];
        assert_eq!(read_console(&mut *reader, &mut buf, true).unwrap(), 4);
        assert_eq!(&buf[..4], b"abc\n");
        assert_eq!(read_console(&mut *reader, &mut buf, false).unwrap(), 1);
        assert_eq!(buf[0], b'Z');
        assert_eq!(*calls.borrow(), [CAPACITY, CAPACITY]);
        drop(reader);

        let module = make_module(
            vec![main_fn(
                vec![
                    Inst::StrPtr {
                        dst: ValueId(0),
                        str_id: StrId(0),
                    },
                    konst(1, CAPACITY as i64),
                    intr(Some(2), IntrinsicKind::IoWriteStr, &[0, 1]),
                    konst(3, 42),
                    intr(Some(4), IntrinsicKind::IoPrintln, &[3]),
                    intr(Some(5), IntrinsicKind::IoPrintI64, &[3]),
                ],
                5,
            )],
            Some(FuncId(0)),
            vec!["x".repeat(CAPACITY)],
        );
        for (tty, expected) in [(true, vec![CAPACITY, 3, 2]), (false, vec![CAPACITY, 5])] {
            let calls = Rc::new(RefCell::new(vec![]));
            hosts.set_stdout(Sink(calls.clone()), tty);
            let result = interpret_entry_with_hosts(&module, &hosts).unwrap();
            assert!(result.stdout.is_empty());
            assert_eq!(*calls.borrow(), expected);
        }
    }

    fn alloc16() -> Vec<Inst> {
        vec![konst(0, 16), intr(Some(1), IntrinsicKind::MemAlloc, &[0])]
    }

    fn with(mut head: Vec<Inst>, tail: Vec<Inst>) -> Vec<Inst> {
        head.extend(tail);
        head
    }

    fn store(addr: u32, val: u32) -> Inst {
        Inst::Store {
            addr: ValueId(addr),
            offset: 0,
            val: ValueId(val),
            width: MemWidth::I64,
        }
    }

    fn load(dst: u32, addr: u32, offset: i32) -> Inst {
        Inst::Load {
            dst: ValueId(dst),
            addr: ValueId(addr),
            offset,
            width: MemWidth::I64,
        }
    }

    #[test]
    fn test_heap_leak_count_and_free_errors() {
        let free = intr(None, IntrinsicKind::MemFree, &[1, 0]);
        assert_eq!(run(alloc16(), 0).unwrap().live_heap_blocks, 1);
        let ok = run(with(alloc16(), vec![free.clone()]), 0).unwrap();
        assert_eq!(ok.live_heap_blocks, 0);
        fails(
            with(alloc16(), vec![free.clone(), free.clone()]),
            "double MemFree",
        );
        fails(
            with(alloc16(), vec![free.clone(), load(2, 1, 0)]),
            "use-after-free read",
        );
        fails(
            with(alloc16(), vec![free.clone(), store(1, 0)]),
            "use-after-free write",
        );
        fails(
            with(
                alloc16(),
                vec![konst(2, 8), intr(None, IntrinsicKind::MemFree, &[1, 2])],
            ),
            "size mismatch",
        );
        fails(with(alloc16(), vec![load(2, 1, 16)]), "out of bounds");
    }

    #[test]
    fn realloc_tracks_size_lifetime_and_preserves_only_the_prefix() {
        let resize = intr(Some(3), IntrinsicKind::MemRealloc, &[1, 0, 2]);
        let grown = with(alloc16(), vec![store(1, 0), konst(2, 32), resize.clone()]);
        assert_eq!(
            run(with(grown.clone(), vec![load(4, 3, 0)]), 4)
                .unwrap()
                .ret,
            InterpVal::Scalar(16)
        );
        assert_eq!(
            run(with(grown.clone(), vec![load(4, 3, 16)]), 4)
                .unwrap()
                .ret,
            InterpVal::Scalar(0)
        );
        let freed = run(
            with(
                grown.clone(),
                vec![intr(None, IntrinsicKind::MemFree, &[3, 2])],
            ),
            0,
        )
        .unwrap();
        assert_eq!(freed.live_heap_blocks, 0);
        fails(with(grown.clone(), vec![load(4, 1, 0)]), "use-after-free");
        fails(with(grown.clone(), vec![load(4, 3, 25)]), "out of bounds");
        fails(with(grown, vec![resize.clone()]), "double MemRealloc");
        fails(
            with(alloc16(), vec![konst(2, 0), resize.clone()]),
            "must be positive",
        );
        fails(
            with(alloc16(), vec![konst(2, 8), resize, load(4, 3, 1)]),
            "out of bounds",
        );
        fails(
            with(
                alloc16(),
                vec![
                    konst(2, 8),
                    intr(Some(3), IntrinsicKind::MemRealloc, &[1, 2, 0]),
                ],
            ),
            "size mismatch",
        );
    }

    #[test]
    fn test_memmove_overlap_and_bounds() {
        let insts = with(
            alloc16(),
            vec![
                konst(2, 0x0807_0605_0403_0201),
                store(1, 2),
                konst(3, 2),
                Inst::BinOp {
                    dst: ValueId(4),
                    op: IrBinOp::Add,
                    lhs: ValueId(1),
                    rhs: ValueId(3),
                },
                konst(5, 6),
                intr(None, IntrinsicKind::MemMove, &[4, 1, 5]),
                load(6, 1, 0),
            ],
        );
        assert_eq!(
            run(insts, 6).unwrap().ret,
            InterpVal::Scalar(0x0605_0403_0201_0201)
        );
        fails(
            with(
                alloc16(),
                vec![konst(2, 17), intr(None, IntrinsicKind::MemMove, &[1, 1, 2])],
            ),
            "out of bounds",
        );
        fails(
            with(
                alloc16(),
                vec![konst(2, -1), intr(None, IntrinsicKind::MemMove, &[1, 1, 2])],
            ),
            "negative length",
        );
    }

    #[test]
    fn test_atomics() {
        let insts = with(
            alloc16(),
            vec![
                konst(2, 5),
                intr(None, IntrinsicKind::AtomicStore, &[1, 2]),
                konst(3, 3),
                intr(Some(4), IntrinsicKind::AtomicFetchAdd, &[1, 3]),
                konst(5, 8),
                konst(6, 20),
                intr(Some(7), IntrinsicKind::AtomicCas, &[1, 5, 6]),
                intr(Some(8), IntrinsicKind::AtomicCas, &[1, 5, 2]),
                intr(Some(9), IntrinsicKind::AtomicLoad, &[1]),
                konst(10, 1000),
                Inst::BinOp {
                    dst: ValueId(11),
                    op: IrBinOp::Mul,
                    lhs: ValueId(4),
                    rhs: ValueId(10),
                },
                Inst::BinOp {
                    dst: ValueId(12),
                    op: IrBinOp::Add,
                    lhs: ValueId(11),
                    rhs: ValueId(7),
                },
                Inst::BinOp {
                    dst: ValueId(13),
                    op: IrBinOp::Mul,
                    lhs: ValueId(12),
                    rhs: ValueId(10),
                },
                Inst::BinOp {
                    dst: ValueId(14),
                    op: IrBinOp::Add,
                    lhs: ValueId(13),
                    rhs: ValueId(9),
                },
            ],
        );
        assert_eq!(run(insts, 14).unwrap().ret, InterpVal::Scalar(5_008_020));
        fails(
            with(
                alloc16(),
                vec![konst(2, 1), intr(Some(3), IntrinsicKind::AtomicLoad, &[2])],
            ),
            "unaligned atomic",
        );
    }

    #[test]
    fn sync_wait_compares_only_the_low_word_and_wake_preserves_memory() {
        let lock = 0x1234_5678_ffff_ffff;
        let program = |expected| {
            with(
                alloc16(),
                vec![
                    konst(2, lock),
                    intr(None, IntrinsicKind::AtomicStore, &[1, 2]),
                    konst(3, expected),
                    intr(None, IntrinsicKind::SyncWait, &[1, 3]),
                    intr(None, IntrinsicKind::SyncWakeOne, &[1]),
                    intr(Some(4), IntrinsicKind::AtomicLoad, &[1]),
                ],
            )
        };
        assert_eq!(
            run(program(lock - 1), 4).unwrap().ret,
            InterpVal::Scalar(lock)
        );
        fails(program(-1), "sync.wait would block");
    }

    #[test]
    fn sync_rejects_unaligned_addresses() {
        for op in [
            intr(None, IntrinsicKind::SyncWait, &[0, 0]),
            intr(None, IntrinsicKind::SyncWakeOne, &[0]),
        ] {
            fails(vec![konst(0, 4), op], "unaligned atomic");
        }
    }

    fn thread_module(main: Vec<Inst>, ret: u32) -> IrModule {
        let mut worker = main_fn(
            vec![
                konst(1, 1),
                Inst::BinOp {
                    dst: ValueId(2),
                    op: IrBinOp::Add,
                    lhs: ValueId(0),
                    rhs: ValueId(1),
                },
            ],
            2,
        );
        worker.id = FuncId(1);
        worker.name = "thread$w".to_string();
        worker.params = vec![IrParam::Scalar {
            name: "cell".to_string(),
            val: ValueId(0),
            ty: IrType::Ptr,
        }];
        make_module(
            vec![main_fn(main, ret), worker],
            Some(FuncId(0)),
            Vec::new(),
        )
    }

    fn spawn() -> Vec<Inst> {
        vec![
            Inst::FuncAddr {
                dst: ValueId(0),
                func: FuncId(1),
            },
            konst(1, 41),
            intr(Some(2), IntrinsicKind::ThreadSpawn, &[0, 1]),
        ]
    }

    #[test]
    fn test_thread_spawn_join_once() {
        let join = intr(Some(3), IntrinsicKind::ThreadJoin, &[2]);
        let ok = thread_module(with(spawn(), vec![join.clone()]), 3);
        assert_eq!(interpret_entry(&ok).unwrap().ret, InterpVal::Scalar(42));

        let twice = thread_module(with(spawn(), vec![join.clone(), join]), 3);
        let err = interpret_entry(&twice).unwrap_err();
        assert!(err.contains("already joined"), "{}", err);

        fails(
            vec![konst(0, 7), intr(Some(1), IntrinsicKind::ThreadJoin, &[0])],
            "unknown or already joined",
        );
        fails(
            vec![
                konst(0, 7),
                intr(Some(1), IntrinsicKind::ThreadSpawn, &[0, 0]),
            ],
            "non-function",
        );
    }

    #[test]
    fn test_trap_and_syscall_fail() {
        fails(vec![intr(None, IntrinsicKind::Trap, &[])], "rt.trap");
        fails(
            vec![intr(None, IntrinsicKind::OsSyscall6, &[])],
            "unsupported in pure interpreter",
        );
    }

    #[test]
    fn test_os_exit_from_nested_call() {
        let main = main_fn(
            vec![
                konst(0, 1),
                Inst::Call {
                    dst: None,
                    dst_len: None,
                    callee: FuncId(1),
                    args: Vec::new(),
                    sret: None,
                },
                intr(None, IntrinsicKind::Trap, &[]),
            ],
            0,
        );
        let mut quit = main_fn(
            with(
                alloc16(),
                vec![konst(2, 7), intr(None, IntrinsicKind::OsExit, &[2])],
            ),
            0,
        );
        quit.id = FuncId(1);
        quit.name = "quit".to_string();
        let m = make_module(vec![main, quit], Some(FuncId(0)), Vec::new());
        let res = interpret_entry(&m).unwrap();
        assert_eq!(res.ret, InterpVal::Scalar(7));
        assert_eq!(res.live_heap_blocks, 1);
    }

    #[test]
    fn test_env_default_missing_and_host_map() {
        let insts = |kind| {
            vec![
                Inst::StrPtr {
                    dst: ValueId(0),
                    str_id: StrId(0),
                },
                konst(1, 4),
                Inst::Intrinsic {
                    dst: Some(ValueId(2)),
                    dst_len: (kind == IntrinsicKind::OsEnv).then_some(ValueId(3)),
                    kind,
                    args: vec![ValueId(0), ValueId(1)],
                },
            ]
        };
        let module = |insts, ret| {
            make_module(
                vec![main_fn(insts, ret)],
                Some(FuncId(0)),
                vec!["HOME".to_string()],
            )
        };
        let len = module(insts(IntrinsicKind::OsEnvLen), 2);
        assert_eq!(interpret_entry(&len).unwrap().ret, InterpVal::Scalar(-1));
        let env_len = module(insts(IntrinsicKind::OsEnv), 3);
        assert_eq!(interpret_entry(&env_len).unwrap().ret, InterpVal::Scalar(0));

        let mut hosts = HostRegistry::new();
        hosts.set_env(b"HOME", b"/h");
        let run = |m: &IrModule| interpret_entry_with_hosts(m, &hosts).unwrap().ret;
        assert_eq!(run(&len), InterpVal::Scalar(2));
        let printed = module(
            with(
                insts(IntrinsicKind::OsEnv),
                vec![intr(None, IntrinsicKind::IoWriteStr, &[2, 3])],
            ),
            3,
        );
        let res = interpret_entry_with_hosts(&printed, &hosts).unwrap();
        assert_eq!(res.stdout, b"/h");

        let clobber = module(with(insts(IntrinsicKind::OsEnv), vec![store(2, 1)]), 3);
        let err = interpret_entry_with_hosts(&clobber, &hosts).unwrap_err();
        assert!(err.contains("read-only"), "{}", err);

        fails(
            vec![konst(0, 0), intr(Some(1), IntrinsicKind::OsEnvLen, &[0, 0])],
            "outside 1..=255",
        );
    }
}
