use crate::Body;
use word_ir::IntrinsicKind;

use crate::{
    emit_global_get, emit_global_set, emit_i32_const, emit_i64_const, emit_local_get,
    emit_local_set, emit_local_tee, write_uleb,
};

const CLASS_TABLE_BYTES: i32 = 128;
const MAX_ALLOC: i64 = 1 << 30;
const HEAP_LIMIT: i64 = 0xffff_0000;
const TAG_LIVE: i32 = 0x57a1_0000;
const TAG_FREE: i32 = 0x57f4_0000;

const UNREACHABLE: u8 = 0x00;
const BLOCK: u8 = 0x02;
const LOOP: u8 = 0x03;
const IF: u8 = 0x04;
const ELSE: u8 = 0x05;
const END: u8 = 0x0b;
const VOID: u8 = 0x40;
const I32_EQZ: u8 = 0x45;
const I32_EQ: u8 = 0x46;
const I32_NE: u8 = 0x47;
const I32_LE_U: u8 = 0x4d;
const I32_GE_U: u8 = 0x4f;
const I64_EQ: u8 = 0x51;
const I64_LT_U: u8 = 0x54;
const I64_GT_U: u8 = 0x56;
const I32_CLZ: u8 = 0x67;
const I32_ADD: u8 = 0x6a;
const I32_SUB: u8 = 0x6b;
const I32_AND: u8 = 0x71;
const I32_OR: u8 = 0x72;
const I32_SHL: u8 = 0x74;
const I64_ADD: u8 = 0x7c;
const I64_SUB: u8 = 0x7d;
const I64_SHL: u8 = 0x86;
const I64_SHR_U: u8 = 0x88;
const WRAP: u8 = 0xa7;
const EXTEND_U: u8 = 0xad;

pub(crate) struct Heap {
    pub(crate) table: i32,
    pub(crate) start: i32,
    pub(crate) top_global: u32,
}

impl Heap {
    pub(crate) fn place(data_end: i32, top_global: u32) -> Result<Self, String> {
        let table = data_end
            .checked_add(15)
            .map(|v| v & !15)
            .ok_or_else(|| "wasm: heap base overflow".to_string())?;
        let start = table
            .checked_add(CLASS_TABLE_BYTES)
            .ok_or_else(|| "wasm: heap base overflow".to_string())?;
        Ok(Self {
            table,
            start,
            top_global,
        })
    }
}

pub(crate) fn param_count(kind: IntrinsicKind) -> Option<usize> {
    match kind {
        IntrinsicKind::MemAlloc
        | IntrinsicKind::MemTryAlloc
        | IntrinsicKind::AtomicLoad
        | IntrinsicKind::SyncWakeOne => Some(1),
        IntrinsicKind::MemFree
        | IntrinsicKind::AtomicStore
        | IntrinsicKind::AtomicFetchAdd
        | IntrinsicKind::SyncWait => Some(2),
        IntrinsicKind::MemMove | IntrinsicKind::MemRealloc | IntrinsicKind::AtomicCas => Some(3),
        _ => None,
    }
}

fn get(o: &mut Vec<u8>, l: u32) {
    emit_local_get(o, l);
}

fn set(o: &mut Vec<u8>, l: u32) {
    emit_local_set(o, l);
}

fn c32(o: &mut Vec<u8>, v: i32) {
    emit_i32_const(o, v);
}

fn c64(o: &mut Vec<u8>, v: i64) {
    emit_i64_const(o, v);
}

fn mem(o: &mut Body, opcode: u8, align: u8, offset: u32) {
    o.memory(&[opcode, align]);
    write_uleb(o, offset);
}

fn load32(o: &mut Body, offset: u32) {
    mem(o, 0x28, 2, offset);
}

fn store32(o: &mut Body, offset: u32) {
    mem(o, 0x36, 2, offset);
}

fn trap_if(o: &mut Vec<u8>) {
    o.extend_from_slice(&[IF, VOID, UNREACHABLE, END]);
}

fn memory_bytes(o: &mut Body) {
    o.memory(&[0x3f, 0x00, EXTEND_U]);
    c64(o, 16);
    o.push(I64_SHL);
}

fn trap_unless_addr32(o: &mut Vec<u8>, ptr: u32) {
    get(o, ptr);
    c64(o, 0xffff_ffff);
    o.push(I64_GT_U);
    trap_if(o);
}

fn trap_unless_alloc_size(o: &mut Vec<u8>, size: u32) {
    get(o, size);
    c64(o, 1);
    o.push(I64_SUB);
    c64(o, MAX_ALLOC - 1);
    o.push(I64_GT_U);
    trap_if(o);
}

fn size_class(o: &mut Vec<u8>, size: u32, class: u32) {
    c32(o, 32);
    get(o, size);
    o.push(WRAP);
    c32(o, 7);
    o.extend_from_slice(&[I32_ADD, I32_CLZ, I32_SUB]);
    set(o, class);
}

fn class_slot(o: &mut Vec<u8>, heap: &Heap, class: u32) {
    get(o, class);
    c32(o, 2);
    o.push(I32_SHL);
    c32(o, heap.table);
    o.push(I32_ADD);
}

fn tag(o: &mut Vec<u8>, base: i32, class: u32) {
    c32(o, base);
    get(o, class);
    o.push(I32_OR);
}

fn allocation_failed_if(o: &mut Vec<u8>, fallible: bool) {
    if fallible {
        o.extend_from_slice(&[IF, VOID]);
        c64(o, 0);
        o.extend_from_slice(&[0x0f, END]);
    } else {
        trap_if(o);
    }
}

fn alloc(o: &mut Body, heap: &Heap, size: u32, class: u32, block: u32, end: u32, fallible: bool) {
    trap_unless_alloc_size(o, size);
    size_class(o, size, class);
    class_slot(o, heap, class);
    load32(o, 0);
    emit_local_tee(o, block);
    o.extend_from_slice(&[IF, VOID]);
    class_slot(o, heap, class);
    get(o, block);
    load32(o, 8);
    store32(o, 0);
    get(o, block);
    c32(o, 8);
    o.push(I32_ADD);
    c32(o, 0);
    get(o, size);
    o.push(WRAP);
    o.memory(&[0xfc, 0x0b, 0x00]);
    o.push(ELSE);
    emit_global_get(o, heap.top_global);
    o.push(EXTEND_U);
    c64(o, 1);
    get(o, class);
    o.extend_from_slice(&[EXTEND_U, I64_SHL, I64_ADD]);
    emit_local_tee(o, end);
    c64(o, HEAP_LIMIT);
    o.push(I64_GT_U);
    allocation_failed_if(o, fallible);
    get(o, end);
    memory_bytes(o);
    o.extend_from_slice(&[I64_GT_U, IF, VOID]);
    get(o, end);
    memory_bytes(o);
    o.push(I64_SUB);
    c64(o, 65535);
    o.push(I64_ADD);
    c64(o, 16);
    o.extend_from_slice(&[I64_SHR_U, WRAP]);
    o.memory(&[0x40, 0x00]);
    c32(o, -1);
    o.push(0x46);
    allocation_failed_if(o, fallible);
    o.push(END);
    emit_global_get(o, heap.top_global);
    set(o, block);
    get(o, end);
    o.push(WRAP);
    emit_global_set(o, heap.top_global);
    o.push(END);
    get(o, block);
    tag(o, TAG_LIVE, class);
    store32(o, 0);
    get(o, block);
    get(o, size);
    o.push(WRAP);
    store32(o, 4);
    get(o, block);
    c32(o, 8);
    o.extend_from_slice(&[I32_ADD, EXTEND_U]);
}

fn check_block(o: &mut Body, heap: &Heap, class: u32, block: u32) {
    let (ptr, size) = (0, 1);
    trap_unless_addr32(o, ptr);
    trap_unless_alloc_size(o, size);
    get(o, ptr);
    c64(o, i64::from(heap.start) + 8);
    o.push(I64_LT_U);
    trap_if(o);
    get(o, ptr);
    emit_global_get(o, heap.top_global);
    o.extend_from_slice(&[EXTEND_U, 0x5a]);
    trap_if(o);
    get(o, ptr);
    o.push(WRAP);
    c32(o, 15);
    o.push(I32_AND);
    c32(o, 8);
    o.push(I32_NE);
    trap_if(o);
    get(o, ptr);
    o.push(WRAP);
    c32(o, 8);
    o.push(I32_SUB);
    set(o, block);
    size_class(o, size, class);
    get(o, block);
    load32(o, 0);
    tag(o, TAG_LIVE, class);
    o.push(I32_NE);
    trap_if(o);
    get(o, block);
    load32(o, 4);
    get(o, size);
    o.push(WRAP);
    o.push(I32_NE);
    trap_if(o);
}

fn release(o: &mut Body, heap: &Heap, class: u32, block: u32) {
    get(o, block);
    tag(o, TAG_FREE, class);
    store32(o, 0);
    get(o, block);
    class_slot(o, heap, class);
    load32(o, 0);
    store32(o, 8);
    class_slot(o, heap, class);
    get(o, block);
    store32(o, 0);
}

fn realloc(o: &mut Body, heap: &Heap) {
    let (ptr, old, new, class, block, new_class, new_block, end, fresh) =
        (0, 1, 2, 3, 4, 5, 6, 7, 8);
    check_block(o, heap, class, block);
    alloc(o, heap, new, new_class, new_block, end, false);
    emit_local_tee(o, fresh);
    o.push(WRAP);
    get(o, ptr);
    o.push(WRAP);
    for value in [old, new, old, new] {
        get(o, value);
    }
    o.extend_from_slice(&[I64_LT_U, 0x1b, WRAP]);
    o.memory(&[0xfc, 0x0a, 0, 0]);
    release(o, heap, class, block);
    get(o, fresh);
}

fn trap_unless_range(o: &mut Body, ptr: u32, len: u32) {
    trap_unless_addr32(o, ptr);
    get(o, ptr);
    get(o, len);
    o.push(I64_ADD);
    memory_bytes(o);
    o.push(I64_GT_U);
    trap_if(o);
}

fn copy_byte(o: &mut Body, dst: u32, src: u32, idx: u32) {
    get(o, dst);
    get(o, idx);
    o.push(I32_ADD);
    get(o, src);
    get(o, idx);
    o.push(I32_ADD);
    mem(o, 0x2d, 0, 0);
    mem(o, 0x3a, 0, 0);
}

fn memmove(o: &mut Body) {
    let (dst, src, len, d, s, n, i) = (0, 1, 2, 3, 4, 5, 6);
    trap_unless_addr32(o, len);
    trap_unless_range(o, dst, len);
    trap_unless_range(o, src, len);
    for (from, to) in [(dst, d), (src, s), (len, n)] {
        get(o, from);
        o.push(WRAP);
        set(o, to);
    }
    get(o, d);
    get(o, s);
    o.extend_from_slice(&[I32_LE_U, IF, VOID]);
    o.extend_from_slice(&[BLOCK, VOID, LOOP, VOID]);
    get(o, i);
    get(o, n);
    o.extend_from_slice(&[I32_GE_U, 0x0d, 0x01]);
    copy_byte(o, d, s, i);
    get(o, i);
    c32(o, 1);
    o.push(I32_ADD);
    set(o, i);
    o.extend_from_slice(&[0x0c, 0x00, END, END]);
    o.push(ELSE);
    get(o, n);
    set(o, i);
    o.extend_from_slice(&[BLOCK, VOID, LOOP, VOID]);
    get(o, i);
    o.extend_from_slice(&[I32_EQZ, 0x0d, 0x01]);
    get(o, i);
    c32(o, 1);
    o.push(I32_SUB);
    set(o, i);
    copy_byte(o, d, s, i);
    o.extend_from_slice(&[0x0c, 0x00, END, END]);
    o.push(END);
    c64(o, 0);
}

fn atomic_addr(o: &mut Vec<u8>, ptr: u32) {
    get(o, ptr);
    o.push(WRAP);
}

fn atomic_load(o: &mut Body, ptr: u32) {
    atomic_addr(o, ptr);
    mem(o, 0x29, 3, 0);
}

pub(crate) fn helper_body(kind: IntrinsicKind, heap: Option<&Heap>) -> Result<Body, String> {
    let need_heap = || heap.ok_or_else(|| "wasm: allocator used without a heap".to_string());
    let mut o = Body::default();
    match kind {
        IntrinsicKind::MemAlloc | IntrinsicKind::MemTryAlloc => {
            o.extend_from_slice(&[2, 2, 0x7f, 1, 0x7e]);
            alloc(
                &mut o,
                need_heap()?,
                0,
                1,
                2,
                3,
                kind == IntrinsicKind::MemTryAlloc,
            );
        }
        IntrinsicKind::MemRealloc => {
            o.extend_from_slice(&[2, 4, 0x7f, 2, 0x7e]);
            realloc(&mut o, need_heap()?);
        }
        IntrinsicKind::MemFree => {
            o.extend_from_slice(&[1, 2, 0x7f]);
            check_block(&mut o, need_heap()?, 2, 3);
            release(&mut o, need_heap()?, 2, 3);
            c64(&mut o, 0);
        }
        IntrinsicKind::MemMove => {
            o.extend_from_slice(&[1, 4, 0x7f]);
            memmove(&mut o);
        }
        IntrinsicKind::AtomicLoad => {
            o.push(0);
            trap_unless_addr32(&mut o, 0);
            atomic_load(&mut o, 0);
        }
        IntrinsicKind::AtomicStore => {
            o.push(0);
            trap_unless_addr32(&mut o, 0);
            atomic_addr(&mut o, 0);
            get(&mut o, 1);
            mem(&mut o, 0x37, 3, 0);
            c64(&mut o, 0);
        }
        IntrinsicKind::AtomicCas => {
            o.extend_from_slice(&[1, 1, 0x7e]);
            trap_unless_addr32(&mut o, 0);
            atomic_load(&mut o, 0);
            emit_local_tee(&mut o, 3);
            get(&mut o, 1);
            o.extend_from_slice(&[I64_EQ, IF, VOID]);
            atomic_addr(&mut o, 0);
            get(&mut o, 2);
            mem(&mut o, 0x37, 3, 0);
            o.push(END);
            get(&mut o, 3);
        }
        IntrinsicKind::AtomicFetchAdd => {
            o.extend_from_slice(&[1, 1, 0x7e]);
            trap_unless_addr32(&mut o, 0);
            atomic_load(&mut o, 0);
            set(&mut o, 2);
            atomic_addr(&mut o, 0);
            get(&mut o, 2);
            get(&mut o, 1);
            o.push(I64_ADD);
            mem(&mut o, 0x37, 3, 0);
            get(&mut o, 2);
        }
        IntrinsicKind::SyncWait | IntrinsicKind::SyncWakeOne => {
            o.push(0);
            trap_unless_addr32(&mut o, 0);
            atomic_addr(&mut o, 0);
            c32(&mut o, 7);
            o.push(I32_AND);
            trap_if(&mut o);
            if kind == IntrinsicKind::SyncWait {
                atomic_addr(&mut o, 0);
                load32(&mut o, 0);
                get(&mut o, 1);
                o.extend_from_slice(&[WRAP, I32_EQ]);
                trap_if(&mut o);
            }
            c64(&mut o, 0);
        }
        other => return Err(format!("wasm: no runtime helper for '{:?}'", other)),
    }
    o.push(END);
    Ok(o)
}
