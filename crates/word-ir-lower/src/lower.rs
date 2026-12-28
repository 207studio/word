use crate::nodes::{flatten_field_access, Expr, ExprKind, Origin, Stmt};
mod aggregate;
mod calls;
mod dispatch;
mod emit;
mod guards;

use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::*;
use word_hir::{DefId, HirProgram};
use word_own::{DropAction, ExitKind, ExitPlans};

use crate::exits::{self, BodyExits};
use crate::hir_types::{BodyTypes, Callees, HirBodies};
use crate::lower_call::{c_symbol, is_c_scalar, scalar_by_ref};
use crate::lower_drop::{
    box_elements, check_supported_type, drop_decl_matches, drop_fn_name, lower_drop_fn, DropBody,
};
use crate::lower_ext::{check_projection_positions, fn_ret_ty, lower_trampoline};
use crate::lower_float::lower_decimal;
use word_ir::ir::{
    BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrExtern, IrFunc, IrLiteral,
    IrModule, IrParam, IrRetTy, IrType, IrUnOp, MemWidth, SlotId, StackSlot, StrId, Terminator,
    ValueId,
};
use word_ir::layout::{
    build_enum_map, build_scalar_enum_map, eval_program_consts, ir_type_of, mem_width_of,
    validate_program_ast, ConstEnv, TypeLayouts,
};

#[derive(Debug, Clone, Copy, Default)]
pub struct LowerOptions {
    pub keep_pub_exports: bool,
}

/// Lowers a program to IR, monomorphizing it first if it still has generics.
pub fn lower_program(program: &Program, opts: LowerOptions) -> Result<IrModule, String> {
    let mono = word_mono::elaborate_program(program)?;
    let hir = word_hir::build_hir(&mono);
    lower_hir_program(&hir, &mono, opts)
}

pub fn lower_hir_program(
    hir: &HirProgram,
    program: &Program,
    opts: LowerOptions,
) -> Result<IrModule, String> {
    let plans = exits::analyze(program)?;
    lower_typed(hir, program, &plans, opts, false, &BTreeSet::new())
}

pub(crate) fn lower_typed(
    hir: &HirProgram,
    program: &Program,
    plans: &ExitPlans,
    opts: LowerOptions,
    track_lines: bool,
    contract_only: &BTreeSet<String>,
) -> Result<IrModule, String> {
    assemble(
        hir,
        program,
        plans,
        opts,
        track_lines,
        contract_only,
        &mut crate::cache::Session::default(),
    )
}

pub(crate) fn assemble(
    hir: &HirProgram,
    program: &Program,
    plans: &ExitPlans,
    opts: LowerOptions,
    track_lines: bool,
    contract_only: &BTreeSet<String>,
    session: &mut crate::cache::Session,
) -> Result<IrModule, String> {
    validate_program_ast(program)?;
    let layouts = TypeLayouts::build(program)?;
    let mut enums = build_enum_map(program);
    for e in builtin_os_result_enums() {
        let entry = enums.entry(e.name).or_default();
        for v in e.variants {
            entry.entry(v.name).or_insert(v.discriminant);
        }
    }
    let scalar_enums = build_scalar_enum_map(program);
    let consts = eval_program_consts(program, &scalar_enums)?;
    let drops = DropInfo::new(program);
    let callees = Callees::new(hir, program);
    let bodies = HirBodies::new(hir, program, &callees)?;
    let boxes = box_elements(program, &bodies, &layouts);

    let roots = export_roots(program, opts, contract_only, session.expose)?;
    let ordinary: Vec<_> = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(i, f)| (!f.is_proof()).then_some(i))
        .collect();
    let mut fn_index = BTreeMap::new();
    for (idx, &i) in ordinary.iter().enumerate() {
        fn_index.insert(program.functions[i].name.clone(), FuncId(idx as u32));
    }

    let mut drop_types: Vec<(Type, String)> = Vec::new();
    for s in &program.structs {
        drop_types.push((Type::Struct(s.name.clone()), s.crate_name.clone()));
    }
    for e in &program.enums {
        drop_types.push((Type::Enum(e.name.clone()), e.crate_name.clone()));
    }
    drop_types.retain(|(t, _)| drops.needs_drop(t));
    let mut drop_fns = BTreeMap::new();
    for (i, (ty, crate_name)) in drop_types.iter().enumerate() {
        let id = FuncId((ordinary.len() + i) as u32);
        if let Type::Struct(n) | Type::Enum(n) = ty {
            drop_fns.insert(n.clone(), (id, word_hir::canonical_key(crate_name, n)));
            fn_index.insert(drop_fn_name(n), id);
        }
    }

    let mut origins = crate::cache::Origins {
        enabled: track_lines && session.cache.is_some(),
        ..Default::default()
    };
    if fn_index.len() != ordinary.len() + drop_types.len() {
        return Err("lower: ambiguous function identity".into());
    }
    if session.cache.is_some() {
        session.prepare(program, &consts, &mut origins, &bodies.glue);
        session.names.resize(fn_index.len(), String::new());
        for (name, &id) in &fn_index {
            session.names[id.0 as usize] = name.clone();
        }
        for (f, h) in program.functions.iter().zip(&hir.fns) {
            session.helpers.insert(
                crate::lower_ext::thread_fn_name(&f.name),
                Helper::Thread(h.def_id),
            );
        }
        session.helpers.insert("u64$text".into(), Helper::Unsigned);
        session.helpers.insert("float$text".into(), Helper::Decimal);
        session.helpers.insert("float$scale".into(), Helper::Scale);
    }
    let mut mod_ctx = ModuleLowerCtx {
        runtime_checks: std::mem::take(&mut session.runtime_checks),
        emitted_checks: Default::default(),
        origins,
        recording: session.cache.is_some(),
        literal_order: Vec::new(),
        helper_order: Vec::new(),
        track_lines,
        helpers: Vec::new(),
        helper_base: fn_index.len() as u32,
        layouts,
        consts,
        enums,
        fn_index,
        strings: Vec::new(),
        string_map: BTreeMap::new(),
        drops,
        drop_fns,
        ir_externs: BTreeMap::new(),
    };

    for s in &program.structs {
        for (_, ty) in &s.fields {
            check_supported_type(&mod_ctx, ty)?;
        }
    }
    for e in &program.enums {
        for ty in e.variants.iter().filter_map(|v| v.payload.as_ref()) {
            check_supported_type(&mod_ctx, ty)?;
        }
    }

    let dispatch = dispatch::Dispatch::resolve(program, &mod_ctx.fn_index)?;
    let mut pending: BTreeSet<_> = roots.iter().map(|name| mod_ctx.fn_index[name]).collect();
    let entry = roots.contains("main").then(|| mod_ctx.fn_index["main"]);
    let mut functions = BTreeMap::new();
    while let Some(id) = pending.pop_first() {
        let idx = id.0 as usize;
        let mut function = if let Some(&i) = ordinary.get(idx) {
            let f = &program.functions[i];
            let types = &bodies.functions[i];
            let exits = BodyExits::function(plans, f)?;
            if session.cache.is_some() {
                session.body_key(
                    &f.name,
                    &word_hir::canonical_key(&f.crate_name, &f.name),
                    (&f.span, &types.body),
                    types,
                    (&exits.index, exits.plan),
                    &mut mod_ctx,
                );
            }
            let mut function = session.lower(&mut mod_ctx, id, |ctx| {
                lower_function(id, f, types, exits, ctx)
            })?;
            function.is_pub &= roots.contains(&f.name);
            function
        } else if let Some((ty, crate_name)) = drop_types.get(idx - ordinary.len()) {
            let body = program
                .drops
                .iter()
                .zip(&bodies.drops)
                .find(|(d, _)| drop_decl_matches(d, ty))
                .map_or_else(
                    || DropBody::implicit(&mod_ctx, ty, boxes.get(ty)),
                    |(decl, types)| DropBody::Declared(decl, types),
                );
            if session.cache.is_some() {
                let name = session.names[id.0 as usize].clone();
                if let DropBody::Declared(decl, types) = body {
                    let exits = BodyExits::destructor(plans, crate_name, decl)?;
                    let proof_name = word_hir::canonical_key(
                        crate_name,
                        &exits::drop_name(crate_name, &decl.type_name),
                    );
                    session.body_key(
                        &name,
                        &proof_name,
                        (&decl.span, &types.body),
                        types,
                        (&exits.index, exits.plan),
                        &mut mod_ctx,
                    );
                } else if matches!(body, DropBody::Chain(_)) {
                    session.derive(&name, b"iterative-box-drop-v1");
                } else {
                    session.helper_key(&name, None);
                }
            }
            session.lower(&mut mod_ctx, id, |ctx| {
                lower_drop_fn(id, ty, crate_name, body, plans, &bodies.glue, ctx)
            })?
        } else {
            let helper = *mod_ctx
                .helpers
                .get(idx - mod_ctx.helper_base as usize)
                .ok_or_else(|| format!("lower: missing helper {id:?}"))?;
            if session.cache.is_some() {
                let name = session.names[id.0 as usize].clone();
                let target = match helper {
                    Helper::Thread(target) => bodies.glue.function(target).map(|f| f.name.as_str()),
                    _ => None,
                };
                session.helper_key(&name, target);
            }
            let function = session.lower(&mut mod_ctx, id, |ctx| match helper {
                Helper::Thread(target) => lower_trampoline(id, target, &bodies.glue, ctx),
                Helper::Unsigned | Helper::Decimal | Helper::Scale => {
                    lower_decimal(id, helper, &bodies.glue, ctx)
                }
            })?;
            if mod_ctx.fn_index.insert(function.name.clone(), id).is_some() {
                return Err(format!("lower: duplicate helper '{}'", function.name));
            }
            function
        };
        dispatch.link(&mut function)?;
        for target in word_ir::live::targets(&function) {
            if target != id && !functions.contains_key(&target) {
                pending.insert(target);
                if let Some(Helper::Thread(thread)) = target
                    .0
                    .checked_sub(mod_ctx.helper_base)
                    .and_then(|i| mod_ctx.helpers.get(i as usize))
                {
                    let decl = bodies
                        .glue
                        .function(*thread)
                        .ok_or("lower: missing thread target")?;
                    let callee = *mod_ctx
                        .fn_index
                        .get(&decl.name)
                        .ok_or("lower: missing thread function")?;
                    if callee != id && !functions.contains_key(&callee) {
                        pending.insert(callee);
                    }
                }
            }
        }
        functions.insert(id, function);
    }
    session.origins = mod_ctx.origins.table;
    let mut module = IrModule {
        functions: functions.into_values().collect(),
        fn_index: mod_ctx.fn_index,
        entry,
        strings: mod_ctx.strings,
        layouts: mod_ctx.layouts,
        consts: mod_ctx.consts,
        used_intrinsics: BTreeSet::new(),
        externs: mod_ctx.ir_externs.into_values().collect(),
    };
    word_ir::live::reindex(&mut module)?;
    Ok(module)
}

fn export_roots(
    program: &Program,
    opts: LowerOptions,
    contract_only: &BTreeSet<String>,
    expose: Option<&BTreeMap<String, String>>,
) -> Result<BTreeSet<String>, String> {
    if let Some(exports) = expose {
        let selected = exports.values().collect::<BTreeSet<_>>();
        return Ok(program
            .functions
            .iter()
            .filter(|f| {
                !f.is_proof() && selected.contains(&word_hir::canonical_key(&f.crate_name, &f.name))
            })
            .map(|f| f.name.clone())
            .collect());
    }
    let public = opts.keep_pub_exports || !program.functions.iter().any(|f| f.name == "main");
    let instances = if public {
        word_mono::public_instances(program)?
    } else {
        BTreeSet::new()
    };
    Ok(program
        .functions
        .iter()
        .filter(|f| {
            !f.is_proof()
                && !contract_only.contains(&f.name)
                && !f
                    .mono_origin
                    .as_ref()
                    .is_some_and(|name| contract_only.contains(name))
                && (f.name == "main"
                    || f.is_extern_c
                    || public
                        && f.is_pub
                        && (f.mono_origin.is_none()
                            || instances
                                .contains(&word_hir::canonical_key(&f.crate_name, &f.name))))
        })
        .map(|f| f.name.clone())
        .collect())
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Helper {
    Thread(DefId),
    Unsigned,
    Decimal,
    Scale,
}

pub(crate) struct ModuleLowerCtx {
    pub(crate) runtime_checks: word_hir::RuntimeChecks,
    emitted_checks: BTreeSet<word_hir::RuntimeSite>,
    pub(crate) origins: crate::cache::Origins,
    recording: bool,
    pub(crate) literal_order: Vec<StrId>,
    pub(crate) helper_order: Vec<FuncId>,
    pub(crate) track_lines: bool,
    pub(crate) layouts: TypeLayouts,
    pub(crate) consts: ConstEnv,
    pub(crate) enums: BTreeMap<String, BTreeMap<String, i64>>,
    pub(crate) fn_index: BTreeMap<String, FuncId>,
    pub(crate) strings: Vec<IrLiteral>,
    pub(crate) string_map: BTreeMap<IrLiteral, StrId>,
    pub(crate) drops: DropInfo,
    pub(crate) drop_fns: BTreeMap<String, (FuncId, String)>,
    pub(crate) ir_externs: BTreeMap<String, IrExtern>,
    pub(crate) helpers: Vec<Helper>,
    pub(crate) helper_base: u32,
}

impl ModuleLowerCtx {
    pub(crate) fn helper_id(&mut self, target: Helper) -> FuncId {
        let i = match self.helpers.iter().position(|t| *t == target) {
            Some(i) => i,
            None => {
                self.helpers.push(target);
                self.helpers.len() - 1
            }
        };
        let id = FuncId(self.helper_base + i as u32);
        if self.recording && !self.helper_order.contains(&id) {
            self.helper_order.push(id);
        }
        id
    }

    fn intern_literal(&mut self, s: IrLiteral) -> StrId {
        let id = *self.string_map.entry(s.clone()).or_insert_with(|| {
            let id = StrId(self.strings.len() as u32);
            self.strings.push(s);
            id
        });
        if self.recording {
            self.literal_order.push(id);
        }
        id
    }
}

/// Where a variable lives: a local stack slot or behind a pointer parameter.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Place {
    Slot(SlotId),
    Ptr(ValueId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BorrowOrigin {
    Local,
    Parameter,
    Reborrow,
}

#[derive(Debug, Clone)]
pub(crate) struct Binding {
    pub(crate) origin: BorrowOrigin,
    pub(crate) place: Place,
    pub(crate) ty: Type,
    pub(crate) ownership: Ownership,
    pub(crate) inout_live: Option<SlotId>,
    /// Index into `FnLowerCtx::droppables` when this binding owns a droppable value.
    pub(crate) drop: Option<usize>,
}

impl Binding {
    pub(crate) fn borrowed(&self) -> bool {
        matches!(self.ownership, Ownership::View | Ownership::Inout)
    }

    pub(crate) fn new(place: Place, ty: Type, ownership: Ownership) -> Self {
        Self {
            place,
            ty,
            ownership,
            inout_live: None,
            origin: BorrowOrigin::Local,
            drop: None,
        }
    }
}

/// A scope-owned value and the slot holding its runtime liveness flag.
#[derive(Debug, Clone)]
pub(crate) struct Droppable {
    pub(crate) binding: Option<word_ast::NodeKey>,
    pub(crate) fields: Vec<FieldDrop>,
}

#[derive(Debug, Clone)]
pub(crate) struct FieldDrop {
    pub(crate) action: Option<DropAction>,
    pub(crate) path: Vec<String>,
    pub(crate) place: Place,
    pub(crate) ty: Type,
    pub(crate) flag: SlotId,
}

pub(crate) struct LoopTarget {
    pub(crate) header: BlockId,
    pub(crate) exit: BlockId,
    pub(crate) depth: usize,
    pub(crate) has_break: bool,
}

pub(crate) struct FnLowerCtx<'a> {
    pub(crate) exits: BodyExits<'a>,
    pub(crate) source: Option<word_ir::debug::SourceLocation>,
    pub(crate) mod_ctx: &'a mut ModuleLowerCtx,
    pub(crate) types: &'a BodyTypes<'a>,
    pub(crate) ret_ast_ty: Type,
    pub(crate) ret_ty: IrRetTy,
    pub(crate) params: Vec<IrParam>,
    slots: Vec<StackSlot>,
    blocks: Vec<BasicBlock>,
    value_types: Vec<IrType>,
    pub(crate) cur_bb: BlockId,
    pub(crate) cur_terminated: bool,
    pub(crate) vars: BTreeMap<String, Binding>,
    pub(crate) loops: Vec<LoopTarget>,
    pub(crate) droppables: Vec<Droppable>,
    pub(crate) scopes: Vec<Vec<usize>>,
    /// Target of `ret` inside a drop body.
    pub(crate) epilogue: Option<BlockId>,
    /// `inout bool` exports: (C `bool*`, local 8-byte slot) copied back on return.
    pub(crate) writebacks: Vec<(ValueId, SlotId)>,
    pub(crate) ret_ownership: Ownership,
    pub(crate) may_diverge: bool,
}

pub(crate) fn ir_ret_ty(layouts: &TypeLayouts, ty: &Type) -> Result<IrRetTy, String> {
    if *ty == Type::Unit {
        Ok(IrRetTy::Unit)
    } else if matches!(ty, Type::Slice(_)) {
        Ok(IrRetTy::Slice)
    } else if layouts.is_aggregate_type(ty) {
        let size = layouts.type_size(ty)?;
        Ok(IrRetTy::SRet(size))
    } else {
        Ok(IrRetTy::Scalar(ir_type_of(ty)))
    }
}

fn type_size_align(layouts: &TypeLayouts, ty: &Type) -> Result<(i32, i32), String> {
    match ty {
        Type::Enum(ename) => Ok(layouts
            .enums
            .get(ename)
            .map_or((8, 8), |el| (el.total_size, el.align))),
        Type::Slice(_) => Ok((16, 8)),
        Type::NamedArray(_, name) => Err(format!(
            "lower: unresolved NamedArray length constant '{}'",
            name
        )),
        Type::Array(elem, n) => {
            let (esize, ealign) = type_size_align(layouts, elem)?;
            let n_i32 = i32::try_from(*n)
                .map_err(|_| "lower: array length exceeds i32::MAX".to_string())?;
            let total = esize
                .checked_mul(n_i32)
                .ok_or_else(|| "lower: array byte size overflow".to_string())?;
            Ok((total, ealign))
        }
        Type::Struct(sname) => layouts
            .structs
            .get(sname)
            .map(|l| (l.size, l.align))
            .ok_or_else(|| format!("lower: unknown struct '{}'", sname)),
        _ => {
            let size = layouts.type_size(ty)?;
            Ok((size, size))
        }
    }
}

pub(crate) fn is_array_literal(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _)
    )
}

fn untyped_array_in<'a, 'b>(expr: &'a Expr<'b>) -> Option<&'a Expr<'b>> {
    match &expr.kind {
        ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _) => Some(expr),
        ExprKind::Index(base, _) | ExprKind::FieldAccess(base, _) => untyped_array_in(base),
        _ => None,
    }
}

fn layouts_conflict(from: &Type, to: &Type) -> bool {
    match (from, to) {
        (Type::Array(a, n), Type::Array(b, m)) => n != m || layouts_conflict(a, b),
        _ => from != to && (from.is_numeric() || to.is_numeric()),
    }
}

fn lower_function(
    id: FuncId,
    f: &FnDecl,
    types: &BodyTypes,
    exits: BodyExits<'_>,
    mod_ctx: &mut ModuleLowerCtx,
) -> Result<IrFunc, String> {
    let ret_ty = fn_ret_ty(&mod_ctx.layouts, f)?;
    let projection = f.ret_ownership != Ownership::Copy;
    if projection && f.is_extern_c {
        return Err(format!(
            "lower: E_FFI_TYPE: exported function '{}' cannot return a borrow",
            f.name
        ));
    }
    check_projection_positions(mod_ctx, types, &types.body, projection)?;
    check_supported_type(mod_ctx, &f.ret_ty)?;
    if f.is_extern_c
        && !(f.ret_ty == Type::Unit
            || is_c_scalar(&f.ret_ty) && !mod_ctx.layouts.is_aggregate_type(&f.ret_ty))
    {
        return Err(format!(
            "lower: E_FFI_TYPE: exported function '{}' must return a scalar or unit",
            f.name
        ));
    }
    let mut ctx = FnLowerCtx::new(mod_ctx, types, f.ret_ty.clone(), ret_ty);
    ctx.exits = exits;
    ctx.ret_ownership = f.ret_ownership;
    ctx.may_diverge = f.effects.iter().any(|e| e == "diverge");
    ctx.push_scope();
    for (i, p) in f.params.iter().enumerate() {
        ctx.lower_param(f, i, p)?;
    }
    ctx.set_exit_source(&f.span, &types.body)?;
    ctx.lower_block(&types.body)?;

    if !ctx.cur_terminated {
        if f.ret_ty != Type::Unit {
            return Err(format!(
                "lower: E_MISSING_RETURN: function '{}' can exit without returning {}",
                f.name,
                f.ret_ty.display()
            ));
        }
        ctx.emit_exit(0, ctx.exits.index.root(), ExitKind::Fallthrough, f.span)?;
        ctx.emit_return(None, None);
    }

    ctx.finish(
        id,
        f.name.clone(),
        f.is_pub,
        f.crate_name.clone(),
        f.is_extern_c,
    )
}

impl<'a> FnLowerCtx<'a> {
    pub(crate) fn new(
        mod_ctx: &'a mut ModuleLowerCtx,
        types: &'a BodyTypes<'a>,
        ret_ast_ty: Type,
        ret_ty: IrRetTy,
    ) -> Self {
        let entry_bb = BasicBlock {
            id: BlockId(0),
            params: Vec::new(),
            insts: Vec::new(),
            term: Terminator::Unreachable,
        };
        Self {
            exits: BodyExits::glue(),
            source: None,
            mod_ctx,
            types,
            ret_ast_ty,
            ret_ty,
            params: Vec::new(),
            slots: Vec::new(),
            blocks: vec![entry_bb],
            value_types: Vec::new(),
            cur_bb: BlockId(0),
            cur_terminated: false,
            vars: BTreeMap::new(),
            loops: Vec::new(),
            droppables: Vec::new(),
            scopes: Vec::new(),
            epilogue: None,
            writebacks: Vec::new(),
            ret_ownership: Ownership::Copy,
            may_diverge: false,
        }
    }

    pub(crate) fn finish(
        mut self,
        id: FuncId,
        name: String,
        is_pub: bool,
        crate_name: String,
        is_extern_c: bool,
    ) -> Result<IrFunc, String> {
        if self.mod_ctx.track_lines {
            for block in &mut self.blocks {
                block.insts.insert(
                    0,
                    Inst::Debug(Box::new(word_ir::debug::DebugEvent::Scope(Vec::new()))),
                );
            }
        }
        let func = IrFunc {
            id,
            export_name: is_extern_c.then(|| c_symbol(&name).to_string()),
            name,
            is_pub,
            crate_name,
            params: self.params,
            ret_ty: self.ret_ty,
            slots: self.slots,
            blocks: self.blocks,
            value_types: self.value_types,
            leaf_const_ret: None,
            is_extern_c,
        };
        self.exits.verify(&func)?;
        self.mod_ctx.check_coverage(self.types.owner)?;
        Ok(func)
    }

    fn lower_param(&mut self, f: &FnDecl, i: usize, p: &Param) -> Result<(), String> {
        self.check_supported(&p.ty)?;
        let borrowed = matches!(p.ownership, Ownership::View | Ownership::Inout);
        let droppable = !borrowed && self.mod_ctx.drops.needs_drop(&p.ty);
        let ffi_by_value = || {
            format!(
                "lower: E_FFI_TYPE: parameter '{}' of exported '{}' must be `view` or `inout`",
                p.name, f.name
            )
        };
        let binding = if matches!(p.ty, Type::Slice(_)) && p.ownership != Ownership::Inout {
            if f.is_extern_c && p.ownership != Ownership::View {
                return Err(ffi_by_value());
            }
            let ptr = self.alloc_val(IrType::Ptr);
            let len = self.alloc_val(IrType::I64);
            self.params.push(IrParam::Slice {
                name: p.name.clone(),
                ptr,
                len,
            });
            let slot = self.alloc_slot(16, 8);
            let addr = self.emit_slot_addr(slot);
            self.emit_store(addr, 0, ptr, MemWidth::I64);
            self.emit_store(addr, 8, len, MemWidth::I64);
            Binding::new(Place::Slot(slot), p.ty.clone(), p.ownership)
        } else if matches!(p.ty, Type::Slice(_)) || self.mod_ctx.layouts.is_aggregate_type(&p.ty) {
            if f.is_extern_c && !borrowed {
                return Err(ffi_by_value());
            }
            let size = self.mod_ctx.layouts.type_size(&p.ty)?;
            let ptr = self.alloc_val(IrType::Ptr);
            self.params.push(IrParam::AggPtr {
                name: p.name.clone(),
                ptr,
                size,
            });
            let local = if p.ownership == Ownership::Copy && !self.mod_ctx.drops.is_move_only(&p.ty)
            {
                self.load_typed(ptr, &p.ty)?
            } else {
                ptr
            };
            Binding::new(Place::Ptr(local), p.ty.clone(), p.ownership)
        } else if scalar_by_ref(p.ownership, f.is_extern_c) {
            let ptr = self.alloc_val(IrType::Ptr);
            self.params.push(IrParam::Scalar {
                name: p.name.clone(),
                val: ptr,
                ty: IrType::Ptr,
            });
            if f.is_extern_c && p.ty == Type::Bool {
                let slot = self.alloc_slot(8, 8);
                let addr = self.emit_slot_addr(slot);
                let byte = self.emit_load(ptr, 0, MemWidth::U8, IrType::U8);
                let v = self.ensure_bool(byte)?;
                self.emit_store(addr, 0, v, MemWidth::I64);
                if p.ownership == Ownership::Inout {
                    self.writebacks.push((ptr, slot));
                }
                Binding::new(Place::Slot(slot), p.ty.clone(), p.ownership)
            } else {
                Binding::new(Place::Ptr(ptr), p.ty.clone(), p.ownership)
            }
        } else {
            let ir_ty = ir_type_of(&p.ty);
            let val = self.alloc_val(ir_ty);
            self.params.push(IrParam::Scalar {
                name: p.name.clone(),
                val,
                ty: ir_ty,
            });
            let slot = self.alloc_slot(8, 8);
            let addr = self.emit_slot_addr(slot);
            let stored = if p.ty == Type::U8 {
                self.emit_mask_u8(val)
            } else if f.is_extern_c {
                self.emit_cast(val, ir_ty)
            } else {
                val
            };
            self.emit_store(addr, 0, stored, mem_width_of(&p.ty));
            Binding::new(Place::Slot(slot), p.ty.clone(), p.ownership)
        };
        let mut binding = binding;
        if borrowed && matches!(binding.place, Place::Ptr(_)) {
            binding.origin = BorrowOrigin::Parameter;
        }
        if p.ownership == Ownership::Inout
            && self.exits.index.taken(&p.name)
            && self.mod_ctx.drops.needs_drop(&p.ty)
        {
            let flag = self.alloc_slot(8, 8);
            self.store_flag(flag, true);
            binding.inout_live = Some(flag);
        }
        if droppable {
            binding.drop = Some(self.register_owned(
                binding.place,
                p.ty.clone(),
                self.exits.index.param(i),
                &p.name,
            )?);
        }
        self.bind_named(p.name.clone(), binding, true)?;
        Ok(())
    }

    fn expect_slice_type(&self, ty: &Type, expr: &Expr) -> Result<(), String> {
        if matches!(ty, Type::Slice(_)) {
            return Ok(());
        }
        Err(format!(
            "lower: E_TYPE_MISMATCH: '{}' is `{}`, not a Slice",
            expr.to_source(),
            ty.display()
        ))
    }

    pub(crate) fn element_type(&self, ty: &Type) -> Result<Type, String> {
        match ty {
            Type::Array(e, _) | Type::Slice(e) => Ok((**e).clone()),
            _ => Err(format!(
                "lower: cannot index non-indexable type '{}'",
                ty.display()
            )),
        }
    }

    fn slice_elem_of(&self, expr: &Expr, callee: &str) -> Result<Type, String> {
        match self.ty_of(expr) {
            Some(Type::Slice(e)) => Ok(*e),
            _ => Err(format!("lower: {} expects a Slice", callee)),
        }
    }

    fn resolve_str_literal(&self, expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Str(s) => Some(s.clone()),
            ExprKind::Var(name) if !self.vars.contains_key(name) => {
                self.mod_ctx.consts.get_str(name).map(|s| s.to_string())
            }
            _ => None,
        }
    }

    fn try_const_i64(&self, expr: &Expr) -> Option<i64> {
        match &expr.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Bool(b) => Some(if *b { 1 } else { 0 }),
            ExprKind::Var(name) if !self.vars.contains_key(name) => {
                self.mod_ctx.consts.get_i64(name)
            }
            _ => None,
        }
    }

    pub(crate) fn require_type(&self, expr: &Expr, otherwise: &str) -> Result<Type, String> {
        self.ty_of(expr)
            .ok_or_else(|| match untyped_array_in(expr) {
                Some(array) => format!(
                    "lower: E_TYPE_MISMATCH: the elements of '{}' have no common type; annotate it or convert them with `as`",
                    array.to_source()
                ),
                None => otherwise.to_string(),
            })
    }

    pub(crate) fn check_array_value(&self, value: &Expr, expected: &Type) -> Result<(), String> {
        if !matches!(expected, Type::Array(_, _)) || is_array_literal(value) {
            return Ok(());
        }
        match self.ty_of(value) {
            Some(found) if layouts_conflict(&found, expected) => Err(format!(
                "lower: E_TYPE_MISMATCH: '{}' is `{}`, expected `{}`",
                value.to_source(),
                found.display(),
                expected.display()
            )),
            _ => Ok(()),
        }
    }

    pub(crate) fn var_addr(&mut self, name: &str) -> Result<ValueId, String> {
        match self.vars.get(name).map(|b| b.place) {
            Some(place) => Ok(self.place_addr(place)),
            None => match self.mod_ctx.consts.arrays.get(name).cloned() {
                Some(data) => Ok(self.emit_literal_ptr(data)),
                None => Err(format!("lower: unknown variable '{}'", name)),
            },
        }
    }
}
