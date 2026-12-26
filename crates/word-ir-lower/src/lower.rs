use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::*;
use word_hir::{DefId, HirProgram};
use word_own::{DropAction, ExitKind, ExitPlans};

use crate::exits::{self, BodyExits};
use crate::hir_types::{BodyTypes, Callees, HirBodies};
use crate::lower_call::{c_symbol, is_c_scalar, scalar_by_ref};
use crate::lower_drop::{check_supported_type, drop_decl_matches, drop_fn_name, lower_drop_fn};
use crate::lower_ext::{check_projection_positions, fn_ret_ty, lower_trampoline};
use crate::lower_float::lower_decimal;
use word_ir::ir::{
    BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrExtern, IrFunc, IrModule, IrParam,
    IrRetTy, IrType, IrUnOp, MemWidth, SlotId, StackSlot, StrId, Terminator, ValueId,
};
use word_ir::layout::{
    build_enum_map, build_scalar_enum_map, eval_program_consts, flatten_field_access, ir_type_of,
    mem_width_of, validate_program_ast, ConstEnv, TypeLayouts,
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
    let plans = exits::analyze(program);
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

    let mut roots = export_roots(program, &bodies, &layouts, opts, contract_only);
    let own = collect_reachable_fns(program, &bodies, &layouts, roots.clone());
    for (d, types) in program.drops.iter().zip(&bodies.drops) {
        collect_stmt_callees(&d.body, types, &mut roots, &layouts);
    }
    let reachable = collect_reachable_fns(program, &bodies, &layouts, roots);

    let mut fn_index: BTreeMap<String, FuncId> = BTreeMap::new();
    for (idx, &i) in reachable.iter().enumerate() {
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
        let id = FuncId((reachable.len() + i) as u32);
        if let Type::Struct(n) | Type::Enum(n) = ty {
            drop_fns.insert(n.clone(), (id, word_hir::canonical_key(crate_name, n)));
            fn_index.insert(drop_fn_name(n), id);
        }
    }

    let mut origins = crate::cache::Origins {
        enabled: track_lines && session.cache.is_some(),
        ..Default::default()
    };
    if session.cache.is_some() {
        session.prepare(program, &consts, &mut origins);
        if fn_index.len() != reachable.len() + drop_types.len() {
            return Err("lower: ambiguous function identity".into());
        }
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
        session.helpers.insert("float$text".into(), Helper::Decimal);
        session.helpers.insert("float$scale".into(), Helper::Scale);
    }
    let mut mod_ctx = ModuleLowerCtx {
        origins,
        recording: session.cache.is_some(),
        literal_order: Vec::new(),
        helper_order: Vec::new(),
        track_lines,
        helpers: Vec::new(),
        helper_base: 0,
        layouts,
        consts,
        enums,
        fn_index,
        strings: Vec::new(),
        string_map: BTreeMap::new(),
        used_intrinsics: BTreeSet::new(),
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

    mod_ctx.helper_base = (reachable.len() + drop_types.len()) as u32;
    let mut functions = Vec::with_capacity(reachable.len() + drop_types.len());
    for (idx, &i) in reachable.iter().enumerate() {
        let f = &program.functions[i];
        let types = &bodies.functions[i];
        let exits = BodyExits::function(plans, f)?;
        let id = FuncId(idx as u32);
        if session.cache.is_some() {
            session.body_key(
                &f.name,
                &word_hir::canonical_key(&f.crate_name, &f.name),
                (&f.span, &f.body),
                types,
                (&exits.index, exits.plan),
                &mut mod_ctx.origins,
            );
        }
        functions.push(session.lower(&mut mod_ctx, id, |ctx| {
            lower_function(id, f, types, exits, ctx)
        })?);
    }
    for (i, (ty, crate_name)) in drop_types.iter().enumerate() {
        let id = FuncId((reachable.len() + i) as u32);
        let body = program
            .drops
            .iter()
            .zip(&bodies.drops)
            .find(|(d, _)| drop_decl_matches(d, ty));
        if session.cache.is_some() {
            let name = session.names[id.0 as usize].clone();
            if let Some((decl, types)) = body {
                let exits = BodyExits::destructor(plans, crate_name, decl)?;
                let proof_name = word_hir::canonical_key(
                    crate_name,
                    &exits::drop_name(crate_name, &decl.type_name),
                );
                session.body_key(
                    &name,
                    &proof_name,
                    (&decl.span, &decl.body),
                    types,
                    (&exits.index, exits.plan),
                    &mut mod_ctx.origins,
                );
            } else {
                session.helper_key(&name, None);
            }
        }
        functions.push(session.lower(&mut mod_ctx, id, |ctx| {
            lower_drop_fn(id, ty, crate_name, body, plans, &bodies.glue, ctx)
        })?);
    }

    while let Some(&helper) = mod_ctx
        .helpers
        .get(functions.len() - mod_ctx.helper_base as usize)
    {
        let id = FuncId(functions.len() as u32);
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
            Helper::Decimal | Helper::Scale => lower_decimal(id, helper, &bodies.glue, ctx),
        })?;
        mod_ctx.fn_index.insert(function.name.clone(), id);
        functions.push(function);
    }

    let own_names: BTreeSet<&str> = own
        .iter()
        .map(|&i| program.functions[i].name.as_str())
        .collect();
    session.origins = mod_ctx.origins.table;
    let mut fn_index = mod_ctx.fn_index;
    prune_functions(
        &mut functions,
        &mut fn_index,
        &own_names,
        &mut mod_ctx.strings,
    );
    let entry = fn_index.get("main").copied();

    let (used_intrinsics, externs) = collect_uses(&functions, mod_ctx.ir_externs);

    Ok(IrModule {
        functions,
        fn_index,
        entry,
        strings: mod_ctx.strings,
        layouts: mod_ctx.layouts,
        consts: mod_ctx.consts,
        used_intrinsics,
        externs,
    })
}

fn collect_uses(
    functions: &[IrFunc],
    mut declared: BTreeMap<String, IrExtern>,
) -> (BTreeSet<IntrinsicKind>, Vec<IrExtern>) {
    let mut intrinsics = BTreeSet::new();
    let mut called = BTreeSet::new();
    for inst in functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
    {
        match inst {
            Inst::Intrinsic { kind, .. } => {
                intrinsics.insert(*kind);
            }
            Inst::ExternCall { name, .. } => {
                called.insert(name.clone());
            }
            _ => {}
        }
    }
    declared.retain(|name, _| called.contains(name));
    (intrinsics, declared.into_values().collect())
}

/// Removes drop glue (and helpers only reachable from drop bodies) that nothing calls.
fn prune_functions(
    functions: &mut Vec<IrFunc>,
    fn_index: &mut BTreeMap<String, FuncId>,
    roots: &BTreeSet<&str>,
    strings: &mut Vec<String>,
) {
    let mut live = vec![false; functions.len()];
    let mut live_strings = vec![false; strings.len()];
    let mut queue: Vec<usize> = functions
        .iter()
        .enumerate()
        .filter(|(_, f)| roots.contains(f.name.as_str()))
        .map(|(i, _)| i)
        .collect();
    while let Some(i) = queue.pop() {
        if std::mem::replace(&mut live[i], true) {
            continue;
        }
        for inst in functions[i].blocks.iter().flat_map(|b| &b.insts) {
            match inst {
                Inst::Call { callee, .. } | Inst::FuncAddr { func: callee, .. } => {
                    queue.push(callee.0 as usize)
                }
                Inst::StrPtr { str_id, .. } => live_strings[str_id.0 as usize] = true,
                _ => {}
            }
        }
    }
    if live.iter().all(|&l| l) && live_strings.iter().all(|&l| l) {
        return;
    }
    let remap = retain_live(functions, &live, FuncId);
    let str_remap = retain_live(strings, &live_strings, StrId);
    for f in functions.iter_mut() {
        f.id = remap[f.id.0 as usize];
        for inst in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
            match inst {
                Inst::Call { callee, .. } | Inst::FuncAddr { func: callee, .. } => {
                    *callee = remap[callee.0 as usize]
                }
                Inst::StrPtr { str_id, .. } => *str_id = str_remap[str_id.0 as usize],
                _ => {}
            }
        }
    }
    fn_index.retain(|_, id| live[id.0 as usize]);
    for id in fn_index.values_mut() {
        *id = remap[id.0 as usize];
    }
}

fn retain_live<T, I>(items: &mut Vec<T>, live: &[bool], id: impl Fn(u32) -> I) -> Vec<I> {
    let mut remap = Vec::with_capacity(items.len());
    let mut next = 0;
    items.retain(|_| {
        let keep = live[remap.len()];
        remap.push(id(next));
        next += u32::from(keep);
        keep
    });
    remap
}

fn export_roots(
    program: &Program,
    bodies: &HirBodies,
    layouts: &TypeLayouts,
    opts: LowerOptions,
    contract_only: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut roots = BTreeSet::new();
    let mut runtime = BTreeSet::new();
    let keep_exports = opts.keep_pub_exports || !program.functions.iter().any(|f| f.name == "main");
    let eligible = |f: &FnDecl| {
        !contract_only.contains(&f.name)
            && !f
                .mono_origin
                .as_ref()
                .is_some_and(|origin| contract_only.contains(origin))
    };
    for f in program.functions.iter().filter(|f| !f.is_lemma) {
        if f.name == "main" || f.is_extern_c {
            roots.insert(f.name.clone());
        }
        if keep_exports && f.mono_origin.is_none() && eligible(f) {
            runtime.insert(f.name.clone());
        }
    }
    if keep_exports {
        for i in collect_reachable_fns(program, bodies, layouts, runtime) {
            let f = &program.functions[i];
            if f.is_pub && eligible(f) {
                roots.insert(f.name.clone());
            }
        }
    }
    roots
}

fn collect_reachable_fns(
    program: &Program,
    bodies: &HirBodies,
    layouts: &TypeLayouts,
    mut pending: BTreeSet<String>,
) -> Vec<usize> {
    let fn_map: BTreeMap<&str, usize> = program
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| !f.is_lemma)
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();

    let mut visited = vec![false; program.functions.len()];
    while let Some(name) = pending.pop_first() {
        let Some(&i) = fn_map.get(name.as_str()) else {
            continue;
        };
        if !std::mem::replace(&mut visited[i], true) {
            collect_stmt_callees(
                &program.functions[i].body,
                &bodies.functions[i],
                &mut pending,
                layouts,
            );
        }
    }
    visited
        .iter()
        .enumerate()
        .filter_map(|(i, &live)| live.then_some(i))
        .collect()
}

fn collect_stmt_callees(
    stmts: &[Stmt],
    types: &BodyTypes,
    out: &mut BTreeSet<String>,
    layouts: &TypeLayouts,
) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::GhostLet { .. } => {}
            StmtKind::Expr(e) if types.proof_call(e) => {}
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. } => {
                collect_expr_callees(value, out, layouts);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_callees(index, out, layouts);
                collect_expr_callees(value, out, layouts);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_callees(cond, out, layouts);
                collect_stmt_callees(then_body, types, out, layouts);
                collect_stmt_callees(else_body, types, out, layouts);
            }
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                collect_expr_callees(scrutinee, out, layouts);
                for arm in arms {
                    if let Some(ref pat) = arm.pattern {
                        collect_expr_callees(pat, out, layouts);
                    }
                    collect_stmt_callees(&arm.body, types, out, layouts);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                collect_stmt_callees(test_prefix, types, out, layouts);
                collect_expr_callees(cond, out, layouts);
                collect_stmt_callees(body, types, out, layouts);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                collect_expr_callees(e, out, layouts);
            }
            StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }
}

fn collect_expr_callees(expr: &Expr, out: &mut BTreeSet<String>, layouts: &TypeLayouts) {
    match &expr.kind {
        ExprKind::BinOp(_, lhs, rhs) => {
            collect_expr_callees(lhs, out, layouts);
            collect_expr_callees(rhs, out, layouts);
        }
        ExprKind::UnOp(_, inner)
        | ExprKind::FieldAccess(inner, _)
        | ExprKind::Cast(inner, _)
        | ExprKind::ArrayRepeat(inner, _)
        | ExprKind::ArrayRepeatConst(inner, _) => {
            collect_expr_callees(inner, out, layouts);
        }
        ExprKind::Index(arr, idx) => {
            collect_expr_callees(arr, out, layouts);
            collect_expr_callees(idx, out, layouts);
        }
        ExprKind::ArrayLit(elems) => {
            for el in elems {
                collect_expr_callees(el, out, layouts);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            for (_, val) in fields {
                collect_expr_callees(val, out, layouts);
            }
            if let Some(decl) = layouts.struct_decls.get(name) {
                for def in decl.defaults.iter().flatten() {
                    collect_expr_callees(def, out, layouts);
                }
            }
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            collect_expr_callees(p, out, layouts);
        }
        ExprKind::Call { callee, args, .. } => {
            out.insert(callee.clone());
            if callee == "thread.spawn" {
                if let Some(ExprKind::Var(target)) = args.first().map(|a| &a.kind) {
                    out.insert(target.clone());
                }
            }
            for a in args {
                collect_expr_callees(a, out, layouts);
            }
        }
        ExprKind::Quantifier { .. }
        | ExprKind::Int(_)
        | ExprKind::SpecInt(_)
        | ExprKind::RefSubject(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::EnumVariant { payload: None, .. }
        | ExprKind::NewResource { .. }
        | ExprKind::Closure(_)
        | ExprKind::MethodCall { .. }
        | ExprKind::Try(_)
        | ExprKind::IfExpr { .. }
        | ExprKind::MatchExpr { .. } => {}
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Helper {
    Thread(DefId),
    Decimal,
    Scale,
}

pub(crate) struct ModuleLowerCtx {
    pub(crate) origins: crate::cache::Origins,
    recording: bool,
    pub(crate) literal_order: Vec<StrId>,
    pub(crate) helper_order: Vec<FuncId>,
    pub(crate) track_lines: bool,
    pub(crate) layouts: TypeLayouts,
    pub(crate) consts: ConstEnv,
    pub(crate) enums: BTreeMap<String, BTreeMap<String, i64>>,
    pub(crate) fn_index: BTreeMap<String, FuncId>,
    pub(crate) strings: Vec<String>,
    pub(crate) string_map: BTreeMap<String, StrId>,
    used_intrinsics: BTreeSet<IntrinsicKind>,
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

    fn intern_string(&mut self, s: &str) -> StrId {
        let id = *self.string_map.entry(s.to_owned()).or_insert_with(|| {
            let id = StrId(self.strings.len() as u32);
            self.strings.push(s.to_owned());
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

#[derive(Debug, Clone)]
pub(crate) struct Binding {
    pub(crate) place: Place,
    pub(crate) ty: Type,
    /// `view`/`inout` borrow: the value can never be moved out through it.
    pub(crate) borrowed: bool,
    /// Index into `FnLowerCtx::droppables` when this binding owns a droppable value.
    pub(crate) drop: Option<usize>,
}

impl Binding {
    pub(crate) fn new(place: Place, ty: Type, borrowed: bool) -> Self {
        Self {
            place,
            ty,
            borrowed,
            drop: None,
        }
    }
}

/// A scope-owned value and the slot holding its runtime liveness flag.
#[derive(Debug, Clone)]
pub(crate) struct Droppable {
    pub(crate) action: Option<DropAction>,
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
    pub(crate) borrow_roots: BTreeSet<ValueId>,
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

fn untyped_array_in(expr: &Expr) -> Option<&Expr> {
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
    check_projection_positions(mod_ctx, types, &f.body, projection)?;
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
    ctx.set_exit_source(&f.span, &f.body)?;
    ctx.lower_block(&f.body)?;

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
    types.check_mirrored()?;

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
            borrow_roots: BTreeSet::new(),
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
            Binding::new(Place::Slot(slot), p.ty.clone(), borrowed)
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
            Binding::new(Place::Ptr(ptr), p.ty.clone(), borrowed)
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
                Binding::new(Place::Slot(slot), p.ty.clone(), true)
            } else {
                Binding::new(Place::Ptr(ptr), p.ty.clone(), true)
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
            Binding::new(Place::Slot(slot), p.ty.clone(), borrowed)
        };
        if let (true, Place::Ptr(ptr)) = (borrowed, binding.place) {
            self.borrow_roots.insert(ptr);
        }
        let mut binding = binding;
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

    pub(crate) fn bind_named(
        &mut self,
        name: String,
        binding: Binding,
        parameter: bool,
    ) -> Result<(), String> {
        if self.mod_ctx.track_lines && name != "_" {
            use word_ir::debug::{DebugEvent, DebugLocal, DebugType};
            let size = self.mod_ctx.layouts.type_size(&binding.ty)?;
            let indirect = matches!(binding.place, Place::Ptr(_));
            let slot = match binding.place {
                Place::Slot(slot) => slot,
                Place::Ptr(ptr) => {
                    let slot = self.alloc_slot(8, 8);
                    let addr = self.emit_slot_addr(slot);
                    self.emit_store(addr, 0, ptr, MemWidth::I64);
                    slot
                }
            };
            let ty = DebugType::new(
                &binding.ty,
                size as u32,
                self.mod_ctx.layouts.is_aggregate_type(&binding.ty),
            );
            self.emit(Inst::Debug(Box::new(DebugEvent::Local(DebugLocal {
                slot,
                name: name.clone(),
                ty,
                parameter,
                indirect,
            }))));
        }
        self.vars.insert(name, binding);
        Ok(())
    }

    pub(crate) fn place_addr(&mut self, place: Place) -> ValueId {
        match place {
            Place::Slot(slot) => self.emit_slot_addr(slot),
            Place::Ptr(ptr) => ptr,
        }
    }

    pub(crate) fn alloc_val(&mut self, ty: IrType) -> ValueId {
        let id = ValueId(self.value_types.len() as u32);
        self.value_types.push(ty);
        id
    }

    pub(crate) fn val_type(&self, v: ValueId) -> IrType {
        self.value_types[v.0 as usize]
    }

    pub(crate) fn alloc_slot(&mut self, size: i32, align: i32) -> SlotId {
        let id = SlotId(self.slots.len() as u32);
        self.slots.push(StackSlot {
            id,
            size: size.max(1),
            align: align.max(1),
        });
        id
    }

    pub(crate) fn alloc_slot_for_type(&mut self, ty: &Type) -> Result<SlotId, String> {
        self.check_supported(ty)?;
        if matches!(ty, Type::Slice(_)) {
            Ok(self.alloc_slot(16, 8))
        } else if self.mod_ctx.layouts.is_aggregate_type(ty) {
            let (sz, align) = type_size_align(&self.mod_ctx.layouts, ty)?;
            Ok(self.alloc_slot(sz, align))
        } else {
            Ok(self.alloc_slot(8, 8))
        }
    }

    pub(crate) fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            id,
            params: Vec::new(),
            insts: Vec::new(),
            term: Terminator::Unreachable,
        });
        id
    }

    pub(crate) fn new_block_with_params(
        &mut self,
        param_tys: &[IrType],
    ) -> (BlockId, Vec<ValueId>) {
        let id = BlockId(self.blocks.len() as u32);
        let mut params = Vec::with_capacity(param_tys.len());
        let mut vals = Vec::with_capacity(param_tys.len());
        for &ty in param_tys {
            let v = self.alloc_val(ty);
            params.push((v, ty));
            vals.push(v);
        }
        self.blocks.push(BasicBlock {
            id,
            params,
            insts: Vec::new(),
            term: Terminator::Unreachable,
        });
        (id, vals)
    }

    pub(crate) fn switch_to(&mut self, bb: BlockId) {
        self.cur_bb = bb;
        self.cur_terminated = false;
        self.emit_line();
    }

    pub(crate) fn set_exit_source(
        &mut self,
        declaration: &Span,
        body: &[Stmt],
    ) -> Result<(), String> {
        if self.mod_ctx.track_lines {
            let span = body
                .iter()
                .rev()
                .find(|s| !self.types.proof_stmt(s))
                .map_or(declaration, |stmt| &stmt.span);
            if span.line != 0 {
                self.source = Some(self.mod_ctx.origins.marker(span)?);
            }
        }
        Ok(())
    }

    pub(crate) fn emit_line(&mut self) {
        if let Some(loc) = self.source {
            self.emit(Inst::SourceLine(loc));
        }
    }

    pub(crate) fn emit(&mut self, inst: Inst) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb.0 as usize].insts.push(inst);
        }
    }

    pub(crate) fn terminate(&mut self, term: Terminator) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb.0 as usize].term = term;
            self.cur_terminated = true;
        }
    }

    pub(crate) fn set_block_term(&mut self, bb: BlockId, term: Terminator) {
        self.blocks[bb.0 as usize].term = term;
    }

    pub(crate) fn emit_const_int(&mut self, val: i64, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::ConstInt { dst, val, ty });
        dst
    }

    pub(crate) fn emit_str_ptr(&mut self, s: &str) -> ValueId {
        let str_id = self.mod_ctx.intern_string(s);
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::StrPtr { dst, str_id });
        dst
    }

    pub(crate) fn emit_slot_addr(&mut self, slot: SlotId) -> ValueId {
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::SlotAddr { dst, slot });
        dst
    }

    pub(crate) fn emit_sret_addr(&mut self) -> ValueId {
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::SRetAddr { dst });
        dst
    }

    pub(crate) fn emit_binop(
        &mut self,
        op: IrBinOp,
        lhs: ValueId,
        rhs: ValueId,
        ty: IrType,
    ) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::BinOp { dst, op, lhs, rhs });
        dst
    }

    pub(crate) fn emit_unop(&mut self, op: IrUnOp, val: ValueId, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::UnOp { dst, op, val });
        dst
    }

    pub(crate) fn emit_mask_u8(&mut self, val: ValueId) -> ValueId {
        let dst = self.alloc_val(IrType::U8);
        self.emit(Inst::MaskU8 { dst, val });
        dst
    }

    pub(crate) fn emit_load(
        &mut self,
        addr: ValueId,
        offset: i32,
        width: MemWidth,
        ty: IrType,
    ) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::Load {
            dst,
            addr,
            offset,
            width,
        });
        dst
    }

    pub(crate) fn emit_store(&mut self, addr: ValueId, offset: i32, val: ValueId, width: MemWidth) {
        self.emit(Inst::Store {
            addr,
            offset,
            val,
            width,
        });
    }

    pub(crate) fn emit_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        args: Vec<ValueId>,
        dst_ty: Option<IrType>,
        dst_len_ty: Option<IrType>,
    ) -> (Option<ValueId>, Option<ValueId>) {
        self.mod_ctx.used_intrinsics.insert(kind);
        let dst = dst_ty.map(|t| self.alloc_val(t));
        let dst_len = dst_len_ty.map(|t| self.alloc_val(t));
        self.emit(Inst::Intrinsic {
            dst,
            dst_len,
            kind,
            args,
        });
        (dst, dst_len)
    }

    pub(crate) fn add_const_offset(&mut self, base: ValueId, offset: i32) -> ValueId {
        if offset == 0 {
            base
        } else {
            let off_val = self.emit_const_int(offset as i64, IrType::I64);
            self.emit_binop(IrBinOp::Add, base, off_val, IrType::Ptr)
        }
    }

    pub(crate) fn offset_ptr_scaled(
        &mut self,
        base: ValueId,
        idx: ValueId,
        stride: i32,
    ) -> ValueId {
        let idx = if matches!(self.val_type(idx), IrType::I64 | IrType::U8 | IrType::Bool) {
            idx
        } else {
            self.emit_cast(idx, IrType::I64)
        };
        let byte_off = if stride == 1 {
            idx
        } else {
            let s = self.emit_const_int(stride as i64, IrType::I64);
            self.emit_binop(IrBinOp::Mul, idx, s, IrType::I64)
        };
        self.emit_binop(IrBinOp::Add, base, byte_off, IrType::Ptr)
    }

    pub(crate) fn reject_unit(&self, val: ValueId) -> Result<(), String> {
        if self.val_type(val) == IrType::Unit && !self.cur_terminated {
            return Err("lower: E_TYPE_MISMATCH: a `()` expression has no value".to_string());
        }
        Ok(())
    }

    pub(crate) fn ensure_bool(&mut self, val: ValueId) -> Result<ValueId, String> {
        self.reject_unit(val)?;
        Ok(if self.val_type(val) == IrType::Bool {
            val
        } else {
            let zero = self.emit_const_int(0, IrType::I64);
            self.emit_binop(IrBinOp::Ne, val, zero, IrType::Bool)
        })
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
            None => Err(format!("lower: unknown variable '{}'", name)),
        }
    }

    pub(crate) fn lower_init_at_addr(
        &mut self,
        dest_addr: ValueId,
        ty: &Type,
        value: &Expr,
    ) -> Result<(), String> {
        if self.mod_ctx.drops.needs_drop(ty) {
            if let Type::Array(_, _) = ty {
                return self.check_supported(ty);
            }
            match &value.kind {
                ExprKind::Var(name) if self.vars.contains_key(name) => {
                    let src = self.var_addr(name)?;
                    let size = self.mod_ctx.layouts.type_size(ty)?;
                    self.emit(Inst::MemCopy {
                        dst: dest_addr,
                        src,
                        size,
                    });
                    return self.consume(value);
                }
                ExprKind::FieldAccess(_, _) | ExprKind::Index(_, _) => return self.consume(value),
                ExprKind::Call { callee, .. } if callee == "slice.get" => {
                    return self.consume(value)
                }
                _ => {}
            }
        }
        match ty {
            Type::Slice(_) => {
                let (ptr, len) = self.lower_slice_expr(value)?;
                self.emit_store(dest_addr, 0, ptr, MemWidth::I64);
                self.emit_store(dest_addr, 8, len, MemWidth::I64);
                Ok(())
            }
            Type::Array(elem, len) => {
                self.check_array_value(value, ty)?;
                let esize = self.mod_ctx.layouts.type_size(elem)?;
                let provided = match &value.kind {
                    ExprKind::ArrayLit(elems) => elems.len(),
                    ExprKind::ArrayRepeat(_, count) => *count,
                    _ => *len,
                };
                if provided > *len {
                    return Err(format!(
                        "lower: E_TYPE_MISMATCH: array has {} elements, the type needs {}",
                        provided, len
                    ));
                }
                match &value.kind {
                    ExprKind::ArrayLit(elems) => {
                        for (i, el) in elems.iter().enumerate() {
                            let off = (i as i32)
                                .checked_mul(esize)
                                .ok_or_else(|| "lower: array offset overflow".to_string())?;
                            let el_addr = self.add_const_offset(dest_addr, off);
                            self.lower_init_at_addr(el_addr, elem, el)?;
                        }
                        if elems.len() < *len {
                            let start = (elems.len() as i32) * esize;
                            let rem = ((*len - elems.len()) as i32) * esize;
                            if rem > 0 {
                                let rem_addr = self.add_const_offset(dest_addr, start);
                                self.emit(Inst::MemZero {
                                    dst: rem_addr,
                                    size: rem,
                                });
                            }
                        }
                        Ok(())
                    }
                    ExprKind::ArrayRepeat(val_expr, count) => {
                        self.lower_array_repeat(dest_addr, elem, esize, val_expr, *count)
                    }
                    ExprKind::ArrayRepeatConst(_, name) => Err(format!(
                        "lower: unresolved ArrayRepeatConst length constant '{}'",
                        name
                    )),
                    ExprKind::Call { .. } if self.sret_type(value).is_some() => {
                        self.lower_user_call(value, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let total = esize
                            .checked_mul(*len as i32)
                            .ok_or_else(|| "lower: array byte size overflow".to_string())?;
                        let src_addr = self.lower_agg_addr(value)?;
                        if total > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: total,
                            });
                        }
                        Ok(())
                    }
                }
            }
            Type::Struct(sname) => {
                let layout = self
                    .mod_ctx
                    .layouts
                    .structs
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("lower: unknown struct '{}'", sname))?;
                let decl = self
                    .types
                    .struct_decl(sname)
                    .ok_or_else(|| format!("lower: unknown struct '{}'", sname))?;
                match &value.kind {
                    ExprKind::StructLit { fields, .. } => {
                        if layout.fields.is_empty() && layout.size > 0 {
                            self.emit(Inst::MemZero {
                                dst: dest_addr,
                                size: layout.size,
                            });
                            return Ok(());
                        }
                        let mut remaining = layout.field_map;
                        for (fname, fval) in fields {
                            let (offset, field_ty) = remaining.remove(fname).ok_or_else(|| {
                                format!("lower: E_TYPE_MISMATCH: unknown or repeated field '{sname}.{fname}'")
                            })?;
                            let addr = self.add_const_offset(dest_addr, offset);
                            self.lower_init_at_addr(addr, &field_ty, fval)?;
                        }
                        for (idx, (fname, foff, fty)) in layout.fields.iter().enumerate() {
                            if !remaining.contains_key(fname) {
                                continue;
                            }
                            let faddr = self.add_const_offset(dest_addr, *foff);
                            if let Some(fval) = decl.defaults.get(idx).and_then(|d| d.as_ref()) {
                                self.lower_init_at_addr(faddr, fty, fval)?;
                            } else {
                                let fsize = self.mod_ctx.layouts.type_size(fty)?;
                                if fsize > 0 {
                                    self.emit(Inst::MemZero {
                                        dst: faddr,
                                        size: fsize,
                                    });
                                }
                            }
                        }
                        Ok(())
                    }
                    ExprKind::Call { .. } if self.sret_type(value).is_some() => {
                        self.lower_user_call(value, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let src_addr = self.lower_agg_addr(value)?;
                        if layout.size > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: layout.size,
                            });
                        }
                        Ok(())
                    }
                }
            }
            Type::Enum(ename) if self.mod_ctx.layouts.is_payload_enum(ename) => {
                let elayout = self
                    .mod_ctx
                    .layouts
                    .enums
                    .get(ename)
                    .cloned()
                    .ok_or_else(|| format!("lower: unknown payload enum '{}'", ename))?;
                match &value.kind {
                    ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        payload,
                        ..
                    } => {
                        let (disc, payload_ty_opt) =
                            elayout.variants.get(variant).cloned().ok_or_else(|| {
                                format!("lower: unknown variant {}::{}", enum_name, variant)
                            })?;
                        let payload_area = elayout.total_size - elayout.payload_offset;
                        if payload_area > 0 {
                            let paddr = self.add_const_offset(dest_addr, elayout.payload_offset);
                            self.emit(Inst::MemZero {
                                dst: paddr,
                                size: payload_area,
                            });
                        }
                        let tag = self.emit_const_int(disc, IrType::I64);
                        self.emit_store(dest_addr, 0, tag, MemWidth::I64);
                        if let (Some(p_expr), Some(p_ty)) = (payload, payload_ty_opt) {
                            let paddr = self.add_const_offset(dest_addr, elayout.payload_offset);
                            self.lower_init_at_addr(paddr, &p_ty, p_expr)?;
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args, .. } if self.is_os_result_call(callee) => {
                        self.lower_os_result_call_into(dest_addr, callee, args)
                    }
                    ExprKind::Call { .. } if self.sret_type(value).is_some() => {
                        self.lower_user_call(value, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let src_addr = self.lower_agg_addr(value)?;
                        if elayout.total_size > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: elayout.total_size,
                            });
                        }
                        Ok(())
                    }
                }
            }
            _ => {
                let v = self.lower_coerced(value, ty)?;
                self.emit_store(dest_addr, 0, v, mem_width_of(ty));
                Ok(())
            }
        }
    }

    fn lower_array_repeat(
        &mut self,
        dest_addr: ValueId,
        elem: &Type,
        esize: i32,
        val_expr: &Expr,
        count: usize,
    ) -> Result<(), String> {
        if count == 0 {
            return Ok(());
        }
        let total = esize
            .checked_mul(count as i32)
            .ok_or_else(|| "lower: array repeat byte size overflow".to_string())?;
        let scalar =
            !matches!(elem, Type::Slice(_)) && !self.mod_ctx.layouts.is_aggregate_type(elem);
        if scalar && self.try_const_i64(val_expr) == Some(0) {
            if total > 0 {
                self.emit(Inst::MemZero {
                    dst: dest_addr,
                    size: total,
                });
            }
            return Ok(());
        }

        const UNROLL_LIMIT: usize = 8;

        if scalar {
            let v = self.lower_coerced(val_expr, elem)?;
            let width = mem_width_of(elem);
            if count <= UNROLL_LIMIT {
                for i in 0..count {
                    self.emit_store(dest_addr, (i as i32) * esize, v, width);
                }
            } else {
                self.emit_repeat_loop(0, count, |ctx, idx| {
                    let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, esize);
                    ctx.emit_store(el_addr, 0, v, width);
                });
            }
        } else if matches!(elem, Type::Slice(_)) {
            let (ptr, len) = self.lower_slice_expr(val_expr)?;
            if count <= UNROLL_LIMIT {
                for i in 0..count {
                    let off = (i as i32) * 16;
                    self.emit_store(dest_addr, off, ptr, MemWidth::I64);
                    self.emit_store(dest_addr, off + 8, len, MemWidth::I64);
                }
            } else {
                self.emit_repeat_loop(0, count, |ctx, idx| {
                    let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, 16);
                    ctx.emit_store(el_addr, 0, ptr, MemWidth::I64);
                    ctx.emit_store(el_addr, 8, len, MemWidth::I64);
                });
            }
        } else {
            self.lower_init_at_addr(dest_addr, elem, val_expr)?;
            if count > 1 && esize > 0 {
                if count <= UNROLL_LIMIT {
                    for i in 1..count {
                        let el_addr = self.add_const_offset(dest_addr, (i as i32) * esize);
                        self.emit(Inst::MemCopy {
                            dst: el_addr,
                            src: dest_addr,
                            size: esize,
                        });
                    }
                } else {
                    self.emit_repeat_loop(1, count, |ctx, idx| {
                        let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, esize);
                        ctx.emit(Inst::MemCopy {
                            dst: el_addr,
                            src: dest_addr,
                            size: esize,
                        });
                    });
                }
            }
        }
        Ok(())
    }

    fn emit_repeat_loop<F>(&mut self, start: usize, end: usize, mut body: F)
    where
        F: FnMut(&mut Self, ValueId),
    {
        let init_idx = self.emit_const_int(start as i64, IrType::I64);
        let (hdr_bb, hdr_params) = self.new_block_with_params(&[IrType::I64]);
        let idx_val = hdr_params[0];
        let body_bb = self.new_block();
        let exit_bb = self.new_block();

        self.terminate(Terminator::Jump {
            target: hdr_bb,
            args: vec![init_idx],
        });

        self.switch_to(hdr_bb);
        let limit = self.emit_const_int(end as i64, IrType::I64);
        let cond = self.emit_binop(IrBinOp::Lt, idx_val, limit, IrType::Bool);
        self.terminate(Terminator::Branch {
            cond,
            then_bb: body_bb,
            then_args: Vec::new(),
            else_bb: exit_bb,
            else_args: Vec::new(),
        });

        self.switch_to(body_bb);
        body(self, idx_val);
        let one = self.emit_const_int(1, IrType::I64);
        let next_idx = self.emit_binop(IrBinOp::Add, idx_val, one, IrType::I64);
        self.terminate(Terminator::Jump {
            target: hdr_bb,
            args: vec![next_idx],
        });

        self.switch_to(exit_bb);
    }

    fn sret_type(&self, call: &Expr) -> Option<Type> {
        let f = self.types.callee(call)?;
        (f.ret_ownership == Ownership::Copy && self.mod_ctx.layouts.is_aggregate_type(&f.ret_ty))
            .then(|| f.ret_ty.clone())
    }

    pub(crate) fn is_os_result_call(&self, callee: &str) -> bool {
        matches!(
            callee,
            "fs.open" | "net.tcp_listen" | "net.tcp_accept" | "net.tcp_connect"
        )
    }

    pub(crate) fn lower_os_result_call_into(
        &mut self,
        dst_addr: ValueId,
        callee: &str,
        args: &[Expr],
    ) -> Result<(), String> {
        let (kind, ir_args) = match callee {
            "fs.open" => {
                if args.len() != 3 {
                    return Err(format!("lower: fs.open expects 3 args, got {}", args.len()));
                }
                let (path_ptr, path_len) = self.lower_slice_expr(&args[0])?;
                let flags = self.lower_i64(&args[1])?;
                let mode = self.lower_i64(&args[2])?;
                (IntrinsicKind::FsOpen, vec![path_ptr, path_len, flags, mode])
            }
            "net.tcp_listen" => {
                if args.len() != 1 {
                    return Err(format!(
                        "lower: net.tcp_listen expects 1 arg, got {}",
                        args.len()
                    ));
                }
                let port = self.lower_i64(&args[0])?;
                (IntrinsicKind::NetTcpListen, vec![port])
            }
            "net.tcp_accept" => {
                if args.len() != 1 {
                    return Err(format!(
                        "lower: net.tcp_accept expects 1 arg, got {}",
                        args.len()
                    ));
                }
                let lfd = self.lower_i64(&args[0])?;
                (IntrinsicKind::NetTcpAccept, vec![lfd])
            }
            "net.tcp_connect" => {
                if args.len() != 2 {
                    return Err(format!(
                        "lower: net.tcp_connect expects 2 args, got {}",
                        args.len()
                    ));
                }
                let ip = self.lower_i64(&args[0])?;
                let port = self.lower_i64(&args[1])?;
                (IntrinsicKind::NetTcpConnect, vec![ip, port])
            }
            _ => {
                return Err(format!("lower: unexpected OS result call '{}'", callee));
            }
        };

        let (raw_fd_opt, _) = self.emit_intrinsic(kind, ir_args, Some(IrType::I64), None);
        let raw_fd = raw_fd_opt.unwrap();

        let zero = self.emit_const_int(0, IrType::I64);
        let is_ok = self.emit_binop(IrBinOp::Ge, raw_fd, zero, IrType::Bool);

        let then_bb = self.new_block();
        let else_bb = self.new_block();
        let merge_bb = self.new_block();

        self.terminate(Terminator::Branch {
            cond: is_ok,
            then_bb,
            then_args: Vec::new(),
            else_bb,
            else_args: Vec::new(),
        });

        self.switch_to(then_bb);
        let ok_tag = self.emit_const_int(0, IrType::I64);
        self.emit_store(dst_addr, 0, ok_tag, MemWidth::I64);
        self.emit_store(dst_addr, 8, raw_fd, MemWidth::I64);
        self.terminate(Terminator::Jump {
            target: merge_bb,
            args: Vec::new(),
        });

        self.switch_to(else_bb);
        let err_tag = self.emit_const_int(1, IrType::I64);
        self.emit_store(dst_addr, 0, err_tag, MemWidth::I64);
        self.emit_store(dst_addr, 8, raw_fd, MemWidth::I64);
        self.terminate(Terminator::Jump {
            target: merge_bb,
            args: Vec::new(),
        });

        self.switch_to(merge_bb);
        Ok(())
    }

    pub(crate) fn lower_indexable_base(
        &mut self,
        expr: &Expr,
        arr_ty: &Type,
    ) -> Result<ValueId, String> {
        match arr_ty {
            Type::Slice(_) => {
                let (ptr, _) = self.lower_slice_expr(expr)?;
                Ok(ptr)
            }
            _ => self.lower_agg_addr(expr),
        }
    }

    pub(crate) fn lower_agg_as(&mut self, expr: &Expr, ty: &Type) -> Result<ValueId, String> {
        if !matches!(
            expr.kind,
            ExprKind::ArrayLit(_)
                | ExprKind::ArrayRepeat(_, _)
                | ExprKind::StructLit { .. }
                | ExprKind::EnumVariant { .. }
        ) {
            self.check_array_value(expr, ty)?;
            return self.lower_agg_addr(expr);
        }
        let slot = self.alloc_slot_for_type(ty)?;
        let addr = self.emit_slot_addr(slot);
        self.lower_init_at_addr(addr, ty, expr)?;
        Ok(addr)
    }

    pub(crate) fn lower_agg_addr(&mut self, expr: &Expr) -> Result<ValueId, String> {
        match &expr.kind {
            ExprKind::Var(name) => self.var_addr(name),
            ExprKind::StructLit { name, .. } => {
                self.lower_agg_as(expr, &Type::Struct(name.clone()))
            }
            ExprKind::EnumVariant { enum_name, .. }
                if self.mod_ctx.layouts.is_payload_enum(enum_name) =>
            {
                self.lower_agg_as(expr, &Type::Enum(enum_name.clone()))
            }
            ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _) => {
                let arr_ty = self
                    .require_type(expr, "lower: cannot infer array type for aggregate literal")?;
                self.lower_agg_as(expr, &arr_ty)
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self.require_type(
                    root,
                    "lower: cannot infer base type of aggregate field access",
                )?;
                self.reject_droppable_temp(root, &root_ty)?;
                let (total_off, _) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&root_ty, &fields)?;
                let root_addr = self.lower_agg_addr(root)?;
                Ok(self.add_const_offset(root_addr, total_off))
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self.require_type(
                    arr,
                    "lower: cannot infer indexable type for aggregate index",
                )?;
                let elem_ty = match &arr_ty {
                    Type::Array(e, _) | Type::Slice(e) => (**e).clone(),
                    _ => {
                        return Err(format!(
                            "lower: cannot index non-indexable type '{}'",
                            arr_ty.display()
                        ));
                    }
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let base_ptr = self.lower_indexable_base(arr, &arr_ty)?;
                let idx_val = self.lower_i64(idx)?;
                Ok(self.offset_ptr_scaled(base_ptr, idx_val, esize))
            }
            ExprKind::Call { callee, args, .. } if self.is_os_result_call(callee) => {
                let slot = self.alloc_slot(16, 8);
                let addr = self.emit_slot_addr(slot);
                self.lower_os_result_call_into(addr, callee, args)?;
                Ok(addr)
            }
            ExprKind::Call { callee, .. } if self.is_ext_call(expr, callee) => {
                self.lower_value(expr)
            }
            ExprKind::Call { callee, args, .. } if callee == "slice.get" && args.len() == 2 => {
                let elem_ty = match self.ty_of(&args[0]) {
                    Some(Type::Slice(e)) => *e,
                    _ => return Err("lower: slice.get expects a Slice".to_string()),
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let (s_ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx_val = self.lower_i64(&args[1])?;
                Ok(self.offset_ptr_scaled(s_ptr, idx_val, esize))
            }
            ExprKind::Call { callee, .. } if self.types.extern_callee(expr).is_none() => {
                let ret_ty = self
                    .types
                    .callee(expr)
                    .map(|f| f.ret_ty.clone())
                    .ok_or_else(|| format!("lower: unknown aggregate callee '{}'", callee))?;
                let slot = self.alloc_slot_for_type(&ret_ty)?;
                let addr = self.emit_slot_addr(slot);
                self.lower_user_call(expr, Some(addr))?;
                Ok(addr)
            }
            _ => self.lower_value(expr),
        }
    }

    pub(crate) fn lower_slice_expr(&mut self, expr: &Expr) -> Result<(ValueId, ValueId), String> {
        if let Some(s) = self.resolve_str_literal(expr) {
            let ptr = self.emit_str_ptr(&s);
            let len = self.emit_const_int(s.len() as i64, IrType::I64);
            return Ok((ptr, len));
        }

        match &expr.kind {
            ExprKind::ArrayLit(elems) if elems.is_empty() => {
                let ptr = self.emit_const_int(0, IrType::Ptr);
                let len = self.emit_const_int(0, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Var(name) => {
                if let Some(b) = self.vars.get(name) {
                    self.expect_slice_type(&b.ty, expr)?;
                }
                let addr = self.var_addr(name)?;
                let ptr = self.emit_load(addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty =
                    self.require_type(root, "lower: cannot infer base type of slice field access")?;
                self.reject_droppable_temp(root, &root_ty)?;
                let (total_off, final_ty) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&root_ty, &fields)?;
                if !matches!(final_ty, Type::Slice(_)) {
                    return Err(format!(
                        "lower: expected Slice field, found '{}'",
                        final_ty.display()
                    ));
                }
                let root_addr = self.lower_agg_addr(root)?;
                let field_addr = self.add_const_offset(root_addr, total_off);
                let ptr = self.emit_load(field_addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(field_addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty =
                    self.require_type(arr, "lower: cannot infer array type for slice index")?;
                let elem_ty = self.element_type(&arr_ty)?;
                self.expect_slice_type(&elem_ty, expr)?;
                let base_ptr = self.lower_indexable_base(arr, &arr_ty)?;
                let idx_val = self.lower_i64(idx)?;
                let elem_addr = self.offset_ptr_scaled(base_ptr, idx_val, 16);
                let ptr = self.emit_load(elem_addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(elem_addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Call { .. } if self.is_projection_expr(expr) => {
                let (addr, _) = self.lower_projection_call(expr)?;
                let ptr = self.emit_load(addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => match callee.as_str() {
                "mem.slice" if args.len() == 3 => {
                    self.lower_mem_slice(type_args, &args[0], &args[1], &args[2])
                }
                "os.env" if args.len() == 1 => self.lower_os_env(&args[0]),
                "slice.from_str" if args.len() == 1 => {
                    if let Some(s) = self.resolve_str_literal(&args[0]) {
                        let ptr = self.emit_str_ptr(&s);
                        let len = self.emit_const_int(s.len() as i64, IrType::I64);
                        Ok((ptr, len))
                    } else {
                        self.lower_slice_expr(&args[0])
                    }
                }
                "slice.from_buf" if args.len() == 3 => {
                    let buf_ptr = self.lower_i64(&args[0])?;
                    let off = self.lower_i64(&args[1])?;
                    let len = self.lower_i64(&args[2])?;
                    let ptr = self.emit_binop(IrBinOp::Add, buf_ptr, off, IrType::Ptr);
                    Ok((ptr, len))
                }
                "slice.from_array" if args.len() == 3 => {
                    let arr_ty = self
                        .require_type(&args[0], "lower: slice.from_array requires array/slice")?;
                    let esize = match &arr_ty {
                        Type::Array(elem, _) | Type::Slice(elem) => {
                            self.mod_ctx.layouts.type_size(elem)?
                        }
                        _ => {
                            return Err(format!(
                                "lower: slice.from_array expects array/slice, got '{}'",
                                arr_ty.display()
                            ));
                        }
                    };
                    let base_ptr = self.lower_indexable_base(&args[0], &arr_ty)?;
                    let start = self.lower_i64(&args[1])?;
                    let len = self.lower_i64(&args[2])?;
                    let ptr = self.offset_ptr_scaled(base_ptr, start, esize);
                    Ok((ptr, len))
                }
                "slice.sub" | "slice.subslice" if args.len() == 3 => {
                    let elem = self.slice_elem_of(&args[0], callee)?;
                    let esize = self.mod_ctx.layouts.type_size(&elem)?;
                    let (s_ptr, _s_len) = self.lower_slice_expr(&args[0])?;
                    let lo = self.lower_i64(&args[1])?;
                    let hi = self.lower_i64(&args[2])?;
                    let new_len = self.emit_binop(IrBinOp::Sub, hi, lo, IrType::I64);
                    let new_ptr = self.offset_ptr_scaled(s_ptr, lo, esize);
                    Ok((new_ptr, new_len))
                }
                "slice.get" if args.len() == 2 => {
                    let elem = self.slice_elem_of(&args[0], callee)?;
                    self.expect_slice_type(&elem, expr)?;
                    let (s_ptr, _) = self.lower_slice_expr(&args[0])?;
                    let idx_val = self.lower_i64(&args[1])?;
                    let elem_addr = self.offset_ptr_scaled(s_ptr, idx_val, 16);
                    let ptr = self.emit_load(elem_addr, 0, MemWidth::I64, IrType::Ptr);
                    let len = self.emit_load(elem_addr, 8, MemWidth::I64, IrType::I64);
                    Ok((ptr, len))
                }
                "os.argv" if args.len() == 1 => {
                    let idx = self.lower_i64(&args[0])?;
                    let (ptr_opt, len_opt) = self.emit_intrinsic(
                        IntrinsicKind::OsArgv,
                        vec![idx],
                        Some(IrType::Ptr),
                        Some(IrType::I64),
                    );
                    Ok((ptr_opt.unwrap(), len_opt.unwrap()))
                }
                _ => {
                    let (dst, dst_len) = self.lower_user_call(expr, None)?;
                    match (dst, dst_len) {
                        (Some(p), Some(l)) => Ok((p, l)),
                        _ => Err(format!("lower: call '{}' does not return a Slice", callee)),
                    }
                }
            },
            _ => Err(format!(
                "lower: unsupported slice expression '{}'",
                expr.to_source()
            )),
        }
    }

    pub(crate) fn lower_call_expr(
        &mut self,
        full_expr: &Expr,
        callee: &str,
        args: &[Expr],
    ) -> Result<ValueId, String> {
        if self.types.extern_callee(full_expr).is_some() {
            return self.lower_extern_call(full_expr);
        }
        if let Some(value) = self.lower_ext_call(full_expr, callee, args)? {
            return Ok(value);
        }
        match callee {
            "min" | "max" | "sat_sub" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                if args.len() == 2 =>
            {
                return self.lower_math_builtin(callee, args);
            }
            "slice.len" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_const_int(s.len() as i64, IrType::I64));
                }
                let (_, len) = self.lower_slice_expr(&args[0])?;
                return Ok(len);
            }
            "slice.ptr" if args.len() == 1 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                return Ok(ptr);
            }
            "slice.load_u8" if args.len() == 2 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 1);
                return Ok(self.emit_load(addr, 0, MemWidth::U8, IrType::U8));
            }
            "slice.load_i64" if args.len() == 2 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 8);
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "slice.get" if args.len() == 2 => {
                let elem_ty = self.slice_elem_of(&args[0], callee)?;
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, esize);
                return Ok(self.load_element(addr, &elem_ty));
            }
            "slice.store_u8" if args.len() == 3 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let val = self.lower_i64(&args[2])?;
                let masked = self.emit_mask_u8(val);
                let addr = self.offset_ptr_scaled(ptr, idx, 1);
                self.emit_store(addr, 0, masked, MemWidth::U8);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "slice.store_i64" if args.len() == 3 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let val = self.lower_i64(&args[2])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 8);
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "slice.set" if args.len() == 3 => {
                let elem_ty = self.slice_elem_of(&args[0], callee)?;
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, esize);
                if self.mod_ctx.drops.needs_drop(&elem_ty) {
                    self.check_supported(&Type::Slice(Box::new(elem_ty.clone())))?;
                }
                self.lower_init_at_addr(addr, &elem_ty, &args[2])?;
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "slice.from_str" | "slice.from_buf" | "slice.from_array" | "slice.sub"
            | "slice.subslice" => {
                let (ptr, _) = self.lower_slice_expr(full_expr)?;
                return Ok(ptr);
            }
            "str.ptr" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_str_ptr(&s));
                }
                if matches!(self.ty_of(&args[0]), Some(Type::Slice(_))) {
                    let (ptr, _) = self.lower_slice_expr(&args[0])?;
                    return Ok(ptr);
                }
                return self.lower_i64(&args[0]);
            }
            "str.len" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_const_int(s.len() as i64, IrType::I64));
                }
                if matches!(self.ty_of(&args[0]), Some(Type::Slice(_))) {
                    let (_, len) = self.lower_slice_expr(&args[0])?;
                    return Ok(len);
                }
                return Err(
                    "lower: str.len expects a string literal, const string, or slice".to_string(),
                );
            }
            "mem.alloc" if args.len() == 1 => {
                let size = self.lower_i64(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::MemAlloc,
                    vec![size],
                    Some(IrType::Ptr),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "mem.realloc" if args.len() == 3 => {
                let ptr = self.lower_i64(&args[0])?;
                let old = self.lower_i64(&args[1])?;
                let new = self.lower_i64(&args[2])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::MemRealloc,
                    vec![ptr, old, new],
                    Some(IrType::Ptr),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "mem.free" if args.len() == 2 => {
                let ptr = self.lower_i64(&args[0])?;
                let size = self.lower_i64(&args[1])?;
                self.emit_intrinsic(IntrinsicKind::MemFree, vec![ptr, size], None, None);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "mem.load_u8" if args.len() == 2 => {
                let base = self.lower_i64(&args[0])?;
                let off = self.lower_i64(&args[1])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                return Ok(self.emit_load(addr, 0, MemWidth::U8, IrType::U8));
            }
            "mem.load_i64" | "mem.load_u64" if args.len() == 2 => {
                let base = self.lower_i64(&args[0])?;
                let off = self.lower_i64(&args[1])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "mem.store_u8" if args.len() == 3 => {
                let base = self.lower_i64(&args[0])?;
                let off = self.lower_i64(&args[1])?;
                let val = self.lower_i64(&args[2])?;
                let masked = self.emit_mask_u8(val);
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                self.emit_store(addr, 0, masked, MemWidth::U8);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "mem.store_i64" | "mem.store_u64" if args.len() == 3 => {
                let base = self.lower_i64(&args[0])?;
                let off = self.lower_i64(&args[1])?;
                let val = self.lower_i64(&args[2])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "io.write_str" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_str" if args.len() == 2 => {
                let ptr = self.lower_i64(&args[0])?;
                let len = self.lower_i64(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_slice" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_slice" if args.len() == 2 => {
                let fd_is_stdout = self.try_const_i64(&args[0]) == Some(1);
                if fd_is_stdout {
                    let (ptr, len) = self.lower_slice_expr(&args[1])?;
                    let (dst, _) = self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![ptr, len],
                        Some(IrType::I64),
                        None,
                    );
                    return Ok(dst.unwrap());
                }
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 1 => {
                let val = self.lower_i64(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::IoWrite, vec![val], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 2 => {
                let ptr = self.lower_i64(&args[0])?;
                let len = self.lower_i64(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 3 => {
                let fd_is_stdout = self.try_const_i64(&args[0]) == Some(1);
                if fd_is_stdout {
                    let ptr = self.lower_i64(&args[1])?;
                    let len = self.lower_i64(&args[2])?;
                    let (dst, _) = self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![ptr, len],
                        Some(IrType::I64),
                        None,
                    );
                    return Ok(dst.unwrap());
                }
                let fd = self.lower_i64(&args[0])?;
                let ptr = self.lower_i64(&args[1])?;
                let len = self.lower_i64(&args[2])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fmt.float_byte" if args.len() == 2 => {
                return self.lower_float_byte(&args[0], &args[1]);
            }
            "io.print_i64" | "io.print" | "io.println" if args.len() == 1 => {
                let newline = callee == "io.println";
                if callee != "io.print_i64" && self.is_string_or_slice_expr(&args[0]) {
                    let (ptr, len) = self.lower_slice_expr(&args[0])?;
                    let kind = if newline {
                        IntrinsicKind::IoPrintln
                    } else {
                        IntrinsicKind::IoWriteStr
                    };
                    let (dst, _) =
                        self.emit_intrinsic(kind, vec![ptr, len], Some(IrType::I64), None);
                    return Ok(dst.unwrap());
                }
                let value = self.lower_scalar_expr(&args[0])?;
                if callee != "io.print_i64" && self.val_type(value).is_float() {
                    return Ok(self.print_float(value, newline));
                }
                let val = self.printable_integer(value)?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoPrintI64,
                    vec![val],
                    Some(IrType::I64),
                    None,
                );
                if newline {
                    let nl = self.emit_str_ptr("\n");
                    let one = self.emit_const_int(1, IrType::I64);
                    self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![nl, one],
                        Some(IrType::I64),
                        None,
                    );
                }
                return Ok(dst.unwrap());
            }
            "io.println" if args.is_empty() => {
                let ptr = self.emit_str_ptr("");
                let len = self.emit_const_int(0, IrType::I64);
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoPrintln,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "clock.now_ns" if args.is_empty() => {
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::ClockNowNs,
                    Vec::new(),
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "os.argc" if args.is_empty() => {
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::OsArgc, Vec::new(), Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "os.argv" if args.len() == 1 => {
                let idx = self.lower_i64(&args[0])?;
                let (ptr, _) = self.emit_intrinsic(
                    IntrinsicKind::OsArgv,
                    vec![idx],
                    Some(IrType::Ptr),
                    Some(IrType::I64),
                );
                return Ok(ptr.unwrap());
            }
            "os.exec_sh" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::OsExecSh,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.open" | "net.tcp_listen" | "net.tcp_accept" | "net.tcp_connect" => {
                let slot = self.alloc_slot(16, 8);
                let addr = self.emit_slot_addr(slot);
                self.lower_os_result_call_into(addr, callee, args)?;
                return Ok(addr);
            }
            "fs.read" if args.len() == 2 => {
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsRead,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.write" if args.len() == 2 => {
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.close" if args.len() == 1 => {
                let fd = self.lower_i64(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::FsClose, vec![fd], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "net.send" if args.len() == 2 => {
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::NetSend,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "net.recv" if args.len() == 2 => {
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::NetRecv,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "net.close" if args.len() == 1 => {
                let fd = self.lower_i64(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::NetClose, vec![fd], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "hw.out" if args.len() == 2 => {
                let port = self.lower_i64(&args[0])?;
                let val = self.lower_i64(&args[1])?;
                self.emit_intrinsic(IntrinsicKind::HwOut, vec![port, val], None, None);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "hw.in" if args.len() == 1 => {
                let port = self.lower_i64(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::HwIn, vec![port], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "hw.mmio_read64" if args.len() == 1 => {
                let addr = self.lower_i64(&args[0])?;
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "hw.mmio_write64" if args.len() == 2 => {
                let addr = self.lower_i64(&args[0])?;
                let val = self.lower_i64(&args[1])?;
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "hw.rdtsc" if args.is_empty() => {
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::ClockNowNs,
                    Vec::new(),
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            _ => {}
        }

        if let Some(ret_ty) = self.sret_type(full_expr) {
            let slot = self.alloc_slot_for_type(&ret_ty)?;
            let addr = self.emit_slot_addr(slot);
            self.lower_user_call(full_expr, Some(addr))?;
            Ok(addr)
        } else {
            let (dst, _) = self.lower_user_call(full_expr, None)?;
            match dst {
                Some(v) => Ok(v),
                None => Ok(self.emit_const_int(0, IrType::Unit)),
            }
        }
    }

    fn is_string_or_slice_expr(&self, expr: &Expr) -> bool {
        self.resolve_str_literal(expr).is_some() || matches!(self.ty_of(expr), Some(Type::Slice(_)))
    }
}
