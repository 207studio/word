use std::collections::{BTreeMap, BTreeSet, VecDeque};
use word_ast::ast::*;

/// Statistics returned by [`eliminate_dead_code`].
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DceStats {
    pub contract_only: BTreeSet<String>,
    pub functions_before: usize,
    pub functions_after: usize,
    pub functions_removed: usize,
    pub structs_before: usize,
    pub structs_after: usize,
    pub structs_removed: usize,
    pub enums_before: usize,
    pub enums_after: usize,
    pub enums_removed: usize,
    pub consts_before: usize,
    pub consts_after: usize,
    pub consts_removed: usize,
    pub resources_before: usize,
    pub resources_after: usize,
    pub resources_removed: usize,
    pub type_aliases_before: usize,
    pub type_aliases_after: usize,
    pub type_aliases_removed: usize,
    pub drops_before: usize,
    pub drops_after: usize,
    pub drops_removed: usize,
    pub extern_fns_before: usize,
    pub extern_fns_after: usize,
    pub extern_fns_removed: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum WorkItem {
    Fn(String),
    Struct(String),
    Enum(String),
    Const(String),
    Resource(String),
    TypeAlias(String),
    Drop(String),
    Iface(String),
    Impl(usize),
}

pub(crate) struct Live {
    fns: BTreeSet<String>,
    contract_only: BTreeSet<String>,
    structs: BTreeSet<String>,
    enums: BTreeSet<String>,
    consts: BTreeSet<String>,
    resources: BTreeSet<String>,
    aliases: BTreeSet<String>,
    externs: BTreeSet<String>,
    ifaces: BTreeSet<String>,
    iface_impls: BTreeSet<usize>,
}

/// Performs deterministic BFS link-time dead code elimination on `prog` starting from `roots`
/// (e.g. `&["main"]`) plus every exported `extern "C"` function.
///
/// Removes all functions, structs, enums, consts, resources, type aliases, drop declarations and
/// extern declarations unreachable from those roots while preserving the original deterministic
/// declaration order of all surviving items. A drop declaration survives with its type.
pub fn eliminate_dead_code(prog: &mut Program, roots: &[&str]) -> DceStats {
    let functions_before = prog.functions.len();
    let structs_before = prog.structs.len();
    let enums_before = prog.enums.len();
    let consts_before = prog.consts.len();
    let resources_before = prog.resources.len();
    let type_aliases_before = prog.type_aliases.len();
    let drops_before = prog.drops.len();
    let extern_fns_before = prog.extern_fns.len();

    let exported: Vec<String> = prog
        .functions
        .iter()
        .filter(|f| f.is_extern_c)
        .map(|f| f.name.clone())
        .collect();
    let mut all_roots = roots.to_vec();
    all_roots.extend(exported.iter().map(String::as_str));
    let live = reachable(prog, &all_roots);
    retain_live(prog, &live);

    let functions_after = prog.functions.len() - live.contract_only.len();
    let structs_after = prog.structs.len();
    let enums_after = prog.enums.len();
    let consts_after = prog.consts.len();
    let resources_after = prog.resources.len();
    let type_aliases_after = prog.type_aliases.len();
    let drops_after = prog.drops.len();
    let extern_fns_after = prog.extern_fns.len();

    DceStats {
        contract_only: live.contract_only,
        functions_before,
        functions_after,
        functions_removed: functions_before - functions_after,
        structs_before,
        structs_after,
        structs_removed: structs_before - structs_after,
        enums_before,
        enums_after,
        enums_removed: enums_before - enums_after,
        consts_before,
        consts_after,
        consts_removed: consts_before - consts_after,
        resources_before,
        resources_after,
        resources_removed: resources_before - resources_after,
        type_aliases_before,
        type_aliases_after,
        type_aliases_removed: type_aliases_before - type_aliases_after,
        drops_before,
        drops_after,
        drops_removed: drops_before - drops_after,
        extern_fns_before,
        extern_fns_after,
        extern_fns_removed: extern_fns_before - extern_fns_after,
    }
}

pub(crate) fn retain_live(prog: &mut Program, live: &Live) {
    prog.functions.retain(|f| live.fns.contains(&f.name));
    prog.dispatch_tables
        .retain(|name, _| live.fns.contains(name));
    prog.structs.retain(|s| live.structs.contains(&s.name));
    prog.enums.retain(|e| live.enums.contains(&e.name));
    prog.consts.retain(|c| live.consts.contains(&c.name));
    prog.resources.retain(|r| live.resources.contains(&r.name));
    prog.type_aliases
        .retain(|ta| live.aliases.contains(&ta.name));
    prog.ifaces.retain(|i| live.ifaces.contains(&i.name));
    let mut index = 0;
    prog.iface_impls.retain(|_| {
        let keep = live.iface_impls.contains(&index);
        index += 1;
        keep
    });
    prog.drops
        .retain(|d| live.structs.contains(&d.type_name) || live.enums.contains(&d.type_name));
    prog.extern_fns.retain(|f| live.externs.contains(&f.name));
}

pub(crate) fn reachable(prog: &Program, roots: &[&str]) -> Live {
    let mut fn_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, f) in prog.functions.iter().enumerate() {
        fn_index.entry(f.name.clone()).or_default().push(i);
    }
    let mut struct_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, s) in prog.structs.iter().enumerate() {
        struct_index.entry(s.name.clone()).or_default().push(i);
    }
    let mut enum_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, e) in prog.enums.iter().enumerate() {
        enum_index.entry(e.name.clone()).or_default().push(i);
    }
    let mut const_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, c) in prog.consts.iter().enumerate() {
        const_index.entry(c.name.clone()).or_default().push(i);
    }
    let mut resource_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, r) in prog.resources.iter().enumerate() {
        resource_index.entry(r.name.clone()).or_default().push(i);
    }
    let mut alias_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, ta) in prog.type_aliases.iter().enumerate() {
        alias_index.entry(ta.name.clone()).or_default().push(i);
    }

    let mut drop_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, d) in prog.drops.iter().enumerate() {
        drop_index.entry(d.type_name.clone()).or_default().push(i);
    }
    let mut iface_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, iface) in prog.ifaces.iter().enumerate() {
        iface_index.entry(iface.name.clone()).or_default().push(i);
    }
    let mut iface_impl_index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut method_impls: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, imp) in prog.iface_impls.iter().enumerate() {
        for (_, method) in &imp.method_fns {
            method_impls.entry(method).or_default().push(i);
        }
        iface_impl_index
            .entry(imp.iface_name.clone())
            .or_default()
            .push(i);
        let short = imp
            .iface_name
            .rsplit("::")
            .next()
            .unwrap_or(&imp.iface_name);
        let short = short.rsplit_once("__").map_or(short, |(_, t)| t);
        if short != imp.iface_name {
            iface_impl_index
                .entry(short.to_string())
                .or_default()
                .push(i);
        }
    }
    let extern_names: BTreeSet<String> = prog.extern_fns.iter().map(|f| f.name.clone()).collect();

    let mut method_by_name: BTreeMap<String, Vec<(String, String, bool)>> = BTreeMap::new();
    for f in &prog.functions {
        if let Some(ref mname) = f.method_name {
            method_by_name.entry(mname.clone()).or_default().push((
                f.crate_name.clone(),
                f.name.clone(),
                f.is_pub,
            ));
        }
    }

    let mut state = DceState {
        dispatch_tables: &prog.dispatch_tables,
        drop_index: &drop_index,
        extern_names: &extern_names,
        method_by_name: &method_by_name,
        current_crate: String::new(),
        live_externs: BTreeSet::new(),
        fn_index: &fn_index,
        struct_index: &struct_index,
        enum_index: &enum_index,
        const_index: &const_index,
        resource_index: &resource_index,
        alias_index: &alias_index,
        live_fns: BTreeSet::new(),
        live_structs: BTreeSet::new(),
        live_enums: BTreeSet::new(),
        live_consts: BTreeSet::new(),
        live_resources: BTreeSet::new(),
        live_aliases: BTreeSet::new(),
        live_ifaces: BTreeSet::new(),
        queue: VecDeque::new(),
    };

    for &root in roots {
        state.mark_fn(root);
        if struct_index.contains_key(root) {
            state.mark_struct(root);
        }
        if enum_index.contains_key(root) {
            state.mark_enum(root);
        }
        if const_index.contains_key(root) {
            state.mark_const(root);
        }
        if resource_index.contains_key(root) {
            state.mark_resource(root);
        }
        if alias_index.contains_key(root) {
            state.mark_alias(root);
        }
        if iface_index.contains_key(root) {
            state.mark_iface(root);
        }
    }

    let mut seen_impls = BTreeSet::new();
    let mut declarations = BTreeSet::new();
    let mut contracts = VecDeque::new();
    let mut contract_only = BTreeSet::new();
    let mut checking_contracts = false;
    while let Some(item) = state.queue.pop_front().or_else(|| {
        checking_contracts = true;
        contracts.pop_front()
    }) {
        match item {
            WorkItem::Fn(name) => {
                if checking_contracts && fn_index.contains_key(&name) {
                    contract_only.insert(name.clone());
                }
                if let Some(owners) = method_impls.get(name.as_str()) {
                    contracts.extend(owners.iter().copied().map(WorkItem::Impl));
                }
                state.visit_fn_item(prog, name);
            }
            WorkItem::Struct(name) => {
                if let Some(indices) = struct_index.get(&name) {
                    let empty = BTreeSet::new();
                    for &idx in indices {
                        let s = &prog.structs[idx];
                        state.current_crate = s.crate_name.clone();
                        let mut fields = BTreeSet::new();
                        for (i, (name, fty)) in s.fields.iter().enumerate() {
                            state.visit_type(fty);
                            if let Some(Some(range)) = s.field_ranges.get(i) {
                                state.visit_refinement(range, &fields, Some(name));
                            }
                            fields.insert(name.clone());
                        }
                        for m in &s.models {
                            state.visit_type(&m.ty);
                            state.visit_expr(&m.expr, &fields);
                            fields.insert(m.name.clone());
                        }
                        for inv in &s.invariants {
                            state.visit_expr(inv, &fields);
                        }
                        for expr in s.defaults.iter().flatten() {
                            state.visit_expr(expr, &empty);
                        }
                    }
                }
            }
            WorkItem::Const(name) => {
                if let Some(indices) = const_index.get(&name) {
                    let empty = BTreeSet::new();
                    for &idx in indices {
                        let c = &prog.consts[idx];
                        state.current_crate = c.crate_name.clone();
                        state.visit_type(&c.ty);
                        state.visit_expr(&c.value, &empty);
                    }
                }
            }
            WorkItem::TypeAlias(name) => {
                if let Some(indices) = alias_index.get(&name) {
                    let locals = BTreeSet::new();
                    for &idx in indices {
                        let ta = &prog.type_aliases[idx];
                        state.current_crate = ta.crate_name.clone();
                        state.visit_type(&ta.base);
                        if let Some(r) = &ta.refinement {
                            state.visit_refinement(r, &locals, None);
                        }
                    }
                }
            }
            WorkItem::Enum(name) => {
                if let Some(indices) = enum_index.get(&name) {
                    for &idx in indices {
                        let e = &prog.enums[idx];
                        state.current_crate = e.crate_name.clone();
                        for v in &e.variants {
                            if let Some(pty) = &v.payload {
                                state.visit_type(pty);
                            }
                        }
                    }
                }
            }
            WorkItem::Resource(_) => {}
            WorkItem::Drop(name) => {
                if let Some(indices) = drop_index.get(&name) {
                    for &idx in indices {
                        let d = &prog.drops[idx];
                        state.current_crate = d.crate_name.clone();
                        let mut locals = BTreeSet::from([d.self_name.clone()]);
                        state.visit_stmts(&d.body, &mut locals);
                    }
                }
            }
            WorkItem::Iface(name) => {
                if declarations.insert(name.clone()) {
                    state.visit_iface_decl(prog, &name, &iface_index);
                }
                let short = name.rsplit("::").next().unwrap_or(&name);
                let short = short.rsplit_once("__").map_or(short, |(_, t)| t);
                for key in [name.as_str(), short] {
                    if let Some(indices) = iface_impl_index.get(key) {
                        state
                            .queue
                            .extend(indices.iter().copied().map(WorkItem::Impl));
                    }
                }
            }
            WorkItem::Impl(idx) => {
                if !seen_impls.insert(idx) {
                    continue;
                }
                let imp = &prog.iface_impls[idx];
                if declarations.insert(imp.iface_name.clone()) {
                    state.visit_iface_decl(prog, &imp.iface_name, &iface_index);
                }
                state.visit_impl(imp);
            }
        }
    }

    Live {
        fns: state.live_fns,
        contract_only,
        structs: state.live_structs,
        enums: state.live_enums,
        consts: state.live_consts,
        resources: state.live_resources,
        aliases: state.live_aliases,
        externs: state.live_externs,
        ifaces: declarations,
        iface_impls: seen_impls,
    }
}

struct DceState<'a> {
    dispatch_tables: &'a BTreeMap<String, Vec<String>>,
    fn_index: &'a BTreeMap<String, Vec<usize>>,
    struct_index: &'a BTreeMap<String, Vec<usize>>,
    enum_index: &'a BTreeMap<String, Vec<usize>>,
    const_index: &'a BTreeMap<String, Vec<usize>>,
    resource_index: &'a BTreeMap<String, Vec<usize>>,
    alias_index: &'a BTreeMap<String, Vec<usize>>,
    drop_index: &'a BTreeMap<String, Vec<usize>>,
    extern_names: &'a BTreeSet<String>,
    method_by_name: &'a BTreeMap<String, Vec<(String, String, bool)>>,
    current_crate: String,
    live_externs: BTreeSet<String>,
    live_fns: BTreeSet<String>,
    live_structs: BTreeSet<String>,
    live_enums: BTreeSet<String>,
    live_consts: BTreeSet<String>,
    live_resources: BTreeSet<String>,
    live_aliases: BTreeSet<String>,
    live_ifaces: BTreeSet<String>,
    queue: VecDeque<WorkItem>,
}

impl<'a> DceState<'a> {
    fn mark_iface(&mut self, name: &str) {
        if self.live_ifaces.insert(name.to_string()) {
            self.queue.push_back(WorkItem::Iface(name.to_string()));
        }
        let mangled = name.replace("::", "__");
        if mangled != name && self.live_ifaces.insert(mangled.clone()) {
            self.queue.push_back(WorkItem::Iface(mangled));
        }
    }

    fn mark_fn(&mut self, name: &str) {
        let is_fn = self.fn_index.contains_key(name) && self.live_fns.insert(name.to_string());
        let is_extern =
            self.extern_names.contains(name) && self.live_externs.insert(name.to_string());
        if is_fn || is_extern {
            self.queue.push_back(WorkItem::Fn(name.to_string()));
        }
    }

    fn mark_drop(&mut self, name: &str) {
        if self.drop_index.contains_key(name) {
            self.queue.push_back(WorkItem::Drop(name.to_string()));
        }
    }

    fn mark_struct(&mut self, name: &str) {
        if self.struct_index.contains_key(name) && self.live_structs.insert(name.to_string()) {
            self.queue.push_back(WorkItem::Struct(name.to_string()));
            self.mark_drop(name);
        }
        if self.alias_index.contains_key(name) {
            self.mark_alias(name);
        }
    }

    fn mark_enum(&mut self, name: &str) {
        if self.enum_index.contains_key(name) && self.live_enums.insert(name.to_string()) {
            self.queue.push_back(WorkItem::Enum(name.to_string()));
            self.mark_drop(name);
        }
    }

    fn mark_const(&mut self, name: &str) {
        if self.const_index.contains_key(name) && self.live_consts.insert(name.to_string()) {
            self.queue.push_back(WorkItem::Const(name.to_string()));
        }
    }

    fn mark_resource(&mut self, name: &str) {
        if self.resource_index.contains_key(name) && self.live_resources.insert(name.to_string()) {
            self.queue.push_back(WorkItem::Resource(name.to_string()));
        }
    }

    fn mark_alias(&mut self, name: &str) {
        if self.alias_index.contains_key(name) && self.live_aliases.insert(name.to_string()) {
            self.queue.push_back(WorkItem::TypeAlias(name.to_string()));
        }
    }

    fn visit_type(&mut self, ty: &Type) {
        match ty {
            Type::I64
            | Type::U8
            | Type::I8
            | Type::I16
            | Type::I32
            | Type::U16
            | Type::U32
            | Type::U64
            | Type::Usize
            | Type::F32
            | Type::F64
            | Type::Bool
            | Type::Unit
            | Type::TypeParam(_)
            | Type::Infer => {}
            Type::Generic { name, args } => {
                self.mark_struct(name);
                self.mark_enum(name);
                for a in args {
                    self.visit_type(a);
                }
            }
            Type::Array(elem, _) | Type::Slice(elem) => self.visit_type(elem),
            Type::NamedArray(elem, const_name) => {
                self.visit_type(elem);
                self.mark_const(const_name);
            }
            Type::Struct(name) => self.mark_struct(name),
            Type::Enum(name) => self.mark_enum(name),
            Type::Resource { name, .. } => self.mark_resource(name),
        }
    }

    fn visit_stmts(&mut self, stmts: &[Stmt], locals: &mut BTreeSet<String>) {
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update,
                } => {
                    self.visit_type(ty);
                    self.visit_expr(value, locals);
                    if !update {
                        locals.insert(name.clone());
                    }
                }
                StmtKind::Let {
                    name,
                    ty,
                    refinement,
                    value,
                    ..
                } => {
                    self.visit_type(ty);
                    self.visit_expr(value, locals);
                    if let Some(r) = refinement {
                        self.visit_refinement(r, locals, Some(name));
                    }
                    locals.insert(name.clone());
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.visit_type(ty);
                    self.visit_expr(scrutinee, locals);
                    for arm in arms {
                        if let Some(pat) = &arm.pattern {
                            self.visit_expr(pat, locals);
                        }
                        let mut arm_locals = locals.clone();
                        if let Some(bind) = &arm.binding {
                            arm_locals.insert(bind.clone());
                        }
                        self.visit_stmts(&arm.body, &mut arm_locals);
                    }
                    if let Some(r) = refinement {
                        self.visit_refinement(r, locals, Some(name));
                    }
                    locals.insert(name.clone());
                }
                StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                    self.visit_expr(value, locals);
                }
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.visit_expr(index, locals);
                    self.visit_expr(value, locals);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.visit_expr(cond, locals);
                    let mut then_locals = locals.clone();
                    self.visit_stmts(then_body, &mut then_locals);
                    let mut else_locals = locals.clone();
                    self.visit_stmts(else_body, &mut else_locals);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.visit_expr(scrutinee, locals);
                    for arm in arms {
                        if let Some(pat) = &arm.pattern {
                            self.visit_expr(pat, locals);
                        }
                        let mut arm_locals = locals.clone();
                        if let Some(bind) = &arm.binding {
                            arm_locals.insert(bind.clone());
                        }
                        self.visit_stmts(&arm.body, &mut arm_locals);
                    }
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    for inv in invariants {
                        self.visit_expr(inv, locals);
                    }
                    if let Some(dec) = decreases {
                        self.visit_expr(dec, locals);
                    }
                    let mut test_locals = locals.clone();
                    self.visit_stmts(test_prefix, &mut test_locals);
                    self.visit_expr(cond, &test_locals);
                    let mut body_locals = locals.clone();
                    self.visit_stmts(body, &mut body_locals);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.visit_expr(e, locals);
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
    }

    fn visit_refinement(&mut self, expr: &Expr, locals: &BTreeSet<String>, subject: Option<&str>) {
        let mut predicate = locals.clone();
        predicate.insert("v".into());
        if let Some(name) = subject {
            predicate.insert(name.into());
        }
        let mut pending = vec![expr];
        while let Some(term) = pending.pop() {
            if term.range_spec().is_some() {
                self.visit_expr(term, locals);
            } else if let ExprKind::BinOp(BinOp::And, left, right) = &term.kind {
                pending.push(right);
                pending.push(left);
            } else {
                self.visit_expr(term, &predicate);
            }
        }
    }

    fn visit_expr(&mut self, expr: &Expr, locals: &BTreeSet<String>) {
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit => {}
            ExprKind::Var(name) => {
                if !locals.contains(name) {
                    self.mark_const(name);
                    self.mark_fn(name);
                }
            }
            ExprKind::BinOp(_, l, r) => {
                self.visit_expr(l, locals);
                self.visit_expr(r, locals);
            }
            ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => self.visit_expr(x, locals),
            ExprKind::Cast(x, ty) => {
                self.visit_type(ty);
                self.visit_expr(x, locals);
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                for t in type_args {
                    self.visit_type(t);
                }
                if callee == word_ast::ast::INVOKE_METHOD {
                    for name in self.dispatch_tables.keys() {
                        self.mark_fn(name);
                    }
                } else if let Some(rest) = callee.strip_prefix("__iface::") {
                    if let Some((iname, _)) = rest.rsplit_once("::") {
                        self.mark_iface(iname);
                    }
                } else if !locals.contains(callee)
                    && (self.fn_index.contains_key(callee) || self.extern_names.contains(callee))
                {
                    self.mark_fn(callee);
                }
                if callee == "thread.spawn" {
                    if let Some(ExprKind::Var(spawned)) = args.first().map(|a| &a.kind) {
                        if !locals.contains(spawned) {
                            self.mark_fn(spawned);
                        }
                    }
                }
                for a in args {
                    self.visit_expr(a, locals);
                }
            }
            ExprKind::ArrayLit(elems) => {
                for e in elems {
                    self.visit_expr(e, locals);
                }
            }
            ExprKind::ArrayRepeat(val, _) => self.visit_expr(val, locals),
            ExprKind::ArrayRepeatConst(val, const_name) => {
                self.visit_expr(val, locals);
                self.mark_const(const_name);
            }
            ExprKind::Index(arr, idx) => {
                self.visit_expr(arr, locals);
                self.visit_expr(idx, locals);
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                for t in type_args {
                    self.visit_type(t);
                }
                self.mark_struct(name);
                for (_, v) in fields {
                    self.visit_expr(v, locals);
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                payload,
                type_args,
                ..
            } => {
                for t in type_args {
                    self.visit_type(t);
                }
                self.mark_enum(enum_name);
                if let Some(p) = payload {
                    self.visit_expr(p, locals);
                }
            }
            ExprKind::NewResource { name, .. } => {
                self.mark_resource(name);
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                self.visit_expr(receiver, locals);
                for t in type_args {
                    self.visit_type(t);
                }
                for a in args {
                    self.visit_expr(a, locals);
                }
                if let Some(cands) = self.method_by_name.get(method) {
                    let cur = self.current_crate.clone();
                    let to_mark: Vec<String> = cands
                        .iter()
                        .filter(|(fcrate, _, is_pub)| *is_pub || cur.is_empty() || fcrate == &cur)
                        .map(|(_, fname, _)| fname.clone())
                        .collect();
                    for fname in to_mark {
                        self.mark_fn(&fname);
                    }
                }
            }
            ExprKind::Quantifier {
                lower,
                upper,
                binder,
                body,
                ..
            } => {
                self.visit_expr(lower, locals);
                self.visit_expr(upper, locals);
                let mut inner = locals.clone();
                inner.insert(binder.clone());
                self.visit_expr(body, &inner);
            }
            ExprKind::Closure(c) => {
                let mut inner = locals.clone();
                for p in &c.params {
                    if let Some(ty) = &p.ty {
                        self.visit_type(ty);
                    }
                    inner.insert(p.name.clone());
                }
                if let Some(result) = &c.result_hint {
                    self.visit_type(&result.ty);
                }
                match &c.body {
                    ClosureBody::Expr(e) => self.visit_expr(e, &inner),
                    ClosureBody::Block(body) => self.visit_stmts(body, &mut inner),
                }
            }
            ExprKind::Try(x) => self.visit_expr(x, locals),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.visit_expr(cond, locals);
                let mut l1 = locals.clone();
                self.visit_stmts(then_body, &mut l1);
                let mut l2 = locals.clone();
                self.visit_stmts(else_body, &mut l2);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.visit_expr(scrutinee, locals);
                for arm in arms {
                    let mut l = locals.clone();
                    if let Some(p) = &arm.pattern {
                        self.visit_expr(p, locals);
                    }
                    if let Some(b) = &arm.binding {
                        l.insert(b.clone());
                    }
                    self.visit_stmts(&arm.body, &mut l);
                }
            }
        }
    }

    fn visit_fn_item(&mut self, prog: &Program, name: String) {
        let fn_index = self.fn_index;
        for f in prog.extern_fns.iter().filter(|f| f.name == name) {
            self.current_crate = f.crate_name.clone();
            let mut locals = BTreeSet::new();
            for p in &f.params {
                self.visit_type(&p.ty);
                locals.insert(p.name.clone());
                if let Some(r) = &p.refinement {
                    self.visit_refinement(r, &locals, None);
                }
            }
            self.visit_type(&f.ret_ty);
            for req in &f.requires {
                self.visit_expr(req, &locals);
            }
            locals.insert("ret".into());
            for ens in &f.ensures {
                self.visit_expr(ens, &locals);
            }
        }
        if let Some(indices) = fn_index.get(&name) {
            for &idx in indices {
                let f = &prog.functions[idx];
                self.current_crate = f.crate_name.clone();
                self.visit_bounds(&f.type_bounds);
                let mut locals = BTreeSet::new();
                for p in &f.params {
                    self.visit_type(&p.ty);
                    locals.insert(p.name.clone());
                    if let Some(r) = &p.refinement {
                        self.visit_refinement(r, &locals, None);
                    }
                }
                self.visit_type(&f.ret_ty);
                if let Some(r) = &f.ret_refinement {
                    self.visit_refinement(r, &locals, Some("ret"));
                }
                for req in &f.requires {
                    self.visit_expr(req, &locals);
                }
                if let Some(dec) = &f.decreases {
                    self.visit_expr(dec, &locals);
                }
                let mut ens_locals = locals.clone();
                ens_locals.insert("ret".to_string());
                for ens in &f.ensures {
                    self.visit_expr(ens, &ens_locals);
                }
                self.visit_stmts(&f.body, &mut locals);
            }
        }
    }

    fn visit_iface_decl(
        &mut self,
        prog: &Program,
        name: &str,
        iface_index: &BTreeMap<String, Vec<usize>>,
    ) {
        if let Some(indices) = iface_index.get(name) {
            for &idx in indices {
                let iface = &prog.ifaces[idx];
                self.current_crate = iface.crate_name.clone();
                for m in &iface.methods {
                    let mut locals = BTreeSet::new();
                    for p in &m.params {
                        self.visit_type(&p.ty);
                        locals.insert(p.name.clone());
                        if let Some(r) = &p.refinement {
                            self.visit_refinement(r, &locals, None);
                        }
                    }
                    self.visit_type(&m.ret_ty);
                    if let Some(r) = &m.ret_refinement {
                        self.visit_refinement(r, &locals, Some("ret"));
                    }
                    for req in &m.requires {
                        self.visit_expr(req, &locals);
                    }
                    let mut ens_locals = locals.clone();
                    ens_locals.insert("ret".to_string());
                    for ens in &m.ensures {
                        self.visit_expr(ens, &ens_locals);
                    }
                    if let Some(dec) = &m.decreases {
                        self.visit_expr(dec, &locals);
                    }
                }
            }
        }
    }

    fn visit_bounds(&mut self, bounds: &[(String, Vec<Bound>)]) {
        for (_, list) in bounds {
            for bound in list {
                match bound {
                    Bound::Interface(b) => {
                        if b.iface != "Copy" {
                            self.mark_iface(&b.iface);
                        }
                        for ty in &b.args {
                            self.visit_type(ty);
                        }
                    }
                    Bound::Callable(sig) => {
                        for input in &sig.inputs {
                            self.visit_type(&input.ty);
                        }
                        self.visit_type(&sig.result.ty);
                    }
                }
            }
        }
    }

    fn visit_impl(&mut self, imp: &IfaceImplDecl) {
        self.current_crate = imp.crate_name.clone();
        self.visit_type(&imp.target_ty);
        for arg in &imp.iface_args {
            self.visit_type(arg);
        }
        self.visit_bounds(&imp.type_bounds);
        for (_, method) in &imp.method_fns {
            self.mark_fn(method);
        }
    }
}
