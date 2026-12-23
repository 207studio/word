use std::collections::{BTreeMap, BTreeSet, VecDeque};
use word_ast::ast::*;

/// Statistics returned by [`eliminate_dead_code`].
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DceStats {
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
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum WorkItem {
    Fn(String),
    Struct(String),
    Enum(String),
    Const(String),
    Resource(String),
    TypeAlias(String),
}

/// Performs deterministic BFS link-time dead code elimination on `prog` starting from `roots`
/// (e.g. `&["main"]`).
///
/// Removes all functions, structs, enums, consts, resources, and type aliases unreachable from
/// `roots` while preserving the original deterministic declaration order of all surviving items.
pub fn eliminate_dead_code(prog: &mut Program, roots: &[&str]) -> DceStats {
    let functions_before = prog.functions.len();
    let structs_before = prog.structs.len();
    let enums_before = prog.enums.len();
    let consts_before = prog.consts.len();
    let resources_before = prog.resources.len();
    let type_aliases_before = prog.type_aliases.len();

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

    let mut state = DceState {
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
        queue: VecDeque::new(),
    };

    for &root in roots {
        if fn_index.contains_key(root) {
            state.mark_fn(root);
        }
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
    }

    while let Some(item) = state.queue.pop_front() {
        match item {
            WorkItem::Fn(name) => {
                if let Some(indices) = fn_index.get(&name) {
                    for &idx in indices {
                        let f = &prog.functions[idx];
                        let mut locals = BTreeSet::new();
                        for p in &f.params {
                            state.visit_type(&p.ty);
                            if let Some(r) = &p.refinement {
                                let mut rl = locals.clone();
                                rl.insert(p.name.clone());
                                rl.insert("v".to_string());
                                state.visit_expr(r, &rl);
                            }
                            locals.insert(p.name.clone());
                        }
                        state.visit_type(&f.ret_ty);
                        if let Some(r) = &f.ret_refinement {
                            let mut rl = locals.clone();
                            rl.insert("v".to_string());
                            rl.insert("ret".to_string());
                            state.visit_expr(r, &rl);
                        }
                        for req in &f.requires {
                            state.visit_expr(req, &locals);
                        }
                        if let Some(dec) = &f.decreases {
                            state.visit_expr(dec, &locals);
                        }
                        let mut ens_locals = locals.clone();
                        ens_locals.insert("ret".to_string());
                        for ens in &f.ensures {
                            state.visit_expr(ens, &ens_locals);
                        }
                        state.visit_stmts(&f.body, &mut locals);
                    }
                }
            }
            WorkItem::Struct(name) => {
                if let Some(indices) = struct_index.get(&name) {
                    let empty = BTreeSet::new();
                    for &idx in indices {
                        let s = &prog.structs[idx];
                        for (_, fty) in &s.fields {
                            state.visit_type(fty);
                        }
                        for def in &s.defaults {
                            if let Some(expr) = def {
                                state.visit_expr(expr, &empty);
                            }
                        }
                    }
                }
            }
            WorkItem::Const(name) => {
                if let Some(indices) = const_index.get(&name) {
                    let empty = BTreeSet::new();
                    for &idx in indices {
                        let c = &prog.consts[idx];
                        state.visit_type(&c.ty);
                        state.visit_expr(&c.value, &empty);
                    }
                }
            }
            WorkItem::TypeAlias(name) => {
                if let Some(indices) = alias_index.get(&name) {
                    let mut locals = BTreeSet::new();
                    locals.insert("v".to_string());
                    for &idx in indices {
                        let ta = &prog.type_aliases[idx];
                        state.visit_type(&ta.base);
                        if let Some(r) = &ta.refinement {
                            state.visit_expr(r, &locals);
                        }
                    }
                }
            }
            WorkItem::Enum(name) => {
                if let Some(indices) = enum_index.get(&name) {
                    for &idx in indices {
                        let e = &prog.enums[idx];
                        for v in &e.variants {
                            if let Some(pty) = &v.payload {
                                state.visit_type(pty);
                            }
                        }
                    }
                }
            }
            WorkItem::Resource(_) => {}
        }
    }

    let live_fns = state.live_fns;
    let live_structs = state.live_structs;
    let live_enums = state.live_enums;
    let live_consts = state.live_consts;
    let live_resources = state.live_resources;
    let live_aliases = state.live_aliases;

    prog.functions.retain(|f| live_fns.contains(&f.name));
    prog.structs.retain(|s| live_structs.contains(&s.name));
    prog.enums.retain(|e| live_enums.contains(&e.name));
    prog.consts.retain(|c| live_consts.contains(&c.name));
    prog.resources.retain(|r| live_resources.contains(&r.name));
    prog.type_aliases.retain(|ta| live_aliases.contains(&ta.name));

    let functions_after = prog.functions.len();
    let structs_after = prog.structs.len();
    let enums_after = prog.enums.len();
    let consts_after = prog.consts.len();
    let resources_after = prog.resources.len();
    let type_aliases_after = prog.type_aliases.len();

    DceStats {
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
    }
}

struct DceState<'a> {
    fn_index: &'a BTreeMap<String, Vec<usize>>,
    struct_index: &'a BTreeMap<String, Vec<usize>>,
    enum_index: &'a BTreeMap<String, Vec<usize>>,
    const_index: &'a BTreeMap<String, Vec<usize>>,
    resource_index: &'a BTreeMap<String, Vec<usize>>,
    alias_index: &'a BTreeMap<String, Vec<usize>>,
    live_fns: BTreeSet<String>,
    live_structs: BTreeSet<String>,
    live_enums: BTreeSet<String>,
    live_consts: BTreeSet<String>,
    live_resources: BTreeSet<String>,
    live_aliases: BTreeSet<String>,
    queue: VecDeque<WorkItem>,
}

impl<'a> DceState<'a> {
    fn mark_fn(&mut self, name: &str) {
        if self.fn_index.contains_key(name) && self.live_fns.insert(name.to_string()) {
            self.queue.push_back(WorkItem::Fn(name.to_string()));
        }
    }

    fn mark_struct(&mut self, name: &str) {
        if self.struct_index.contains_key(name) && self.live_structs.insert(name.to_string()) {
            self.queue.push_back(WorkItem::Struct(name.to_string()));
        }
        if self.alias_index.contains_key(name) {
            self.mark_alias(name);
        }
    }

    fn mark_enum(&mut self, name: &str) {
        if self.enum_index.contains_key(name) && self.live_enums.insert(name.to_string()) {
            self.queue.push_back(WorkItem::Enum(name.to_string()));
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
            Type::I64 | Type::U8 | Type::Bool | Type::Unit => {}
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
                        let mut rl = locals.clone();
                        rl.insert(name.clone());
                        rl.insert("v".to_string());
                        self.visit_expr(r, &rl);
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
                        let mut rl = locals.clone();
                        rl.insert(name.clone());
                        rl.insert("v".to_string());
                        self.visit_expr(r, &rl);
                    }
                    locals.insert(name.clone());
                }
                StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                    self.visit_expr(value, locals);
                }
                StmtKind::IndexAssign { index, value, .. } => {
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
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    self.visit_expr(cond, locals);
                    for inv in invariants {
                        self.visit_expr(inv, locals);
                    }
                    if let Some(dec) = decreases {
                        self.visit_expr(dec, locals);
                    }
                    let mut body_locals = locals.clone();
                    self.visit_stmts(body, &mut body_locals);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.visit_expr(e, locals);
                }
                StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
            }
        }
    }

    fn visit_expr(&mut self, expr: &Expr, locals: &BTreeSet<String>) {
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::Unit => {}
            ExprKind::Var(name) => {
                if !locals.contains(name) {
                    self.mark_const(name);
                }
            }
            ExprKind::BinOp(_, l, r) => {
                self.visit_expr(l, locals);
                self.visit_expr(r, locals);
            }
            ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => self.visit_expr(x, locals),
            ExprKind::Call { callee, args } => {
                if !is_builtin_callee(callee) {
                    self.mark_fn(callee);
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
            ExprKind::StructLit { name, fields } => {
                self.mark_struct(name);
                for (_, v) in fields {
                    self.visit_expr(v, locals);
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                payload,
                ..
            } => {
                self.mark_enum(enum_name);
                if let Some(p) = payload {
                    self.visit_expr(p, locals);
                }
            }
            ExprKind::NewResource { name, .. } => {
                self.mark_resource(name);
            }
        }
    }
}

fn is_builtin_callee(callee: &str) -> bool {
    word_hash::is_builtin_callee(callee)
        || callee.starts_with("io.")
        || callee.starts_with("os.")
        || callee.starts_with("mem.")
        || callee.starts_with("str.")
        || callee.starts_with("clock.")
        || callee.starts_with("hw.")
        || callee.starts_with("slice.")
        || callee.starts_with("fs.")
        || callee.starts_with("net.")
}
