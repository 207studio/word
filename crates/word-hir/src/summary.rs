use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::{
    DropInfo, Expr, ExprKind, FnDecl, Ownership, Program, Stmt, StmtKind, Type,
};

use crate::const_eval::ConstTable;
use crate::ids::{canonical_key, DefTable};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum RoReturn {
    #[default]
    None,
    Whole,
    StructFields(BTreeSet<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum RoWrite {
    #[default]
    None,
    Whole,
    StructFields(BTreeSet<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FnSummary {
    pub canonical_key: String,
    pub ret_ro: RoReturn,
    pub param_ro_writes: BTreeMap<usize, RoWrite>,
    pub frees_params: BTreeSet<usize>,
    pub explicit_frees: BTreeSet<usize>,
    pub mutates_params: BTreeSet<usize>,
    pub direct_effects: BTreeSet<String>,
    pub transitive_effects: BTreeSet<String>,
    pub in_recursive_scc: bool,
    pub scc_members: BTreeSet<String>,
}

impl FnSummary {
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        push_str(&mut out, &self.canonical_key);
        match &self.ret_ro {
            RoReturn::None => out.push(0),
            RoReturn::Whole => out.push(1),
            RoReturn::StructFields(fs) => {
                out.push(2);
                push_usize(&mut out, fs.len());
                for f in fs {
                    push_str(&mut out, f);
                }
            }
        }
        push_usize(&mut out, self.param_ro_writes.len());
        for (idx, w) in &self.param_ro_writes {
            push_usize(&mut out, *idx);
            match w {
                RoWrite::None => out.push(0),
                RoWrite::Whole => out.push(1),
                RoWrite::StructFields(fs) => {
                    out.push(2);
                    push_usize(&mut out, fs.len());
                    for f in fs {
                        push_str(&mut out, f);
                    }
                }
            }
        }
        push_usize_set(&mut out, &self.frees_params);
        push_usize_set(&mut out, &self.explicit_frees);
        push_usize_set(&mut out, &self.mutates_params);
        push_str_set(&mut out, &self.transitive_effects);
        out.push(if self.in_recursive_scc { 1 } else { 0 });
        push_str_set(&mut out, &self.scc_members);
        out
    }
}

fn push_usize(out: &mut Vec<u8>, v: usize) {
    out.extend_from_slice(&(v as u64).to_le_bytes());
}

fn push_str(out: &mut Vec<u8>, s: &str) {
    push_usize(out, s.len());
    out.extend_from_slice(s.as_bytes());
}

fn push_usize_set(out: &mut Vec<u8>, set: &BTreeSet<usize>) {
    push_usize(out, set.len());
    for v in set {
        push_usize(out, *v);
    }
}

fn push_str_set(out: &mut Vec<u8>, set: &BTreeSet<String>) {
    push_usize(out, set.len());
    for s in set {
        push_str(out, s);
    }
}

#[derive(Debug, Clone, Default)]
pub struct SummaryStore {
    pub by_key: BTreeMap<String, FnSummary>,
    pub name_to_key: BTreeMap<String, String>,
}

impl SummaryStore {
    pub fn get_for_callee(&self, caller_crate: &str, callee: &str) -> Option<&FnSummary> {
        if !callee.contains("::") && !caller_crate.is_empty() {
            let same = format!("{}::{}", caller_crate, callee);
            if let Some(s) = self.by_key.get(&same) {
                return Some(s);
            }
        }
        if let Some(k) = self.name_to_key.get(callee) {
            return self.by_key.get(k);
        }
        self.by_key.get(callee)
    }

    pub fn compute(program: &Program, _defs: &DefTable, _consts: &ConstTable) -> Self {
        let mut store = Self::default();
        let drop_info = DropInfo::new(program);
        let mut fn_by_key: HashMap<String, &FnDecl> = HashMap::new();
        let mut struct_fields: HashMap<String, Vec<(String, Type, Option<Expr>)>> = HashMap::new();
        for s in &program.structs {
            let fs: Vec<(String, Type, Option<Expr>)> = s
                .fields
                .iter()
                .enumerate()
                .map(|(i, (n, t))| (n.clone(), t.clone(), s.defaults.get(i).cloned().flatten()))
                .collect();
            struct_fields.insert(s.name.clone(), fs.clone());
            if !s.crate_name.is_empty() && !s.name.contains("::") {
                struct_fields.insert(format!("{}::{}", s.crate_name, s.name), fs);
            }
        }

        for f in &program.functions {
            let key = canonical_key(&f.crate_name, &f.name);
            store.name_to_key.insert(key.clone(), key.clone());
            store.name_to_key.entry(f.name.clone()).or_insert_with(|| key.clone());
            fn_by_key.insert(key.clone(), f);
            let mut sum = FnSummary {
                canonical_key: key.clone(),
                ..FnSummary::default()
            };
            for eff in &f.effects {
                sum.direct_effects.insert(eff.clone());
                sum.transitive_effects.insert(eff.clone());
            }
            let is_opaque_stub = f.body.is_empty() && (!f.crate_name.is_empty() || !matches!(f.ret_ty, Type::Unit));
            if is_opaque_stub {
                match &f.ret_ty {
                    Type::Slice(_) | Type::Enum(_) | Type::Array(_, _) | Type::NamedArray(_, _) => {
                        sum.ret_ro = RoReturn::Whole;
                    }
                    Type::Struct(sn) | Type::Generic { name: sn, .. } if struct_fields.contains_key(sn) => {
                        let mut sf = BTreeSet::new();
                        collect_struct_slice_paths(sn, "", &struct_fields, &mut sf, &mut Vec::new());
                        if !sf.is_empty() {
                            sum.ret_ro = RoReturn::StructFields(sf);
                        }
                    }
                    Type::Generic { .. } => {
                        sum.ret_ro = RoReturn::Whole;
                    }
                    _ => {}
                }
                for (i, p) in f.params.iter().enumerate() {
                    if p.ownership != Ownership::View {
                        match &p.ty {
                            Type::Struct(sn) | Type::Generic { name: sn, .. } if struct_fields.contains_key(sn) => {
                                let mut sf = BTreeSet::new();
                                collect_struct_slice_paths(sn, "", &struct_fields, &mut sf, &mut Vec::new());
                                if !sf.is_empty() {
                                    sum.param_ro_writes.insert(i, RoWrite::StructFields(sf));
                                }
                            }
                            Type::Slice(_) | Type::Array(_, _) | Type::NamedArray(_, _) => {
                                sum.param_ro_writes.insert(i, RoWrite::Whole);
                            }
                            _ => {}
                        }
                    }
                }
            }
            store.by_key.insert(key, sum);
        }

        let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for f in &program.functions {
            let caller = canonical_key(&f.crate_name, &f.name);
            let mut callees = BTreeSet::new();
            let mut body_effects = BTreeSet::new();
            collect_calls_and_effects(&f.body, &f.crate_name, &store.name_to_key, &mut callees, &mut body_effects);
            collect_implicit_drop_effects(f, &drop_info, &mut body_effects);
            if let Some(sum) = store.by_key.get_mut(&caller) {
                sum.direct_effects.extend(body_effects.iter().cloned());
                sum.transitive_effects.extend(body_effects);
            }
            adj.insert(caller, callees);
        }

        let sccs = compute_sccs(&adj);
        for scc in sccs {
            let recursive = scc.len() > 1
                || scc
                    .iter()
                    .next()
                    .is_some_and(|n| adj.get(n).is_some_and(|es| es.contains(n)));
            if recursive {
                for n in &scc {
                    if let Some(sum) = store.by_key.get_mut(n) {
                        sum.in_recursive_scc = true;
                        sum.scc_members = scc.clone();
                    }
                }
            }
        }

        loop {
            let mut changed = false;
            for f in &program.functions {
                let caller = canonical_key(&f.crate_name, &f.name);
                let callees = adj.get(&caller).cloned().unwrap_or_default();
                let mut next_effects = store.by_key[&caller].transitive_effects.clone();
                for c in &callees {
                    if let Some(csum) = store.by_key.get(c) {
                        next_effects.extend(csum.transitive_effects.iter().cloned());
                    }
                }
                if next_effects != store.by_key[&caller].transitive_effects {
                    store.by_key.get_mut(&caller).unwrap().transitive_effects = next_effects;
                    changed = true;
                }

                let (frees, explicit_frees) =
                    scan_param_frees(f, &store.name_to_key, &store.by_key);
                if frees != store.by_key[&caller].frees_params
                    || explicit_frees != store.by_key[&caller].explicit_frees
                {
                    let entry = store.by_key.get_mut(&caller).unwrap();
                    entry.frees_params = frees;
                    entry.explicit_frees = explicit_frees;
                    changed = true;
                }

                let mutates = scan_param_mutations(f, &store.name_to_key, &store.by_key);
                if mutates != store.by_key[&caller].mutates_params {
                    store.by_key.get_mut(&caller).unwrap().mutates_params = mutates;
                    changed = true;
                }

                let (ret_ro, param_writes) =
                    scan_ro_summary(f, &struct_fields, &store.name_to_key, &store.by_key);
                let cur = store.by_key.get_mut(&caller).unwrap();
                if merge_ro_return(&mut cur.ret_ro, ret_ro) {
                    changed = true;
                }
                for (pidx, pw) in param_writes {
                    let slot = cur.param_ro_writes.entry(pidx).or_default();
                    if merge_ro_write(slot, pw) {
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        store
    }
}

fn merge_ro_return(dst: &mut RoReturn, src: RoReturn) -> bool {
    match (dst, src) {
        (_, RoReturn::None) => false,
        (RoReturn::Whole, _) => false,
        (d, RoReturn::Whole) => {
            *d = RoReturn::Whole;
            true
        }
        (RoReturn::StructFields(df), RoReturn::StructFields(sf)) => {
            let before = df.len();
            df.extend(sf);
            df.len() != before
        }
        (d @ RoReturn::None, RoReturn::StructFields(sf)) if !sf.is_empty() => {
            *d = RoReturn::StructFields(sf);
            true
        }
        _ => false,
    }
}

fn merge_ro_write(dst: &mut RoWrite, src: RoWrite) -> bool {
    match (dst, src) {
        (_, RoWrite::None) => false,
        (RoWrite::Whole, _) => false,
        (d, RoWrite::Whole) => {
            *d = RoWrite::Whole;
            true
        }
        (RoWrite::StructFields(df), RoWrite::StructFields(sf)) => {
            let before = df.len();
            df.extend(sf);
            df.len() != before
        }
        (d @ RoWrite::None, RoWrite::StructFields(sf)) if !sf.is_empty() => {
            *d = RoWrite::StructFields(sf);
            true
        }
        _ => false,
    }
}

fn resolve_callee_key(
    caller_crate: &str,
    callee: &str,
    name_to_key: &BTreeMap<String, String>,
) -> Option<String> {
    if !callee.contains("::") && !caller_crate.is_empty() {
        let same = format!("{}::{}", caller_crate, callee);
        if name_to_key.contains_key(&same) {
            return Some(same);
        }
    }
    name_to_key.get(callee).cloned()
}

fn collect_calls_and_effects(
    stmts: &[Stmt],
    crate_name: &str,
    name_to_key: &BTreeMap<String, String>,
    callees: &mut BTreeSet<String>,
    effects: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                collect_expr_calls_and_effects(value, crate_name, name_to_key, callees, effects);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_calls_and_effects(index, crate_name, name_to_key, callees, effects);
                collect_expr_calls_and_effects(value, crate_name, name_to_key, callees, effects);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_calls_and_effects(cond, crate_name, name_to_key, callees, effects);
                collect_calls_and_effects(then_body, crate_name, name_to_key, callees, effects);
                collect_calls_and_effects(else_body, crate_name, name_to_key, callees, effects);
            }
            StmtKind::While { cond, body, .. } => {
                collect_expr_calls_and_effects(cond, crate_name, name_to_key, callees, effects);
                collect_calls_and_effects(body, crate_name, name_to_key, callees, effects);
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                collect_expr_calls_and_effects(scrutinee, crate_name, name_to_key, callees, effects);
                for a in arms {
                    collect_calls_and_effects(&a.body, crate_name, name_to_key, callees, effects);
                }
            }
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
}

fn collect_expr_calls_and_effects(
    e: &Expr,
    crate_name: &str,
    name_to_key: &BTreeMap<String, String>,
    callees: &mut BTreeSet<String>,
    effects: &mut BTreeSet<String>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if let Some(eff) = intrinsic_effect(callee) {
                effects.insert(eff.to_string());
            }
            if let Some(k) = resolve_callee_key(crate_name, callee, name_to_key) {
                callees.insert(k);
            }
            for a in args {
                collect_expr_calls_and_effects(a, crate_name, name_to_key, callees, effects);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_calls_and_effects(receiver, crate_name, name_to_key, callees, effects);
            for a in args {
                collect_expr_calls_and_effects(a, crate_name, name_to_key, callees, effects);
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            collect_expr_calls_and_effects(l, crate_name, name_to_key, callees, effects);
            collect_expr_calls_and_effects(r, crate_name, name_to_key, callees, effects);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            collect_expr_calls_and_effects(x, crate_name, name_to_key, callees, effects);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                collect_expr_calls_and_effects(x, crate_name, name_to_key, callees, effects);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_calls_and_effects(v, crate_name, name_to_key, callees, effects);
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            collect_expr_calls_and_effects(p, crate_name, name_to_key, callees, effects);
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_calls_and_effects(cond, crate_name, name_to_key, callees, effects);
            collect_calls_and_effects(then_body, crate_name, name_to_key, callees, effects);
            collect_calls_and_effects(else_body, crate_name, name_to_key, callees, effects);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_calls_and_effects(scrutinee, crate_name, name_to_key, callees, effects);
            for a in arms {
                collect_calls_and_effects(&a.body, crate_name, name_to_key, callees, effects);
            }
        }
        _ => {}
    }
}

fn intrinsic_effect(callee: &str) -> Option<&'static str> {
    if callee.starts_with("io.") {
        Some("io")
    } else if callee.starts_with("fs.") {
        Some("fs")
    } else if callee.starts_with("net.") {
        Some("net")
    } else if callee.starts_with("os.") {
        Some("os")
    } else if callee.starts_with("hw.") {
        Some("hw")
    } else if callee.starts_with("thread.") || callee.starts_with("atomic.") {
        Some("sync")
    } else if matches!(callee, "mem.alloc" | "mem.free" | "slice.store_u8" | "slice.set") {
        Some("mem")
    } else if matches!(callee, "mem.put" | "mem.take" | "mem.copy" | "mem.slice" | "mem.place") {
        Some("raw_mem")
    } else {
        None
    }
}

fn compute_sccs(adj: &BTreeMap<String, BTreeSet<String>>) -> Vec<BTreeSet<String>> {
    struct Tarjan<'a> {
        adj: &'a BTreeMap<String, BTreeSet<String>>,
        idx: usize,
        indices: HashMap<String, usize>,
        lowlink: HashMap<String, usize>,
        on_stack: BTreeSet<String>,
        stack: Vec<String>,
        out: Vec<BTreeSet<String>>,
    }
    fn strongconnect(t: &mut Tarjan<'_>, v: String) {
        let vi = t.idx;
        t.idx += 1;
        t.indices.insert(v.clone(), vi);
        t.lowlink.insert(v.clone(), vi);
        t.stack.push(v.clone());
        t.on_stack.insert(v.clone());

        if let Some(ws) = t.adj.get(&v) {
            for w in ws {
                if !t.adj.contains_key(w) {
                    continue;
                }
                if !t.indices.contains_key(w) {
                    strongconnect(t, w.clone());
                    let lw = t.lowlink[w];
                    let lv = t.lowlink.get_mut(&v).unwrap();
                    if lw < *lv {
                        *lv = lw;
                    }
                } else if t.on_stack.contains(w) {
                    let iw = t.indices[w];
                    let lv = t.lowlink.get_mut(&v).unwrap();
                    if iw < *lv {
                        *lv = iw;
                    }
                }
            }
        }
        if t.lowlink[&v] == t.indices[&v] {
            let mut comp = BTreeSet::new();
            while let Some(w) = t.stack.pop() {
                t.on_stack.remove(&w);
                comp.insert(w.clone());
                if w == v {
                    break;
                }
            }
            t.out.push(comp);
        }
    }
    let mut t = Tarjan {
        adj,
        idx: 0,
        indices: HashMap::new(),
        lowlink: HashMap::new(),
        on_stack: BTreeSet::new(),
        stack: Vec::new(),
        out: Vec::new(),
    };
    for node in adj.keys() {
        if !t.indices.contains_key(node) {
            strongconnect(&mut t, node.clone());
        }
    }
    t.out
}

fn scan_param_frees(
    f: &FnDecl,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
) -> (BTreeSet<usize>, BTreeSet<usize>) {
    let param_idx: HashMap<&str, usize> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), i))
        .collect();
    let mut aliases: HashMap<String, usize> = param_idx
        .iter()
        .map(|(n, i)| ((*n).to_string(), *i))
        .collect();
    let mut frees = BTreeSet::new();
    let mut explicit = BTreeSet::new();
    scan_stmts_frees(
        &f.body,
        &f.crate_name,
        name_to_key,
        summaries,
        &mut aliases,
        &mut frees,
        &mut explicit,
    );
    (frees, explicit)
}

fn scan_stmts_frees(
    stmts: &[Stmt],
    crate_name: &str,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    aliases: &mut HashMap<String, usize>,
    frees: &mut BTreeSet<usize>,
    explicit: &mut BTreeSet<usize>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value } => {
                scan_expr_frees(value, crate_name, name_to_key, summaries, aliases, frees, explicit);
                if let ExprKind::Var(src) = &value.kind {
                    if let Some(&idx) = aliases.get(src) {
                        aliases.insert(name.clone(), idx);
                    }
                }
            }
            StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                scan_expr_frees(value, crate_name, name_to_key, summaries, aliases, frees, explicit);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                scan_expr_frees(index, crate_name, name_to_key, summaries, aliases, frees, explicit);
                scan_expr_frees(value, crate_name, name_to_key, summaries, aliases, frees, explicit);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_expr_frees(cond, crate_name, name_to_key, summaries, aliases, frees, explicit);
                scan_stmts_frees(then_body, crate_name, name_to_key, summaries, aliases, frees, explicit);
                scan_stmts_frees(else_body, crate_name, name_to_key, summaries, aliases, frees, explicit);
            }
            StmtKind::While { cond, body, .. } => {
                scan_expr_frees(cond, crate_name, name_to_key, summaries, aliases, frees, explicit);
                scan_stmts_frees(body, crate_name, name_to_key, summaries, aliases, frees, explicit);
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                scan_expr_frees(scrutinee, crate_name, name_to_key, summaries, aliases, frees, explicit);
                for a in arms {
                    scan_stmts_frees(&a.body, crate_name, name_to_key, summaries, aliases, frees, explicit);
                }
            }
            _ => {}
        }
    }
}

fn scan_expr_frees(
    e: &Expr,
    crate_name: &str,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    aliases: &HashMap<String, usize>,
    frees: &mut BTreeSet<usize>,
    explicit: &mut BTreeSet<usize>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if callee == "mem.free" {
                if let Some(Expr { kind: ExprKind::Var(v), .. }) = args.first() {
                    if let Some(&idx) = aliases.get(v) {
                        frees.insert(idx);
                        explicit.insert(idx);
                    }
                }
            } else if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                if let Some(csum) = summaries.get(&ck) {
                    for &pidx in &csum.frees_params {
                        if let Some(Expr { kind: ExprKind::Var(v), .. }) = args.get(pidx) {
                            if let Some(&idx) = aliases.get(v) {
                                frees.insert(idx);
                                if csum.explicit_frees.contains(&pidx) {
                                    explicit.insert(idx);
                                }
                            }
                        }
                    }
                }
            }
            for a in args {
                scan_expr_frees(a, crate_name, name_to_key, summaries, aliases, frees, explicit);
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            scan_expr_frees(l, crate_name, name_to_key, summaries, aliases, frees, explicit);
            scan_expr_frees(r, crate_name, name_to_key, summaries, aliases, frees, explicit);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_expr_frees(x, crate_name, name_to_key, summaries, aliases, frees, explicit);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_expr_frees(x, crate_name, name_to_key, summaries, aliases, frees, explicit);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_frees(v, crate_name, name_to_key, summaries, aliases, frees, explicit);
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            scan_expr_frees(p, crate_name, name_to_key, summaries, aliases, frees, explicit);
        }
        _ => {}
    }
}

fn scan_param_mutations(
    f: &FnDecl,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    let param_idx: HashMap<&str, usize> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), i))
        .collect();
    if f.body.is_empty() {
        for (i, p) in f.params.iter().enumerate() {
            if p.ownership != Ownership::View && !p.ty.is_numeric() && p.ty != Type::Bool {
                out.insert(i);
            }
        }
        return out;
    }
    scan_stmts_mut(&f.body, &f.crate_name, &param_idx, name_to_key, summaries, &mut out);
    out
}

fn scan_stmts_mut(
    stmts: &[Stmt],
    crate_name: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    out: &mut BTreeSet<usize>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Assign { name, value } => {
                if let Some(&i) = param_idx.get(name.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::FieldAssign { target, value, .. } => {
                if let Some(&i) = param_idx.get(target.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::IndexAssign { array, index, value } => {
                if let Some(&i) = param_idx.get(array.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(index, crate_name, param_idx, name_to_key, summaries, out);
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::Let { value, .. } | StmtKind::Return(value) | StmtKind::Expr(value) => {
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_expr_mut(cond, crate_name, param_idx, name_to_key, summaries, out);
                scan_stmts_mut(then_body, crate_name, param_idx, name_to_key, summaries, out);
                scan_stmts_mut(else_body, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::While { cond, body, .. } => {
                scan_expr_mut(cond, crate_name, param_idx, name_to_key, summaries, out);
                scan_stmts_mut(body, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                scan_expr_mut(scrutinee, crate_name, param_idx, name_to_key, summaries, out);
                for a in arms {
                    scan_stmts_mut(&a.body, crate_name, param_idx, name_to_key, summaries, out);
                }
            }
            StmtKind::Transition { var, .. } | StmtKind::Consume { var } => {
                if let Some(&i) = param_idx.get(var.as_str()) {
                    out.insert(i);
                }
            }
            StmtKind::Break => {}
        }
    }
}

fn scan_expr_mut(
    e: &Expr,
    crate_name: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    out: &mut BTreeSet<usize>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if matches!(callee.as_str(), "slice.set" | "slice.store_u8") {
                if let Some(root) = args.first().and_then(root_var) {
                    if let Some(&i) = param_idx.get(root) {
                        out.insert(i);
                    }
                }
            } else if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                if let Some(csum) = summaries.get(&ck) {
                    for (ai, arg) in args.iter().enumerate() {
                        if csum.mutates_params.contains(&ai) {
                            if let Some(root) = root_var(arg) {
                                if let Some(&pi) = param_idx.get(root) {
                                    out.insert(pi);
                                }
                            }
                        }
                    }
                }
            } else if callee.starts_with("__iface::") {
                for arg in args {
                    if let Some(root) = root_var(arg) {
                        if let Some(&pi) = param_idx.get(root) {
                            out.insert(pi);
                        }
                    }
                }
            }
            for a in args {
                scan_expr_mut(a, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            scan_expr_mut(l, crate_name, param_idx, name_to_key, summaries, out);
            scan_expr_mut(r, crate_name, param_idx, name_to_key, summaries, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_expr_mut(x, crate_name, param_idx, name_to_key, summaries, out);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_expr_mut(x, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_mut(v, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            scan_expr_mut(p, crate_name, param_idx, name_to_key, summaries, out);
        }
        _ => {}
    }
}

fn scan_ro_summary(
    f: &FnDecl,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
) -> (RoReturn, BTreeMap<usize, RoWrite>) {
    let mut ro_vars = BTreeSet::new();
    let mut ro_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for p in &f.params {
        if p.ownership == Ownership::View {
            ro_vars.insert(p.name.clone());
            if let Type::Struct(sn) | Type::Generic { name: sn, .. } = &p.ty {
                if struct_fields.contains_key(sn) {
                    let mut sf = BTreeSet::new();
                    collect_struct_slice_paths(sn, "", struct_fields, &mut sf, &mut Vec::new());
                    if !sf.is_empty() {
                        ro_fields.insert(p.name.clone(), sf);
                    }
                }
            }
        }
    }
    let mut ret_ro = RoReturn::None;
    let mut param_writes: BTreeMap<usize, RoWrite> = BTreeMap::new();
    let param_idx: HashMap<&str, usize> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), i))
        .collect();
    loop {
        let prev_v = ro_vars.len();
        let prev_f: usize = ro_fields.values().map(BTreeSet::len).sum();
        scan_ro_stmts(
            &f.body,
            &f.crate_name,
            &f.ret_ty,
            &param_idx,
            struct_fields,
            name_to_key,
            summaries,
            &mut ro_vars,
            &mut ro_fields,
            &mut ret_ro,
            &mut param_writes,
        );
        let cur_f: usize = ro_fields.values().map(BTreeSet::len).sum();
        if ro_vars.len() == prev_v && cur_f == prev_f {
            break;
        }
    }
    (ret_ro, param_writes)
}

#[allow(clippy::too_many_arguments)]
fn scan_ro_stmts(
    stmts: &[Stmt],
    crate_name: &str,
    ret_ty: &Type,
    param_idx: &HashMap<&str, usize>,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    ret_ro: &mut RoReturn,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, ownership, value, .. } => {
                if *ownership == Ownership::View
                    || expr_is_ro(value, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                {
                    ro_vars.insert(name.clone());
                }
                let rf = expr_ro_fields(value, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
                if !rf.is_empty() {
                    ro_fields.entry(name.clone()).or_default().extend(rf);
                }
            }
            StmtKind::Assign { name, value } => {
                if expr_is_ro(value, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields) {
                    ro_vars.insert(name.clone());
                }
                let rf = expr_ro_fields(value, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
                if !rf.is_empty() {
                    ro_fields.entry(name.clone()).or_default().extend(rf);
                }
            }
            StmtKind::FieldAssign { target, fields, value } => {
                let rel = fields.join(".");
                let is_ro = expr_is_ro(value, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
                let rf = expr_ro_fields(value, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
                if is_ro {
                    ro_fields.entry(target.clone()).or_default().insert(rel.clone());
                    if let Some(&pi) = param_idx.get(target.as_str()) {
                        let mut set = BTreeSet::new();
                        set.insert(rel.clone());
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::StructFields(set));
                    }
                }
                if !rf.is_empty() {
                    let mut prefixed = BTreeSet::new();
                    for sub in rf {
                        let p = if rel.is_empty() { sub } else { format!("{}.{}", rel, sub) };
                        prefixed.insert(p);
                    }
                    ro_fields.entry(target.clone()).or_default().extend(prefixed.iter().cloned());
                    if let Some(&pi) = param_idx.get(target.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::StructFields(prefixed));
                    }
                }
            }
            StmtKind::IndexAssign { array, value, .. } => {
                if expr_is_ro(value, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                    || !expr_ro_fields(value, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
                {
                    ro_vars.insert(array.clone());
                    if let Some(&pi) = param_idx.get(array.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    }
                }
            }
            StmtKind::Expr(e) => {
                if let ExprKind::Call { callee, args, .. } = &e.kind {
                    if matches!(callee.as_str(), "slice.set" | "slice.store_u8") && args.len() == 3 {
                        if expr_is_ro(&args[2], crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                            || !expr_ro_fields(&args[2], crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
                        {
                            if let Some(root) = root_var(&args[0]) {
                                ro_vars.insert(root.to_string());
                                if let Some(&pi) = param_idx.get(root) {
                                    merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                                }
                            }
                        }
                    } else if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                        if let Some(csum) = summaries.get(&ck) {
                            for (&pidx, pw) in &csum.param_ro_writes {
                                if let Some(arg) = args.get(pidx) {
                                    if let Some(root) = root_var(arg) {
                                        match pw {
                                            RoWrite::Whole => {
                                                ro_vars.insert(root.to_string());
                                                if let Some(&pi) = param_idx.get(root) {
                                                    merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                                                }
                                            }
                                            RoWrite::StructFields(fs) => {
                                                ro_fields.entry(root.to_string()).or_default().extend(fs.iter().cloned());
                                                if let Some(&pi) = param_idx.get(root) {
                                                    merge_ro_write(
                                                        param_writes.entry(pi).or_default(),
                                                        RoWrite::StructFields(fs.clone()),
                                                    );
                                                }
                                            }
                                            RoWrite::None => {}
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            StmtKind::If { then_body, else_body, .. } => {
                scan_ro_stmts(then_body, crate_name, ret_ty, param_idx, struct_fields, name_to_key, summaries, ro_vars, ro_fields, ret_ro, param_writes);
                scan_ro_stmts(else_body, crate_name, ret_ty, param_idx, struct_fields, name_to_key, summaries, ro_vars, ro_fields, ret_ro, param_writes);
            }
            StmtKind::While { body, .. } => {
                scan_ro_stmts(body, crate_name, ret_ty, param_idx, struct_fields, name_to_key, summaries, ro_vars, ro_fields, ret_ro, param_writes);
            }
            StmtKind::Match { scrutinee, arms } => {
                let scr_ro = expr_is_ro(scrutinee, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
                for a in arms {
                    if scr_ro {
                        if let Some(ref b) = a.binding {
                            ro_vars.insert(b.clone());
                        }
                    }
                    scan_ro_stmts(&a.body, crate_name, ret_ty, param_idx, struct_fields, name_to_key, summaries, ro_vars, ro_fields, ret_ro, param_writes);
                }
            }
            StmtKind::LetMatch { name, ownership, scrutinee, arms, .. } => {
                if *ownership == Ownership::View {
                    ro_vars.insert(name.clone());
                }
                let scr_ro = expr_is_ro(scrutinee, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
                for a in arms {
                    if scr_ro {
                        if let Some(ref b) = a.binding {
                            ro_vars.insert(b.clone());
                        }
                    }
                    scan_ro_stmts(&a.body, crate_name, ret_ty, param_idx, struct_fields, name_to_key, summaries, ro_vars, ro_fields, ret_ro, param_writes);
                    if let Some(Stmt { kind: StmtKind::Expr(ve), .. }) = a.body.last() {
                        if expr_is_ro(ve, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields) {
                            ro_vars.insert(name.clone());
                        }
                        let rf = expr_ro_fields(ve, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
                        if !rf.is_empty() {
                            ro_fields.entry(name.clone()).or_default().extend(rf);
                        }
                    }
                }
            }
            StmtKind::Return(expr) => {
                let is_struct_ret = matches!(ret_ty, Type::Struct(_))
                    || matches!(ret_ty, Type::Generic { name, .. } if struct_fields.contains_key(name));
                if is_struct_ret {
                    let mut rf = expr_ro_fields(expr, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
                    if expr_is_ro(expr, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields) {
                        if let Type::Struct(sn) | Type::Generic { name: sn, .. } = ret_ty {
                            collect_struct_slice_paths(sn, "", struct_fields, &mut rf, &mut Vec::new());
                        }
                    }
                    if !rf.is_empty() {
                        merge_ro_return(ret_ro, RoReturn::StructFields(rf));
                    }
                } else if expr_is_ro(expr, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields) {
                    merge_ro_return(ret_ro, RoReturn::Whole);
                }
            }
            _ => {}
        }
    }
}

fn expr_is_ro(
    e: &Expr,
    crate_name: &str,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    ro_vars: &BTreeSet<String>,
    ro_fields: &BTreeMap<String, BTreeSet<String>>,
) -> bool {
    match &e.kind {
        ExprKind::Str(_) => true,
        ExprKind::Var(v) => ro_vars.contains(v),
        ExprKind::FieldAccess(base, field) => {
            if expr_is_ro(base, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields) {
                return true;
            }
            let base_fields = expr_ro_fields(base, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields);
            let prefix = format!("{}.", field);
            base_fields.contains(field) || base_fields.iter().any(|f| f.starts_with(&prefix))
        }
        ExprKind::Index(base, _) => {
            expr_is_ro(base, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                || !expr_ro_fields(base, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
        }
        ExprKind::ArrayLit(xs) => xs.iter().any(|x| {
            expr_is_ro(x, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                || !expr_ro_fields(x, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
        }),
        ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) => {
            expr_is_ro(x, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                || !expr_ro_fields(x, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            expr_is_ro(p, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                || !expr_ro_fields(p, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
        }
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "slice.from_str" | "os.env" | "os.argv" => true,
            "slice.sub" | "slice.subslice" | "slice.from_array" | "slice.get" => args.first().is_some_and(|a| {
                expr_is_ro(a, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                    || !expr_ro_fields(a, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
            }),
            _ => {
                if callee.starts_with("__iface::") {
                    return true;
                }
                if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                    if let Some(csum) = summaries.get(&ck) {
                        if matches!(csum.ret_ro, RoReturn::Whole) {
                            return true;
                        }
                    }
                }
                args.iter().any(|a| {
                    expr_is_ro(a, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                        || !expr_ro_fields(a, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
                })
            }
        },
        _ => false,
    }
}

fn expr_ro_fields(
    e: &Expr,
    crate_name: &str,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    ro_vars: &BTreeSet<String>,
    ro_fields: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match &e.kind {
        ExprKind::Var(v) => {
            if let Some(s) = ro_fields.get(v) {
                out.extend(s.iter().cloned());
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            let pmap: HashMap<&str, &Expr> = fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
            if let Some(decl) = struct_fields.get(name) {
                for (fname, fty, def_opt) in decl {
                    if let Some(init) = pmap.get(fname.as_str()).copied().or(def_opt.as_ref()) {
                        let is_sub_struct = matches!(fty, Type::Struct(_))
                            || matches!(fty, Type::Generic { name: sub, .. } if struct_fields.contains_key(sub));
                        if is_sub_struct {
                            for sub in expr_ro_fields(init, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields) {
                                out.insert(format!("{}.{}", fname, sub));
                            }
                            if expr_is_ro(init, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields) {
                                if let Type::Struct(sn) | Type::Generic { name: sn, .. } = fty {
                                    collect_struct_slice_paths(sn, fname, struct_fields, &mut out, &mut Vec::new());
                                }
                            }
                        } else if expr_is_ro(init, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields)
                            || !expr_ro_fields(init, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields).is_empty()
                        {
                            out.insert(fname.clone());
                        }
                    }
                }
            }
        }
        ExprKind::FieldAccess(base, field) => {
            let dot = format!("{}.", field);
            for rel in expr_ro_fields(base, crate_name, struct_fields, name_to_key, summaries, ro_vars, ro_fields) {
                if let Some(rest) = rel.strip_prefix(&dot) {
                    out.insert(rest.to_string());
                }
            }
        }
        ExprKind::Call { callee, .. } => {
            if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                if let Some(csum) = summaries.get(&ck) {
                    if let RoReturn::StructFields(fs) = &csum.ret_ro {
                        out.extend(fs.iter().cloned());
                    }
                }
            }
        }
        _ => {}
    }
    out
}

fn root_var(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.as_str()),
        ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => root_var(b),
        _ => None,
    }
}

fn collect_implicit_drop_effects(
    f: &FnDecl,
    drop_info: &DropInfo,
    out_effects: &mut BTreeSet<String>,
) {
    for p in &f.params {
        if p.ownership != Ownership::View {
            let effs = drop_info.effects(&p.ty);
            if !effs.is_empty() && !var_trivially_returned(&f.body, &p.name) {
                for eff in effs {
                    out_effects.insert(eff);
                }
            }
        }
    }
    collect_stmt_drop_effects(&f.body, drop_info, out_effects);
}

fn var_trivially_returned(stmts: &[Stmt], name: &str) -> bool {
    matches!(
        stmts,
        [Stmt {
            kind: StmtKind::Return(Expr {
                kind: ExprKind::Var(v),
                ..
            }),
            ..
        }] if v == name
    )
}

fn collect_stmt_drop_effects(
    stmts: &[Stmt],
    drop_info: &DropInfo,
    out_effects: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                for eff in drop_info.effects(ty) {
                    out_effects.insert(eff);
                }
                collect_expr_drop_effects(value, drop_info, out_effects);
            }
            StmtKind::LetMatch {
                ty,
                scrutinee,
                arms,
                ..
            } => {
                for eff in drop_info.effects(ty) {
                    out_effects.insert(eff);
                }
                collect_expr_drop_effects(scrutinee, drop_info, out_effects);
                for a in arms {
                    collect_stmt_drop_effects(&a.body, drop_info, out_effects);
                }
            }
            StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => collect_expr_drop_effects(value, drop_info, out_effects),
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_drop_effects(index, drop_info, out_effects);
                collect_expr_drop_effects(value, drop_info, out_effects);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_drop_effects(cond, drop_info, out_effects);
                collect_stmt_drop_effects(then_body, drop_info, out_effects);
                collect_stmt_drop_effects(else_body, drop_info, out_effects);
            }
            StmtKind::Match { scrutinee, arms } => {
                collect_expr_drop_effects(scrutinee, drop_info, out_effects);
                for a in arms {
                    collect_stmt_drop_effects(&a.body, drop_info, out_effects);
                }
            }
            StmtKind::While { cond, body, .. } => {
                collect_expr_drop_effects(cond, drop_info, out_effects);
                collect_stmt_drop_effects(body, drop_info, out_effects);
            }
            _ => {}
        }
    }
}

fn collect_expr_drop_effects(
    e: &Expr,
    drop_info: &DropInfo,
    out_effects: &mut BTreeSet<String>,
) {
    match &e.kind {
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            let ty = if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic {
                    name: name.clone(),
                    args: type_args.clone(),
                }
            };
            for eff in drop_info.effects(&ty) {
                out_effects.insert(eff);
            }
            for (_, v) in fields {
                collect_expr_drop_effects(v, drop_info, out_effects);
            }
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => {
            let ty = if type_args.is_empty() {
                Type::Enum(enum_name.clone())
            } else {
                Type::Generic {
                    name: enum_name.clone(),
                    args: type_args.clone(),
                }
            };
            for eff in drop_info.effects(&ty) {
                out_effects.insert(eff);
            }
            if let Some(p) = payload {
                collect_expr_drop_effects(p, drop_info, out_effects);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                collect_expr_drop_effects(a, drop_info, out_effects);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_drop_effects(receiver, drop_info, out_effects);
            for a in args {
                collect_expr_drop_effects(a, drop_info, out_effects);
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            collect_expr_drop_effects(l, drop_info, out_effects);
            collect_expr_drop_effects(r, drop_info, out_effects);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            collect_expr_drop_effects(x, drop_info, out_effects);
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_drop_effects(cond, drop_info, out_effects);
            collect_stmt_drop_effects(then_body, drop_info, out_effects);
            collect_stmt_drop_effects(else_body, drop_info, out_effects);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_drop_effects(scrutinee, drop_info, out_effects);
            for a in arms {
                collect_stmt_drop_effects(&a.body, drop_info, out_effects);
            }
        }
        _ => {}
    }
}

fn collect_struct_slice_paths(
    sname: &str,
    prefix: &str,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    out: &mut BTreeSet<String>,
    visiting: &mut Vec<String>,
) {
    if visiting.iter().any(|s| s == sname) {
        return;
    }
    visiting.push(sname.to_string());
    if let Some(fields) = structs.get(sname) {
        for (fname, fty, _) in fields {
            let rel = if prefix.is_empty() {
                fname.clone()
            } else {
                format!("{}.{}", prefix, fname)
            };
            match fty {
                Type::Slice(_)
                | Type::Enum(_)
                | Type::Array(_, _)
                | Type::NamedArray(_, _)
                | Type::TypeParam(_) => {
                    out.insert(rel);
                }
                Type::Struct(sub) => {
                    collect_struct_slice_paths(sub, &rel, structs, out, visiting);
                }
                Type::Generic { name: sub, .. } => {
                    if structs.contains_key(sub) {
                        collect_struct_slice_paths(sub, &rel, structs, out, visiting);
                    } else {
                        out.insert(rel);
                    }
                }
                _ => {}
            }
        }
    }
    visiting.pop();
}
