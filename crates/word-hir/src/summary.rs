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
        push_str_set(&mut out, &self.direct_effects);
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

        let mut enum_payloads: HashMap<String, Vec<Type>> = HashMap::new();
        for e in &program.enums {
            let ps: Vec<Type> = e.variants.iter().filter_map(|v| v.payload.clone()).collect();
            enum_payloads.insert(e.name.clone(), ps.clone());
            if !e.crate_name.is_empty() && !e.name.contains("::") {
                enum_payloads.insert(format!("{}::{}", e.crate_name, e.name), ps);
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
                    Type::Slice(_) | Type::Array(_, _) | Type::NamedArray(_, _) => {
                        if ty_may_contain_slice(&f.ret_ty, &struct_fields, &enum_payloads, &mut Vec::new()) {
                            sum.ret_ro = RoReturn::Whole;
                        }
                    }
                    Type::Enum(en) => {
                        if ty_may_contain_slice(&Type::Enum(en.clone()), &struct_fields, &enum_payloads, &mut Vec::new()) {
                            sum.ret_ro = RoReturn::Whole;
                        }
                    }
                    Type::Struct(sn) | Type::Generic { name: sn, .. } if struct_fields.contains_key(sn) => {
                        let mut sf = BTreeSet::new();
                        collect_struct_slice_paths(sn, "", &struct_fields, &enum_payloads, &mut sf, &mut Vec::new());
                        if !sf.is_empty() {
                            sum.ret_ro = RoReturn::StructFields(sf);
                        }
                    }
                    Type::Generic { name: en, .. } if enum_payloads.contains_key(en) => {
                        if ty_may_contain_slice(&f.ret_ty, &struct_fields, &enum_payloads, &mut Vec::new()) {
                            sum.ret_ro = RoReturn::Whole;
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
                                collect_struct_slice_paths(sn, "", &struct_fields, &enum_payloads, &mut sf, &mut Vec::new());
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
                if !f.crate_name.is_empty()
                    && f.effects.iter().any(|e| e == "mem" || e == "raw_mem")
                {
                    for (i, p) in f.params.iter().enumerate() {
                        if matches!(p.ty, Type::I64) {
                            sum.frees_params.insert(i);
                            sum.explicit_frees.insert(i);
                        }
                    }
                }
            }
            store.by_key.insert(key, sum);
        }

        let mut drop_nodes: BTreeMap<String, (String, Vec<Stmt>, BTreeSet<String>)> = BTreeMap::new();
        for d in &program.drops {
            let tkey = canonical_key(&d.crate_name, &d.type_name);
            let dkey = drop_node_key(&tkey);
            let effs: BTreeSet<String> = d.effects.iter().cloned().collect();
            drop_nodes.insert(dkey.clone(), (d.crate_name.clone(), d.body.clone(), effs));
            store.name_to_key.entry(dkey.clone()).or_insert_with(|| dkey.clone());
            store.by_key.entry(dkey.clone()).or_insert_with(|| FnSummary {
                canonical_key: dkey,
                ..FnSummary::default()
            });
        }

        let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (dkey, (dcrate, dbody, deffs)) in &drop_nodes {
            let mut callees = BTreeSet::new();
            let mut body_effects = deffs.clone();
            collect_calls_and_effects(dbody, dcrate, &store.name_to_key, &mut callees, &mut body_effects);
            collect_stmt_drop_nodes(dbody, dcrate, &drop_info, &struct_fields, &enum_payloads, &mut callees);
            if let Some(sum) = store.by_key.get_mut(dkey) {
                sum.direct_effects.extend(body_effects.iter().cloned());
                sum.transitive_effects.extend(body_effects);
            }
            adj.insert(dkey.clone(), callees);
        }
        for f in &program.functions {
            let caller = canonical_key(&f.crate_name, &f.name);
            let mut callees = BTreeSet::new();
            let mut body_effects = BTreeSet::new();
            collect_calls_and_effects(&f.body, &f.crate_name, &store.name_to_key, &mut callees, &mut body_effects);
            collect_implicit_drop_effects(f, &drop_info, &mut body_effects);
            collect_fn_drop_nodes(f, &drop_info, &struct_fields, &enum_payloads, &mut callees);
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

                let (mut frees, mut explicit_frees) =
                    scan_param_frees(f, &drop_info, &struct_fields, &enum_payloads, &store.name_to_key, &store.by_key);
                frees.extend(store.by_key[&caller].frees_params.iter().copied());
                explicit_frees.extend(store.by_key[&caller].explicit_frees.iter().copied());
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
                    scan_ro_summary(f, &struct_fields, &enum_payloads, &store.name_to_key, &store.by_key);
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
            if callee == "thread.spawn" {
                if let Some(Expr { kind: ExprKind::Var(target), .. }) = args.first() {
                    if let Some(k) = resolve_callee_key(crate_name, target, name_to_key) {
                        callees.insert(k);
                    }
                }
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
    struct Frame {
        v: String,
        neighbors: Vec<String>,
        pos: usize,
    }
    let mut idx = 0usize;
    let mut indices: HashMap<String, usize> = HashMap::new();
    let mut lowlink: HashMap<String, usize> = HashMap::new();
    let mut on_stack: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<String> = Vec::new();
    let mut out: Vec<BTreeSet<String>> = Vec::new();

    for start in adj.keys() {
        if indices.contains_key(start) {
            continue;
        }
        let mut call_stack: Vec<Frame> = Vec::new();
        let enter = |v: String,
                     adj: &BTreeMap<String, BTreeSet<String>>,
                     idx: &mut usize,
                     indices: &mut HashMap<String, usize>,
                     lowlink: &mut HashMap<String, usize>,
                     on_stack: &mut BTreeSet<String>,
                     stack: &mut Vec<String>,
                     call_stack: &mut Vec<Frame>| {
            let vi = *idx;
            *idx += 1;
            indices.insert(v.clone(), vi);
            lowlink.insert(v.clone(), vi);
            stack.push(v.clone());
            on_stack.insert(v.clone());
            let neighbors: Vec<String> = adj
                .get(&v)
                .map(|ws| ws.iter().filter(|w| adj.contains_key(*w)).cloned().collect())
                .unwrap_or_default();
            call_stack.push(Frame { v, neighbors, pos: 0 });
        };
        enter(
            start.clone(),
            adj,
            &mut idx,
            &mut indices,
            &mut lowlink,
            &mut on_stack,
            &mut stack,
            &mut call_stack,
        );
        while let Some(frame) = call_stack.last_mut() {
            if frame.pos < frame.neighbors.len() {
                let w = frame.neighbors[frame.pos].clone();
                frame.pos += 1;
                if !indices.contains_key(&w) {
                    enter(
                        w,
                        adj,
                        &mut idx,
                        &mut indices,
                        &mut lowlink,
                        &mut on_stack,
                        &mut stack,
                        &mut call_stack,
                    );
                } else if on_stack.contains(&w) {
                    let iw = indices[&w];
                    let lv = lowlink.get_mut(&frame.v).unwrap();
                    if iw < *lv {
                        *lv = iw;
                    }
                }
            } else {
                let done = call_stack.pop().unwrap();
                let lv = lowlink[&done.v];
                if lv == indices[&done.v] {
                    let mut comp = BTreeSet::new();
                    while let Some(w) = stack.pop() {
                        on_stack.remove(&w);
                        comp.insert(w.clone());
                        if w == done.v {
                            break;
                        }
                    }
                    out.push(comp);
                }
                if let Some(parent) = call_stack.last() {
                    let plv = lowlink.get_mut(&parent.v).unwrap();
                    if lv < *plv {
                        *plv = lv;
                    }
                }
            }
        }
    }
    out
}

fn drop_node_key(type_key: &str) -> String {
    format!("drop${}", type_key.replace("::", "$"))
}

fn drop_may_free(
    ty: &Type,
    crate_name: &str,
    drop_info: &DropInfo,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    depth: usize,
) -> bool {
    if depth > 24 {
        return true;
    }
    if let Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } = ty {
        let qual = canonical_key(crate_name, n);
        if let Some(d) = drop_info.decl(&qual).or_else(|| drop_info.decl(n)) {
            if d.effects.iter().any(|e| e == "mem" || e == "raw_mem") {
                return true;
            }
        }
        if let Some(fs) = struct_fields.get(&qual).or_else(|| struct_fields.get(n)) {
            if fs.iter().any(|(_, ft, _)| {
                drop_info.needs_drop(ft)
                    && drop_may_free(ft, crate_name, drop_info, struct_fields, enum_payloads, depth + 1)
            }) {
                return true;
            }
        }
        if let Some(ps) = enum_payloads.get(&qual).or_else(|| enum_payloads.get(n)) {
            if ps.iter().any(|pt| {
                drop_info.needs_drop(pt)
                    && drop_may_free(pt, crate_name, drop_info, struct_fields, enum_payloads, depth + 1)
            }) {
                return true;
            }
        }
    }
    if let Type::Array(e, _) | Type::NamedArray(e, _) = ty {
        return drop_info.needs_drop(e)
            && drop_may_free(e, crate_name, drop_info, struct_fields, enum_payloads, depth + 1);
    }
    false
}

fn collect_type_drop_nodes(
    ty: &Type,
    crate_name: &str,
    drop_info: &DropInfo,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    out: &mut BTreeSet<String>,
    depth: usize,
) {
    if depth > 24 || !drop_info.needs_drop(ty) {
        return;
    }
    match ty {
        Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => {
            let qual = canonical_key(crate_name, n);
            if drop_info.decl(&qual).is_some() {
                out.insert(drop_node_key(&qual));
            } else if drop_info.decl(n).is_some() {
                out.insert(drop_node_key(n));
            }
            if let Some(fs) = struct_fields.get(&qual).or_else(|| struct_fields.get(n)) {
                for (_, ft, _) in fs {
                    collect_type_drop_nodes(ft, crate_name, drop_info, struct_fields, enum_payloads, out, depth + 1);
                }
            }
            if let Some(ps) = enum_payloads.get(&qual).or_else(|| enum_payloads.get(n)) {
                for pt in ps {
                    collect_type_drop_nodes(pt, crate_name, drop_info, struct_fields, enum_payloads, out, depth + 1);
                }
            }
        }
        Type::Array(e, _) | Type::NamedArray(e, _) => {
            collect_type_drop_nodes(e, crate_name, drop_info, struct_fields, enum_payloads, out, depth + 1);
        }
        _ => {}
    }
}

fn collect_fn_drop_nodes(
    f: &FnDecl,
    drop_info: &DropInfo,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    out: &mut BTreeSet<String>,
) {
    for p in &f.params {
        if p.ownership != Ownership::View && !var_trivially_returned(&f.body, &p.name) {
            collect_type_drop_nodes(&p.ty, &f.crate_name, drop_info, struct_fields, enum_payloads, out, 0);
        }
    }
    collect_stmt_drop_nodes(&f.body, &f.crate_name, drop_info, struct_fields, enum_payloads, out);
}

fn collect_stmt_drop_nodes(
    stmts: &[Stmt],
    crate_name: &str,
    drop_info: &DropInfo,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                collect_type_drop_nodes(ty, crate_name, drop_info, struct_fields, enum_payloads, out, 0);
                collect_expr_drop_nodes(value, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
            StmtKind::LetMatch { ty, scrutinee, arms, .. } => {
                collect_type_drop_nodes(ty, crate_name, drop_info, struct_fields, enum_payloads, out, 0);
                collect_expr_drop_nodes(scrutinee, crate_name, drop_info, struct_fields, enum_payloads, out);
                for a in arms {
                    collect_stmt_drop_nodes(&a.body, crate_name, drop_info, struct_fields, enum_payloads, out);
                }
            }
            StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                collect_expr_drop_nodes(value, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_drop_nodes(index, crate_name, drop_info, struct_fields, enum_payloads, out);
                collect_expr_drop_nodes(value, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
            StmtKind::If { cond, then_body, else_body } => {
                collect_expr_drop_nodes(cond, crate_name, drop_info, struct_fields, enum_payloads, out);
                collect_stmt_drop_nodes(then_body, crate_name, drop_info, struct_fields, enum_payloads, out);
                collect_stmt_drop_nodes(else_body, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                collect_expr_drop_nodes(scrutinee, crate_name, drop_info, struct_fields, enum_payloads, out);
                for a in arms {
                    collect_stmt_drop_nodes(&a.body, crate_name, drop_info, struct_fields, enum_payloads, out);
                }
            }
            StmtKind::While { cond, body, .. } => {
                collect_expr_drop_nodes(cond, crate_name, drop_info, struct_fields, enum_payloads, out);
                collect_stmt_drop_nodes(body, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
            _ => {}
        }
    }
}

fn collect_expr_drop_nodes(
    e: &Expr,
    crate_name: &str,
    drop_info: &DropInfo,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    out: &mut BTreeSet<String>,
) {
    match &e.kind {
        ExprKind::StructLit { name, fields, type_args } => {
            let ty = if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic { name: name.clone(), args: type_args.clone() }
            };
            collect_type_drop_nodes(&ty, crate_name, drop_info, struct_fields, enum_payloads, out, 0);
            for (_, v) in fields {
                collect_expr_drop_nodes(v, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
        }
        ExprKind::EnumVariant { enum_name, payload, type_args, .. } => {
            let ty = if type_args.is_empty() {
                Type::Enum(enum_name.clone())
            } else {
                Type::Generic { name: enum_name.clone(), args: type_args.clone() }
            };
            collect_type_drop_nodes(&ty, crate_name, drop_info, struct_fields, enum_payloads, out, 0);
            if let Some(p) = payload {
                collect_expr_drop_nodes(p, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                collect_expr_drop_nodes(a, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_drop_nodes(receiver, crate_name, drop_info, struct_fields, enum_payloads, out);
            for a in args {
                collect_expr_drop_nodes(a, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            collect_expr_drop_nodes(l, crate_name, drop_info, struct_fields, enum_payloads, out);
            collect_expr_drop_nodes(r, crate_name, drop_info, struct_fields, enum_payloads, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            collect_expr_drop_nodes(x, crate_name, drop_info, struct_fields, enum_payloads, out);
        }
        ExprKind::IfExpr { cond, then_body, else_body } => {
            collect_expr_drop_nodes(cond, crate_name, drop_info, struct_fields, enum_payloads, out);
            collect_stmt_drop_nodes(then_body, crate_name, drop_info, struct_fields, enum_payloads, out);
            collect_stmt_drop_nodes(else_body, crate_name, drop_info, struct_fields, enum_payloads, out);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_drop_nodes(scrutinee, crate_name, drop_info, struct_fields, enum_payloads, out);
            for a in arms {
                collect_stmt_drop_nodes(&a.body, crate_name, drop_info, struct_fields, enum_payloads, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_param_frees(
    f: &FnDecl,
    drop_info: &DropInfo,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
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
        drop_info,
        struct_fields,
        enum_payloads,
        name_to_key,
        summaries,
        &mut aliases,
        &mut frees,
        &mut explicit,
    );
    (frees, explicit)
}

#[allow(clippy::too_many_arguments)]
fn scan_stmts_frees(
    stmts: &[Stmt],
    crate_name: &str,
    drop_info: &DropInfo,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    aliases: &mut HashMap<String, usize>,
    frees: &mut BTreeSet<usize>,
    explicit: &mut BTreeSet<usize>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value } => {
                scan_expr_frees(value, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
                if let ExprKind::Var(src) = &value.kind {
                    if let Some(&idx) = aliases.get(src) {
                        aliases.insert(name.clone(), idx);
                    }
                }
            }
            StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                scan_expr_frees(value, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                scan_expr_frees(index, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
                scan_expr_frees(value, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_expr_frees(cond, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
                scan_stmts_frees(then_body, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
                scan_stmts_frees(else_body, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
            StmtKind::While { cond, body, .. } => {
                scan_expr_frees(cond, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
                scan_stmts_frees(body, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                scan_expr_frees(scrutinee, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
                for a in arms {
                    scan_stmts_frees(&a.body, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_expr_frees(
    e: &Expr,
    crate_name: &str,
    drop_info: &DropInfo,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    aliases: &mut HashMap<String, usize>,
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
                scan_expr_frees(a, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            scan_expr_frees(receiver, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            for a in args {
                scan_expr_frees(a, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            scan_expr_frees(l, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            scan_expr_frees(r, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_expr_frees(x, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_expr_frees(x, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
        }
        ExprKind::StructLit { name, fields, type_args } => {
            let ty = if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic { name: name.clone(), args: type_args.clone() }
            };
            let frees_via_drop = drop_info.needs_drop(&ty)
                && drop_may_free(&ty, crate_name, drop_info, struct_fields, enum_payloads, 0);
            for (_, v) in fields {
                if frees_via_drop {
                    if let ExprKind::Var(vn) = &v.kind {
                        if let Some(&idx) = aliases.get(vn) {
                            frees.insert(idx);
                        }
                    }
                }
                scan_expr_frees(v, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
        }
        ExprKind::EnumVariant { enum_name, payload: Some(p), type_args, .. } => {
            let ty = if type_args.is_empty() {
                Type::Enum(enum_name.clone())
            } else {
                Type::Generic { name: enum_name.clone(), args: type_args.clone() }
            };
            if drop_info.needs_drop(&ty)
                && drop_may_free(&ty, crate_name, drop_info, struct_fields, enum_payloads, 0)
            {
                if let ExprKind::Var(vn) = &p.kind {
                    if let Some(&idx) = aliases.get(vn) {
                        frees.insert(idx);
                    }
                }
            }
            scan_expr_frees(p, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
        }
        ExprKind::IfExpr { cond, then_body, else_body } => {
            scan_expr_frees(cond, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            scan_stmts_frees(then_body, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            scan_stmts_frees(else_body, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            scan_expr_frees(scrutinee, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            for a in arms {
                scan_stmts_frees(&a.body, crate_name, drop_info, struct_fields, enum_payloads, name_to_key, summaries, aliases, frees, explicit);
            }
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

const MAX_RO_FIELD_DEPTH: usize = 16;

fn push_ro_field(
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    var: &str,
    path: String,
) {
    if path.is_empty() || path.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
        ro_vars.insert(var.to_string());
    } else {
        ro_fields.entry(var.to_string()).or_default().insert(path);
    }
}

fn extract_field_path(e: &Expr) -> Option<(String, Vec<String>)> {
    match &e.kind {
        ExprKind::Var(v) => Some((v.clone(), Vec::new())),
        ExprKind::FieldAccess(b, f) => {
            let (root, mut segs) = extract_field_path(b)?;
            segs.push(f.clone());
            Some((root, segs))
        }
        _ => None,
    }
}

fn scan_ro_summary(
    f: &FnDecl,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
) -> (RoReturn, BTreeMap<usize, RoWrite>) {
    let mut ro_vars = BTreeSet::new();
    let mut ro_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut arr_aliases: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for p in &f.params {
        if p.ownership == Ownership::View {
            ro_vars.insert(p.name.clone());
            if let Type::Struct(sn) | Type::Generic { name: sn, .. } = &p.ty {
                if struct_fields.contains_key(sn) {
                    let mut sf = BTreeSet::new();
                    collect_struct_slice_paths(sn, "", struct_fields, enum_payloads, &mut sf, &mut Vec::new());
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
        let prev_a: usize = arr_aliases.values().map(BTreeSet::len).sum();
        let prev_pw = param_writes.clone();
        let prev_rr = ret_ro.clone();
        scan_ro_stmts(
            &f.body,
            &f.crate_name,
            &f.ret_ty,
            &param_idx,
            struct_fields,
            enum_payloads,
            name_to_key,
            summaries,
            &mut ro_vars,
            &mut ro_fields,
            &mut arr_aliases,
            &mut ret_ro,
            &mut param_writes,
        );
        let cur_ro: Vec<String> = ro_vars.iter().cloned().collect();
        for v in cur_ro {
            if let Some(peers) = arr_aliases.get(&v).cloned() {
                for peer in peers {
                    ro_vars.insert(peer.clone());
                    if let Some(&pi) = param_idx.get(peer.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    }
                }
            }
        }
        let cur_f: usize = ro_fields.values().map(BTreeSet::len).sum();
        let cur_a: usize = arr_aliases.values().map(BTreeSet::len).sum();
        if ro_vars.len() == prev_v
            && cur_f == prev_f
            && cur_a == prev_a
            && param_writes == prev_pw
            && ret_ro == prev_rr
        {
            break;
        }
    }
    (ret_ro, param_writes)
}

#[allow(clippy::too_many_arguments)]
fn scan_ro_expr_calls(
    e: &Expr,
    crate_name: &str,
    ret_ty: &Type,
    param_idx: &HashMap<&str, usize>,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    arr_aliases: &mut BTreeMap<String, BTreeSet<String>>,
    ret_ro: &mut RoReturn,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                scan_ro_expr_calls(a, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            }
            if matches!(callee.as_str(), "slice.set" | "slice.store_u8") && args.len() == 3 {
                if expr_is_ro(&args[2], crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                    || !expr_ro_fields(&args[2], crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
                {
                    apply_ro_write_to_arg(&args[0], &RoWrite::Whole, param_idx, ro_vars, ro_fields, param_writes);
                }
            } else if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                if let Some(csum) = summaries.get(&ck) {
                    for (&pidx, pw) in &csum.param_ro_writes {
                        if let Some(arg) = args.get(pidx) {
                            apply_ro_write_to_arg(arg, pw, param_idx, ro_vars, ro_fields, param_writes);
                        }
                    }
                }
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            scan_ro_expr_calls(receiver, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            for a in args {
                scan_ro_expr_calls(a, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            scan_ro_expr_calls(l, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            scan_ro_expr_calls(r, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_ro_expr_calls(x, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_ro_expr_calls(x, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_ro_expr_calls(v, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            scan_ro_expr_calls(p, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
        }
        ExprKind::IfExpr { cond, then_body, else_body } => {
            scan_ro_expr_calls(cond, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            scan_ro_stmts(then_body, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            scan_ro_stmts(else_body, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            scan_ro_expr_calls(scrutinee, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            for a in arms {
                scan_ro_stmts(&a.body, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            }
        }
        _ => {}
    }
}

fn apply_ro_write_to_arg(
    arg: &Expr,
    pw: &RoWrite,
    param_idx: &HashMap<&str, usize>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    if matches!(pw, RoWrite::None) {
        return;
    }
    if let Some((root, segs)) = extract_field_path(arg) {
        let prefix = segs.join(".");
        match pw {
            RoWrite::Whole => {
                if prefix.is_empty() {
                    ro_vars.insert(root.clone());
                    if let Some(&pi) = param_idx.get(root.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    }
                } else {
                    push_ro_field(ro_vars, ro_fields, &root, prefix.clone());
                    if let Some(&pi) = param_idx.get(root.as_str()) {
                        if prefix.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else {
                            let mut set = BTreeSet::new();
                            set.insert(prefix);
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::StructFields(set));
                        }
                    }
                }
            }
            RoWrite::StructFields(fs) => {
                let mut prefixed = BTreeSet::new();
                let mut overflowed = false;
                for sub in fs {
                    let full = if prefix.is_empty() {
                        sub.clone()
                    } else {
                        format!("{}.{}", prefix, sub)
                    };
                    if full.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                        overflowed = true;
                        ro_vars.insert(root.clone());
                    } else {
                        push_ro_field(ro_vars, ro_fields, &root, full.clone());
                        prefixed.insert(full);
                    }
                }
                if let Some(&pi) = param_idx.get(root.as_str()) {
                    if overflowed {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    } else if !prefixed.is_empty() {
                        merge_ro_write(
                            param_writes.entry(pi).or_default(),
                            RoWrite::StructFields(prefixed),
                        );
                    }
                }
            }
            RoWrite::None => {}
        }
    } else if let Some(root) = root_var(arg) {
        ro_vars.insert(root.to_string());
        if let Some(&pi) = param_idx.get(root) {
            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_ro_stmts(
    stmts: &[Stmt],
    crate_name: &str,
    ret_ty: &Type,
    param_idx: &HashMap<&str, usize>,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    arr_aliases: &mut BTreeMap<String, BTreeSet<String>>,
    ret_ro: &mut RoReturn,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, ownership, value, .. } => {
                scan_ro_expr_calls(value, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                if let ExprKind::Call { callee, args, .. } = &value.kind {
                    if callee == "slice.from_array" {
                        if let Some(root) = args.first().and_then(root_var) {
                            arr_aliases.entry(root.to_string()).or_default().insert(name.clone());
                            arr_aliases.entry(name.clone()).or_default().insert(root.to_string());
                        }
                    }
                }
                if *ownership == Ownership::View
                    || expr_is_ro(value, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                {
                    ro_vars.insert(name.clone());
                }
                let rf = expr_ro_fields(value, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
                for path in rf {
                    push_ro_field(ro_vars, ro_fields, name, path);
                }
            }
            StmtKind::Assign { name, value } => {
                scan_ro_expr_calls(value, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                if let ExprKind::Call { callee, args, .. } = &value.kind {
                    if callee == "slice.from_array" {
                        if let Some(root) = args.first().and_then(root_var) {
                            arr_aliases.entry(root.to_string()).or_default().insert(name.clone());
                            arr_aliases.entry(name.clone()).or_default().insert(root.to_string());
                        }
                    }
                }
                if expr_is_ro(value, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields) {
                    ro_vars.insert(name.clone());
                }
                let rf = expr_ro_fields(value, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
                for path in rf {
                    push_ro_field(ro_vars, ro_fields, name, path);
                }
            }
            StmtKind::FieldAssign { target, fields, value } => {
                scan_ro_expr_calls(value, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                let rel = fields.join(".");
                let is_ro = expr_is_ro(value, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
                let rf = expr_ro_fields(value, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
                if is_ro {
                    push_ro_field(ro_vars, ro_fields, target, rel.clone());
                    if let Some(&pi) = param_idx.get(target.as_str()) {
                        if rel.is_empty() || rel.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else {
                            let mut set = BTreeSet::new();
                            set.insert(rel.clone());
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::StructFields(set));
                        }
                    }
                }
                if !rf.is_empty() {
                    let mut prefixed = BTreeSet::new();
                    let mut overflowed = false;
                    for sub in rf {
                        let p = if rel.is_empty() { sub } else { format!("{}.{}", rel, sub) };
                        if p.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                            overflowed = true;
                            ro_vars.insert(target.clone());
                        } else {
                            push_ro_field(ro_vars, ro_fields, target, p.clone());
                            prefixed.insert(p);
                        }
                    }
                    if let Some(&pi) = param_idx.get(target.as_str()) {
                        if overflowed {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else if !prefixed.is_empty() {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::StructFields(prefixed));
                        }
                    }
                }
            }
            StmtKind::IndexAssign { array, index, value } => {
                scan_ro_expr_calls(index, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                scan_ro_expr_calls(value, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                if expr_is_ro(value, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                    || !expr_ro_fields(value, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
                {
                    ro_vars.insert(array.clone());
                    if let Some(&pi) = param_idx.get(array.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    }
                }
            }
            StmtKind::Expr(e) => {
                scan_ro_expr_calls(e, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            }
            StmtKind::If { cond, then_body, else_body } => {
                scan_ro_expr_calls(cond, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                scan_ro_stmts(then_body, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                scan_ro_stmts(else_body, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            }
            StmtKind::While { cond, body, .. } => {
                scan_ro_expr_calls(cond, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                scan_ro_stmts(body, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
            }
            StmtKind::Match { scrutinee, arms } => {
                scan_ro_expr_calls(scrutinee, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                let scr_ro = expr_is_ro(scrutinee, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
                for a in arms {
                    if scr_ro {
                        if let Some(ref b) = a.binding {
                            ro_vars.insert(b.clone());
                        }
                    }
                    scan_ro_stmts(&a.body, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                }
            }
            StmtKind::LetMatch { name, ownership, scrutinee, arms, .. } => {
                scan_ro_expr_calls(scrutinee, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                if *ownership == Ownership::View {
                    ro_vars.insert(name.clone());
                }
                let scr_ro = expr_is_ro(scrutinee, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
                for a in arms {
                    if scr_ro {
                        if let Some(ref b) = a.binding {
                            ro_vars.insert(b.clone());
                        }
                    }
                    scan_ro_stmts(&a.body, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                    if let Some(Stmt { kind: StmtKind::Expr(ve), .. }) = a.body.last() {
                        if expr_is_ro(ve, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields) {
                            ro_vars.insert(name.clone());
                        }
                        let rf = expr_ro_fields(ve, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
                        for path in rf {
                            push_ro_field(ro_vars, ro_fields, name, path);
                        }
                    }
                }
            }
            StmtKind::Return(expr) => {
                scan_ro_expr_calls(expr, crate_name, ret_ty, param_idx, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields, arr_aliases, ret_ro, param_writes);
                let is_struct_ret = matches!(ret_ty, Type::Struct(_))
                    || matches!(ret_ty, Type::Generic { name, .. } if struct_fields.contains_key(name));
                if is_struct_ret {
                    let mut rf = expr_ro_fields(expr, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
                    if expr_is_ro(expr, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields) {
                        if let Type::Struct(sn) | Type::Generic { name: sn, .. } = ret_ty {
                            collect_struct_slice_paths(sn, "", struct_fields, enum_payloads, &mut rf, &mut Vec::new());
                        }
                    }
                    if !rf.is_empty() {
                        merge_ro_return(ret_ro, RoReturn::StructFields(rf));
                    }
                } else if ty_may_contain_slice(ret_ty, struct_fields, enum_payloads, &mut Vec::new())
                    && expr_is_ro(expr, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                {
                    merge_ro_return(ret_ro, RoReturn::Whole);
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expr_is_ro(
    e: &Expr,
    crate_name: &str,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    ro_vars: &BTreeSet<String>,
    ro_fields: &BTreeMap<String, BTreeSet<String>>,
) -> bool {
    match &e.kind {
        ExprKind::Str(_) => true,
        ExprKind::Var(v) => ro_vars.contains(v),
        ExprKind::FieldAccess(base, field) => {
            if expr_is_ro(base, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields) {
                return true;
            }
            let base_fields = expr_ro_fields(base, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields);
            let prefix = format!("{}.", field);
            base_fields.contains(field) || base_fields.iter().any(|f| f.starts_with(&prefix))
        }
        ExprKind::Index(base, _) => {
            expr_is_ro(base, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                || !expr_ro_fields(base, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
        }
        ExprKind::ArrayLit(xs) => xs.iter().any(|x| {
            expr_is_ro(x, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                || !expr_ro_fields(x, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
        }),
        ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) => {
            expr_is_ro(x, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                || !expr_ro_fields(x, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            expr_is_ro(p, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                || !expr_ro_fields(p, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
        }
        ExprKind::IfExpr { then_body, else_body, .. } => {
            let tail_ro = |body: &[Stmt]| {
                matches!(body.last(), Some(Stmt { kind: StmtKind::Expr(ve), .. })
                    if expr_is_ro(ve, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields))
            };
            tail_ro(then_body) || tail_ro(else_body)
        }
        ExprKind::MatchExpr { arms, .. } => arms.iter().any(|a| {
            matches!(a.body.last(), Some(Stmt { kind: StmtKind::Expr(ve), .. })
                if expr_is_ro(ve, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields))
        }),
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "slice.from_str" | "os.env" | "os.argv" => true,
            "slice.sub" | "slice.subslice" | "slice.from_array" | "slice.get" => args.first().is_some_and(|a| {
                expr_is_ro(a, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                    || !expr_ro_fields(a, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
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
                    expr_is_ro(a, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                        || !expr_ro_fields(a, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
                })
            }
        },
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn expr_ro_fields(
    e: &Expr,
    crate_name: &str,
    struct_fields: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enum_payloads: &HashMap<String, Vec<Type>>,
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
                            for sub in expr_ro_fields(init, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields) {
                                let p = format!("{}.{}", fname, sub);
                                if p.bytes().filter(|&b| b == b'.').count() < MAX_RO_FIELD_DEPTH {
                                    out.insert(p);
                                }
                            }
                            if expr_is_ro(init, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields) {
                                if let Type::Struct(sn) | Type::Generic { name: sn, .. } = fty {
                                    collect_struct_slice_paths(sn, fname, struct_fields, enum_payloads, &mut out, &mut Vec::new());
                                }
                            }
                        } else if expr_is_ro(init, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields)
                            || !expr_ro_fields(init, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields).is_empty()
                        {
                            out.insert(fname.clone());
                        }
                    }
                }
            }
        }
        ExprKind::FieldAccess(base, field) => {
            let dot = format!("{}.", field);
            for rel in expr_ro_fields(base, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields) {
                if let Some(rest) = rel.strip_prefix(&dot) {
                    out.insert(rest.to_string());
                }
            }
        }
        ExprKind::IfExpr { then_body, else_body, .. } => {
            for body in [then_body, else_body] {
                if let Some(Stmt { kind: StmtKind::Expr(ve), .. }) = body.last() {
                    out.extend(expr_ro_fields(ve, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields));
                }
            }
        }
        ExprKind::MatchExpr { arms, .. } => {
            for a in arms {
                if let Some(Stmt { kind: StmtKind::Expr(ve), .. }) = a.body.last() {
                    out.extend(expr_ro_fields(ve, crate_name, struct_fields, enum_payloads, name_to_key, summaries, ro_vars, ro_fields));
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

fn ty_may_contain_slice(
    ty: &Type,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enums: &HashMap<String, Vec<Type>>,
    visiting: &mut Vec<String>,
) -> bool {
    match ty {
        Type::Slice(_) | Type::TypeParam(_) => true,
        Type::Array(e, _) | Type::NamedArray(e, _) => ty_may_contain_slice(e, structs, enums, visiting),
        Type::Struct(sub) => {
            if visiting.iter().any(|s| s == sub) {
                return false;
            }
            visiting.push(sub.clone());
            let hit = structs
                .get(sub)
                .is_some_and(|fs| fs.iter().any(|(_, ft, _)| ty_may_contain_slice(ft, structs, enums, visiting)));
            visiting.pop();
            hit
        }
        Type::Enum(sub) => {
            if visiting.iter().any(|s| s == sub) {
                return false;
            }
            visiting.push(sub.clone());
            let hit = enums
                .get(sub)
                .is_some_and(|ps| ps.iter().any(|pt| ty_may_contain_slice(pt, structs, enums, visiting)));
            visiting.pop();
            hit
        }
        Type::Generic { name: sub, args } => {
            if args.iter().any(|a| ty_may_contain_slice(a, structs, enums, visiting)) {
                return true;
            }
            if visiting.iter().any(|s| s == sub) {
                return false;
            }
            visiting.push(sub.clone());
            let hit = if let Some(fs) = structs.get(sub) {
                fs.iter().any(|(_, ft, _)| ty_may_contain_slice(ft, structs, enums, visiting))
            } else if let Some(ps) = enums.get(sub) {
                ps.iter().any(|pt| ty_may_contain_slice(pt, structs, enums, visiting))
            } else {
                true
            };
            visiting.pop();
            hit
        }
        _ => false,
    }
}

fn collect_struct_slice_paths(
    sname: &str,
    prefix: &str,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enums: &HashMap<String, Vec<Type>>,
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
                Type::Slice(_) | Type::TypeParam(_) => {
                    out.insert(rel);
                }
                Type::Array(e, _) | Type::NamedArray(e, _) => {
                    if ty_may_contain_slice(e, structs, enums, &mut Vec::new()) {
                        out.insert(rel);
                    }
                }
                Type::Enum(_) => {
                    if ty_may_contain_slice(fty, structs, enums, &mut Vec::new()) {
                        out.insert(rel);
                    }
                }
                Type::Struct(sub) => {
                    collect_struct_slice_paths(sub, &rel, structs, enums, out, visiting);
                }
                Type::Generic { name: sub, .. } => {
                    if structs.contains_key(sub) {
                        collect_struct_slice_paths(sub, &rel, structs, enums, out, visiting);
                    } else if ty_may_contain_slice(fty, structs, enums, &mut Vec::new()) {
                        out.insert(rel);
                    }
                }
                _ => {}
            }
        }
    }
    visiting.pop();
}
