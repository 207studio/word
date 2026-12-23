pub mod cap;
pub use cap::{
    audit_program_effects, effect_permitted_by_budget, CrateCapPolicy, CrateEffectAudit,
    EffectAuditReport, EffectBudgetViolation,
};

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::*;
use word_ast::SourceMap;
use word_hash::{cap_policy_hash, proof_unit_hash_v2, CrateProofCache, ProofCache};
use word_smt::{prove_implication, Formula, LinExpr, ProveErr};

use crate::cap::{compute_transitive_effects, fn_canonical_key};

/// Maximum statically allowed slice/allocation length (256 MiB).
pub const MAX_SLICE_LEN: i128 = 268_435_456;

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub code: &'static str,
    pub crate_name: String,
    pub file: String,
    pub function: String,
    pub line: usize,
    pub col: usize,
    pub span: Span,
    pub message: String,
    pub violated_contract: Option<String>,
    pub counterexample: Option<BTreeMap<String, i128>>,
    pub repair_hint: String,
    pub fix_hint: Option<String>,
}

impl Diagnostic {
    pub fn fn_name(&self) -> &str {
        &self.function
    }

    pub fn hint(&self) -> &str {
        self.fix_hint.as_deref().unwrap_or(&self.repair_hint)
    }

    pub fn to_json(&self) -> String {
        let ce = match &self.counterexample {
            Some(map) => {
                let items: Vec<String> = map
                    .iter()
                    .map(|(k, v)| format!("\"{}\": {}", escape_json(k), v))
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            None => "null".to_string(),
        };
        let vc = match &self.violated_contract {
            Some(s) => format!("\"{}\"", escape_json(s)),
            None => "null".to_string(),
        };
        let fh = match &self.fix_hint {
            Some(s) => format!("\"{}\"", escape_json(s)),
            None => "null".to_string(),
        };
        format!(
            "{{\"code\": \"{}\", \"crate\": \"{}\", \"file\": \"{}\", \"fn\": \"{}\", \"line\": {}, \"col\": {}, \"msg\": \"{}\", \"violated\": {}, \"counterexample\": {}, \"repair_hint\": \"{}\", \"fix_hint\": {}}}",
            self.code,
            escape_json(&self.crate_name),
            escape_json(&self.file),
            escape_json(&self.function),
            self.line,
            self.col,
            escape_json(&self.message),
            vc,
            ce,
            escape_json(&self.repair_hint),
            fh
        )
    }
}

fn escape_json(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
}

#[derive(Debug, Clone)]
pub struct VerifyReport {
    pub total_functions: usize,
    pub cached_hits: usize,
    pub proven_obligations: usize,
    pub eliminated_bounds_checks: usize,
    pub eliminated_div_checks: usize,
    #[allow(dead_code)]
    pub proof_hashes: BTreeMap<String, String>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConstVal {
    Int(i64),
    Bool(bool),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConstEvalMark {
    Visiting,
    Done,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ResourceStatus {
    Live(String),
    Consumed(usize),
}

impl ResourceStatus {
    /// Line-agnostic linear state comparison (DX #3): two `Consumed(_)` states match
    /// regardless of which source line consumed the resource in each branch.
    fn same_state(&self, other: &Self) -> bool {
        match (self, other) {
            (ResourceStatus::Live(a), ResourceStatus::Live(b)) => a == b,
            (ResourceStatus::Consumed(_), ResourceStatus::Consumed(_)) => true,
            _ => false,
        }
    }
}

#[derive(Debug, Clone)]
struct ExprInfo {
    lin: Option<LinExpr>,
    ty: Option<Type>,
    slice_len: Option<LinExpr>,
    is_view: bool,
    /// Relative field paths within a returned/evaluated struct that hold a read-only `view` slice.
    ro_struct_fields: BTreeSet<String>,
    /// Relative field paths within a returned struct expression (e.g. from a call) -> fresh SSA var.
    struct_field_ssas: BTreeMap<String, String>,
    /// Backing `mem.alloc` buffer variable(s) from which this slice expression was derived.
    buf_origins: BTreeSet<String>,
    /// True if this slice expression derives from a buffer that has already been freed (or may be freed).
    is_freed_slice: bool,
}

impl ExprInfo {
    fn none() -> Self {
        Self {
            lin: None,
            ty: None,
            slice_len: None,
            is_view: false,
            ro_struct_fields: BTreeSet::new(),
            struct_field_ssas: BTreeMap::new(),
            buf_origins: BTreeSet::new(),
            is_freed_slice: false,
        }
    }

    fn with_lin(lin: LinExpr, ty: Type) -> Self {
        Self {
            lin: Some(lin),
            ty: Some(ty),
            slice_len: None,
            is_view: false,
            ro_struct_fields: BTreeSet::new(),
            struct_field_ssas: BTreeMap::new(),
            buf_origins: BTreeSet::new(),
            is_freed_slice: false,
        }
    }

    fn with_ty(ty: Type) -> Self {
        Self {
            lin: None,
            ty: Some(ty),
            slice_len: None,
            is_view: false,
            ro_struct_fields: BTreeSet::new(),
            struct_field_ssas: BTreeMap::new(),
            buf_origins: BTreeSet::new(),
            is_freed_slice: false,
        }
    }
}

#[derive(Debug, Clone)]
struct VerifyState {
    ssa_map: HashMap<String, String>,
    var_types: HashMap<String, Type>,
    var_ownership: HashMap<String, Ownership>,
    /// Tracks keys in `ssa_map` that represent `Slice<T>` lengths (`*.len`) so merges/havocs
    /// preserve `0 <= len <= MAX_SLICE_LEN`.
    slice_len_keys: HashSet<String>,
    /// Tracks struct field paths (e.g. `pkt.data`) initialized/assigned from a read-only `view` slice
    /// so storing a `view Slice<T>` in a struct cannot launder mutability.
    view_fields: HashSet<String>,
    /// Tracks enum variables carrying a read-only (`view`/`.rodata`) slice payload (directly or
    /// via a struct/nested enum/function return) to prevent mutability laundering via `match`.
    ro_enum_vars: HashSet<String>,
    buf_caps: HashMap<String, LinExpr>,
    /// Maps slice variables / field paths to the backing buffer variable(s) they derive from.
    slice_buf_origin: BTreeMap<String, BTreeSet<String>>,
    /// Buffer variables that have been freed (or possibly freed along a branch/loop).
    freed_bufs: BTreeSet<String>,
    /// Slice variables / field paths invalidated because a backing buffer was freed.
    freed_slices: BTreeSet<String>,
    argc_ssa: Option<String>,
    linear_state: HashMap<String, (String, Ownership, ResourceStatus)>,
    path_conds: Vec<Formula>,
    break_states: Vec<BreakExitState>,
    active_loop_invs: Vec<Vec<Expr>>,
    ssa_counter: usize,
    proven_obligations: usize,
    eliminated_bounds_checks: usize,
    eliminated_div_checks: usize,
}

#[derive(Clone, Debug)]
struct BreakExitState {
    linear_state: HashMap<String, (String, Ownership, ResourceStatus)>,
    view_vars: BTreeSet<String>,
    view_fields: BTreeSet<String>,
    ro_enum_vars: BTreeSet<String>,
    freed_bufs: BTreeSet<String>,
    freed_slices: BTreeSet<String>,
    slice_buf_origin: BTreeMap<String, BTreeSet<String>>,
}

impl VerifyState {
    fn new() -> Self {
        Self {
            ssa_map: HashMap::new(),
            var_types: HashMap::new(),
            var_ownership: HashMap::new(),
            slice_len_keys: HashSet::new(),
            view_fields: HashSet::new(),
            ro_enum_vars: HashSet::new(),
            buf_caps: HashMap::new(),
            slice_buf_origin: BTreeMap::new(),
            freed_bufs: BTreeSet::new(),
            freed_slices: BTreeSet::new(),
            argc_ssa: None,
            linear_state: HashMap::new(),
            path_conds: Vec::new(),
            break_states: Vec::new(),
            active_loop_invs: Vec::new(),
            ssa_counter: 0,
            proven_obligations: 0,
            eliminated_bounds_checks: 0,
            eliminated_div_checks: 0,
        }
    }

    fn fresh(&mut self, base: &str) -> String {
        self.ssa_counter += 1;
        format!("{}#{}", base, self.ssa_counter)
    }

    fn current_ssa(&self, var: &str) -> String {
        self.ssa_map
            .get(var)
            .cloned()
            .unwrap_or_else(|| var.to_string())
    }

    fn mark_buf_freed(&mut self, buf: &str) {
        self.buf_caps.remove(buf);
        self.freed_bufs.insert(buf.to_string());
        let derived: Vec<String> = self
            .slice_buf_origin
            .iter()
            .filter_map(|(slice_key, origins)| {
                if origins.contains(buf) {
                    Some(slice_key.clone())
                } else {
                    None
                }
            })
            .collect();
        for sk in derived {
            self.freed_slices.insert(sk);
        }
    }

    fn is_slice_freed(&self, key: &str) -> bool {
        if self.freed_slices.contains(key) {
            return true;
        }
        if let Some(origins) = self.slice_buf_origin.get(key) {
            if origins.iter().any(|b| self.freed_bufs.contains(b)) {
                return true;
            }
        }
        false
    }

    fn clear_struct_prefix_meta(&mut self, prefix: &str) {
        let dot = format!("{}.", prefix);
        self.view_fields
            .retain(|k| k != prefix && !k.starts_with(&dot));
        self.slice_buf_origin
            .retain(|k, _| k != prefix && !k.starts_with(&dot));
        self.freed_slices
            .retain(|k| k != prefix && !k.starts_with(&dot));
    }

    fn collect_struct_ro_fields(&self, prefix: &str) -> BTreeSet<String> {
        let dot = format!("{}.", prefix);
        let mut out = BTreeSet::new();
        for k in &self.view_fields {
            if let Some(rel) = k.strip_prefix(&dot) {
                out.insert(rel.to_string());
            }
        }
        out
    }

    fn collect_struct_buf_origins(&self, prefix: &str) -> (BTreeSet<String>, bool) {
        let dot = format!("{}.", prefix);
        let mut origins = BTreeSet::new();
        let mut freed = false;
        for (k, origs) in &self.slice_buf_origin {
            if k == prefix || k.starts_with(&dot) {
                for b in origs {
                    if self.freed_bufs.contains(b) {
                        freed = true;
                    }
                    origins.insert(b.clone());
                }
            }
        }
        for k in &self.freed_slices {
            if k == prefix || k.starts_with(&dot) {
                freed = true;
            }
        }
        (origins, freed)
    }

    fn snapshot_break_state(&self) -> BreakExitState {
        let view_vars: BTreeSet<String> = self
            .var_ownership
            .iter()
            .filter_map(|(k, o)| if *o == Ownership::View { Some(k.clone()) } else { None })
            .collect();
        BreakExitState {
            linear_state: self.linear_state.clone(),
            view_vars,
            view_fields: self.view_fields.iter().cloned().collect(),
            ro_enum_vars: self.ro_enum_vars.iter().cloned().collect(),
            freed_bufs: self.freed_bufs.clone(),
            freed_slices: self.freed_slices.clone(),
            slice_buf_origin: self.slice_buf_origin.clone(),
        }
    }

    fn restore_shadowed_var(&mut self, outer: &VerifyState, bname: &str) {
        let dot = format!("{}.", bname);
        self.ssa_map.retain(|k, _| k != bname && !k.starts_with(&dot));
        for (k, v) in &outer.ssa_map {
            if k == bname || k.starts_with(&dot) {
                self.ssa_map.insert(k.clone(), v.clone());
            }
        }
        self.var_types.remove(bname);
        if let Some(t) = outer.var_types.get(bname) {
            self.var_types.insert(bname.to_string(), t.clone());
        }
        self.var_ownership.remove(bname);
        if let Some(o) = outer.var_ownership.get(bname) {
            self.var_ownership.insert(bname.to_string(), *o);
        }
        self.ro_enum_vars.remove(bname);
        if outer.ro_enum_vars.contains(bname) {
            self.ro_enum_vars.insert(bname.to_string());
        }
        self.view_fields.retain(|k| k != bname && !k.starts_with(&dot));
        for k in &outer.view_fields {
            if k == bname || k.starts_with(&dot) {
                self.view_fields.insert(k.clone());
            }
        }
        self.slice_len_keys.retain(|k| k != bname && !k.starts_with(&dot));
        for k in &outer.slice_len_keys {
            if k == bname || k.starts_with(&dot) {
                self.slice_len_keys.insert(k.clone());
            }
        }
        self.buf_caps.remove(bname);
        if let Some(c) = outer.buf_caps.get(bname) {
            self.buf_caps.insert(bname.to_string(), c.clone());
        }
        self.freed_bufs.remove(bname);
        if outer.freed_bufs.contains(bname) {
            self.freed_bufs.insert(bname.to_string());
        }
        self.slice_buf_origin
            .retain(|k, _| k != bname && !k.starts_with(&dot));
        for (k, v) in &outer.slice_buf_origin {
            if k == bname || k.starts_with(&dot) {
                self.slice_buf_origin.insert(k.clone(), v.clone());
            }
        }
        self.freed_slices.retain(|k| k != bname && !k.starts_with(&dot));
        for k in &outer.freed_slices {
            if k == bname || k.starts_with(&dot) {
                self.freed_slices.insert(k.clone());
            }
        }
        self.linear_state.remove(bname);
        if let Some(l) = outer.linear_state.get(bname) {
            self.linear_state.insert(bname.to_string(), l.clone());
        }
    }

    fn assume_i64_range(&mut self, var: &str) {
        self.path_conds
            .push(Formula::ge(LinExpr::var(var), LinExpr::constant(i64::MIN as i128)));
        self.path_conds
            .push(Formula::le(LinExpr::var(var), LinExpr::constant(i64::MAX as i128)));
    }

    fn assume_u8_range(&mut self, var: &str) {
        self.path_conds
            .push(Formula::ge(LinExpr::var(var), LinExpr::constant(0)));
        self.path_conds
            .push(Formula::le(LinExpr::var(var), LinExpr::constant(255)));
    }

    fn assume_slice_len_range(&mut self, var: &str) {
        self.path_conds
            .push(Formula::ge(LinExpr::var(var), LinExpr::constant(0)));
        self.path_conds
            .push(Formula::le(LinExpr::var(var), LinExpr::constant(MAX_SLICE_LEN)));
    }
}

pub struct Verifier<'a> {
    program: &'a Program,
    target: String,
    sourcemap: Option<SourceMap>,
    cap_policy: CrateCapPolicy,
    dep_abi_hashes: BTreeMap<String, String>,
    fn_sigs: HashMap<String, &'a FnDecl>,
    fn_trans_effects: BTreeMap<String, BTreeSet<String>>,
    /// Conservative fixed-point summary: true if a `Slice`-returning function may return `.rodata`
    /// or a read-only `view` slice (prevents mutability laundering across function calls).
    fn_returns_ro_slice: BTreeMap<String, bool>,
    /// Conservative fixed-point summary: relative field paths of a returned struct that may hold
    /// a read-only `view`/`.rodata` slice.
    fn_returns_ro_struct_fields: BTreeMap<String, BTreeSet<String>>,
    /// Conservative fixed-point summary: true if an `Enum`-returning function may embed a
    /// read-only `view`/`.rodata` slice payload (prevents mutability laundering via payload enums).
    fn_returns_ro_enum: BTreeMap<String, bool>,
    /// Conservative fixed-point summary: for each function and mutable struct param index,
    /// relative field paths that may be assigned a read-only `view`/`.rodata` slice.
    fn_writes_ro_to_param_fields: BTreeMap<String, BTreeMap<usize, BTreeSet<String>>>,
    /// Lookup map from unqualified/qualified function name to canonical key.
    fn_name_to_key: BTreeMap<String, String>,
    /// Conservative fixed-point summary: parameter indices freed via `mem.free` inside a function.
    fn_frees_params: BTreeMap<String, BTreeSet<usize>>,
    resource_states: HashMap<String, HashSet<String>>,
    structs: HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enums: HashMap<String, HashMap<String, EnumVariantDecl>>,
    enum_order: HashMap<String, Vec<String>>,
    enum_discs: HashMap<String, Vec<i64>>,
    const_env: BTreeMap<String, ConstVal>,
    const_types: BTreeMap<String, Type>,
    consts_evaluated: bool,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> Verifier<'a> {
    pub fn new(program: &'a Program) -> Self {
        Self::new_for_target(program, "linux-x64")
    }

    pub fn new_for_target(program: &'a Program, target: &str) -> Self {
        let mut fn_sigs = HashMap::new();
        for f in &program.functions {
            fn_sigs.insert(f.name.clone(), f);
            if !f.crate_name.is_empty() {
                fn_sigs.insert(format!("{}::{}", f.crate_name, f.name), f);
            }
        }
        let mut resource_states = HashMap::new();
        for r in &program.resources {
            let states: HashSet<String> = r.states.iter().cloned().collect();
            resource_states.insert(r.name.clone(), states.clone());
            if !r.crate_name.is_empty() {
                resource_states.insert(format!("{}::{}", r.crate_name, r.name), states);
            }
        }
        let mut structs = HashMap::new();
        for s in &program.structs {
            let mut entries = Vec::with_capacity(s.fields.len());
            for (i, (fname, fty)) in s.fields.iter().enumerate() {
                let def = s.defaults.get(i).cloned().flatten();
                entries.push((fname.clone(), fty.clone(), def));
            }
            structs.insert(s.name.clone(), entries.clone());
            if !s.crate_name.is_empty() {
                structs.insert(format!("{}::{}", s.crate_name, s.name), entries);
            }
        }
        let mut enums = HashMap::new();
        let mut enum_order = HashMap::new();
        let mut enum_discs = HashMap::new();
        for e in &program.enums {
            let mut map = HashMap::new();
            let mut order = Vec::with_capacity(e.variants.len());
            let mut discs = Vec::with_capacity(e.variants.len());
            for vdecl in &e.variants {
                map.insert(vdecl.name.clone(), vdecl.clone());
                order.push(vdecl.name.clone());
                discs.push(vdecl.discriminant);
            }
            enums.insert(e.name.clone(), map.clone());
            enum_order.insert(e.name.clone(), order.clone());
            enum_discs.insert(e.name.clone(), discs.clone());
            if !e.crate_name.is_empty() {
                let qual = format!("{}::{}", e.crate_name, e.name);
                enums.insert(qual.clone(), map);
                enum_order.insert(qual.clone(), order);
                enum_discs.insert(qual, discs);
            }
        }
        let (_, fn_trans_effects, _) = compute_transitive_effects(program);
        let (
            fn_returns_ro_slice,
            fn_returns_ro_struct_fields,
            fn_returns_ro_enum,
            fn_writes_ro_to_param_fields,
        ) = compute_ro_return_summaries(program, &structs, &enums);
        let mut fn_name_to_key: BTreeMap<String, String> = BTreeMap::new();
        for f in &program.functions {
            let key = fn_canonical_key(f);
            fn_name_to_key.insert(key.clone(), key.clone());
            fn_name_to_key.entry(f.name.clone()).or_insert(key);
        }
        let fn_frees_params = compute_fn_frees_params(program);
        Self {
            program,
            target: target.to_string(),
            sourcemap: None,
            cap_policy: CrateCapPolicy::unrestricted(),
            dep_abi_hashes: BTreeMap::new(),
            fn_sigs,
            fn_trans_effects,
            fn_returns_ro_slice,
            fn_returns_ro_struct_fields,
            fn_returns_ro_enum,
            fn_writes_ro_to_param_fields,
            fn_name_to_key,
            fn_frees_params,
            resource_states,
            structs,
            enums,
            enum_order,
            enum_discs,
            const_env: BTreeMap::new(),
            const_types: BTreeMap::new(),
            consts_evaluated: false,
            diagnostics: Vec::new(),
        }
    }

    pub fn with_sourcemap(mut self, sm: &SourceMap) -> Self {
        self.sourcemap = Some(sm.clone());
        self
    }

    pub fn with_cap_policy(mut self, policy: CrateCapPolicy) -> Self {
        self.cap_policy = policy;
        self
    }

    pub fn with_crate_budgets(mut self, budgets: BTreeMap<String, BTreeSet<String>>) -> Self {
        self.cap_policy.crate_budgets = budgets;
        self
    }

    pub fn with_dep_abi_hashes(mut self, dep_abi_hashes: BTreeMap<String, String>) -> Self {
        self.dep_abi_hashes = dep_abi_hashes;
        self
    }

    fn resolve_location(&self, fallback_crate: &str, span: &Span) -> (String, String) {
        if let Some(ref sm) = self.sourcemap {
            if let Some((cname, path)) = sm.get(span.file_id) {
                let resolved_crate = if !cname.is_empty() {
                    cname.to_string()
                } else if !fallback_crate.is_empty() {
                    fallback_crate.to_string()
                } else {
                    self.cap_policy.crate_name.clone()
                };
                return (resolved_crate, path.to_string());
            }
        }
        let resolved_crate = if !fallback_crate.is_empty() {
            fallback_crate.to_string()
        } else {
            self.cap_policy.crate_name.clone()
        };
        (resolved_crate, String::new())
    }

    fn emit_diag(
        &mut self,
        code: &'static str,
        fn_name: &str,
        crate_hint: &str,
        span: &Span,
        message: String,
        violated_contract: Option<String>,
        counterexample: Option<BTreeMap<String, i128>>,
        hint: String,
    ) {
        let (crate_name, file) = self.resolve_location(crate_hint, span);
        self.diagnostics.push(Diagnostic {
            code,
            crate_name,
            file,
            function: fn_name.to_string(),
            line: span.line,
            col: span.col,
            span: *span,
            message,
            violated_contract,
            counterexample,
            repair_hint: hint.clone(),
            fix_hint: Some(hint),
        });
    }

    fn emit_fn_diag(
        &mut self,
        f: &FnDecl,
        code: &'static str,
        span: &Span,
        message: String,
        violated_contract: Option<String>,
        counterexample: Option<BTreeMap<String, i128>>,
        hint: String,
    ) {
        self.emit_diag(
            code,
            &f.name,
            &f.crate_name,
            span,
            message,
            violated_contract,
            counterexample,
            hint,
        );
    }

    fn owning_crate_for<'b>(&'b self, f: &'b FnDecl) -> &'b str {
        if !f.crate_name.is_empty() {
            &f.crate_name
        } else {
            &self.cap_policy.crate_name
        }
    }

    fn cap_hash_for_fn(&self, f: &FnDecl) -> String {
        let cname = self.owning_crate_for(f);
        cap_policy_hash(self.cap_policy.budget_for_crate(cname))
    }

    fn proof_hash_for_fn(&self, f: &FnDecl) -> String {
        let cap_hash = self.cap_hash_for_fn(f);
        proof_unit_hash_v2(
            f,
            self.program,
            &self.target,
            &cap_hash,
            &self.dep_abi_hashes,
        )
    }

    /// Evaluates all top-level `const` declarations in DAG order with cycle detection,
    /// checked i64 arithmetic, checked shift bounds, and checked div-by-0.
    fn ensure_consts_evaluated(&mut self) {
        if self.consts_evaluated {
            return;
        }
        self.consts_evaluated = true;

        let mut decl_map: BTreeMap<String, &'a ConstDecl> = BTreeMap::new();
        for c in &self.program.consts {
            decl_map.insert(c.name.clone(), c);
            if !c.crate_name.is_empty() {
                decl_map.insert(format!("{}::{}", c.crate_name, c.name), c);
            }
        }

        let mut marks: BTreeMap<String, ConstEvalMark> = BTreeMap::new();
        for c in &self.program.consts {
            let _ = self.eval_const_decl(c, &decl_map, &mut marks);
        }

        // Resolve NamedArray field types inside structs now that const_env is populated.
        let struct_keys: Vec<String> = self.structs.keys().cloned().collect();
        for skey in struct_keys {
            if let Some(fields) = self.structs.get(&skey).cloned() {
                let mut resolved_fields = Vec::with_capacity(fields.len());
                for (fname, fty, def) in fields {
                    let rty = self.resolve_type(&fty, "<struct>", "", &Span::new(0, 0));
                    resolved_fields.push((fname, rty, def));
                }
                self.structs.insert(skey, resolved_fields);
            }
        }
    }

    fn eval_const_decl(
        &mut self,
        c: &'a ConstDecl,
        decl_map: &BTreeMap<String, &'a ConstDecl>,
        marks: &mut BTreeMap<String, ConstEvalMark>,
    ) -> Option<ConstVal> {
        let key = c.name.clone();
        if let Some(&v) = self.const_env.get(&key) {
            return Some(v);
        }
        match marks.get(&key) {
            Some(ConstEvalMark::Visiting) => {
                self.emit_diag(
                    "E_CONST_CYCLE",
                    &format!("const {}", c.name),
                    &c.crate_name,
                    &c.span,
                    format!("cyclic constant dependency detected while evaluating `{}`", c.name),
                    Some(format!("const {} must form an acyclic DAG", c.name)),
                    None,
                    format!("break the circular reference involving `const {}`", c.name),
                );
                return None;
            }
            Some(ConstEvalMark::Done) => return None,
            None => {}
        }

        marks.insert(key.clone(), ConstEvalMark::Visiting);
        let val = self.eval_const_expr(&c.value, c, decl_map, marks);
        marks.insert(key.clone(), ConstEvalMark::Done);

        if let Some(v) = val {
            match (&c.ty, v) {
                (Type::I64, ConstVal::Int(_)) | (Type::Bool, ConstVal::Bool(_)) => {
                    self.const_env.insert(c.name.clone(), v);
                    self.const_types.insert(c.name.clone(), c.ty.clone());
                    if !c.crate_name.is_empty() {
                        let qual = format!("{}::{}", c.crate_name, c.name);
                        self.const_env.insert(qual.clone(), v);
                        self.const_types.insert(qual, c.ty.clone());
                    }
                    Some(v)
                }
                (Type::U8, ConstVal::Int(n)) => {
                    if (0..=255).contains(&n) {
                        self.const_env.insert(c.name.clone(), v);
                        self.const_types.insert(c.name.clone(), Type::U8);
                        if !c.crate_name.is_empty() {
                            let qual = format!("{}::{}", c.crate_name, c.name);
                            self.const_env.insert(qual.clone(), v);
                            self.const_types.insert(qual, Type::U8);
                        }
                        Some(v)
                    } else {
                        self.emit_diag(
                            "E_CONST_OVERFLOW",
                            &format!("const {}", c.name),
                            &c.crate_name,
                            &c.span,
                            format!("const `{}: u8` value {} is outside valid u8 range [0, 255]", c.name, n),
                            Some(format!("0 <= {} <= 255", c.name)),
                            None,
                            format!("change `{}` value to fit in 0..=255 or use `i64`", c.name),
                        );
                        None
                    }
                }
                (Type::Enum(ename), ConstVal::Int(n)) => {
                    let valid = self
                        .enum_discs
                        .get(ename)
                        .map(|ds| ds.contains(&n))
                        .unwrap_or(false);
                    if valid {
                        self.const_env.insert(c.name.clone(), v);
                        self.const_types.insert(c.name.clone(), c.ty.clone());
                        Some(v)
                    } else {
                        self.emit_diag(
                            "E_TYPE_MISMATCH",
                            &format!("const {}", c.name),
                            &c.crate_name,
                            &c.span,
                            format!("const `{}` value {} is not a valid discriminant of enum `{}`", c.name, n, ename),
                            None,
                            None,
                            format!("use a valid variant of enum `{}`", ename),
                        );
                        None
                    }
                }
                _ => {
                    self.emit_diag(
                        "E_TYPE_MISMATCH",
                        &format!("const {}", c.name),
                        &c.crate_name,
                        &c.span,
                        format!("const `{}` initializer does not match declared type `{}`", c.name, c.ty.display()),
                        None,
                        None,
                        format!("change initializer or declared type of `const {}`", c.name),
                    );
                    None
                }
            }
        } else {
            None
        }
    }

    fn eval_const_expr(
        &mut self,
        expr: &Expr,
        owner: &'a ConstDecl,
        decl_map: &BTreeMap<String, &'a ConstDecl>,
        marks: &mut BTreeMap<String, ConstEvalMark>,
    ) -> Option<ConstVal> {
        let ctx_fn = format!("const {}", owner.name);
        match &expr.kind {
            ExprKind::Int(n) => Some(ConstVal::Int(*n)),
            ExprKind::Bool(b) => Some(ConstVal::Bool(*b)),
            ExprKind::EnumVariant { enum_name, variant, payload } => {
                if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)) {
                    if payload.is_some() || vdecl.payload.is_some() {
                        self.emit_diag(
                            "E_CONST_INVALID",
                            &ctx_fn,
                            &owner.crate_name,
                            &expr.span,
                            format!(
                                "payload enum variant `{}::{}` cannot be used as an integer `const` value",
                                enum_name, variant
                            ),
                            None,
                            None,
                            "use unit enum variants or integer/bool expressions in `const` declarations".to_string(),
                        );
                        return None;
                    }
                    Some(ConstVal::Int(vdecl.discriminant))
                } else {
                    self.emit_diag(
                        "E_UNKNOWN_VARIANT",
                        &ctx_fn,
                        &owner.crate_name,
                        &expr.span,
                        format!("unknown enum variant `{}::{}` in const `{}`", enum_name, variant, owner.name),
                        None,
                        None,
                        format!("use a declared variant of enum `{}`", enum_name),
                    );
                    None
                }
            }
            ExprKind::Var(name) => {
                if let Some(&v) = self.const_env.get(name) {
                    return Some(v);
                }
                if let Some(&dep_decl) = decl_map.get(name) {
                    self.eval_const_decl(dep_decl, decl_map, marks)
                } else {
                    self.emit_diag(
                        "E_UNRESOLVED_CONST",
                        &ctx_fn,
                        &owner.crate_name,
                        &expr.span,
                        format!("unresolved constant `{}` referenced in `const {}`", name, owner.name),
                        None,
                        None,
                        format!("define `const {}: i64 = ...` or import it via `use`", name),
                    );
                    None
                }
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let v = self.eval_const_expr(inner, owner, decl_map, marks)?;
                match v {
                    ConstVal::Int(n) => match n.checked_neg() {
                        Some(res) => Some(ConstVal::Int(res)),
                        None => {
                            self.emit_diag(
                                "E_CONST_OVERFLOW",
                                &ctx_fn,
                                &owner.crate_name,
                                &expr.span,
                                format!("64-bit signed integer overflow negating `{}` in `const {}`", expr.to_source(), owner.name),
                                Some("INT64_MIN <= expr <= INT64_MAX".to_string()),
                                None,
                                "keep constant negation within signed 64-bit bounds".to_string(),
                            );
                            None
                        }
                    },
                    ConstVal::Bool(_) => {
                        self.emit_diag(
                            "E_TYPE_MISMATCH",
                            &ctx_fn,
                            &owner.crate_name,
                            &expr.span,
                            format!("cannot apply unary `-` to bool in `const {}`", owner.name),
                            None,
                            None,
                            "use `!` to negate boolean constants".to_string(),
                        );
                        None
                    }
                }
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                let v = self.eval_const_expr(inner, owner, decl_map, marks)?;
                match v {
                    ConstVal::Bool(b) => Some(ConstVal::Bool(!b)),
                    ConstVal::Int(_) => {
                        self.emit_diag(
                            "E_TYPE_MISMATCH",
                            &ctx_fn,
                            &owner.crate_name,
                            &expr.span,
                            format!("cannot apply `!` to integer in `const {}`", owner.name),
                            None,
                            None,
                            "apply `!` only to boolean expressions".to_string(),
                        );
                        None
                    }
                }
            }
            ExprKind::BinOp(op, l, r) => {
                let lv = self.eval_const_expr(l, owner, decl_map, marks)?;
                let rv = self.eval_const_expr(r, owner, decl_map, marks)?;
                match (lv, rv) {
                    (ConstVal::Int(a), ConstVal::Int(b)) => match op {
                        BinOp::Add => match a.checked_add(b) {
                            Some(res) => Some(ConstVal::Int(res)),
                            None => {
                                self.emit_diag(
                                    "E_CONST_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("64-bit signed integer overflow in `const {}`: {} + {}", owner.name, a, b),
                                    Some("INT64_MIN <= a + b <= INT64_MAX".to_string()),
                                    None,
                                    "reduce constant operands to fit within signed 64-bit range".to_string(),
                                );
                                None
                            }
                        },
                        BinOp::Sub => match a.checked_sub(b) {
                            Some(res) => Some(ConstVal::Int(res)),
                            None => {
                                self.emit_diag(
                                    "E_CONST_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("64-bit signed integer overflow in `const {}`: {} - {}", owner.name, a, b),
                                    Some("INT64_MIN <= a - b <= INT64_MAX".to_string()),
                                    None,
                                    "reduce constant operands to fit within signed 64-bit range".to_string(),
                                );
                                None
                            }
                        },
                        BinOp::Mul => match a.checked_mul(b) {
                            Some(res) => Some(ConstVal::Int(res)),
                            None => {
                                self.emit_diag(
                                    "E_CONST_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("64-bit signed integer overflow in `const {}`: {} * {}", owner.name, a, b),
                                    Some("INT64_MIN <= a * b <= INT64_MAX".to_string()),
                                    None,
                                    "reduce constant factors to fit within signed 64-bit range".to_string(),
                                );
                                None
                            }
                        },
                        BinOp::Div => {
                            if b == 0 {
                                self.emit_diag(
                                    "E_DIV_BY_ZERO",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("division by zero in `const {}`", owner.name),
                                    Some("divisor != 0".to_string()),
                                    None,
                                    "use a non-zero constant divisor".to_string(),
                                );
                                None
                            } else {
                                match a.checked_div(b) {
                                    Some(res) => Some(ConstVal::Int(res)),
                                    None => {
                                        self.emit_diag(
                                            "E_CONST_OVERFLOW",
                                            &ctx_fn,
                                            &owner.crate_name,
                                            &expr.span,
                                            format!("signed division overflow (INT64_MIN / -1) in `const {}`", owner.name),
                                            Some("!(a == INT64_MIN && b == -1)".to_string()),
                                            None,
                                            "avoid dividing INT64_MIN by -1".to_string(),
                                        );
                                        None
                                    }
                                }
                            }
                        }
                        BinOp::Mod => {
                            if b == 0 {
                                self.emit_diag(
                                    "E_DIV_BY_ZERO",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("modulo by zero in `const {}`", owner.name),
                                    Some("divisor != 0".to_string()),
                                    None,
                                    "use a non-zero constant divisor".to_string(),
                                );
                                None
                            } else {
                                match a.checked_rem(b) {
                                    Some(res) => Some(ConstVal::Int(res)),
                                    None => {
                                        self.emit_diag(
                                            "E_CONST_OVERFLOW",
                                            &ctx_fn,
                                            &owner.crate_name,
                                            &expr.span,
                                            format!("signed modulo overflow (INT64_MIN % -1) in `const {}`", owner.name),
                                            Some("!(a == INT64_MIN && b == -1)".to_string()),
                                            None,
                                            "avoid computing INT64_MIN % -1".to_string(),
                                        );
                                        None
                                    }
                                }
                            }
                        }
                        BinOp::BitAnd => Some(ConstVal::Int(a & b)),
                        BinOp::BitOr => Some(ConstVal::Int(a | b)),
                        BinOp::BitXor => Some(ConstVal::Int(a ^ b)),
                        BinOp::Shl => {
                            if !(0..64).contains(&b) {
                                self.emit_diag(
                                    "E_SHIFT_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("shift amount {} out of bounds [0, 64) in `const {}`", b, owner.name),
                                    Some("0 <= shift && shift < 64".to_string()),
                                    None,
                                    "ensure constant shift amount is in 0..64".to_string(),
                                );
                                None
                            } else {
                                Some(ConstVal::Int(a.wrapping_shl(b as u32)))
                            }
                        }
                        BinOp::Shr => {
                            if !(0..64).contains(&b) {
                                self.emit_diag(
                                    "E_SHIFT_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("shift amount {} out of bounds [0, 64) in `const {}`", b, owner.name),
                                    Some("0 <= shift && shift < 64".to_string()),
                                    None,
                                    "ensure constant shift amount is in 0..64".to_string(),
                                );
                                None
                            } else {
                                Some(ConstVal::Int(a.wrapping_shr(b as u32)))
                            }
                        }
                        BinOp::Eq => Some(ConstVal::Bool(a == b)),
                        BinOp::Ne => Some(ConstVal::Bool(a != b)),
                        BinOp::Lt => Some(ConstVal::Bool(a < b)),
                        BinOp::Le => Some(ConstVal::Bool(a <= b)),
                        BinOp::Gt => Some(ConstVal::Bool(a > b)),
                        BinOp::Ge => Some(ConstVal::Bool(a >= b)),
                        BinOp::And | BinOp::Or => {
                            self.emit_diag(
                                "E_TYPE_MISMATCH",
                                &ctx_fn,
                                &owner.crate_name,
                                &expr.span,
                                format!("logical operator `{}` requires bool operands in `const {}`", op.sym(), owner.name),
                                None,
                                None,
                                "use bitwise `&`/`|` for integers or boolean comparisons".to_string(),
                            );
                            None
                        }
                    },
                    (ConstVal::Bool(a), ConstVal::Bool(b)) => match op {
                        BinOp::And => Some(ConstVal::Bool(a && b)),
                        BinOp::Or => Some(ConstVal::Bool(a || b)),
                        BinOp::Eq => Some(ConstVal::Bool(a == b)),
                        BinOp::Ne => Some(ConstVal::Bool(a != b)),
                        _ => {
                            self.emit_diag(
                                "E_TYPE_MISMATCH",
                                &ctx_fn,
                                &owner.crate_name,
                                &expr.span,
                                format!("operator `{}` not valid for bool operands in `const {}`", op.sym(), owner.name),
                                None,
                                None,
                                "use `&&`, `||`, `==`, or `!=` on booleans".to_string(),
                            );
                            None
                        }
                    },
                    _ => {
                        self.emit_diag(
                            "E_TYPE_MISMATCH",
                            &ctx_fn,
                            &owner.crate_name,
                            &expr.span,
                            format!("mismatched operand types for `{}` in `const {}`", op.sym(), owner.name),
                            None,
                            None,
                            "ensure both operands of constant expression have compatible types".to_string(),
                        );
                        None
                    }
                }
            }
            _ => {
                self.emit_diag(
                    "E_CONST_INVALID",
                    &ctx_fn,
                    &owner.crate_name,
                    &expr.span,
                    format!("non-constant expression `{}` in `const {}`", expr.to_source(), owner.name),
                    None,
                    None,
                    "const initializers may only use literals, enum variants, other consts, and checked operators".to_string(),
                );
                None
            }
        }
    }

    /// Resolves `Type::NamedArray` using `self.const_env`, rejecting unresolved or negative lengths cleanly.
    fn resolve_type(&mut self, ty: &Type, fn_name: &str, crate_hint: &str, span: &Span) -> Type {
        match ty {
            Type::Array(elem, n) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                Type::Array(Box::new(re), *n)
            }
            Type::Slice(elem) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                Type::Slice(Box::new(re))
            }
            Type::NamedArray(elem, const_name) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                match self.const_env.get(const_name) {
                    Some(ConstVal::Int(n)) if *n >= 0 && (*n as i128) <= MAX_SLICE_LEN => {
                        Type::Array(Box::new(re), *n as usize)
                    }
                    Some(ConstVal::Int(n)) => {
                        self.emit_diag(
                            "E_UNRESOLVED_CONST",
                            fn_name,
                            crate_hint,
                            span,
                            format!("array length const `{}` = {} must be in [0, {}]", const_name, n, MAX_SLICE_LEN),
                            Some(format!("0 <= {} <= {}", const_name, MAX_SLICE_LEN)),
                            None,
                            format!("set `const {}` to a non-negative length <= {}", const_name, MAX_SLICE_LEN),
                        );
                        Type::NamedArray(Box::new(re), const_name.clone())
                    }
                    _ => {
                        self.emit_diag(
                            "E_UNRESOLVED_CONST",
                            fn_name,
                            crate_hint,
                            span,
                            format!("unresolved array length constant `{}` in type `[ {}; {} ]`", const_name, re.display(), const_name),
                            None,
                            None,
                            format!("define `const {}: i64 = <N>` before using it as an array length", const_name),
                        );
                        Type::NamedArray(Box::new(re), const_name.clone())
                    }
                }
            }
            other => other.clone(),
        }
    }

    pub fn verify_program(&mut self, cache: &mut ProofCache, use_cache: bool) -> VerifyReport {
        self.ensure_consts_evaluated();

        let mut cached_hits = 0usize;
        let mut total_obligations = 0usize;
        let mut total_bounds = 0usize;
        let mut total_divs = 0usize;
        let mut proof_hashes = BTreeMap::new();

        for f in &self.program.functions {
            let phash = self.proof_hash_for_fn(f);
            proof_hashes.insert(fn_canonical_key(f), phash.clone());
            if !f.crate_name.is_empty() {
                proof_hashes.entry(f.name.clone()).or_insert_with(|| phash.clone());
            }

            if use_cache && cache.is_verified(&phash) {
                cached_hits += 1;
                continue;
            }

            let err_before = self.diagnostics.len();
            let (obs, bnds, divs) = self.verify_fn(f);
            total_obligations += obs;
            total_bounds += bnds;
            total_divs += divs;

            if self.diagnostics.len() == err_before {
                cache.mark_verified(phash);
            }
        }

        VerifyReport {
            total_functions: self.program.functions.len(),
            cached_hits,
            proven_obligations: total_obligations,
            eliminated_bounds_checks: total_bounds,
            eliminated_div_checks: total_divs,
            proof_hashes,
            diagnostics: self.diagnostics.clone(),
        }
    }

    pub fn verify_program_with_crate_cache(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
    ) -> VerifyReport {
        self.ensure_consts_evaluated();

        let crate_name = cache.crate_name();
        let mut total_functions = 0usize;
        let mut cached_hits = 0usize;
        let mut total_obligations = 0usize;
        let mut total_bounds = 0usize;
        let mut total_divs = 0usize;
        let mut proof_hashes = BTreeMap::new();

        for f in &self.program.functions {
            // Neon #4: Skip external imported dep `pub fn` empty-body stubs (verified in their own crate).
            if !crate_name.is_empty() && !f.crate_name.is_empty() && f.crate_name != crate_name {
                continue;
            }
            total_functions += 1;

            let phash = self.proof_hash_for_fn(f);
            proof_hashes.insert(fn_canonical_key(f), phash.clone());
            if !f.crate_name.is_empty() {
                proof_hashes.entry(f.name.clone()).or_insert_with(|| phash.clone());
            }

            if use_cache && cache.is_verified(&phash) {
                cached_hits += 1;
                continue;
            }

            let err_before = self.diagnostics.len();
            let (obs, bnds, divs) = self.verify_fn(f);
            total_obligations += obs;
            total_bounds += bnds;
            total_divs += divs;

            if self.diagnostics.len() == err_before {
                let _ = cache.mark_verified(&phash);
            }
        }

        VerifyReport {
            total_functions,
            cached_hits,
            proven_obligations: total_obligations,
            eliminated_bounds_checks: total_bounds,
            eliminated_div_checks: total_divs,
            proof_hashes,
            diagnostics: self.diagnostics.clone(),
        }
    }

    fn resolve_callee_sig(&self, f: &FnDecl, callee: &str) -> Option<&'a FnDecl> {
        if !callee.contains("::") && !f.crate_name.is_empty() {
            let same_crate = format!("{}::{}", f.crate_name, callee);
            self.fn_sigs
                .get(&same_crate)
                .copied()
                .or_else(|| self.fn_sigs.get(callee).copied())
        } else {
            self.fn_sigs.get(callee).copied()
        }
    }

    fn assume_enum_range(&self, st: &mut VerifyState, var: &str, ename: &str) {
        if let Some(discs) = self.enum_discs.get(ename) {
            if discs.is_empty() {
                return;
            }
            let mut sorted = discs.clone();
            sorted.sort_unstable();
            sorted.dedup();
            let min_v = sorted[0] as i128;
            let max_v = sorted[sorted.len() - 1] as i128;
            let contiguous = max_v
                .checked_sub(min_v)
                .and_then(|d| d.checked_add(1))
                .map(|span| span == sorted.len() as i128)
                .unwrap_or(false);
            if contiguous || sorted.len() > 32 {
                st.path_conds
                    .push(Formula::ge(LinExpr::var(var), LinExpr::constant(min_v)));
                st.path_conds
                    .push(Formula::le(LinExpr::var(var), LinExpr::constant(max_v)));
            } else {
                let disj: Vec<Formula> = sorted
                    .into_iter()
                    .map(|d| Formula::eq(LinExpr::var(var), LinExpr::constant(d as i128)))
                    .collect();
                st.path_conds.push(Formula::Or(disj));
            }
        }
    }

    fn assume_range_for_type(&self, st: &mut VerifyState, ty: &Type, ssa: &str) {
        match ty {
            Type::I64 => st.assume_i64_range(ssa),
            Type::U8 => st.assume_u8_range(ssa),
            Type::Enum(ename) => self.assume_enum_range(st, ssa, ename),
            Type::Bool => {
                st.path_conds
                    .push(Formula::ge(LinExpr::var(ssa), LinExpr::constant(0)));
                st.path_conds
                    .push(Formula::le(LinExpr::var(ssa), LinExpr::constant(1)));
            }
            _ => {}
        }
    }

    /// Binds a payload variable extracted by a `match` / `let ... = match` enum variant arm,
    /// enforcing domain invariants (`[0, 255]` for `u8`, `0 <= len <= MAX_SLICE_LEN` for `Slice`,
    /// struct field SSAs for `Struct`, and read-only `Ownership::View` anti-laundering propagation).
    fn bind_match_payload(
        &self,
        st: &mut VerifyState,
        bname: &str,
        pty: &Type,
        scr_is_view: bool,
        scr_buf_origins: &BTreeSet<String>,
        scr_is_freed_slice: bool,
    ) {
        let ssa = st.fresh(bname);
        st.var_types.insert(bname.to_string(), pty.clone());
        st.ssa_map.insert(bname.to_string(), ssa.clone());
        let own = if scr_is_view && matches!(pty, Type::Slice(_) | Type::Struct(_) | Type::Enum(_)) {
            Ownership::View
        } else {
            Ownership::Copy
        };
        st.var_ownership.insert(bname.to_string(), own);
        st.buf_caps.remove(bname);
        st.freed_bufs.remove(bname);
        match pty {
            Type::I64 => st.assume_i64_range(&ssa),
            Type::U8 => st.assume_u8_range(&ssa),
            Type::Bool => {
                st.path_conds
                    .push(Formula::ge(LinExpr::var(&ssa), LinExpr::constant(0)));
                st.path_conds
                    .push(Formula::le(LinExpr::var(&ssa), LinExpr::constant(1)));
            }
            Type::Enum(ename) => {
                self.assume_enum_range(st, &ssa, ename);
                if scr_is_view {
                    st.ro_enum_vars.insert(bname.to_string());
                } else {
                    st.ro_enum_vars.remove(bname);
                }
                if !scr_buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(bname.to_string(), scr_buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(bname);
                }
                if scr_is_freed_slice {
                    st.freed_slices.insert(bname.to_string());
                } else {
                    st.freed_slices.remove(bname);
                }
            }
            Type::Slice(_) => {
                let len_key = format!("{}.len", bname);
                let len_ssa = st.fresh(&len_key);
                st.ssa_map.insert(len_key.clone(), len_ssa.clone());
                st.slice_len_keys.insert(len_key);
                st.assume_slice_len_range(&len_ssa);
                if !scr_buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(bname.to_string(), scr_buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(bname);
                }
                if scr_is_freed_slice {
                    st.freed_slices.insert(bname.to_string());
                } else {
                    st.freed_slices.remove(bname);
                }
            }
            Type::Struct(sname) => {
                st.clear_struct_prefix_meta(bname);
                self.register_struct_fields_ssa(st, bname, sname, 0);
                if scr_is_view || !scr_buf_origins.is_empty() || scr_is_freed_slice {
                    let mut all_slices = BTreeSet::new();
                    collect_all_struct_slice_fields(sname, "", &self.structs, &mut all_slices, 0);
                    for rel in all_slices {
                        let fkey = format!("{}.{}", bname, rel);
                        if scr_is_view {
                            st.view_fields.insert(fkey.clone());
                        }
                        if !scr_buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(fkey.clone(), scr_buf_origins.clone());
                        }
                        if scr_is_freed_slice {
                            st.freed_slices.insert(fkey);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Recursively initializes SSA keys and range invariants for a struct variable (or nested struct path).
    fn register_struct_fields_ssa(&self, st: &mut VerifyState, prefix: &str, sname: &str, depth: usize) {
        if depth > 16 {
            return;
        }
        if let Some(fields) = self.structs.get(sname).cloned() {
            for (fname, fty, _) in fields {
                let key = format!("{}.{}", prefix, fname);
                st.ssa_map.insert(key.clone(), key.clone());
                match &fty {
                    Type::I64 => st.assume_i64_range(&key),
                    Type::U8 => st.assume_u8_range(&key),
                    Type::Enum(ename) => self.assume_enum_range(st, &key, ename),
                    Type::Slice(_) => {
                        let len_key = format!("{}.len", key);
                        st.ssa_map.insert(len_key.clone(), len_key.clone());
                        st.slice_len_keys.insert(len_key.clone());
                        st.assume_slice_len_range(&len_key);
                    }
                    Type::Struct(sub) => {
                        self.register_struct_fields_ssa(st, &key, sub, depth + 1);
                    }
                    _ => {}
                }
            }
        }
    }

    /// Recursively copies struct field SSAs, slice lengths, `view_fields`, and `slice_buf_origin`
    /// from `src_prefix` to `dst_prefix` (handles `let p2 = p`, `p2 = p`, and struct-in-struct copy).
    fn copy_struct_fields_ssa(
        &self,
        st: &mut VerifyState,
        dst_prefix: &str,
        src_prefix: &str,
        sname: &str,
        depth: usize,
    ) {
        if depth > 16 {
            return;
        }
        let src_root_is_view = src_prefix
            .split('.')
            .next()
            .and_then(|r| st.var_ownership.get(r))
            .map(|o| *o == Ownership::View)
            .unwrap_or(false);
        if let Some(decl_fields) = self.structs.get(sname).cloned() {
            for (fname, fty, _) in decl_fields {
                let dst_key = format!("{}.{}", dst_prefix, fname);
                let src_key = format!("{}.{}", src_prefix, fname);
                match &fty {
                    Type::Struct(sub_sname) => {
                        self.copy_struct_fields_ssa(st, &dst_key, &src_key, sub_sname, depth + 1);
                    }
                    Type::Slice(_) => {
                        let src_len = st.current_ssa(&format!("{}.len", src_key));
                        let dst_len_key = format!("{}.len", dst_key);
                        let dst_len_ssa = st.fresh(&dst_len_key);
                        st.ssa_map.insert(dst_len_key.clone(), dst_len_ssa.clone());
                        st.slice_len_keys.insert(dst_len_key);
                        st.assume_slice_len_range(&dst_len_ssa);
                        st.path_conds.push(Formula::eq(
                            LinExpr::var(&dst_len_ssa),
                            LinExpr::var(&src_len),
                        ));
                        if src_root_is_view || st.view_fields.contains(&src_key) {
                            st.view_fields.insert(dst_key.clone());
                        } else {
                            st.view_fields.remove(&dst_key);
                        }
                        if let Some(origins) = st.slice_buf_origin.get(&src_key).cloned() {
                            st.slice_buf_origin.insert(dst_key.clone(), origins);
                        } else {
                            st.slice_buf_origin.remove(&dst_key);
                        }
                        if st.is_slice_freed(&src_key) {
                            st.freed_slices.insert(dst_key);
                        } else {
                            st.freed_slices.remove(&dst_key);
                        }
                    }
                    Type::Enum(_) => {
                        let src_ssa = st.current_ssa(&src_key);
                        let dst_ssa = st.fresh(&dst_key);
                        st.ssa_map.insert(dst_key.clone(), dst_ssa.clone());
                        self.assume_range_for_type(st, &fty, &dst_ssa);
                        st.path_conds.push(Formula::eq(
                            LinExpr::var(&dst_ssa),
                            LinExpr::var(&src_ssa),
                        ));
                        if src_root_is_view || st.view_fields.contains(&src_key) {
                            st.view_fields.insert(dst_key.clone());
                        } else {
                            st.view_fields.remove(&dst_key);
                        }
                        if let Some(origins) = st.slice_buf_origin.get(&src_key).cloned() {
                            st.slice_buf_origin.insert(dst_key.clone(), origins);
                        } else {
                            st.slice_buf_origin.remove(&dst_key);
                        }
                        if st.is_slice_freed(&src_key) {
                            st.freed_slices.insert(dst_key);
                        } else {
                            st.freed_slices.remove(&dst_key);
                        }
                    }
                    _ => {
                        let src_ssa = st.current_ssa(&src_key);
                        let dst_ssa = st.fresh(&dst_key);
                        st.ssa_map.insert(dst_key, dst_ssa.clone());
                        self.assume_range_for_type(st, &fty, &dst_ssa);
                        st.path_conds.push(Formula::eq(
                            LinExpr::var(&dst_ssa),
                            LinExpr::var(&src_ssa),
                        ));
                    }
                }
            }
        }
    }

    /// Recursively binds SSA for a `StructLit` (including omitted fields using `StructDecl.defaults`).
    fn bind_struct_lit_ssa(
        &self,
        f: &FnDecl,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        provided: &[(String, Expr)],
        depth: usize,
    ) {
        if depth > 16 {
            return;
        }
        let provided_map: HashMap<&str, &Expr> = provided.iter().map(|(k, v)| (k.as_str(), v)).collect();
        if let Some(decl_fields) = self.structs.get(sname).cloned() {
            for (fname, fty, default_opt) in decl_fields {
                let key = format!("{}.{}", prefix, fname);
                let init_expr = provided_map.get(fname.as_str()).copied().or(default_opt.as_ref());
                match &fty {
                    Type::Struct(sub_sname) => {
                        if let Some(Expr {
                            kind: ExprKind::StructLit {
                                name: lit_name,
                                fields: lit_fields,
                            },
                            ..
                        }) = init_expr
                        {
                            self.bind_struct_lit_ssa(f, st, &key, lit_name, lit_fields, depth + 1);
                        } else if let Some(src_path) = init_expr.and_then(field_path) {
                            self.copy_struct_fields_ssa(st, &key, &src_path, sub_sname, depth + 1);
                        } else {
                            self.havoc_struct_fields(st, &key, sub_sname, depth + 1);
                            if let Some(Expr {
                                kind: ExprKind::Call { callee, .. },
                                ..
                            }) = init_expr
                            {
                                if let Some(sig) = self.resolve_callee_sig(f, callee) {
                                    let ckey = fn_canonical_key(sig);
                                    if let Some(ro_flds) = self.fn_returns_ro_struct_fields.get(&ckey) {
                                        for rel in ro_flds {
                                            st.view_fields.insert(format!("{}.{}", key, rel));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Type::Slice(_) => {
                        let len_key = format!("{}.len", key);
                        let len_ssa = st.fresh(&len_key);
                        st.ssa_map.insert(len_key.clone(), len_ssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&len_ssa);
                        if let Some(e) = init_expr {
                            if let Some(slen) = self.expr_slice_len_static(e, st) {
                                st.path_conds.push(Formula::eq(LinExpr::var(&len_ssa), slen));
                            }
                            if self.expr_is_view_static(f, e, st) {
                                st.view_fields.insert(key.clone());
                            } else {
                                st.view_fields.remove(&key);
                            }
                            let origins = self.expr_buf_origins_static(e, st);
                            if !origins.is_empty() {
                                let freed = origins.iter().any(|b| st.freed_bufs.contains(b));
                                st.slice_buf_origin.insert(key.clone(), origins);
                                if freed {
                                    st.freed_slices.insert(key.clone());
                                } else {
                                    st.freed_slices.remove(&key);
                                }
                            } else {
                                st.slice_buf_origin.remove(&key);
                                st.freed_slices.remove(&key);
                            }
                        }
                    }
                    _ => {
                        let fssa = st.fresh(&key);
                        st.ssa_map.insert(key, fssa.clone());
                        if let Some(e) = init_expr {
                            if let Some(flin) = self.expr_to_lin(e, st, &HashMap::new()) {
                                st.path_conds.push(Formula::eq(LinExpr::var(&fssa), flin));
                            }
                        }
                        self.assume_range_for_type(st, &fty, &fssa);
                    }
                }
            }
        }
    }

    /// Unified struct binding for `let v = expr`, `v = expr`, `a.b = expr`, and `LetMatch` arms.
    /// Preserves `StructLit` fields, struct return `ens ret.<field>` SSAs, struct-copy SSAs,
    /// `view_fields`, and `slice_buf_origin`.
    fn bind_struct_value_ssa(
        &self,
        f: &FnDecl,
        st: &mut VerifyState,
        dst_prefix: &str,
        sname: &str,
        value: &Expr,
        val_info: &ExprInfo,
    ) {
        let same_path_copy = field_path(value).as_deref() == Some(dst_prefix);
        if !same_path_copy {
            // Snapshot src metadata before clearing dst_prefix (only clears dst_prefix.*).
            if let ExprKind::StructLit {
                name: lit_name,
                fields: lit_fields,
            } = &value.kind
            {
                st.clear_struct_prefix_meta(dst_prefix);
                self.bind_struct_lit_ssa(f, st, dst_prefix, lit_name, lit_fields, 0);
            } else if !val_info.struct_field_ssas.is_empty() {
                st.clear_struct_prefix_meta(dst_prefix);
                // First register/havoc all struct fields so every field has a valid SSA entry,
                // then equate each field with its proven return SSA from `val_info.struct_field_ssas`.
                self.havoc_struct_fields(st, dst_prefix, sname, 0);
                for (rel_key, ret_ssa) in &val_info.struct_field_ssas {
                    let dst_key = format!("{}.{}", dst_prefix, rel_key);
                    let fssa = st.fresh(&dst_key);
                    st.ssa_map.insert(dst_key.clone(), fssa.clone());
                    if rel_key.ends_with(".len") {
                        st.slice_len_keys.insert(dst_key.clone());
                        st.assume_slice_len_range(&fssa);
                    } else {
                        self.assume_range_for_ssa_key(st, &dst_key, &fssa);
                    }
                    st.path_conds
                        .push(Formula::eq(LinExpr::var(&fssa), LinExpr::var(ret_ssa)));
                }
            } else if let Some(src_path) = field_path(value) {
                // Copy fields before clearing if dst doesn't overlap src; copy_struct_fields_ssa
                // reads src_key before writing dst_key.
                self.copy_struct_fields_ssa(st, dst_prefix, &src_path, sname, 0);
            } else {
                st.clear_struct_prefix_meta(dst_prefix);
                self.havoc_struct_fields(st, dst_prefix, sname, 0);
            }
        }
        // Propagate read-only view slice fields from `val_info.ro_struct_fields`!
        for rel in &val_info.ro_struct_fields {
            st.view_fields.insert(format!("{}.{}", dst_prefix, rel));
        }
    }

    /// Recursively binds `StructLit` field expressions into a contract substitution map under `prefix`
    /// (used for `ret Rect { w: a, h: b }` to verify `ens ret.w >= 0 && ret.h >= 0`).
    fn bind_struct_lit_subst(
        &self,
        st: &VerifyState,
        prefix: &str,
        sname: &str,
        provided: &[(String, Expr)],
        subst: &mut HashMap<String, LinExpr>,
        depth: usize,
    ) {
        if depth > 16 {
            return;
        }
        let provided_map: HashMap<&str, &Expr> = provided.iter().map(|(k, v)| (k.as_str(), v)).collect();
        if let Some(decl_fields) = self.structs.get(sname) {
            for (fname, fty, default_opt) in decl_fields {
                let key = format!("{}.{}", prefix, fname);
                let init_expr = provided_map.get(fname.as_str()).copied().or(default_opt.as_ref());
                match fty {
                    Type::Struct(sub_sname) => {
                        if let Some(Expr {
                            kind: ExprKind::StructLit {
                                name: lit_name,
                                fields: lit_fields,
                            },
                            ..
                        }) = init_expr
                        {
                            self.bind_struct_lit_subst(st, &key, lit_name, lit_fields, subst, depth + 1);
                        } else if let Some(src_path) = init_expr.and_then(field_path) {
                            self.bind_struct_arg_subst(st, &src_path, &key, sub_sname, subst, depth + 1);
                        }
                    }
                    Type::Slice(_) => {
                        if let Some(e) = init_expr {
                            if let Some(slen) = self.expr_slice_len_static(e, st) {
                                subst.insert(format!("{}.len", key), slen);
                            }
                        }
                    }
                    _ => {
                        if let Some(e) = init_expr {
                            if let Some(flin) = self.expr_to_lin(e, st, &HashMap::new()) {
                                subst.insert(key, flin);
                            }
                        }
                    }
                }
            }
        }
    }

    /// Creates fresh SSA variables for every field (and nested struct / slice `.len` field)
    /// of a struct returned from a function call, binding `ret.<field>` and `v.<field>` in `ens_subst`
    /// and recording `rel_field -> ssa` in `out_field_ssas`.
    fn create_ret_struct_field_ssas(
        &self,
        st: &mut VerifyState,
        ret_var: &str,
        rel_prefix: &str,
        sname: &str,
        ens_subst: &mut HashMap<String, LinExpr>,
        out_field_ssas: &mut BTreeMap<String, String>,
        depth: usize,
    ) {
        if depth > 16 {
            return;
        }
        if let Some(decl_fields) = self.structs.get(sname).cloned() {
            for (fname, fty, _) in decl_fields {
                let rel_key = if rel_prefix.is_empty() {
                    fname.clone()
                } else {
                    format!("{}.{}", rel_prefix, fname)
                };
                match &fty {
                    Type::Struct(sub_sname) => {
                        self.create_ret_struct_field_ssas(
                            st,
                            ret_var,
                            &rel_key,
                            sub_sname,
                            ens_subst,
                            out_field_ssas,
                            depth + 1,
                        );
                    }
                    Type::Slice(_) => {
                        let rel_len = format!("{}.len", rel_key);
                        let lssa = st.fresh(&format!("{}.{}", ret_var, rel_len));
                        st.assume_slice_len_range(&lssa);
                        ens_subst.insert(format!("ret.{}", rel_len), LinExpr::var(&lssa));
                        ens_subst.insert(format!("v.{}", rel_len), LinExpr::var(&lssa));
                        out_field_ssas.insert(rel_len, lssa);
                    }
                    _ => {
                        let fssa = st.fresh(&format!("{}.{}", ret_var, rel_key));
                        self.assume_range_for_type(st, &fty, &fssa);
                        ens_subst.insert(format!("ret.{}", rel_key), LinExpr::var(&fssa));
                        ens_subst.insert(format!("v.{}", rel_key), LinExpr::var(&fssa));
                        out_field_ssas.insert(rel_key, fssa);
                    }
                }
            }
        }
    }

    /// Merges buffer capacities, freed buffers, slice origins, and invalidated slices across all
    /// non-diverging control-flow branches (`If`, `Match`, `LetMatch`).
    ///
    /// A buffer remains in `buf_caps` ONLY if it is still live in EVERY non-diverging branch;
    /// if ANY branch freed `b`, `b` is removed from `buf_caps`, added to `freed_bufs`, and EVERY
    /// slice derived from `b` is marked freed.
    fn merge_branch_memory_state(st: &mut VerifyState, branches: &[&VerifyState]) {
        if branches.is_empty() {
            return;
        }
        // Keep only buffers present in ALL non-diverging branches.
        let existing_bufs: Vec<String> = st.buf_caps.keys().cloned().collect();
        for b in existing_bufs {
            if branches.iter().any(|br| !br.buf_caps.contains_key(&b)) {
                st.buf_caps.remove(&b);
            }
        }
        // Union freed buffers, slice origins, and freed slices from every surviving branch.
        for br in branches {
            for fb in &br.freed_bufs {
                if st.var_types.contains_key(fb) || st.freed_bufs.contains(fb) {
                    st.freed_bufs.insert(fb.clone());
                }
            }
            for (sk, origins) in &br.slice_buf_origin {
                if st.var_types.contains_key(sk) || sk.contains('.') {
                    st.slice_buf_origin
                        .entry(sk.clone())
                        .or_default()
                        .extend(origins.iter().cloned());
                }
            }
            for fs in &br.freed_slices {
                if st.var_types.contains_key(fs) || fs.contains('.') {
                    st.freed_slices.insert(fs.clone());
                }
            }
        }
        // Sweep: every freed buffer invalidates its cap and all derived slices!
        let all_freed: Vec<String> = st.freed_bufs.iter().cloned().collect();
        for fb in all_freed {
            st.mark_buf_freed(&fb);
        }
    }

    fn havoc_struct_fields(&self, st: &mut VerifyState, prefix: &str, sname: &str, depth: usize) {
        if depth > 16 {
            return;
        }
        if let Some(decl_fields) = self.structs.get(sname).cloned() {
            for (fname, fty, _) in decl_fields {
                let key = format!("{}.{}", prefix, fname);
                match &fty {
                    Type::Struct(sub) => {
                        self.havoc_struct_fields(st, &key, sub, depth + 1);
                    }
                    Type::Slice(_) => {
                        let len_key = format!("{}.len", key);
                        let lssa = st.fresh(&len_key);
                        st.ssa_map.insert(len_key.clone(), lssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&lssa);
                    }
                    _ => {
                        let fssa = st.fresh(&key);
                        st.ssa_map.insert(key, fssa.clone());
                        self.assume_range_for_type(st, &fty, &fssa);
                    }
                }
            }
        }
    }

    fn havoc_struct_fields_with_subst(
        &self,
        st: &mut VerifyState,
        arg_prefix: &str,
        param_prefix: &str,
        sname: &str,
        ens_subst: &mut HashMap<String, LinExpr>,
        depth: usize,
    ) {
        if depth > 16 {
            return;
        }
        if let Some(decl_fields) = self.structs.get(sname).cloned() {
            for (fname, fty, _) in decl_fields {
                let akey = format!("{}.{}", arg_prefix, fname);
                let pkey = format!("{}.{}", param_prefix, fname);
                match &fty {
                    Type::Struct(sub) => {
                        self.havoc_struct_fields_with_subst(st, &akey, &pkey, sub, ens_subst, depth + 1);
                    }
                    Type::Slice(_) => {
                        let alen = format!("{}.len", akey);
                        let plen = format!("{}.len", pkey);
                        let lssa = st.fresh(&alen);
                        st.ssa_map.insert(alen.clone(), lssa.clone());
                        st.slice_len_keys.insert(alen);
                        st.assume_slice_len_range(&lssa);
                        ens_subst.insert(plen, LinExpr::var(&lssa));
                    }
                    _ => {
                        let fssa = st.fresh(&akey);
                        st.ssa_map.insert(akey, fssa.clone());
                        self.assume_range_for_type(st, &fty, &fssa);
                        ens_subst.insert(pkey, LinExpr::var(&fssa));
                    }
                }
            }
        }
    }

    fn bind_struct_arg_subst(
        &self,
        st: &VerifyState,
        arg_prefix: &str,
        param_prefix: &str,
        sname: &str,
        subst: &mut HashMap<String, LinExpr>,
        depth: usize,
    ) {
        if depth > 16 {
            return;
        }
        if let Some(fields) = self.structs.get(sname) {
            for (fname, fty, _) in fields {
                let from_key = format!("{}.{}", arg_prefix, fname);
                let to_key = format!("{}.{}", param_prefix, fname);
                match fty {
                    Type::Struct(sub) => {
                        self.bind_struct_arg_subst(st, &from_key, &to_key, sub, subst, depth + 1);
                    }
                    Type::Slice(_) => {
                        let flen = format!("{}.len", from_key);
                        let tlen = format!("{}.len", to_key);
                        subst.insert(tlen, LinExpr::var(st.current_ssa(&flen)));
                    }
                    _ => {
                        subst.insert(to_key, LinExpr::var(st.current_ssa(&from_key)));
                    }
                }
            }
        }
    }

    fn resolve_field_chain_type(&self, root_ty: &Type, fields: &[String]) -> Option<Type> {
        let mut cur = root_ty.clone();
        for fld in fields {
            match cur {
                Type::Struct(ref sname) => {
                    let decl = self.structs.get(sname)?;
                    let (_, fty, _) = decl.iter().find(|(n, _, _)| n == fld)?;
                    cur = fty.clone();
                }
                Type::Slice(_) if fld == "len" => {
                    cur = Type::I64;
                }
                _ => return None,
            }
        }
        Some(cur)
    }

    fn resolve_ssa_key_type(&self, st: &VerifyState, key: &str) -> Option<Type> {
        if let Some(ty) = st.var_types.get(key) {
            return Some(ty.clone());
        }
        if let Some((root, rest)) = key.split_once('.') {
            let root_ty = st.var_types.get(root)?;
            let fields: Vec<String> = rest.split('.').map(String::from).collect();
            self.resolve_field_chain_type(root_ty, &fields)
        } else {
            None
        }
    }

    fn assume_range_for_ssa_key(&self, st: &mut VerifyState, key: &str, ssa: &str) {
        if st.slice_len_keys.contains(key) {
            st.assume_slice_len_range(ssa);
            return;
        }
        if let Some(ty) = self.resolve_ssa_key_type(st, key) {
            self.assume_range_for_type(st, &ty, ssa);
        } else {
            st.assume_i64_range(ssa);
        }
    }

    fn expr_slice_len_static(&self, e: &Expr, st: &VerifyState) -> Option<LinExpr> {
        match &e.kind {
            ExprKind::Str(lit) => Some(LinExpr::constant(lit.len() as i128)),
            ExprKind::Var(v) => {
                if matches!(st.var_types.get(v), Some(Type::Slice(_))) {
                    Some(LinExpr::var(st.current_ssa(&format!("{}.len", v))))
                } else {
                    None
                }
            }
            ExprKind::FieldAccess(_, _) => {
                if let Some(path) = field_path(e) {
                    if matches!(self.resolve_ssa_key_type(st, &path), Some(Type::Slice(_))) {
                        return Some(LinExpr::var(st.current_ssa(&format!("{}.len", path))));
                    }
                }
                None
            }
            ExprKind::Call { callee, args } => match callee.as_str() {
                "slice.from_str" if args.len() == 1 => {
                    if let ExprKind::Str(lit) = &args[0].kind {
                        Some(LinExpr::constant(lit.len() as i128))
                    } else {
                        None
                    }
                }
                "slice.from_buf" | "slice.from_array" if args.len() == 3 => {
                    self.expr_to_lin(&args[2], st, &HashMap::new())
                }
                "slice.sub" | "slice.subslice" if args.len() == 3 => {
                    let lo = self.expr_to_lin(&args[1], st, &HashMap::new())?;
                    let hi = self.expr_to_lin(&args[2], st, &HashMap::new())?;
                    hi.checked_sub(&lo)
                }
                _ => None,
            },
            ExprKind::ArrayLit(elems) if elems.is_empty() => Some(LinExpr::constant(0)),
            _ => None,
        }
    }

    fn expr_buf_origins_static(&self, e: &Expr, st: &VerifyState) -> BTreeSet<String> {
        match &e.kind {
            ExprKind::Var(v) => st.slice_buf_origin.get(v).cloned().unwrap_or_default(),
            ExprKind::FieldAccess(_, _) => field_path(e)
                .and_then(|p| st.slice_buf_origin.get(&p).cloned())
                .unwrap_or_default(),
            ExprKind::Call { callee, args } => match callee.as_str() {
                "slice.from_buf" => {
                    let mut out = BTreeSet::new();
                    if let Some(Expr {
                        kind: ExprKind::Var(b),
                        ..
                    }) = args.first()
                    {
                        out.insert(b.clone());
                    }
                    out
                }
                "slice.sub" | "slice.subslice" => args
                    .first()
                    .map(|a| self.expr_buf_origins_static(a, st))
                    .unwrap_or_default(),
                _ => BTreeSet::new(),
            },
            _ => BTreeSet::new(),
        }
    }

    fn expr_is_view_static(&self, f: &FnDecl, e: &Expr, st: &VerifyState) -> bool {
        match &e.kind {
            ExprKind::Str(_) => true,
            ExprKind::Var(v) => {
                st.var_ownership.get(v) == Some(&Ownership::View) || st.ro_enum_vars.contains(v)
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => self.expr_is_view_static(f, p, st),
            ExprKind::FieldAccess(_, _) => {
                if let Some(path) = field_path(e) {
                    if st.view_fields.contains(&path) {
                        return true;
                    }
                }
                field_root(e)
                    .and_then(|r| st.var_ownership.get(r))
                    .map(|o| *o == Ownership::View)
                    .unwrap_or(false)
            }
            ExprKind::Call { callee, args } => match callee.as_str() {
                "slice.from_str" => true,
                "slice.sub" | "slice.subslice" | "slice.from_array" => args
                    .first()
                    .map(|a| self.expr_is_view_static(f, a, st))
                    .unwrap_or(false),
                _ => {
                    if let Some(sig) = self.resolve_callee_sig(f, callee) {
                        let ckey = fn_canonical_key(sig);
                        if self.fn_returns_ro_slice.get(&ckey) == Some(&true)
                            || self.fn_returns_ro_enum.get(&ckey) == Some(&true)
                        {
                            return true;
                        }
                        if matches!(sig.ret_ty, Type::Slice(_) | Type::Enum(_))
                            && args.iter().any(|a| self.expr_is_view_static(f, a, st))
                        {
                            return true;
                        }
                    }
                    false
                }
            },
            _ => false,
        }
    }

    fn check_crate_cap_budget(
        &mut self,
        f: &FnDecl,
        eff: &str,
        via_callee: Option<&str>,
        span: &Span,
    ) {
        let owning = self.owning_crate_for(f).to_string();
        if let Some(allowed) = self.cap_policy.budget_for_crate(&owning) {
            if !effect_permitted_by_budget(allowed, eff) {
                let crate_display = if owning.is_empty() { "root" } else { &owning };
                let (msg, hint) = match via_callee {
                    Some(callee) => (
                        format!(
                            "capability budget exceeded in crate `{}`: `{}` transitively requires effect `{}` via `{}` (allowed: [{}])",
                            crate_display,
                            f.name,
                            eff,
                            callee,
                            allowed.iter().cloned().collect::<Vec<_>>().join(", ")
                        ),
                        format!(
                            "remove call to `{}` from `{}` or add \"{}\" to crate `{}` allowed_effects in word.toml",
                            callee, f.name, eff, crate_display
                        ),
                    ),
                    None => (
                        format!(
                            "capability budget exceeded in crate `{}`: `{}` declares effect `{}` which is forbidden by crate policy (allowed: [{}])",
                            crate_display,
                            f.name,
                            eff,
                            allowed.iter().cloned().collect::<Vec<_>>().join(", ")
                        ),
                        format!(
                            "remove `eff {{ {} }}` from `{}` or add \"{}\" to crate `{}` allowed_effects in word.toml",
                            eff, f.name, eff, crate_display
                        ),
                    ),
                };
                self.emit_fn_diag(
                    f,
                    "E_CAP_BUDGET_EXCEEDED",
                    span,
                    msg,
                    Some(format!("crate `{}` allowed_effects permits `{}`", crate_display, eff)),
                    None,
                    hint,
                );
            }
        }
    }

    fn verify_fn(&mut self, f: &FnDecl) -> (usize, usize, usize) {
        self.ensure_consts_evaluated();

        // Per-crate capability budget check on every declared effect of `f`.
        for eff in &f.effects {
            self.check_crate_cap_budget(f, eff, None, &f.span);
        }

        // Resolve function return type (rejecting unresolved NamedArray cleanly).
        let fn_ret_ty = self.resolve_type(&f.ret_ty, &f.name, &f.crate_name, &f.span);

        let mut st = VerifyState::new();

        for p in &f.params {
            let p_ty = self.resolve_type(&p.ty, &f.name, &f.crate_name, &p.span);
            st.var_types.insert(p.name.clone(), p_ty.clone());
            st.var_ownership.insert(p.name.clone(), p.ownership);
            st.ssa_map.insert(p.name.clone(), p.name.clone());
            match &p_ty {
                Type::I64 => {
                    st.assume_i64_range(&p.name);
                }
                Type::U8 => {
                    st.assume_u8_range(&p.name);
                }
                Type::Slice(_) => {
                    let len_key = format!("{}.len", p.name);
                    st.ssa_map.insert(len_key.clone(), len_key.clone());
                    st.slice_len_keys.insert(len_key.clone());
                    st.assume_slice_len_range(&len_key);
                }
                Type::Enum(ename) => {
                    self.assume_enum_range(&mut st, &p.name, ename);
                }
                Type::Struct(sname) => {
                    self.register_struct_fields_ssa(&mut st, &p.name, sname, 0);
                }
                Type::Resource { name, state } => {
                    if let Some(valid_states) = self.resource_states.get(name) {
                        if !valid_states.contains(state) {
                            self.emit_fn_diag(
                                f,
                                "E_STATE_INVALID",
                                &p.span,
                                format!("unknown state '{}' for resource '{}'", state, name),
                                None,
                                None,
                                format!("use a declared state of resource {}", name),
                            );
                        }
                    } else {
                        self.emit_fn_diag(
                            f,
                            "E_RESOURCE_UNKNOWN",
                            &p.span,
                            format!("undeclared resource '{}'", name),
                            None,
                            None,
                            format!("declare `resource {} [{}]` at top level", name, state),
                        );
                    }
                    st.linear_state.insert(
                        p.name.clone(),
                        (name.clone(), p.ownership, ResourceStatus::Live(state.clone())),
                    );
                }
                _ => {}
            }
            if let Some(ref_expr) = &p.refinement {
                let mut subst = HashMap::new();
                subst.insert("v".to_string(), LinExpr::var(&p.name));
                match self.expr_to_formula(ref_expr, &st, &subst) {
                    Some(form) => st.path_conds.push(form),
                    None => self.push_undecidable(f, ref_expr),
                }
            }
        }

        let empty_subst = HashMap::new();
        for req in &f.requires {
            match self.expr_to_formula(req, &st, &empty_subst) {
                Some(form) => st.path_conds.push(form),
                None => self.push_undecidable(f, req),
            }
        }

        let returned = self.verify_block(f, &f.body, &mut st, &fn_ret_ty);

        if !returned {
            if fn_ret_ty != Type::Unit {
                self.emit_fn_diag(
                    f,
                    "E_MISSING_RETURN",
                    &f.span,
                    format!("function '{}' can exit without returning {}", f.name, fn_ret_ty.display()),
                    None,
                    None,
                    "add an explicit `ret <expr>` along every control-flow path".to_string(),
                );
            } else {
                self.check_no_leaks(f, &st, None, &f.span);
            }
        }

        (
            st.proven_obligations,
            st.eliminated_bounds_checks,
            st.eliminated_div_checks,
        )
    }

    fn push_undecidable(&mut self, f: &FnDecl, e: &Expr) {
        self.emit_fn_diag(
            f,
            "E_CONTRACT_UNDECIDABLE",
            &e.span,
            format!("contract expression `{}` is outside decidable QF_LIA fragment", e.to_source()),
            Some(e.to_source()),
            None,
            "express contract using linear arithmetic, comparisons, and boolean logic".to_string(),
        );
    }

    fn verify_block(&mut self, f: &FnDecl, stmts: &[Stmt], st: &mut VerifyState, fn_ret_ty: &Type) -> bool {
        for stmt in stmts {
            if self.verify_stmt(f, stmt, st, fn_ret_ty) {
                return true;
            }
        }
        false
    }

    fn check_u8_narrowing(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        val_info: &ExprInfo,
        expr: &Expr,
        span: &Span,
    ) {
        if val_info.ty == Some(Type::U8) {
            st.proven_obligations += 1;
            return;
        }
        if let Some(ref lin) = val_info.lin {
            if let Some(c) = lin.as_const() {
                if (0..=255).contains(&c) {
                    st.proven_obligations += 1;
                    return;
                }
            }
            let goal = Formula::And(vec![
                Formula::ge(lin.clone(), LinExpr::constant(0)),
                Formula::le(lin.clone(), LinExpr::constant(255)),
            ]);
            self.check_obligation(
                f,
                st,
                &goal,
                "E_INT_OVERFLOW",
                &format!("narrowing `{}` to `u8` requires proof of `0 <= val && val <= 255`", expr.to_source()),
                Some(format!("0 <= {} && {} <= 255", expr.to_source(), expr.to_source())),
                span,
                &format!("guard `0 <= {0} && {0} <= 255` via `req`/`if` or mask with `({0} & 255)`", expr.to_source()),
            );
        } else {
            self.emit_fn_diag(
                f,
                "E_INT_OVERFLOW",
                span,
                format!("cannot prove non-linear expression `{}` fits in `u8` [0, 255]", expr.to_source()),
                Some(format!("0 <= {} && {} <= 255", expr.to_source(), expr.to_source())),
                None,
                format!("mask with `({} & 255)` or bind a proven `u8` value", expr.to_source()),
            );
        }
    }

    fn types_compatible(expected: &Type, actual: &Type) -> bool {
        if expected == actual {
            return true;
        }
        matches!(
            (expected, actual),
            (Type::I64, Type::U8) | (Type::U8, Type::I64)
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn bind_let_value(
        &mut self,
        f: &FnDecl,
        name: &str,
        ownership: Ownership,
        resolved_ty: &Type,
        refinement: Option<&Expr>,
        value: &Expr,
        span: &Span,
        st: &mut VerifyState,
        check_explicit_type: bool,
    ) -> Type {
        let mut val_info = self.verify_expr_info(f, value, st);

        // String literal passed where Slice<u8> is expected
        if let (Type::Slice(elem), ExprKind::Str(lit)) = (resolved_ty, &value.kind) {
            if **elem == Type::U8 {
                val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                val_info.is_view = true;
            }
        }
        // Empty ArrayLit zero-init for Slice<T>
        if let (Type::Slice(_), ExprKind::ArrayLit(elems)) = (resolved_ty, &value.kind) {
            if elems.is_empty() {
                val_info.ty = Some(resolved_ty.clone());
                val_info.slice_len = Some(LinExpr::constant(0));
            }
        }

        // Infer actual type when `let` omits explicit type annotation (parser defaults to Type::I64)
        let eff_ty = if *resolved_ty == Type::I64 {
            match &val_info.ty {
                Some(inferred) if !matches!(inferred, Type::I64 | Type::U8) => inferred.clone(),
                _ => resolved_ty.clone(),
            }
        } else {
            resolved_ty.clone()
        };

        if check_explicit_type && *resolved_ty != Type::I64 && !eff_ty.is_linear() {
            if let Some(ref vty) = val_info.ty {
                if !Self::types_compatible(&eff_ty, vty) {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        span,
                        format!(
                            "value `{}` of type `{}` does not match declared type `{}` for `{}`",
                            value.to_source(),
                            vty.display(),
                            eff_ty.display(),
                            name
                        ),
                        None,
                        None,
                        format!("produce a value of type `{}` for `{}`", eff_ty.display(), name),
                    );
                }
            }
        }

        // Narrowing check for `u8` locals & `[u8; N]` array initializers
        if eff_ty == Type::U8 {
            self.check_u8_narrowing(f, st, &val_info, value, span);
        } else if let Type::Array(ref elem_ty, exp_n) = eff_ty {
            match &value.kind {
                ExprKind::ArrayRepeat(val_e, n) => {
                    if *n != exp_n {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            span,
                            format!(
                                "array repeat length {} does not match expected length {}",
                                n, exp_n
                            ),
                            None,
                            None,
                            format!("use `[{}; {}]` to match declared length", val_e.to_source(), exp_n),
                        );
                    }
                    if **elem_ty == Type::U8 {
                        let el_info = self.verify_expr_info_readonly(val_e, st);
                        self.check_u8_narrowing(f, st, &el_info, val_e, &val_e.span);
                    }
                }
                ExprKind::ArrayRepeatConst(val_e, cname) => {
                    if let Some(ConstVal::Int(n)) = self.const_env.get(cname) {
                        if *n >= 0 && (*n as usize) != exp_n {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                span,
                                format!(
                                    "array repeat length `{}` ({}) does not match expected length {}",
                                    cname, n, exp_n
                                ),
                                None,
                                None,
                                format!("match array repeat length with declared length {}", exp_n),
                            );
                        }
                    }
                    if **elem_ty == Type::U8 {
                        let el_info = self.verify_expr_info_readonly(val_e, st);
                        self.check_u8_narrowing(f, st, &el_info, val_e, &val_e.span);
                    }
                }
                ExprKind::ArrayLit(elems) => {
                    if **elem_ty == Type::U8 {
                        for el in elems {
                            let el_info = self.verify_expr_info_readonly(el, st);
                            self.check_u8_narrowing(f, st, &el_info, el, &el.span);
                        }
                    }
                }
                _ => {}
            }
        }

        let eff_own = if eff_ty.is_linear() && ownership == Ownership::Copy {
            Ownership::Own
        } else if matches!(eff_ty, Type::Slice(_)) && val_info.is_view {
            Ownership::View
        } else {
            ownership
        };
        let ssa = st.fresh(name);
        st.var_types.insert(name.to_string(), eff_ty.clone());
        st.var_ownership.insert(name.to_string(), eff_own);
        st.ssa_map.insert(name.to_string(), ssa.clone());

        if let Some(ref lin) = val_info.lin {
            st.path_conds.push(Formula::eq(LinExpr::var(&ssa), lin.clone()));
        }
        self.assume_range_for_type(st, &eff_ty, &ssa);

        let mut bound_len_ssa: Option<String> = None;
        if matches!(eff_ty, Type::Slice(_)) {
            let len_key = format!("{}.len", name);
            let len_ssa = st.fresh(&len_key);
            st.ssa_map.insert(len_key.clone(), len_ssa.clone());
            st.slice_len_keys.insert(len_key);
            st.assume_slice_len_range(&len_ssa);
            if let Some(ref slen) = val_info.slice_len {
                st.path_conds.push(Formula::eq(LinExpr::var(&len_ssa), slen.clone()));
            }
            bound_len_ssa = Some(len_ssa);

            if !val_info.buf_origins.is_empty() {
                st.slice_buf_origin
                    .insert(name.to_string(), val_info.buf_origins.clone());
            } else {
                st.slice_buf_origin.remove(name);
            }
            if val_info.is_freed_slice {
                st.freed_slices.insert(name.to_string());
            } else {
                st.freed_slices.remove(name);
            }
        } else if matches!(eff_ty, Type::Enum(_)) {
            if val_info.is_view || ownership == Ownership::View {
                st.ro_enum_vars.insert(name.to_string());
            } else {
                st.ro_enum_vars.remove(name);
            }
            if !val_info.buf_origins.is_empty() {
                st.slice_buf_origin
                    .insert(name.to_string(), val_info.buf_origins.clone());
            } else {
                st.slice_buf_origin.remove(name);
            }
            if val_info.is_freed_slice {
                st.freed_slices.insert(name.to_string());
            } else {
                st.freed_slices.remove(name);
            }
        } else {
            st.ro_enum_vars.remove(name);
        }

        // Track capacity / freed status of buffers allocated via `mem.alloc(cap)`
        st.buf_caps.remove(name);
        st.freed_bufs.remove(name);
        if let ExprKind::Call { callee, args } = &value.kind {
            if callee == "mem.alloc" && args.len() == 1 {
                if let Some(cap_lin) = self.expr_to_lin(&args[0], st, &HashMap::new()) {
                    st.buf_caps.insert(name.to_string(), cap_lin);
                }
            } else if callee == "os.argc" && args.is_empty() {
                st.argc_ssa = Some(ssa.clone());
            }
        } else if let ExprKind::Var(src_v) = &value.kind {
            if st.freed_bufs.contains(src_v) {
                st.freed_bufs.insert(name.to_string());
            }
        }

        // Track per-field SSA, struct copy `view_fields`, and call-return `ens ret.<field>`
        if let Type::Struct(ref sname) = eff_ty {
            self.bind_struct_value_ssa(f, st, name, sname, value, &val_info);
        }

        if let Some(ref_expr) = refinement {
            let mut subst = HashMap::new();
            subst.insert("v".to_string(), LinExpr::var(&ssa));
            subst.insert(name.to_string(), LinExpr::var(&ssa));
            if let Some(ref lssa) = bound_len_ssa {
                subst.insert("v.len".to_string(), LinExpr::var(lssa));
                subst.insert(format!("{}.len", name), LinExpr::var(lssa));
            }
            match self.expr_to_formula(ref_expr, st, &subst) {
                Some(goal) => {
                    self.check_obligation(
                        f,
                        st,
                        &goal,
                        "E_REFINEMENT_FAIL",
                        &format!("refinement `{}` for `{}` not proven", ref_expr.to_source(), name),
                        Some(ref_expr.to_source()),
                        span,
                        &format!("strengthen preconditions or guard value assigned to `{}`", name),
                    );
                    st.path_conds.push(goal);
                }
                None => self.push_undecidable(f, ref_expr),
            }
        }

        if let Type::Resource { name: rname, state } = &eff_ty {
            let actual_state = match &value.kind {
                ExprKind::NewResource { name: nr, state: ns } => {
                    if nr != rname || ns != state {
                        self.emit_fn_diag(
                            f,
                            "E_STATE_MISMATCH",
                            span,
                            format!("expected {}@{}, got {}@{}", rname, state, nr, ns),
                            Some(format!("{}@{}", rname, state)),
                            None,
                            format!("construct `new {}@{}` or update annotation", rname, state),
                        );
                    }
                    ns.clone()
                }
                ExprKind::Call { callee, .. } => {
                    if let Some(sig) = self.resolve_callee_sig(f, callee) {
                        if let Type::Resource { state: rs, .. } = &sig.ret_ty {
                            rs.clone()
                        } else {
                            state.clone()
                        }
                    } else {
                        state.clone()
                    }
                }
                ExprKind::Var(src_r) => {
                    if let Some((sr, sown, ResourceStatus::Live(ss))) =
                        st.linear_state.get(src_r).cloned()
                    {
                        if sown == Ownership::View && eff_own == Ownership::Own {
                            self.emit_fn_diag(
                                f,
                                "E_VIEW_MOVE",
                                span,
                                format!("cannot move `view` resource '{}' into `own` binding '{}'", src_r, name),
                                Some(format!("own {}", name)),
                                None,
                                format!("bind '{}' as `view` or pass an `own` resource", name),
                            );
                        }
                        if &sr != rname || &ss != state {
                            self.emit_fn_diag(
                                f,
                                "E_STATE_MISMATCH",
                                span,
                                format!("expected {}@{}, got {}@{}", rname, state, sr, ss),
                                Some(format!("{}@{}", rname, state)),
                                None,
                                format!("transition `{}` to `{}` first", src_r, state),
                            );
                        }
                        if eff_own == Ownership::Own {
                            st.linear_state.insert(
                                src_r.clone(),
                                (sr, sown, ResourceStatus::Consumed(span.line)),
                            );
                        }
                        ss
                    } else {
                        state.clone()
                    }
                }
                _ => state.clone(),
            };
            if let Some((old_r, Ownership::Own, ResourceStatus::Live(old_s))) =
                st.linear_state.get(name).cloned()
            {
                self.emit_fn_diag(
                    f,
                    "E_RESOURCE_LEAK",
                    span,
                    format!(
                        "linear resource leak: shadowing unconsumed `{}: {}@{}`",
                        name, old_r, old_s
                    ),
                    Some(format!("linear resource {} consumed before shadowing", name)),
                    None,
                    format!("consume `{}` before rebinding `{}`", name, name),
                );
            }
            st.linear_state.insert(
                name.to_string(),
                (rname.clone(), eff_own, ResourceStatus::Live(actual_state)),
            );
        } else if let Some((old_r, Ownership::Own, ResourceStatus::Live(old_s))) =
            st.linear_state.get(name).cloned()
        {
            self.emit_fn_diag(
                f,
                "E_RESOURCE_LEAK",
                span,
                format!(
                    "linear resource leak: shadowing unconsumed `{}: {}@{}`",
                    name, old_r, old_s
                ),
                Some(format!("linear resource {} consumed before shadowing", name)),
                None,
                format!("consume `{}` before rebinding `{}`", name, name),
            );
            st.linear_state.remove(name);
        }

        eff_ty
    }

    fn verify_stmt(&mut self, f: &FnDecl, stmt: &Stmt, st: &mut VerifyState, fn_ret_ty: &Type) -> bool {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let resolved_ty = self.resolve_type(ty, &f.name, &f.crate_name, &stmt.span);
                let _ = self.bind_let_value(
                    f,
                    name,
                    *ownership,
                    &resolved_ty,
                    refinement.as_ref(),
                    value,
                    &stmt.span,
                    st,
                    false,
                );
                false
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                let resolved_ty = self.resolve_type(ty, &f.name, &f.crate_name, &stmt.span);
                let scr_info = self.verify_expr_info(f, scrutinee, st);
                let scr_lin = scr_info.lin;
                let scr_is_view = scr_info.is_view;
                let scr_buf_origins = scr_info.buf_origins;
                let scr_is_freed_slice = scr_info.is_freed_slice;
                let outer_linear_keys: HashSet<String> = st.linear_state.keys().cloned().collect();
                let mut scoped_exempt = outer_linear_keys.clone();
                scoped_exempt.insert(name.clone());
                let pre_breaks = st.break_states.len();
                let pre_path_len = st.path_conds.len();

                let scr_enum_name: Option<String> = match scr_info.ty {
                    Some(Type::Enum(en)) => Some(en),
                    _ => match &scrutinee.kind {
                        ExprKind::Var(v) => match st.var_types.get(v) {
                            Some(Type::Enum(en)) => Some(en.clone()),
                            _ => None,
                        },
                        ExprKind::EnumVariant { enum_name, .. } => Some(enum_name.clone()),
                        ExprKind::Call { callee, .. } => match self.resolve_callee_sig(f, callee).map(|s| &s.ret_ty) {
                            Some(Type::Enum(en)) => Some(en.clone()),
                            _ => None,
                        },
                        _ => None,
                    },
                };
                let mut covered_variants: HashSet<String> = HashSet::new();
                let mut all_diverge = !arms.is_empty();
                let mut has_wildcard = false;
                let mut neg_pats: Vec<Formula> = Vec::new();
                let mut surviving_arms: Vec<VerifyState> = Vec::new();
                let mut new_breaks = Vec::new();
                let mut inferred_ty: Option<Type> = None;

                for arm in arms {
                    let mut arm_st = st.clone();
                    arm_st.path_conds.extend(neg_pats.clone());
                    if let Some(ref pat) = arm.pattern {
                        if let ExprKind::EnumVariant { enum_name, variant, .. } = &pat.kind {
                            if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)).cloned() {
                                if scr_enum_name.as_deref() == Some(enum_name.as_str()) {
                                    covered_variants.insert(variant.clone());
                                }
                                if let Some(ref bname) = arm.binding {
                                    if let Some(ref raw_pty) = vdecl.payload {
                                        let pty = self.resolve_type(raw_pty, &f.name, &f.crate_name, &pat.span);
                                        self.bind_match_payload(
                                            &mut arm_st,
                                            bname,
                                            &pty,
                                            scr_is_view,
                                            &scr_buf_origins,
                                            scr_is_freed_slice,
                                        );
                                    } else {
                                        self.emit_fn_diag(
                                            f,
                                            "E_TYPE_MISMATCH",
                                            &pat.span,
                                            format!(
                                                "enum variant `{}::{}` has no payload to bind to `{}`",
                                                enum_name, variant, bname
                                            ),
                                            None,
                                            None,
                                            format!(
                                                "remove payload binding `({})` from pattern `{}::{}`",
                                                bname, enum_name, variant
                                            ),
                                        );
                                    }
                                }
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_UNKNOWN_VARIANT",
                                    &pat.span,
                                    format!("unknown enum variant `{}::{}` in match pattern", enum_name, variant),
                                    None,
                                    None,
                                    format!("check declared variants of enum `{}`", enum_name),
                                );
                            }
                        } else if let Some(ref bname) = arm.binding {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                &pat.span,
                                format!(
                                    "match pattern `{}` cannot bind payload `{}` (not an enum variant)",
                                    pat.to_source(),
                                    bname
                                ),
                                None,
                                None,
                                "bind payloads only on payload-carrying enum variant patterns".to_string(),
                            );
                        }
                        if let (Some(ref sl), Some(pl)) = (&scr_lin, self.expr_to_lin(pat, st, &HashMap::new())) {
                            let eq_f = Formula::eq(sl.clone(), pl);
                            arm_st.path_conds.push(eq_f.clone());
                            neg_pats.push(Formula::not(eq_f));
                        }
                    } else {
                        has_wildcard = true;
                    }

                    let arm_diverged = if arm.body.is_empty() {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &stmt.span,
                            format!(
                                "empty match arm in `let {}: {} = match ...` (expected expression or `ret`/`break`)",
                                name,
                                resolved_ty.display()
                            ),
                            None,
                            None,
                            format!("end every non-diverging match arm with a value of type `{}`", resolved_ty.display()),
                        );
                        false
                    } else {
                        let (prefix, last_slice) = arm.body.split_at(arm.body.len() - 1);
                        let last = &last_slice[0];
                        let prefix_div = self.verify_block(f, prefix, &mut arm_st, fn_ret_ty);
                        if prefix_div {
                            true
                        } else if let StmtKind::Expr(val_expr) = &last.kind {
                            let arm_ty = self.bind_let_value(
                                f,
                                name,
                                *ownership,
                                &resolved_ty,
                                refinement.as_ref(),
                                val_expr,
                                &last.span,
                                &mut arm_st,
                                true,
                            );
                            if inferred_ty.is_none() {
                                inferred_ty = Some(arm_ty);
                            }
                            false
                        } else {
                            let last_div = self.verify_stmt(f, last, &mut arm_st, fn_ret_ty);
                            if !last_div {
                                self.emit_fn_diag(
                                    f,
                                    "E_TYPE_MISMATCH",
                                    &last.span,
                                    format!(
                                        "match arm in `let {}: {} = match ...` must end with a value expression or diverge (`ret`/`break`)",
                                        name,
                                        resolved_ty.display()
                                    ),
                                    None,
                                    None,
                                    format!("end the match arm with a `{}` expression or `ret`/`break`", resolved_ty.display()),
                                );
                            }
                            last_div
                        }
                    };

                    st.proven_obligations += arm_st.proven_obligations - st.proven_obligations;
                    st.eliminated_bounds_checks += arm_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
                    st.eliminated_div_checks += arm_st.eliminated_div_checks - st.eliminated_div_checks;
                    st.ssa_counter = st.ssa_counter.max(arm_st.ssa_counter);
                    new_breaks.extend(arm_st.break_states.iter().skip(pre_breaks).cloned());

                    if !arm_diverged {
                        self.check_scoped_leaks(f, &arm_st, &scoped_exempt, &stmt.span);
                        if let Some(ref bname) = arm.binding {
                            if bname != name {
                                arm_st.restore_shadowed_var(st, bname);
                            }
                        }
                        all_diverge = false;
                        surviving_arms.push(arm_st);
                    }
                }

                // Exhaustiveness check: enum matches must cover all variants or have `_`;
                // non-enum `let ... = match` must have `_` so `name` is always initialized!
                let mut is_exhaustive = has_wildcard;
                if let Some(ref ename) = scr_enum_name {
                    if !has_wildcard {
                        if let Some(all_vars) = self.enum_order.get(ename) {
                            let missing: Vec<String> = all_vars
                                .iter()
                                .filter(|v| !covered_variants.contains(*v))
                                .cloned()
                                .collect();
                            if missing.is_empty() {
                                is_exhaustive = true;
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_NON_EXHAUSTIVE_MATCH",
                                    &stmt.span,
                                    format!(
                                        "non-exhaustive match on enum `{}` in `let {} = match`: missing variant(s) {}",
                                        ename,
                                        name,
                                        missing.join(", ")
                                    ),
                                    Some(format!("exhaustive match over {}", ename)),
                                    None,
                                    format!("add arms for {} or a wildcard `_ => ...` arm", missing.join(", ")),
                                );
                            }
                        }
                    }
                } else if !has_wildcard {
                    self.emit_fn_diag(
                        f,
                        "E_NON_EXHAUSTIVE_MATCH",
                        &stmt.span,
                        format!(
                            "non-exhaustive `let {} = match` requires a wildcard `_ => ...` arm",
                            name
                        ),
                        Some("exhaustive match expression".to_string()),
                        None,
                        "add a wildcard `_ => ...` arm to guarantee initialization".to_string(),
                    );
                }

                st.break_states.extend(new_breaks);

                if all_diverge && is_exhaustive {
                    return true;
                }

                let final_ty = inferred_ty.unwrap_or(resolved_ty);
                let final_own = if surviving_arms
                    .iter()
                    .any(|a| a.var_ownership.get(name) == Some(&Ownership::View))
                {
                    Ownership::View
                } else if final_ty.is_linear() && *ownership == Ownership::Copy {
                    Ownership::Own
                } else {
                    *ownership
                };
                st.var_types.insert(name.clone(), final_ty.clone());
                st.var_ownership.insert(name.clone(), final_own);

                if let Some(first_arm) = surviving_arms.first() {
                    // Check linear agreement for outer resources and newly bound linear `name`
                    for other_arm in surviving_arms.iter().skip(1) {
                        for k in &scoped_exempt {
                            if let (Some((_, _, s1)), Some((_, _, s2))) =
                                (first_arm.linear_state.get(k), other_arm.linear_state.get(k))
                            {
                                if !s1.same_state(s2) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_LINEAR_BRANCH_DIVERGE",
                                        &stmt.span,
                                        format!(
                                            "linear resource '{}' has inconsistent states across match arms ({:?} vs {:?})",
                                            k, s1, s2
                                        ),
                                        Some(format!("linear state agreement for {}", k)),
                                        None,
                                        format!("ensure all non-returning match arms leave '{}' in the same state", k),
                                    );
                                }
                            }
                        }
                    }

                    // Conservative view, view_fields, ro_enum_vars, slice_len_keys propagation
                    for arm_st in &surviving_arms {
                        for (k, own) in &arm_st.var_ownership {
                            if *own == Ownership::View && st.var_types.contains_key(k) {
                                st.var_ownership.insert(k.clone(), Ownership::View);
                            }
                        }
                        for v in &arm_st.ro_enum_vars {
                            if st.var_types.contains_key(v) {
                                st.ro_enum_vars.insert(v.clone());
                            }
                        }
                        st.view_fields.extend(arm_st.view_fields.iter().cloned());
                        st.slice_len_keys.extend(arm_st.slice_len_keys.iter().cloned());
                    }

                    // Merge buf_caps, freed_bufs, slice_buf_origin, freed_slices across arms
                    let arm_refs: Vec<&VerifyState> = surviving_arms.iter().collect();
                    Self::merge_branch_memory_state(st, &arm_refs);

                    // Collect every modified outer key plus `name` and `name.*`
                    let name_dot = format!("{}.", name);
                    let mut to_merge = BTreeSet::new();
                    to_merge.insert(name.clone());
                    for arm_st in &surviving_arms {
                        for (k, v) in &arm_st.ssa_map {
                            let root = k.split('.').next().unwrap_or(k);
                            if k == name
                                || k.starts_with(&name_dot)
                                || (st.ssa_map.get(k) != Some(v) && st.var_types.contains_key(root))
                            {
                                to_merge.insert(k.clone());
                            }
                        }
                    }

                    let mut merged_pairs: Vec<(String, String)> = Vec::with_capacity(to_merge.len());
                    for var in to_merge {
                        let merged = st.fresh(&var);
                        st.ssa_map.insert(var.clone(), merged.clone());
                        st.buf_caps.remove(&var);
                        self.assume_range_for_ssa_key(st, &var, &merged);
                        merged_pairs.push((var, merged));
                    }

                    if surviving_arms.len() <= 8 && !merged_pairs.is_empty() {
                        let mut disj = Vec::new();
                        for arm_st in &surviving_arms {
                            let mut branch = Vec::new();
                            for (var, merged) in &merged_pairs {
                                let a_ssa = arm_st.current_ssa(var);
                                branch.push(Formula::eq(
                                    LinExpr::var(merged),
                                    LinExpr::var(&a_ssa),
                                ));
                            }
                            branch.extend(arm_st.path_conds.iter().skip(pre_path_len).cloned());
                            disj.push(Formula::And(branch));
                        }
                        if !disj.is_empty() {
                            st.path_conds.push(Formula::Or(disj));
                        }
                    }

                    for k in &scoped_exempt {
                        if let Some(val) = first_arm.linear_state.get(k).cloned() {
                            st.linear_state.insert(k.clone(), val);
                        }
                    }
                } else {
                    // Fallback if no arm survived (e.g. non-exhaustive all-diverging match)
                    let ssa = st.fresh(name);
                    st.ssa_map.insert(name.clone(), ssa.clone());
                    self.assume_range_for_type(st, &final_ty, &ssa);
                }
                false
            }
            StmtKind::Assign { name, value } => {
                let mut val_info = self.verify_expr_info(f, value, st);
                let var_ty = st.var_types.get(name).cloned();

                // Linear resource leak / move check on assignment
                let is_self_assign = matches!(&value.kind, ExprKind::Var(src) if src == name);
                if !is_self_assign {
                    if let Some((old_r, Ownership::Own, ResourceStatus::Live(old_s))) =
                        st.linear_state.get(name).cloned()
                    {
                        self.emit_fn_diag(
                            f,
                            "E_RESOURCE_LEAK",
                            &stmt.span,
                            format!(
                                "linear resource leak: overwriting unconsumed `{}: {}@{}`",
                                name, old_r, old_s
                            ),
                            Some(format!("linear resource {} consumed before assignment", name)),
                            None,
                            format!("consume `{}` before reassigning it", name),
                        );
                    }
                    if let ExprKind::Var(src) = &value.kind {
                        if let Some((sr, sown, sstat)) = st.linear_state.get(src).cloned() {
                            let target_own = st
                                .var_ownership
                                .get(name)
                                .copied()
                                .unwrap_or(Ownership::Own);
                            if sown == Ownership::View && target_own == Ownership::Own {
                                self.emit_fn_diag(
                                    f,
                                    "E_VIEW_MOVE",
                                    &stmt.span,
                                    format!(
                                        "cannot move `view` resource '{}' into `own` variable '{}'",
                                        src, name
                                    ),
                                    Some(format!("own {}", name)),
                                    None,
                                    format!("assign an `own` resource to '{}'", name),
                                );
                            }
                            if let ResourceStatus::Live(ss) = sstat {
                                if target_own == Ownership::Own {
                                    st.linear_state.insert(
                                        src.clone(),
                                        (sr.clone(), sown, ResourceStatus::Consumed(stmt.span.line)),
                                    );
                                }
                                st.linear_state.insert(
                                    name.clone(),
                                    (sr, target_own, ResourceStatus::Live(ss)),
                                );
                            } else {
                                st.linear_state.insert(
                                    name.clone(),
                                    (sr, target_own, sstat),
                                );
                            }
                        }
                    } else if let Some(Type::Resource { name: rname, state }) = val_info.ty.as_ref() {
                        let target_own = st
                            .var_ownership
                            .get(name)
                            .copied()
                            .unwrap_or(Ownership::Own);
                        st.linear_state.insert(
                            name.clone(),
                            (rname.clone(), target_own, ResourceStatus::Live(state.clone())),
                        );
                    }
                }

                if let (Some(Type::Slice(ref elem)), ExprKind::Str(lit)) = (&var_ty, &value.kind) {
                    if **elem == Type::U8 {
                        val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                        val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                        val_info.is_view = true;
                    }
                }

                if var_ty == Some(Type::U8) {
                    self.check_u8_narrowing(f, st, &val_info, value, &stmt.span);
                }

                if matches!(var_ty, Some(Type::Slice(_))) && val_info.is_view {
                    // Prevent laundering a read-only `view` slice into a mutable slice variable!
                    st.var_ownership.insert(name.clone(), Ownership::View);
                }

                let ssa = st.fresh(name);
                st.ssa_map.insert(name.clone(), ssa.clone());
                // SOUNDNESS FIX (Mythos v1.0.1): Reassigning a buffer var MUST invalidate its old tracked capacity!
                st.buf_caps.remove(name);
                st.freed_bufs.remove(name);
                if let ExprKind::Call { callee, args } = &value.kind {
                    if callee == "mem.alloc" && args.len() == 1 {
                        if let Some(cap_lin) = self.expr_to_lin(&args[0], st, &HashMap::new()) {
                            st.buf_caps.insert(name.clone(), cap_lin);
                        }
                    } else if callee == "os.argc" && args.is_empty() {
                        st.argc_ssa = Some(ssa.clone());
                    }
                } else if let ExprKind::Var(src_v) = &value.kind {
                    if st.freed_bufs.contains(src_v) {
                        st.freed_bufs.insert(name.clone());
                    }
                }
                if let Some(ref lin) = val_info.lin {
                    st.path_conds.push(Formula::eq(LinExpr::var(&ssa), lin.clone()));
                }
                match &var_ty {
                    Some(Type::Slice(_)) => {
                        let len_key = format!("{}.len", name);
                        let len_ssa = st.fresh(&len_key);
                        st.ssa_map.insert(len_key.clone(), len_ssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&len_ssa);
                        if let Some(ref slen) = val_info.slice_len {
                            st.path_conds.push(Formula::eq(LinExpr::var(&len_ssa), slen.clone()));
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(name.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(name);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(name.clone());
                        } else {
                            st.freed_slices.remove(name);
                        }
                    }
                    Some(Type::Struct(sname)) => {
                        self.bind_struct_value_ssa(f, st, name, sname, value, &val_info);
                    }
                    Some(Type::Enum(ename)) => {
                        self.assume_enum_range(st, &ssa, ename);
                        if val_info.is_view {
                            st.ro_enum_vars.insert(name.clone());
                        } else {
                            st.ro_enum_vars.remove(name);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(name.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(name);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(name.clone());
                        } else {
                            st.freed_slices.remove(name);
                        }
                    }
                    Some(ty) => self.assume_range_for_type(st, ty, &ssa),
                    None => st.assume_i64_range(&ssa),
                }
                false
            }
            StmtKind::FieldAssign { target, fields, value } => {
                let full_path = if fields.is_empty() {
                    target.clone()
                } else {
                    format!("{}.{}", target, fields.join("."))
                };
                if st.var_ownership.get(target) == Some(&Ownership::View) {
                    self.emit_fn_diag(
                        f,
                        "E_VIEW_MUTATE",
                        &stmt.span,
                        format!("cannot mutate field `{}` through read-only `view` borrow", full_path),
                        Some(format!("view {}", target)),
                        None,
                        format!("remove `view` from parameter `{}` to allow field mutation", target),
                    );
                }

                // Resolve nested struct field chain and check existence
                let resolved_field_ty = if let Some(root_ty) = st.var_types.get(target).cloned() {
                    let mut cur = root_ty;
                    let mut ok = true;
                    for fld in fields {
                        match cur {
                            Type::Struct(ref sname) => {
                                if let Some(decl_fields) = self.structs.get(sname) {
                                    if let Some((_, fty, _)) = decl_fields.iter().find(|(n, _, _)| n == fld) {
                                        cur = fty.clone();
                                    } else {
                                        self.emit_fn_diag(
                                            f,
                                            "E_UNKNOWN_FIELD",
                                            &stmt.span,
                                            format!("struct `{}` has no field `{}` in assignment `{}`", sname, fld, full_path),
                                            None,
                                            None,
                                            format!("check declared fields of struct `{}`", sname),
                                        );
                                        ok = false;
                                        break;
                                    }
                                } else {
                                    self.emit_fn_diag(
                                        f,
                                        "E_UNKNOWN_STRUCT",
                                        &stmt.span,
                                        format!("unknown struct `{}` in field assignment `{}`", sname, full_path),
                                        None,
                                        None,
                                        format!("declare `struct {}` before mutating its fields", sname),
                                    );
                                    ok = false;
                                    break;
                                }
                            }
                            ref other => {
                                self.emit_fn_diag(
                                    f,
                                    "E_UNKNOWN_FIELD",
                                    &stmt.span,
                                    format!("cannot access field `{}` on non-struct type `{}` in `{}`", fld, other.display(), full_path),
                                    None,
                                    None,
                                    format!("ensure `{}` has a struct type with field `{}`", target, fld),
                                );
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok { Some(cur) } else { None }
                } else {
                    None
                };

                let mut val_info = self.verify_expr_info(f, value, st);

                if let (Some(Type::Slice(ref elem)), ExprKind::Str(lit)) = (&resolved_field_ty, &value.kind) {
                    if **elem == Type::U8 {
                        val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                        val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                        val_info.is_view = true;
                    }
                }

                if let Some(ref fty) = resolved_field_ty {
                    if *fty == Type::U8 {
                        self.check_u8_narrowing(f, st, &val_info, value, &stmt.span);
                    } else if let Some(ref vty) = val_info.ty {
                        if !Self::types_compatible(fty, vty) {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                &stmt.span,
                                format!("cannot assign value of type `{}` to field `{}` of type `{}`", vty.display(), full_path, fty.display()),
                                None,
                                None,
                                format!("assign a value of type `{}` to `{}`", fty.display(), full_path),
                            );
                        }
                    }
                }

                let ssa = st.fresh(&full_path);
                st.ssa_map.insert(full_path.clone(), ssa.clone());
                if let Some(ref lin) = val_info.lin {
                    st.path_conds.push(Formula::eq(LinExpr::var(&ssa), lin.clone()));
                }
                match &resolved_field_ty {
                    Some(Type::Slice(_)) => {
                        let len_key = format!("{}.len", full_path);
                        let len_ssa = st.fresh(&len_key);
                        st.ssa_map.insert(len_key.clone(), len_ssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&len_ssa);
                        if let Some(ref slen) = val_info.slice_len {
                            st.path_conds.push(Formula::eq(LinExpr::var(&len_ssa), slen.clone()));
                        }
                        if val_info.is_view {
                            st.view_fields.insert(full_path.clone());
                        } else {
                            st.view_fields.remove(&full_path);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(full_path.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(&full_path);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(full_path.clone());
                        } else {
                            st.freed_slices.remove(&full_path);
                        }
                    }
                    Some(Type::Struct(sub_sname)) => {
                        self.bind_struct_value_ssa(f, st, &full_path, sub_sname, value, &val_info);
                    }
                    Some(Type::Enum(ename)) => {
                        self.assume_enum_range(st, &ssa, ename);
                        if val_info.is_view {
                            st.view_fields.insert(full_path.clone());
                        } else {
                            st.view_fields.remove(&full_path);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(full_path.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(&full_path);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(full_path.clone());
                        } else {
                            st.freed_slices.remove(&full_path);
                        }
                    }
                    Some(fty) => self.assume_range_for_type(st, fty, &ssa),
                    None => st.assume_i64_range(&ssa),
                }
                false
            }
            StmtKind::IndexAssign { array, index, value } => {
                let idx_info = self.verify_expr_info(f, index, st);
                let val_info = self.verify_expr_info(f, value, st);
                let arr_ty = st.var_types.get(array).cloned();
                if st.var_ownership.get(array) == Some(&Ownership::View) {
                    self.emit_fn_diag(
                        f,
                        "E_VIEW_MUTATE",
                        &stmt.span,
                        format!("cannot mutate element `{}[{}]` through read-only `view` borrow", array, index.to_source()),
                        Some(format!("view {}", array)),
                        None,
                        format!("remove `view` from `{}` to allow indexed mutation", array),
                    );
                }
                match arr_ty {
                    Some(Type::Array(elem_ty, n)) => {
                        if let Some(idx_e) = idx_info.lin {
                            let bounds_goal = Formula::And(vec![
                                Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                                Formula::lt(idx_e, LinExpr::constant(n as i128)),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &bounds_goal,
                                "E_BOUNDS_UNPROVEN",
                                &format!("array write `{}[{}]` out-of-bounds (len = {})", array, index.to_source(), n),
                                Some(format!("0 <= {} < {}", index.to_source(), n)),
                                &stmt.span,
                                &format!("prove `0 <= {} && {} < {}` via `req`, `inv`, or `if` guard", index.to_source(), index.to_source(), n),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_BOUNDS_UNPROVEN",
                                &stmt.span,
                                format!("non-linear array write index `{}` cannot be proven in bounds [0, {})", index.to_source(), n),
                                Some(format!("0 <= {} < {}", index.to_source(), n)),
                                None,
                                "mask or guard index with a decidable linear bound".to_string(),
                            );
                        }
                        if *elem_ty == Type::U8 {
                            self.check_u8_narrowing(f, st, &val_info, value, &stmt.span);
                        }
                    }
                    Some(Type::Slice(elem_ty)) => {
                        if st.is_slice_freed(array) {
                            self.emit_fn_diag(
                                f,
                                "E_USE_AFTER_FREE",
                                &stmt.span,
                                format!(
                                    "use-after-free: slice `{}` derives from a buffer freed via `mem.free`",
                                    array
                                ),
                                Some(format!("backing buffer of `{}` live", array)),
                                None,
                                format!("do not write to `{}` after freeing its backing buffer", array),
                            );
                        }
                        self.require_effect(f, "mem", "slice.store", &stmt.span);
                        let len_e = LinExpr::var(st.current_ssa(&format!("{}.len", array)));
                        if let Some(idx_e) = idx_info.lin {
                            let bounds_goal = Formula::And(vec![
                                Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                                Formula::lt(idx_e, len_e),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &bounds_goal,
                                "E_SLICE_BOUNDS",
                                &format!("slice write `{}[{}]` out of bounds (must prove `0 <= idx && idx < {}.len`)", array, index.to_source(), array),
                                Some(format!("0 <= {} && {} < {}.len", index.to_source(), index.to_source(), array)),
                                &stmt.span,
                                &format!("guard `if {0} >= 0 && {0} < {1}.len` or iterate with `for {0} in 0..{1}.len`", index.to_source(), array),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_SLICE_BOUNDS",
                                &stmt.span,
                                format!("non-linear slice write index `{}` cannot be proven in [0, {}.len)", index.to_source(), array),
                                Some(format!("0 <= {} && {} < {}.len", index.to_source(), index.to_source(), array)),
                                None,
                                format!("guard index with `0 <= idx && idx < {}.len`", array),
                            );
                        }
                        if *elem_ty == Type::U8 {
                            self.check_u8_narrowing(f, st, &val_info, value, &stmt.span);
                        }
                    }
                    _ => {}
                }
                false
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let _ = self.verify_expr(f, cond, st);
                // SOUNDNESS FIX (Mythos): NEVER default opaque condition to Formula::True!
                let cond_form: Option<Formula> = self.expr_to_formula(cond, st, &HashMap::new());
                let outer_linear_keys: HashSet<String> = st.linear_state.keys().cloned().collect();
                let pre_breaks = st.break_states.len();

                let mut then_st = st.clone();
                if let Some(ref cf) = cond_form {
                    then_st.path_conds.push(cf.clone());
                } else {
                    self.extract_then_conjuncts(cond, st, &mut then_st.path_conds);
                }
                let then_ret = self.verify_block(f, then_body, &mut then_st, fn_ret_ty);
                if !then_ret {
                    self.check_scoped_leaks(f, &then_st, &outer_linear_keys, &stmt.span);
                }

                // Advance ssa_counter before cloning `else_st` so then/else never collide on fresh SSA names!
                let mut else_st = st.clone();
                else_st.ssa_counter = then_st.ssa_counter;
                if let Some(ref cf) = cond_form {
                    else_st.path_conds.push(Formula::not(cf.clone()));
                }
                let else_ret = self.verify_block(f, else_body, &mut else_st, fn_ret_ty);
                if !else_ret {
                    self.check_scoped_leaks(f, &else_st, &outer_linear_keys, &stmt.span);
                }

                st.proven_obligations += (then_st.proven_obligations - st.proven_obligations)
                    + (else_st.proven_obligations - st.proven_obligations);
                st.eliminated_bounds_checks += (then_st.eliminated_bounds_checks - st.eliminated_bounds_checks)
                    + (else_st.eliminated_bounds_checks - st.eliminated_bounds_checks);
                st.eliminated_div_checks += (then_st.eliminated_div_checks - st.eliminated_div_checks)
                    + (else_st.eliminated_div_checks - st.eliminated_div_checks);

                let mut new_breaks = Vec::new();
                new_breaks.extend(then_st.break_states.iter().skip(pre_breaks).cloned());
                new_breaks.extend(else_st.break_states.iter().skip(pre_breaks).cloned());

                if then_ret && else_ret {
                    st.break_states.extend(new_breaks);
                    return true;
                } else if then_ret && !else_ret {
                    let obs = st.proven_obligations;
                    let bnds = st.eliminated_bounds_checks;
                    let divs = st.eliminated_div_checks;
                    *st = else_st;
                    st.proven_obligations = obs;
                    st.eliminated_bounds_checks = bnds;
                    st.eliminated_div_checks = divs;
                    st.break_states.truncate(pre_breaks);
                    st.break_states.extend(new_breaks);
                    return false;
                } else if !then_ret && else_ret {
                    let obs = st.proven_obligations;
                    let bnds = st.eliminated_bounds_checks;
                    let divs = st.eliminated_div_checks;
                    *st = then_st;
                    st.proven_obligations = obs;
                    st.eliminated_bounds_checks = bnds;
                    st.eliminated_div_checks = divs;
                    st.break_states.truncate(pre_breaks);
                    st.break_states.extend(new_breaks);
                    return false;
                } else {
                    for (k, (_, _, t_stat)) in &then_st.linear_state {
                        if st.linear_state.contains_key(k) {
                            if let Some((_, _, e_stat)) = else_st.linear_state.get(k) {
                                if !t_stat.same_state(e_stat) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_LINEAR_BRANCH_DIVERGE",
                                        &stmt.span,
                                        format!(
                                            "linear resource '{}' has inconsistent states across if/else branches ({:?} vs {:?})",
                                            k, t_stat, e_stat
                                        ),
                                        Some(format!("linear state agreement for {}", k)),
                                        None,
                                        format!("ensure both branches leave '{}' in the same state or consumed", k),
                                    );
                                }
                            }
                        }
                    }

                    // Conservative view propagation across branches
                    for (k, own) in &then_st.var_ownership {
                        if *own == Ownership::View && st.var_types.contains_key(k) {
                            st.var_ownership.insert(k.clone(), Ownership::View);
                        }
                    }
                    for (k, own) in &else_st.var_ownership {
                        if *own == Ownership::View && st.var_types.contains_key(k) {
                            st.var_ownership.insert(k.clone(), Ownership::View);
                        }
                    }
                    for v in then_st.ro_enum_vars.iter().chain(else_st.ro_enum_vars.iter()) {
                        if st.var_types.contains_key(v) {
                            st.ro_enum_vars.insert(v.clone());
                        }
                    }
                    st.view_fields.extend(then_st.view_fields.iter().cloned());
                    st.view_fields.extend(else_st.view_fields.iter().cloned());

                    // Mythos #2: Intersect buf_caps and union freed_bufs / derived freed_slices!
                    Self::merge_branch_memory_state(st, &[&then_st, &else_st]);

                    let mut modified = BTreeSet::new();
                    for (k, v) in &then_st.ssa_map {
                        if st.ssa_map.get(k) != Some(v) && (st.var_types.contains_key(k) || k.contains('.')) {
                            modified.insert(k.clone());
                        }
                    }
                    for (k, v) in &else_st.ssa_map {
                        if st.ssa_map.get(k) != Some(v) && (st.var_types.contains_key(k) || k.contains('.')) {
                            modified.insert(k.clone());
                        }
                    }
                    st.ssa_counter = then_st.ssa_counter.max(else_st.ssa_counter);
                    let pre_path_len = st.path_conds.len();
                    let then_new = then_st.path_conds.len().saturating_sub(pre_path_len);
                    let else_new = else_st.path_conds.len().saturating_sub(pre_path_len);
                    let or_count = st.path_conds.iter().filter(|f| matches!(f, Formula::Or(_))).count();

                    let mut merged_pairs: Vec<(String, String, String)> = Vec::with_capacity(modified.len());
                    for var in modified {
                        let t_ssa = then_st.current_ssa(&var);
                        let e_ssa = else_st.current_ssa(&var);
                        let merged = st.fresh(&var);
                        st.ssa_map.insert(var.clone(), merged.clone());
                        st.buf_caps.remove(&var);
                        self.assume_range_for_ssa_key(st, &var, &merged);
                        merged_pairs.push((merged, t_ssa, e_ssa));
                    }
                    if !merged_pairs.is_empty() && or_count < 8 && then_new <= 64 && else_new <= 64 {
                        let mut then_branch = Vec::new();
                        for (merged, t_ssa, _) in &merged_pairs {
                            then_branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(t_ssa)));
                        }
                        if let Some(ref cf) = cond_form {
                            then_branch.push(cf.clone());
                        }
                        then_branch.extend(
                            then_st.path_conds.iter().skip(pre_path_len)
                                .filter(|f| !matches!(f, Formula::Or(_)))
                                .cloned()
                        );
                        let mut else_branch = Vec::new();
                        for (merged, _, e_ssa) in &merged_pairs {
                            else_branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(e_ssa)));
                        }
                        if let Some(ref cf) = cond_form {
                            else_branch.push(Formula::not(cf.clone()));
                        }
                        else_branch.extend(
                            else_st.path_conds.iter().skip(pre_path_len)
                                .filter(|f| !matches!(f, Formula::Or(_)))
                                .cloned()
                        );
                        st.path_conds.push(Formula::Or(vec![
                            Formula::And(then_branch),
                            Formula::And(else_branch),
                        ]));
                    }
                    for (k, val) in then_st.linear_state {
                        if st.linear_state.contains_key(&k) {
                            st.linear_state.insert(k, val);
                        }
                    }
                    st.break_states.extend(new_breaks);
                    false
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let scr_info = self.verify_expr_info(f, scrutinee, st);
                let scr_lin = scr_info.lin;
                let scr_is_view = scr_info.is_view;
                let scr_buf_origins = scr_info.buf_origins;
                let scr_is_freed_slice = scr_info.is_freed_slice;
                let outer_linear_keys: HashSet<String> = st.linear_state.keys().cloned().collect();
                let pre_breaks = st.break_states.len();
                let pre_path_len = st.path_conds.len();

                let scr_enum_name: Option<String> = match scr_info.ty {
                    Some(Type::Enum(en)) => Some(en),
                    _ => match &scrutinee.kind {
                        ExprKind::Var(v) => match st.var_types.get(v) {
                            Some(Type::Enum(en)) => Some(en.clone()),
                            _ => None,
                        },
                        ExprKind::EnumVariant { enum_name, .. } => Some(enum_name.clone()),
                        ExprKind::Call { callee, .. } => match self.resolve_callee_sig(f, callee).map(|s| &s.ret_ty) {
                            Some(Type::Enum(en)) => Some(en.clone()),
                            _ => None,
                        },
                        _ => None,
                    },
                };
                let mut covered_variants: HashSet<String> = HashSet::new();

                let mut all_return = !arms.is_empty();
                let mut has_wildcard = false;
                let mut neg_pats: Vec<Formula> = Vec::new();
                let mut surviving_arms: Vec<VerifyState> = Vec::new();
                let mut new_breaks = Vec::new();

                for arm in arms {
                    let mut arm_st = st.clone();
                    arm_st.path_conds.extend(neg_pats.clone());
                    if let Some(ref pat) = arm.pattern {
                        if let ExprKind::EnumVariant { enum_name, variant, .. } = &pat.kind {
                            if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)).cloned() {
                                if scr_enum_name.as_deref() == Some(enum_name.as_str()) {
                                    covered_variants.insert(variant.clone());
                                }
                                if let Some(ref bname) = arm.binding {
                                    if let Some(ref raw_pty) = vdecl.payload {
                                        let pty = self.resolve_type(raw_pty, &f.name, &f.crate_name, &pat.span);
                                        self.bind_match_payload(
                                            &mut arm_st,
                                            bname,
                                            &pty,
                                            scr_is_view,
                                            &scr_buf_origins,
                                            scr_is_freed_slice,
                                        );
                                    } else {
                                        self.emit_fn_diag(
                                            f,
                                            "E_TYPE_MISMATCH",
                                            &pat.span,
                                            format!(
                                                "enum variant `{}::{}` has no payload to bind to `{}`",
                                                enum_name, variant, bname
                                            ),
                                            None,
                                            None,
                                            format!(
                                                "remove payload binding `({})` from pattern `{}::{}`",
                                                bname, enum_name, variant
                                            ),
                                        );
                                    }
                                }
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_UNKNOWN_VARIANT",
                                    &pat.span,
                                    format!("unknown enum variant `{}::{}` in match pattern", enum_name, variant),
                                    None,
                                    None,
                                    format!("check declared variants of enum `{}`", enum_name),
                                );
                            }
                        } else if let Some(ref bname) = arm.binding {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                &pat.span,
                                format!(
                                    "match pattern `{}` cannot bind payload `{}` (not an enum variant)",
                                    pat.to_source(),
                                    bname
                                ),
                                None,
                                None,
                                "bind payloads only on payload-carrying enum variant patterns".to_string(),
                            );
                        }
                        if let (Some(ref sl), Some(pl)) = (&scr_lin, self.expr_to_lin(pat, st, &HashMap::new())) {
                            let eq_f = Formula::eq(sl.clone(), pl);
                            arm_st.path_conds.push(eq_f.clone());
                            neg_pats.push(Formula::not(eq_f));
                        }
                    } else {
                        has_wildcard = true;
                    }
                    let arm_ret = self.verify_block(f, &arm.body, &mut arm_st, fn_ret_ty);
                    st.proven_obligations += arm_st.proven_obligations - st.proven_obligations;
                    st.eliminated_bounds_checks += arm_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
                    st.eliminated_div_checks += arm_st.eliminated_div_checks - st.eliminated_div_checks;
                    st.ssa_counter = st.ssa_counter.max(arm_st.ssa_counter);
                    new_breaks.extend(arm_st.break_states.iter().skip(pre_breaks).cloned());
                    if !arm_ret {
                        self.check_scoped_leaks(f, &arm_st, &outer_linear_keys, &stmt.span);
                        if let Some(ref bname) = arm.binding {
                            arm_st.restore_shadowed_var(st, bname);
                        }
                        all_return = false;
                        surviving_arms.push(arm_st);
                    }
                }

                // Exhaustiveness check for enum matches
                let mut is_exhaustive = has_wildcard;
                if let Some(ref ename) = scr_enum_name {
                    if !has_wildcard {
                        if let Some(all_vars) = self.enum_order.get(ename) {
                            let missing: Vec<String> = all_vars
                                .iter()
                                .filter(|v| !covered_variants.contains(*v))
                                .cloned()
                                .collect();
                            if missing.is_empty() {
                                is_exhaustive = true;
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_NON_EXHAUSTIVE_MATCH",
                                    &stmt.span,
                                    format!(
                                        "non-exhaustive match on enum `{}`: missing variant(s) {}",
                                        ename,
                                        missing.join(", ")
                                    ),
                                    Some(format!("exhaustive match over {}", ename)),
                                    None,
                                    format!("add arms for {} or a wildcard `_ => ...` arm", missing.join(", ")),
                                );
                            }
                        }
                    }
                }

                if !is_exhaustive {
                    let mut fallthrough = st.clone();
                    fallthrough.path_conds.extend(neg_pats);
                    surviving_arms.push(fallthrough);
                    all_return = false;
                }

                st.break_states.extend(new_breaks);

                if all_return && is_exhaustive {
                    return true;
                }

                if let Some(first_arm) = surviving_arms.first() {
                    for other_arm in surviving_arms.iter().skip(1) {
                        for k in &outer_linear_keys {
                            if let (Some((_, _, s1)), Some((_, _, s2))) =
                                (first_arm.linear_state.get(k), other_arm.linear_state.get(k))
                            {
                                if !s1.same_state(s2) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_LINEAR_BRANCH_DIVERGE",
                                        &stmt.span,
                                        format!(
                                            "linear resource '{}' has inconsistent states across match arms ({:?} vs {:?})",
                                            k, s1, s2
                                        ),
                                        Some(format!("linear state agreement for {}", k)),
                                        None,
                                        format!("ensure all non-returning match arms leave '{}' in the same state", k),
                                    );
                                }
                            }
                        }
                    }

                    for arm_st in &surviving_arms {
                        for (k, own) in &arm_st.var_ownership {
                            if *own == Ownership::View && st.var_types.contains_key(k) {
                                st.var_ownership.insert(k.clone(), Ownership::View);
                            }
                        }
                        for v in &arm_st.ro_enum_vars {
                            if st.var_types.contains_key(v) {
                                st.ro_enum_vars.insert(v.clone());
                            }
                        }
                        st.view_fields.extend(arm_st.view_fields.iter().cloned());
                    }

                    // Mythos #2: Intersect buf_caps and union freed_bufs / derived freed_slices!
                    let arm_refs: Vec<&VerifyState> = surviving_arms.iter().collect();
                    Self::merge_branch_memory_state(st, &arm_refs);

                    let mut modified = BTreeSet::new();
                    for arm_st in &surviving_arms {
                        for (k, v) in &arm_st.ssa_map {
                            let root = k.split('.').next().unwrap_or(k);
                            if st.ssa_map.get(k) != Some(v) && st.var_types.contains_key(root) {
                                modified.insert(k.clone());
                            }
                        }
                    }
                    let mut merged_pairs: Vec<(String, String)> = Vec::with_capacity(modified.len());
                    for var in modified {
                        let merged = st.fresh(&var);
                        st.ssa_map.insert(var.clone(), merged.clone());
                        st.buf_caps.remove(&var);
                        self.assume_range_for_ssa_key(st, &var, &merged);
                        merged_pairs.push((var, merged));
                    }
                    if surviving_arms.len() <= 8 && !merged_pairs.is_empty() {
                        let mut disj = Vec::new();
                        for arm_st in &surviving_arms {
                            let mut branch = Vec::new();
                            for (var, merged) in &merged_pairs {
                                let a_ssa = arm_st.current_ssa(var);
                                branch.push(Formula::eq(
                                    LinExpr::var(merged),
                                    LinExpr::var(&a_ssa),
                                ));
                            }
                            branch.extend(arm_st.path_conds.iter().skip(pre_path_len).cloned());
                            disj.push(Formula::And(branch));
                        }
                        if !disj.is_empty() {
                            st.path_conds.push(Formula::Or(disj));
                        }
                    }

                    for k in &outer_linear_keys {
                        if let Some(val) = first_arm.linear_state.get(k).cloned() {
                            st.linear_state.insert(k.clone(), val);
                        }
                    }
                }
                false
            }
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                let mut eff_invs: Vec<Expr> = invariants.clone();
                let mut eff_dec: Option<Expr> = decreases.clone();
                if eff_invs.is_empty() && eff_dec.is_none() {
                    if let ExprKind::BinOp(BinOp::Lt, lhs, rhs) = &cond.kind {
                        if let ExprKind::Var(_) = &lhs.kind {
                            let sp = stmt.span;
                            let ge_zero = Expr {
                                kind: ExprKind::BinOp(
                                    BinOp::Ge,
                                    lhs.clone(),
                                    Box::new(Expr { kind: ExprKind::Int(0), span: sp }),
                                ),
                                span: sp,
                            };
                            let le_rhs = Expr {
                                kind: ExprKind::BinOp(BinOp::Le, lhs.clone(), rhs.clone()),
                                span: sp,
                            };
                            eff_invs.push(Expr {
                                kind: ExprKind::BinOp(BinOp::And, Box::new(ge_zero), Box::new(le_rhs)),
                                span: sp,
                            });
                            eff_dec = Some(Expr {
                                kind: ExprKind::BinOp(BinOp::Sub, rhs.clone(), lhs.clone()),
                                span: sp,
                            });
                        }
                    }
                }
                let invariants = &eff_invs;
                let decreases = &eff_dec;

                // SOUNDNESS FIX (Mythos): Verify `while` condition on entry!
                let _ = self.verify_expr(f, cond, st);

                for inv in invariants {
                    match self.expr_to_formula(inv, st, &HashMap::new()) {
                        Some(inv_form) => {
                            self.check_obligation(
                                f,
                                st,
                                &inv_form,
                                "E_LOOP_INV_ENTRY",
                                &format!("loop invariant `{}` does not hold on entry", inv.to_source()),
                                Some(inv.to_source()),
                                &stmt.span,
                                "initialize loop variables before `while` to satisfy `inv`",
                            );
                        }
                        None => self.push_undecidable(f, inv),
                    }
                }

                if decreases.is_none() {
                    self.emit_fn_diag(
                        f,
                        "E_LOOP_NON_TOTAL",
                        &stmt.span,
                        "while loop missing termination variant `dec <expr>` (totality required)".to_string(),
                        Some("totality: dec >= 0 && dec' < dec".to_string()),
                        None,
                        "add `dec <non-negative decreasing expression>` (e.g. `dec n - i`)".to_string(),
                    );
                }

                // Collect every variable, struct/slice field mutated, AND buffer freed in BOTH `cond` and `body`!
                let mut assigned = BTreeSet::new();
                self.collect_expr_mutated_structs(f, cond, &mut assigned);
                self.collect_assigned_vars_deep(f, body, &mut assigned);
                let mut freed_in_loop = BTreeSet::new();
                self.collect_expr_freed_bufs(f, cond, &mut freed_in_loop);
                self.collect_freed_bufs_deep(f, body, &mut freed_in_loop);

                let pre_linear = st.linear_state.clone();
                let pre_linear_keys: HashSet<String> = pre_linear.keys().cloned().collect();

                let mut body_st = st.clone();
                body_st.break_states.clear();
                body_st.active_loop_invs.push(invariants.to_vec());
                self.havoc_assigned_set(&mut body_st, &assigned);
                // Mythos #2: Any outer buffer freed anywhere in `cond` or `body` MUST be invalidated
                // BEFORE checking the loop body (to catch iteration-N UAF/double-free)!
                for b in &freed_in_loop {
                    if st.var_types.contains_key(b) || st.buf_caps.contains_key(b) {
                        body_st.mark_buf_freed(b);
                    }
                }
                // Pre-scan `body` for 2nd-iteration `view`/rodata laundering AND loop-local UAF escape!
                self.prescan_while_body_taint(f, body, st, &freed_in_loop, &mut body_st);

                for inv in invariants {
                    if let Some(inv_form) = self.expr_to_formula(inv, &body_st, &HashMap::new()) {
                        body_st.path_conds.push(inv_form);
                    }
                }
                let _ = self.verify_expr(f, cond, &mut body_st);
                if let Some(cond_form) = self.expr_to_formula(cond, &body_st, &HashMap::new()) {
                    body_st.path_conds.push(cond_form);
                }

                let dec_before = decreases.as_ref().and_then(|d| {
                    let e = self.expr_to_lin(d, &body_st, &HashMap::new());
                    if let Some(ref le) = e {
                        let non_neg = Formula::ge(le.clone(), LinExpr::constant(0));
                        self.check_obligation(
                            f,
                            &mut body_st,
                            &non_neg,
                            "E_LOOP_DEC_NEG",
                            &format!("termination measure `{}` may be negative inside loop", d.to_source()),
                            Some(format!("{} >= 0", d.to_source())),
                            &d.span,
                            "strengthen loop invariant `inv` to prove termination measure >= 0",
                        );
                    } else {
                        self.push_undecidable(f, d);
                    }
                    e
                });

                let body_returns = self.verify_block(f, body, &mut body_st, fn_ret_ty);
                body_st.active_loop_invs.pop();

                if !body_returns {
                    self.check_scoped_leaks(f, &body_st, &pre_linear_keys, &stmt.span);
                    for (k, (_, _, pre_stat)) in &pre_linear {
                        if let Some((_, _, post_stat)) = body_st.linear_state.get(k) {
                            if !pre_stat.same_state(post_stat) {
                                self.emit_fn_diag(
                                    f,
                                    "E_LINEAR_LOOP_VIOLATION",
                                    &stmt.span,
                                    format!(
                                        "outer linear resource '{}' changed state inside while loop ({:?} -> {:?}); loop may run 0 or N times",
                                        k, pre_stat, post_stat
                                    ),
                                    Some(format!("loop preserves linear state of {}", k)),
                                    None,
                                    format!("do not consume/transition outer resource '{}' inside a loop, or create/consume it locally per iteration", k),
                                );
                            }
                        }
                    }

                    for inv in invariants {
                        if let Some(inv_form) = self.expr_to_formula(inv, &body_st, &HashMap::new()) {
                            self.check_obligation(
                                f,
                                &mut body_st,
                                &inv_form,
                                "E_LOOP_INV_PRESERVE",
                                &format!("loop invariant `{}` not preserved by loop body", inv.to_source()),
                                Some(inv.to_source()),
                                &inv.span,
                                "adjust loop body updates or strengthen `inv`",
                            );
                        }
                    }

                    if let (Some(d_expr), Some(d_before)) = (decreases, dec_before) {
                        if let Some(d_after) = self.expr_to_lin(d_expr, &body_st, &HashMap::new()) {
                            let dec_goal = Formula::And(vec![
                                Formula::lt(d_after.clone(), d_before),
                                Formula::ge(d_after, LinExpr::constant(0)),
                            ]);
                            self.check_obligation(
                                f,
                                &mut body_st,
                                &dec_goal,
                                "E_LOOP_NO_PROGRESS",
                                &format!("termination measure `{}` does not strictly decrease (risk of infinite loop)", d_expr.to_source()),
                                Some(format!("{0}' < {0} && {0}' >= 0", d_expr.to_source())),
                                &d_expr.span,
                                "ensure loop body makes strict progress toward exit condition",
                            );
                        }
                    }
                }

                for br in &body_st.break_states {
                    for (var, (rname, own, status)) in &br.linear_state {
                        if !pre_linear_keys.contains(var) {
                            if *own == Ownership::Own {
                                if let ResourceStatus::Live(cur_s) = status {
                                    self.emit_fn_diag(
                                        f,
                                        "E_RESOURCE_LEAK",
                                        &stmt.span,
                                        format!("linear resource leak on `break`: `{}: {}@{}` was not consumed before breaking", var, rname, cur_s),
                                        Some(format!("linear resource {} consumed before break", var)),
                                        None,
                                        format!("consume `{}` before `break`", var),
                                    );
                                }
                            }
                        } else if let Some((_, _, pre_stat)) = pre_linear.get(var) {
                            if !pre_stat.same_state(status) {
                                self.emit_fn_diag(
                                    f,
                                    "E_LINEAR_LOOP_VIOLATION",
                                    &stmt.span,
                                    format!("outer linear resource '{}' changed state before `break` ({:?} -> {:?})", var, pre_stat, status),
                                    Some(format!("loop preserves linear state of {}", var)),
                                    None,
                                    format!("preserve outer resource '{}' state across loop breaks", var),
                                );
                            }
                        }
                    }
                    // Propagate `view` taint, `freed_bufs`, `freed_slices`, and `slice_buf_origin` from `break` exits!
                    for v in &br.view_vars {
                        if st.var_types.contains_key(v) {
                            st.var_ownership.insert(v.clone(), Ownership::View);
                        }
                    }
                    for v in &br.ro_enum_vars {
                        if st.var_types.contains_key(v) {
                            st.ro_enum_vars.insert(v.clone());
                        }
                    }
                    for vf in &br.view_fields {
                        let root = vf.split('.').next().unwrap_or(vf);
                        if st.var_types.contains_key(root) {
                            st.view_fields.insert(vf.clone());
                        }
                    }
                    for (sk, origins) in &br.slice_buf_origin {
                        let root = sk.split('.').next().unwrap_or(sk);
                        if st.var_types.contains_key(root) {
                            st.slice_buf_origin
                                .entry(sk.clone())
                                .or_default()
                                .extend(origins.iter().cloned());
                        }
                    }
                    for fs in &br.freed_slices {
                        let root = fs.split('.').next().unwrap_or(fs);
                        if st.var_types.contains_key(root) {
                            st.freed_slices.insert(fs.clone());
                        }
                    }
                    for fb in &br.freed_bufs {
                        if st.var_types.contains_key(fb) || st.buf_caps.contains_key(fb) {
                            st.mark_buf_freed(fb);
                        }
                    }
                }

                // Propagate view ownership, slice origins, and freed buffers from loop body!
                for (k, own) in &body_st.var_ownership {
                    if *own == Ownership::View && st.var_types.contains_key(k) {
                        st.var_ownership.insert(k.clone(), Ownership::View);
                    }
                }
                for v in &body_st.ro_enum_vars {
                    if st.var_types.contains_key(v) {
                        st.ro_enum_vars.insert(v.clone());
                    }
                }
                st.view_fields.extend(body_st.view_fields.iter().cloned());
                for (sk, origins) in &body_st.slice_buf_origin {
                    if st.var_types.contains_key(sk) || sk.contains('.') {
                        st.slice_buf_origin
                            .entry(sk.clone())
                            .or_default()
                            .extend(origins.iter().cloned());
                    }
                }
                for fs in &body_st.freed_slices {
                    if st.var_types.contains_key(fs) || fs.contains('.') {
                        st.freed_slices.insert(fs.clone());
                    }
                }
                for fb in &body_st.freed_bufs {
                    if st.var_types.contains_key(fb) || st.buf_caps.contains_key(fb) {
                        st.mark_buf_freed(fb);
                    }
                }
                for b in &freed_in_loop {
                    if st.var_types.contains_key(b) || st.buf_caps.contains_key(b) {
                        st.mark_buf_freed(b);
                    }
                }

                st.proven_obligations += body_st.proven_obligations - st.proven_obligations;
                st.eliminated_bounds_checks += body_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
                st.eliminated_div_checks += body_st.eliminated_div_checks - st.eliminated_div_checks;
                st.ssa_counter = body_st.ssa_counter;

                self.havoc_assigned_set(st, &assigned);
                for inv in invariants {
                    if let Some(inv_form) = self.expr_to_formula(inv, st, &HashMap::new()) {
                        st.path_conds.push(inv_form);
                    }
                }
                if !stmts_contain_break(body) {
                    if let Some(c_form) = self.expr_to_formula(cond, st, &HashMap::new()) {
                        st.path_conds.push(Formula::not(c_form));
                    }
                }
                false
            }
            StmtKind::Break => {
                if let Some(invs) = st.active_loop_invs.last().cloned() {
                    for inv in &invs {
                        if let Some(inv_form) = self.expr_to_formula(inv, st, &HashMap::new()) {
                            self.check_obligation(
                                f,
                                st,
                                &inv_form,
                                "E_LOOP_INV_BREAK",
                                &format!("loop invariant `{}` violated on `break` exit path", inv.to_source()),
                                Some(inv.to_source()),
                                &stmt.span,
                                "restore loop invariant before `break` or weaken `inv` to hold on break exits",
                            );
                        }
                    }
                }
                st.break_states.push(st.snapshot_break_state());
                true
            }
            StmtKind::Transition { var, new_state } => {
                if let Some((rname, own, status)) = st.linear_state.get(var).cloned() {
                    if own == Ownership::View {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_MUTATE",
                            &stmt.span,
                            format!("cannot transition read-only `view` resource '{}'", var),
                            Some(format!("own {}", var)),
                            None,
                            format!("change parameter '{}' from `view` to `own`", var),
                        );
                    } else if let ResourceStatus::Consumed(line) = status {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_CONSUME",
                            &stmt.span,
                            format!("use-after-consume: resource '{}' was already consumed at line {}", var, line),
                            Some(format!("{} live", var)),
                            None,
                            format!("remove transition on consumed resource '{}'", var),
                        );
                    } else {
                        if let Some(valid) = self.resource_states.get(&rname) {
                            if !valid.contains(new_state) {
                                self.emit_fn_diag(
                                    f,
                                    "E_STATE_INVALID",
                                    &stmt.span,
                                    format!("invalid state '{}' for resource '{}'", new_state, rname),
                                    None,
                                    None,
                                    format!("transition '{}' to a declared state of {}", var, rname),
                                );
                            }
                        }
                        st.linear_state.insert(
                            var.clone(),
                            (rname, own, ResourceStatus::Live(new_state.clone())),
                        );
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_NOT_RESOURCE",
                        &stmt.span,
                        format!("'{}' is not a linear resource", var),
                        None,
                        None,
                        "apply `transition` only to declared resource variables".to_string(),
                    );
                }
                false
            }
            StmtKind::Consume { var } => {
                if let Some((rname, own, status)) = st.linear_state.get(var).cloned() {
                    if own == Ownership::View {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_CONSUME",
                            &stmt.span,
                            format!("cannot consume read-only `view` resource '{}'", var),
                            Some(format!("own {}", var)),
                            None,
                            format!("require `own {}` to consume it", var),
                        );
                    } else if let ResourceStatus::Consumed(line) = status {
                        self.emit_fn_diag(
                            f,
                            "E_DOUBLE_CONSUME",
                            &stmt.span,
                            format!("double-free/double-consume: resource '{}' already consumed at line {}", var, line),
                            Some(format!("{} consumed exactly once", var)),
                            None,
                            format!("remove duplicate `consume {}`", var),
                        );
                    } else {
                        st.linear_state.insert(
                            var.clone(),
                            (rname, own, ResourceStatus::Consumed(stmt.span.line)),
                        );
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_NOT_RESOURCE",
                        &stmt.span,
                        format!("'{}' is not a linear resource", var),
                        None,
                        None,
                        "apply `consume` only to linear resources".to_string(),
                    );
                }
                false
            }
            StmtKind::Return(expr) => {
                let mut ret_info = self.verify_expr_info(f, expr, st);

                if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (fn_ret_ty, &expr.kind) {
                    if **elem == Type::U8 {
                        ret_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                        ret_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                        ret_info.is_view = true;
                    }
                }

                if *fn_ret_ty == Type::U8 {
                    self.check_u8_narrowing(f, st, &ret_info, expr, &stmt.span);
                }

                let returned_var = if let ExprKind::Var(v) = &expr.kind {
                    if let Type::Resource { name: exp_r, state: exp_s } = fn_ret_ty {
                        if let Some((rname, own, status)) = st.linear_state.get(v).cloned() {
                            if own == Ownership::View {
                                self.emit_fn_diag(
                                    f,
                                    "E_RETURN_VIEW",
                                    &stmt.span,
                                    format!("cannot transfer ownership of `view` resource '{}'", v),
                                    Some(format!("own {}@{}", exp_r, exp_s)),
                                    None,
                                    format!("change '{}' to `own`", v),
                                );
                            }
                            match status {
                                ResourceStatus::Live(cur_s) => {
                                    if &rname != exp_r || &cur_s != exp_s {
                                        self.emit_fn_diag(
                                            f,
                                            "E_RETURN_STATE_MISMATCH",
                                            &stmt.span,
                                            format!(
                                                "return resource '{}' is in state {}@{}, expected {}@{}",
                                                v, rname, cur_s, exp_r, exp_s
                                            ),
                                            Some(format!("ret: {}@{}", exp_r, exp_s)),
                                            None,
                                            format!("add `transition {} -> {}` before returning", v, exp_s),
                                        );
                                    }
                                }
                                ResourceStatus::Consumed(line) => {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_CONSUME",
                                        &stmt.span,
                                        format!("cannot return resource '{}' already consumed at line {}", v, line),
                                        Some(format!("{} live", v)),
                                        None,
                                        format!("do not consume '{}' before returning it", v),
                                    );
                                }
                            }
                        }
                        Some(v.as_str())
                    } else {
                        None
                    }
                } else {
                    None
                };

                self.check_no_leaks(f, st, returned_var, &stmt.span);

                let mut subst = HashMap::new();
                if let Some(ref ret_e) = ret_info.lin {
                    subst.insert("ret".to_string(), ret_e.clone());
                    subst.insert("v".to_string(), ret_e.clone());
                }
                if let Some(ref rlen) = ret_info.slice_len {
                    subst.insert("ret.len".to_string(), rlen.clone());
                    subst.insert("v.len".to_string(), rlen.clone());
                }
                if let Some(path) = field_path(expr) {
                    if let Some(Type::Struct(sname)) = self.resolve_ssa_key_type(st, &path) {
                        self.bind_struct_arg_subst(st, &path, "ret", &sname, &mut subst, 0);
                        self.bind_struct_arg_subst(st, &path, "v", &sname, &mut subst, 0);
                    }
                } else if let ExprKind::StructLit { name: sname, fields } = &expr.kind {
                    self.bind_struct_lit_subst(st, "ret", sname, fields, &mut subst, 0);
                    self.bind_struct_lit_subst(st, "v", sname, fields, &mut subst, 0);
                } else if !ret_info.struct_field_ssas.is_empty() {
                    for (rel_key, fssa) in &ret_info.struct_field_ssas {
                        subst.insert(format!("ret.{}", rel_key), LinExpr::var(fssa));
                        subst.insert(format!("v.{}", rel_key), LinExpr::var(fssa));
                    }
                }

                let has_verifiable_ret = !subst.is_empty();
                if has_verifiable_ret {
                    if let Some(ref_expr) = &f.ret_refinement {
                        match self.expr_to_formula(ref_expr, st, &subst) {
                            Some(goal) => {
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_POSTCOND_FAIL",
                                    &format!("return refinement `{}` violated", ref_expr.to_source()),
                                    Some(ref_expr.to_source()),
                                    &stmt.span,
                                    "ensure returned expression satisfies return type refinement or strengthen `req`",
                                );
                            }
                            None => self.push_undecidable(f, ref_expr),
                        }
                    }

                    for ens in &f.ensures {
                        match self.expr_to_formula(ens, st, &subst) {
                            Some(goal) => {
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_POSTCOND_FAIL",
                                    &format!("postcondition `ens {}` violated", ens.to_source()),
                                    Some(format!("ens {}", ens.to_source())),
                                    &stmt.span,
                                    "fix implementation logic or add missing precondition `req`",
                                );
                            }
                            None => self.push_undecidable(f, ens),
                        }
                    }
                } else if !f.ensures.is_empty() || f.ret_refinement.is_some() {
                    self.emit_fn_diag(
                        f,
                        "E_POSTCOND_UNPROVEN",
                        &stmt.span,
                        "return value is non-linear/opaque and cannot prove declared postconditions".to_string(),
                        f.ensures.first().map(|e| e.to_source()),
                        None,
                        "return a verifiable expression or bind intermediate variable with contract".to_string(),
                    );
                }
                true
            }
            StmtKind::Expr(e) => {
                let _ = self.verify_expr(f, e, st);
                false
            }
        }
    }

    fn havoc_assigned_set(&self, st: &mut VerifyState, assigned: &BTreeSet<String>) {
        for v in assigned {
            let hv = st.fresh(v);
            st.ssa_map.insert(v.clone(), hv.clone());
            st.buf_caps.remove(v);
            self.assume_range_for_ssa_key(st, v, &hv);

            if let Some(ty) = self.resolve_ssa_key_type(st, v) {
                match ty {
                    Type::Slice(_) => {
                        let len_key = format!("{}.len", v);
                        let lhv = st.fresh(&len_key);
                        st.ssa_map.insert(len_key.clone(), lhv.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&lhv);
                    }
                    Type::Struct(sname) => {
                        self.havoc_struct_fields(st, v, &sname, 0);
                    }
                    _ => {}
                }
            }
        }
    }

    fn check_no_leaks(&mut self, f: &FnDecl, st: &VerifyState, returned_var: Option<&str>, span: &Span) {
        let mut leaked: Vec<(String, String, String)> = Vec::new();
        for (var, (rname, own, status)) in &st.linear_state {
            if Some(var.as_str()) == returned_var {
                continue;
            }
            if *own == Ownership::Own {
                if let ResourceStatus::Live(cur_s) = status {
                    leaked.push((var.clone(), rname.clone(), cur_s.clone()));
                }
            }
        }
        leaked.sort();
        for (var, rname, cur_s) in leaked {
            self.emit_fn_diag(
                f,
                "E_RESOURCE_LEAK",
                span,
                format!("linear resource leak: `{}: {}@{}` was never consumed or returned", var, rname, cur_s),
                Some(format!("linear resource {} consumed exactly once", var)),
                None,
                format!("call a closing/consuming function on `{}` or `consume {}` before returning", var, var),
            );
        }
    }

    fn check_scoped_leaks(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        outer_keys: &HashSet<String>,
        span: &Span,
    ) {
        let mut leaked: Vec<(String, String, String)> = Vec::new();
        for (var, (rname, own, status)) in &st.linear_state {
            if outer_keys.contains(var) {
                continue;
            }
            if *own == Ownership::Own {
                if let ResourceStatus::Live(cur_s) = status {
                    leaked.push((var.clone(), rname.clone(), cur_s.clone()));
                }
            }
        }
        leaked.sort();
        for (var, rname, cur_s) in leaked {
            self.emit_fn_diag(
                f,
                "E_RESOURCE_LEAK",
                span,
                format!("scoped linear resource leak: `{}: {}@{}` went out of scope unconsumed", var, rname, cur_s),
                Some(format!("linear resource {} consumed before scope exit", var)),
                None,
                format!("consume `{}` before leaving this block/branch/loop", var),
            );
        }
    }

    /// Proves that a linear arithmetic expression stays strictly within signed 64-bit integer range
    /// [i64::MIN, i64::MAX], closing the Z vs wrapping-i64 soundness gap!
    fn check_i64_no_overflow(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        res: Option<LinExpr>,
        expr: &Expr,
    ) -> Option<LinExpr> {
        let e = match res {
            Some(e) => e,
            None => {
                self.emit_fn_diag(
                    f,
                    "E_INT_OVERFLOW",
                    &expr.span,
                    format!("64-bit signed integer overflow in `{}` (exceeds i128 linear range)", expr.to_source()),
                    Some(format!("INT64_MIN <= {} <= INT64_MAX", expr.to_source())),
                    None,
                    "add range preconditions or use `wrapping_add`/`wrapping_sub`/`wrapping_mul`".to_string(),
                );
                return None;
            }
        };
        if let Some(c) = e.as_const() {
            if c >= i64::MIN as i128 && c <= i64::MAX as i128 {
                st.proven_obligations += 1;
                return Some(e);
            }
        }
        let goal = Formula::And(vec![
            Formula::ge(e.clone(), LinExpr::constant(i64::MIN as i128)),
            Formula::le(e.clone(), LinExpr::constant(i64::MAX as i128)),
        ]);
        self.check_obligation(
            f,
            st,
            &goal,
            "E_INT_OVERFLOW",
            &format!("64-bit signed integer overflow possible in `{}`", expr.to_source()),
            Some(format!("INT64_MIN <= {} <= INT64_MAX", expr.to_source())),
            &expr.span,
            "constrain operands via `req`/`inv` or use explicit `wrapping_add`/`wrapping_sub`/`wrapping_mul`",
        );
        Some(e)
    }

    fn verify_expr(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> Option<LinExpr> {
        self.verify_expr_info(f, expr, st).lin
    }

    /// Side-effect-free lookup of an already-verified expression's linear form & inferred type.
    fn verify_expr_info_readonly(&self, expr: &Expr, st: &VerifyState) -> ExprInfo {
        let lin = self.expr_to_lin(expr, st, &HashMap::new());
        let ty = match &expr.kind {
            ExprKind::Int(_) => Some(Type::I64),
            ExprKind::Bool(_) => Some(Type::Bool),
            ExprKind::Unit => Some(Type::Unit),
            ExprKind::Var(v) => st.var_types.get(v).cloned().or_else(|| self.const_types.get(v).cloned()),
            ExprKind::FieldAccess(_, _) => field_path(expr).and_then(|p| self.resolve_ssa_key_type(st, &p)),
            _ => None,
        };
        ExprInfo {
            lin,
            ty,
            slice_len: self.expr_slice_len_static(expr, st),
            ..ExprInfo::none()
        }
    }

    fn verify_expr_info(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> ExprInfo {
        match &expr.kind {
            ExprKind::Int(n) => ExprInfo::with_lin(LinExpr::constant(*n as i128), Type::I64),
            ExprKind::Bool(b) => ExprInfo::with_lin(LinExpr::constant(if *b { 1 } else { 0 }), Type::Bool),
            ExprKind::Str(_) => ExprInfo::none(),
            ExprKind::Unit => ExprInfo::with_ty(Type::Unit),
            ExprKind::NewResource { name, state } => ExprInfo::with_ty(Type::Resource {
                name: name.clone(),
                state: state.clone(),
            }),
            ExprKind::EnumVariant { enum_name, variant, payload } => {
                if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)).cloned() {
                    if let Some(ref raw_pty) = vdecl.payload {
                        let pty = self.resolve_type(raw_pty, &f.name, &f.crate_name, &expr.span);
                        if let Some(pexpr) = payload {
                            let mut pinfo = self.verify_expr_info(f, pexpr, st);
                            if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (&pty, &pexpr.kind) {
                                if **elem == Type::U8 {
                                    pinfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                                    pinfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                                    pinfo.is_view = true;
                                }
                            }
                            if let (Type::Slice(_), ExprKind::ArrayLit(elems)) = (&pty, &pexpr.kind) {
                                if elems.is_empty() {
                                    pinfo.ty = Some(pty.clone());
                                    pinfo.slice_len = Some(LinExpr::constant(0));
                                }
                            }
                            if let Some(ref actual_ty) = pinfo.ty {
                                if !Self::types_compatible(&pty, actual_ty) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &pexpr.span,
                                        format!(
                                            "payload `{}` of type `{}` does not match variant `{}::{}` payload type `{}`",
                                            pexpr.to_source(),
                                            actual_ty.display(),
                                            enum_name,
                                            variant,
                                            pty.display()
                                        ),
                                        None,
                                        None,
                                        format!("pass a payload of type `{}` to `{}::{}`", pty.display(), enum_name, variant),
                                    );
                                }
                            } else if matches!(pexpr.kind, ExprKind::Str(_)) {
                                self.emit_fn_diag(
                                    f,
                                    "E_TYPE_MISMATCH",
                                    &pexpr.span,
                                    format!(
                                        "string literal cannot be used as payload of type `{}` for `{}::{}`",
                                        pty.display(),
                                        enum_name,
                                        variant
                                    ),
                                    None,
                                    None,
                                    format!("pass a payload of type `{}` to `{}::{}`", pty.display(), enum_name, variant),
                                );
                            }
                            if pty == Type::U8 {
                                self.check_u8_narrowing(f, st, &pinfo, pexpr, &pexpr.span);
                            }
                            if pinfo.is_freed_slice {
                                self.emit_fn_diag(
                                    f,
                                    "E_USE_AFTER_FREE",
                                    &pexpr.span,
                                    format!(
                                        "use-after-free: payload `{}` in `{}::{}` derives from a freed buffer",
                                        pexpr.to_source(),
                                        enum_name,
                                        variant
                                    ),
                                    Some(format!("backing buffer of `{}` live", pexpr.to_source())),
                                    None,
                                    "construct payload enum before freeing the backing buffer".to_string(),
                                );
                            }
                            let payload_is_ro = pinfo.is_view || !pinfo.ro_struct_fields.is_empty();
                            return ExprInfo {
                                lin: Some(LinExpr::constant(vdecl.discriminant as i128)),
                                ty: Some(Type::Enum(enum_name.clone())),
                                is_view: payload_is_ro,
                                buf_origins: pinfo.buf_origins,
                                is_freed_slice: pinfo.is_freed_slice,
                                ..ExprInfo::none()
                            };
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                &expr.span,
                                format!(
                                    "enum variant `{}::{}` requires a payload of type `{}`",
                                    enum_name,
                                    variant,
                                    pty.display()
                                ),
                                None,
                                None,
                                format!("construct `{}::{}(<{}>)` with a payload", enum_name, variant, pty.display()),
                            );
                            return ExprInfo::with_lin(
                                LinExpr::constant(vdecl.discriminant as i128),
                                Type::Enum(enum_name.clone()),
                            );
                        }
                    } else {
                        if let Some(pexpr) = payload {
                            let _ = self.verify_expr_info(f, pexpr, st);
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                &pexpr.span,
                                format!(
                                    "unit enum variant `{}::{}` does not take a payload",
                                    enum_name, variant
                                ),
                                None,
                                None,
                                format!("construct `{}::{}` without arguments", enum_name, variant),
                            );
                        }
                        return ExprInfo::with_lin(
                            LinExpr::constant(vdecl.discriminant as i128),
                            Type::Enum(enum_name.clone()),
                        );
                    }
                }
                if let Some(pexpr) = payload {
                    let _ = self.verify_expr_info(f, pexpr, st);
                }
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_VARIANT",
                    &expr.span,
                    format!("unknown enum variant `{}::{}`", enum_name, variant),
                    None,
                    None,
                    format!("check declared variants of enum `{}`", enum_name),
                );
                ExprInfo::none()
            }
            ExprKind::StructLit { name: sname, fields } => {
                if let Some(decl_fields) = self.structs.get(sname).cloned() {
                    let mut provided_map: HashMap<&str, &Expr> = HashMap::new();
                    for (fname, fexpr) in fields {
                        if provided_map.insert(fname.as_str(), fexpr).is_some() {
                            self.emit_fn_diag(
                                f,
                                "E_STRUCT_FIELDS",
                                &fexpr.span,
                                format!("duplicate field `{}` in struct literal `{}`", fname, sname),
                                None,
                                None,
                                format!("remove duplicate initializer for field `{}`", fname),
                            );
                        }
                        if !decl_fields.iter().any(|(dn, _, _)| dn == fname) {
                            self.emit_fn_diag(
                                f,
                                "E_STRUCT_FIELDS",
                                &fexpr.span,
                                format!("unknown field `{}` in struct literal `{}`", fname, sname),
                                None,
                                None,
                                format!("remove `{}` or check fields declared on `struct {}`", fname, sname),
                            );
                        }
                    }

                    let mut ro_struct_fields = BTreeSet::new();
                    let mut buf_origins = BTreeSet::new();
                    let mut is_freed_slice = false;
                    for (dfname, dfty, default_opt) in &decl_fields {
                        let finfo_opt = if let Some(&fexpr) = provided_map.get(dfname.as_str()) {
                            let mut finfo = self.verify_expr_info(f, fexpr, st);
                            if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (dfty, &fexpr.kind) {
                                if **elem == Type::U8 {
                                    finfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                                    finfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                                    finfo.is_view = true;
                                }
                            }
                            if *dfty == Type::U8 {
                                self.check_u8_narrowing(f, st, &finfo, fexpr, &fexpr.span);
                            }
                            Some(finfo)
                        } else if let Some(def_expr) = default_opt {
                            let mut finfo = self.verify_expr_info(f, def_expr, st);
                            if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (dfty, &def_expr.kind) {
                                if **elem == Type::U8 {
                                    finfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                                    finfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                                    finfo.is_view = true;
                                }
                            }
                            if *dfty == Type::U8 {
                                self.check_u8_narrowing(f, st, &finfo, def_expr, &expr.span);
                            }
                            Some(finfo)
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_STRUCT_FIELDS",
                                &expr.span,
                                format!("struct '{}' missing required field '{}' (no default value)", sname, dfname),
                                None,
                                None,
                                format!("add `{}: <{}>` to `{}` literal or define a default in `struct {}`", dfname, dfty.display(), sname, sname),
                            );
                            None
                        };
                        if let Some(finfo) = finfo_opt {
                            buf_origins.extend(finfo.buf_origins.iter().cloned());
                            if finfo.is_freed_slice {
                                is_freed_slice = true;
                            }
                            match dfty {
                                Type::Slice(_) | Type::Enum(_) => {
                                    if finfo.is_view {
                                        ro_struct_fields.insert(dfname.clone());
                                    }
                                }
                                Type::Struct(sub_sname) => {
                                    for sub_rel in &finfo.ro_struct_fields {
                                        ro_struct_fields.insert(format!("{}.{}", dfname, sub_rel));
                                    }
                                    if finfo.is_view {
                                        collect_all_struct_slice_fields(
                                            sub_sname,
                                            dfname,
                                            &self.structs,
                                            &mut ro_struct_fields,
                                            0,
                                        );
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    ExprInfo {
                        ty: Some(Type::Struct(sname.clone())),
                        ro_struct_fields,
                        buf_origins,
                        is_freed_slice,
                        ..ExprInfo::none()
                    }
                } else {
                    for (_, fe) in fields {
                        let _ = self.verify_expr_info(f, fe, st);
                    }
                    self.emit_fn_diag(
                        f,
                        "E_UNKNOWN_STRUCT",
                        &expr.span,
                        format!("unknown struct `{}`", sname),
                        None,
                        None,
                        format!("declare `struct {} {{ ... }}` at top level", sname),
                    );
                    ExprInfo::none()
                }
            }
            ExprKind::FieldAccess(base, field) => {
                // Fast & exact path for variable/nested field chains: `s.len`, `a.b.c`, `pkt.buf.len`
                if let Some(full_path) = field_path(expr) {
                    if let Some(root) = field_root(expr) {
                        if let Some((_, _, ResourceStatus::Consumed(line))) = st.linear_state.get(root) {
                            self.emit_fn_diag(
                                f,
                                "E_USE_AFTER_CONSUME",
                                &expr.span,
                                format!("use-after-consume: resource '{}' was already consumed at line {}", root, line),
                                Some(format!("{} live", root)),
                                None,
                                format!("do not reference '{}' after consuming/moving it", root),
                            );
                        }
                    }
                    let root_is_view = field_root(expr)
                        .and_then(|r| st.var_ownership.get(r))
                        .map(|o| *o == Ownership::View)
                        .unwrap_or(false)
                        || st.view_fields.contains(&full_path);
                    let fty = self.resolve_ssa_key_type(st, &full_path);
                    match fty {
                        Some(Type::Slice(elem)) => {
                            let len_key = format!("{}.len", full_path);
                            let buf_origins = st
                                .slice_buf_origin
                                .get(&full_path)
                                .cloned()
                                .unwrap_or_default();
                            let is_freed_slice = st.is_slice_freed(&full_path);
                            return ExprInfo {
                                lin: None,
                                ty: Some(Type::Slice(elem)),
                                slice_len: Some(LinExpr::var(st.current_ssa(&len_key))),
                                is_view: root_is_view,
                                buf_origins,
                                is_freed_slice,
                                ..ExprInfo::none()
                            };
                        }
                        Some(Type::Struct(sname)) => {
                            let mut ro_struct_fields = st.collect_struct_ro_fields(&full_path);
                            if root_is_view {
                                collect_all_struct_slice_fields(
                                    &sname,
                                    "",
                                    &self.structs,
                                    &mut ro_struct_fields,
                                    0,
                                );
                            }
                            let (buf_origins, is_freed_slice) =
                                st.collect_struct_buf_origins(&full_path);
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(Type::Struct(sname)),
                                is_view: root_is_view,
                                ro_struct_fields,
                                buf_origins,
                                is_freed_slice,
                                ..ExprInfo::none()
                            };
                        }
                        Some(Type::Enum(en)) => {
                            let buf_origins = st
                                .slice_buf_origin
                                .get(&full_path)
                                .cloned()
                                .unwrap_or_default();
                            let is_freed_slice = st.is_slice_freed(&full_path);
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(Type::Enum(en)),
                                is_view: root_is_view,
                                buf_origins,
                                is_freed_slice,
                                ..ExprInfo::none()
                            };
                        }
                        Some(ty) => {
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(ty),
                                is_view: root_is_view,
                                ..ExprInfo::none()
                            };
                        }
                        None => {
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(Type::I64),
                                is_view: root_is_view,
                                ..ExprInfo::none()
                            };
                        }
                    }
                }
                let base_info = self.verify_expr_info(f, base, st);
                if field == "len" {
                    if let Some(Type::Slice(_)) = base_info.ty {
                        if let Some(slen) = base_info.slice_len {
                            return ExprInfo::with_lin(slen, Type::I64);
                        }
                        let tmp = st.fresh("slice_len");
                        st.assume_slice_len_range(&tmp);
                        return ExprInfo::with_lin(LinExpr::var(tmp), Type::I64);
                    }
                }
                if let Some(Type::Struct(ref sname)) = base_info.ty {
                    if let Some(decl_fields) = self.structs.get(sname).cloned() {
                        if let Some((_, fty, _)) = decl_fields.iter().find(|(n, _, _)| n == field) {
                            if let Type::Slice(_) = fty {
                                let len_rel = format!("{}.len", field);
                                let slen = if let Some(lssa) = base_info.struct_field_ssas.get(&len_rel) {
                                    LinExpr::var(lssa)
                                } else {
                                    let ltmp = st.fresh("field_slice_len");
                                    st.assume_slice_len_range(&ltmp);
                                    LinExpr::var(ltmp)
                                };
                                return ExprInfo {
                                    lin: None,
                                    ty: Some(fty.clone()),
                                    slice_len: Some(slen),
                                    is_view: base_info.is_view
                                        || base_info.ro_struct_fields.contains(field),
                                    ..ExprInfo::none()
                                };
                            }
                            if let Type::Struct(sub_sname) = fty {
                                let dot = format!("{}.", field);
                                let mut sub_ro = BTreeSet::new();
                                for r in &base_info.ro_struct_fields {
                                    if let Some(rest) = r.strip_prefix(&dot) {
                                        sub_ro.insert(rest.to_string());
                                    }
                                }
                                if base_info.is_view {
                                    collect_all_struct_slice_fields(
                                        sub_sname,
                                        "",
                                        &self.structs,
                                        &mut sub_ro,
                                        0,
                                    );
                                }
                                let mut sub_ssas = BTreeMap::new();
                                for (k, v) in &base_info.struct_field_ssas {
                                    if let Some(rest) = k.strip_prefix(&dot) {
                                        sub_ssas.insert(rest.to_string(), v.clone());
                                    }
                                }
                                return ExprInfo {
                                    ty: Some(fty.clone()),
                                    is_view: base_info.is_view,
                                    ro_struct_fields: sub_ro,
                                    struct_field_ssas: sub_ssas,
                                    ..ExprInfo::none()
                                };
                            }
                            let field_is_view =
                                base_info.is_view || base_info.ro_struct_fields.contains(field);
                            if let Some(fssa) = base_info.struct_field_ssas.get(field) {
                                return ExprInfo {
                                    lin: Some(LinExpr::var(fssa)),
                                    ty: Some(fty.clone()),
                                    is_view: field_is_view && matches!(fty, Type::Enum(_)),
                                    ..ExprInfo::none()
                                };
                            }
                            let tmp = st.fresh("field");
                            self.assume_range_for_type(st, fty, &tmp);
                            return ExprInfo {
                                lin: Some(LinExpr::var(tmp)),
                                ty: Some(fty.clone()),
                                is_view: field_is_view && matches!(fty, Type::Enum(_)),
                                ..ExprInfo::none()
                            };
                        }
                    }
                }
                let tmp = st.fresh("field");
                st.assume_i64_range(&tmp);
                ExprInfo::with_lin(LinExpr::var(tmp), Type::I64)
            }
            ExprKind::Var(name) => {
                if let Some((_, _, ResourceStatus::Consumed(line))) = st.linear_state.get(name) {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_CONSUME",
                        &expr.span,
                        format!("use-after-consume: resource '{}' was already consumed at line {}", name, line),
                        Some(format!("{} live", name)),
                        None,
                        format!("do not reference '{}' after consuming/moving it", name),
                    );
                }
                if let Some(vty) = st.var_types.get(name).cloned() {
                    let is_view = st.var_ownership.get(name) == Some(&Ownership::View);
                    if let Type::Slice(_) = vty {
                        let len_key = format!("{}.len", name);
                        let buf_origins = st
                            .slice_buf_origin
                            .get(name)
                            .cloned()
                            .unwrap_or_default();
                        let is_freed_slice = st.is_slice_freed(name);
                        return ExprInfo {
                            lin: Some(LinExpr::var(st.current_ssa(name))),
                            ty: Some(vty),
                            slice_len: Some(LinExpr::var(st.current_ssa(&len_key))),
                            is_view,
                            buf_origins,
                            is_freed_slice,
                            ..ExprInfo::none()
                        };
                    }
                    if let Type::Struct(ref sname) = vty {
                        let mut ro_struct_fields = st.collect_struct_ro_fields(name);
                        if is_view {
                            collect_all_struct_slice_fields(
                                sname,
                                "",
                                &self.structs,
                                &mut ro_struct_fields,
                                0,
                            );
                        }
                        let (buf_origins, is_freed_slice) = st.collect_struct_buf_origins(name);
                        return ExprInfo {
                            lin: Some(LinExpr::var(st.current_ssa(name))),
                            ty: Some(vty),
                            is_view,
                            ro_struct_fields,
                            buf_origins,
                            is_freed_slice,
                            ..ExprInfo::none()
                        };
                    }
                    if let Type::Enum(_) = vty {
                        let buf_origins = st
                            .slice_buf_origin
                            .get(name)
                            .cloned()
                            .unwrap_or_default();
                        let is_freed_slice = st.is_slice_freed(name);
                        return ExprInfo {
                            lin: Some(LinExpr::var(st.current_ssa(name))),
                            ty: Some(vty),
                            is_view: is_view || st.ro_enum_vars.contains(name),
                            buf_origins,
                            is_freed_slice,
                            ..ExprInfo::none()
                        };
                    }
                    return ExprInfo {
                        lin: Some(LinExpr::var(st.current_ssa(name))),
                        ty: Some(vty),
                        is_view,
                        ..ExprInfo::none()
                    };
                }
                // Check evaluated top-level constants!
                if let Some(&cval) = self.const_env.get(name) {
                    let cty = self.const_types.get(name).cloned().unwrap_or(Type::I64);
                    let n = match cval {
                        ConstVal::Int(v) => v as i128,
                        ConstVal::Bool(b) => if b { 1 } else { 0 },
                    };
                    return ExprInfo::with_lin(LinExpr::constant(n), cty);
                }
                ExprInfo::with_lin(LinExpr::var(st.current_ssa(name)), Type::I64)
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let inner_e = match self.verify_expr(f, inner, st) {
                    Some(e) => e,
                    None => return ExprInfo::none(),
                };
                let neg = inner_e.checked_scale(-1);
                let checked = self.check_i64_no_overflow(f, st, neg, expr);
                ExprInfo {
                    lin: checked,
                    ty: Some(Type::I64),
                    ..ExprInfo::none()
                }
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                let _ = self.verify_expr(f, inner, st);
                ExprInfo::with_ty(Type::Bool)
            }
            ExprKind::BinOp(BinOp::And, l, r) | ExprKind::BinOp(BinOp::Or, l, r) => {
                let _ = self.verify_expr(f, l, st);
                let mut rhs_st = st.clone();
                if let Some(lf) = self.expr_to_formula(l, st, &HashMap::new()) {
                    if matches!(op_kind_of(expr), Some(BinOp::And)) {
                        rhs_st.path_conds.push(lf);
                    } else {
                        rhs_st.path_conds.push(Formula::not(lf));
                    }
                }
                let _ = self.verify_expr(f, r, &mut rhs_st);
                for (k, (_, _, pre_s)) in &st.linear_state {
                    if let Some((_, _, post_s)) = rhs_st.linear_state.get(k) {
                        if !pre_s.same_state(post_s) {
                            self.emit_fn_diag(
                                f,
                                "E_LINEAR_BRANCH_DIVERGE",
                                &expr.span,
                                format!("linear resource '{}' conditionally mutated/consumed on RHS of short-circuit boolean operator", k),
                                Some(format!("linear state agreement for {}", k)),
                                None,
                                format!("avoid consuming/transitioning '{}' inside `&&`/`||` RHS", k),
                            );
                        }
                    }
                }
                let mut mutated_keys = Vec::new();
                for (k, v) in &rhs_st.ssa_map {
                    if st.ssa_map.get(k) != Some(v) {
                        mutated_keys.push(k.clone());
                    }
                }
                st.ssa_counter = st.ssa_counter.max(rhs_st.ssa_counter);
                for k in mutated_keys {
                    let hv = st.fresh(&k);
                    st.ssa_map.insert(k.clone(), hv.clone());
                    self.assume_range_for_ssa_key(st, &k, &hv);
                }
                // Propagate any buffer freed on RHS of `&&`/`||`
                for fb in &rhs_st.freed_bufs {
                    if st.var_types.contains_key(fb) || st.buf_caps.contains_key(fb) {
                        st.mark_buf_freed(fb);
                    }
                }
                st.proven_obligations += rhs_st.proven_obligations - st.proven_obligations;
                st.eliminated_bounds_checks += rhs_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
                st.eliminated_div_checks += rhs_st.eliminated_div_checks - st.eliminated_div_checks;
                ExprInfo::with_ty(Type::Bool)
            }
            ExprKind::BinOp(op, l, r) => {
                let le = self.verify_expr(f, l, st);
                let re = self.verify_expr(f, r, st);
                let lin = match op {
                    BinOp::Add => match (le, re) {
                        (Some(a), Some(b)) => self.check_i64_no_overflow(f, st, a.checked_add(&b), expr),
                        _ => None,
                    },
                    BinOp::Sub => match (le, re) {
                        (Some(a), Some(b)) => self.check_i64_no_overflow(f, st, a.checked_sub(&b), expr),
                        _ => None,
                    },
                    BinOp::Mul => match (le, re) {
                        (Some(a), Some(b)) => {
                            if let Some(c) = a.as_const() {
                                self.check_i64_no_overflow(f, st, b.checked_scale(c), expr)
                            } else if let Some(c) = b.as_const() {
                                self.check_i64_no_overflow(f, st, a.checked_scale(c), expr)
                            } else {
                                let tmp = st.fresh("mul");
                                st.assume_i64_range(&tmp);
                                // DX #4: Nonlinear `a * b` interval propagation into SMT!
                                let mut propagated_bounds = false;
                                if let (Some((a_lo, a_hi)), Some((b_lo, b_hi))) = (
                                    extract_lin_bounds(&st.path_conds, &a),
                                    extract_lin_bounds(&st.path_conds, &b),
                                ) {
                                    if let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                                        a_lo.checked_mul(b_lo),
                                        a_lo.checked_mul(b_hi),
                                        a_hi.checked_mul(b_lo),
                                        a_hi.checked_mul(b_hi),
                                    ) {
                                        let min_p = p1.min(p2).min(p3).min(p4);
                                        let max_p = p1.max(p2).max(p3).max(p4);
                                        if min_p >= i64::MIN as i128 && max_p <= i64::MAX as i128 {
                                            st.path_conds.push(Formula::ge(
                                                LinExpr::var(&tmp),
                                                LinExpr::constant(min_p),
                                            ));
                                            st.path_conds.push(Formula::le(
                                                LinExpr::var(&tmp),
                                                LinExpr::constant(max_p),
                                            ));
                                            propagated_bounds = true;
                                        }
                                    }
                                }
                                if !propagated_bounds {
                                    let safe_max: i128 = 3_037_000_499;
                                    let a_safe = prove_implication(
                                        &st.path_conds,
                                        &Formula::And(vec![
                                            Formula::ge(a.clone(), LinExpr::constant(0)),
                                            Formula::le(a, LinExpr::constant(safe_max)),
                                        ]),
                                    )
                                    .is_ok();
                                    let b_safe = prove_implication(
                                        &st.path_conds,
                                        &Formula::And(vec![
                                            Formula::ge(b.clone(), LinExpr::constant(0)),
                                            Formula::le(b, LinExpr::constant(safe_max)),
                                        ]),
                                    )
                                    .is_ok();
                                    if a_safe && b_safe {
                                        st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                    } else {
                                        self.emit_fn_diag(
                                            f,
                                            "E_INT_OVERFLOW",
                                            &expr.span,
                                            format!(
                                                "potential integer overflow in nonlinear multiplication `{}`",
                                                expr.to_source()
                                            ),
                                            Some("operands bounded so product fits in i64".to_string()),
                                            None,
                                            "add `req` / `inv` bounds on both operands so their product fits in i64".to_string(),
                                        );
                                    }
                                }
                                Some(LinExpr::var(tmp))
                            }
                        }
                        _ => None,
                    },
                    BinOp::Div | BinOp::Mod => {
                        if let Some(ref denom) = re {
                            let nz = Formula::ne(denom.clone(), LinExpr::constant(0));
                            let safe_trap = if let Some(ref num) = le {
                                Formula::And(vec![
                                    nz,
                                    Formula::Or(vec![
                                        Formula::ne(denom.clone(), LinExpr::constant(-1)),
                                        Formula::gt(num.clone(), LinExpr::constant(i64::MIN as i128)),
                                    ]),
                                ])
                            } else {
                                Formula::And(vec![
                                    nz,
                                    Formula::ne(denom.clone(), LinExpr::constant(-1)),
                                ])
                            };
                            if self.check_obligation(
                                f,
                                st,
                                &safe_trap,
                                "E_DIV_BY_ZERO",
                                &format!("division/modulo trap possible (divisor == 0 or INT64_MIN / -1) for `{}`", r.to_source()),
                                Some(format!("{} != 0 && !({} == INT64_MIN && {} == -1)", r.to_source(), l.to_source(), r.to_source())),
                                &expr.span,
                                &format!("add precondition `req {} > 0` or guard `{} != 0` and avoid `INT64_MIN / -1`", r.to_source(), r.to_source()),
                            ) {
                                st.eliminated_div_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_DIV_BY_ZERO",
                                &expr.span,
                                format!("cannot prove non-linear divisor `{}` != 0", r.to_source()),
                                Some(format!("{} != 0", r.to_source())),
                                None,
                                "guard divisor with explicit `if d > 0`".to_string(),
                            );
                        }
                        let tmp = st.fresh("div");
                        st.assume_i64_range(&tmp);
                        if matches!(op, BinOp::Mod) {
                            if let (Some(ref num), Some(ref denom)) = (&le, &re) {
                                let num_nn = prove_implication(&st.path_conds, &Formula::ge(num.clone(), LinExpr::constant(0))).is_ok();
                                // DX #1: Exact modulo bounds for positive constant divisor `c > 0` (and general positive divisor)
                                if let Some(c) = denom.as_const() {
                                    if c > 0 && num_nn {
                                        st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                        st.path_conds.push(Formula::lt(LinExpr::var(&tmp), LinExpr::constant(c)));
                                        st.path_conds.push(Formula::le(LinExpr::var(&tmp), num.clone()));
                                    }
                                } else {
                                    let den_pos = prove_implication(&st.path_conds, &Formula::gt(denom.clone(), LinExpr::constant(0))).is_ok();
                                    if num_nn && den_pos {
                                        st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                        st.path_conds.push(Formula::lt(LinExpr::var(&tmp), denom.clone()));
                                    }
                                }
                            }
                        } else if let (Some(ref num), Some(ref denom)) = (&le, &re) {
                            // DX #1: Exact QF_LIA Euclidean division axioms for positive constant divisor `0 < c <= 1_000_000_000`
                            let mut handled_const_div = false;
                            if let Some(c) = denom.as_const() {
                                if c > 0 && c <= 1_000_000_000 {
                                    if let (Some(cq), Some(cq_plus), Some(cq_minus)) = (
                                        LinExpr::var(&tmp).checked_scale(c),
                                        LinExpr::var(&tmp)
                                            .checked_scale(c)
                                            .and_then(|e| e.checked_add(&LinExpr::constant(c - 1))),
                                        LinExpr::var(&tmp)
                                            .checked_scale(c)
                                            .and_then(|e| e.checked_sub(&LinExpr::constant(c - 1))),
                                    ) {
                                        let num_nn = prove_implication(
                                            &st.path_conds,
                                            &Formula::ge(num.clone(), LinExpr::constant(0)),
                                        )
                                        .is_ok();
                                        if num_nn {
                                            st.path_conds.push(Formula::le(cq, num.clone()));
                                            st.path_conds.push(Formula::le(num.clone(), cq_plus));
                                            st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                        } else {
                                            let num_np = prove_implication(
                                                &st.path_conds,
                                                &Formula::le(num.clone(), LinExpr::constant(0)),
                                            )
                                            .is_ok();
                                            if num_np {
                                                st.path_conds.push(Formula::ge(cq, num.clone()));
                                                st.path_conds.push(Formula::ge(num.clone(), cq_minus));
                                                st.path_conds.push(Formula::le(LinExpr::var(&tmp), LinExpr::constant(0)));
                                            } else {
                                                st.path_conds.push(Formula::Or(vec![
                                                    Formula::And(vec![
                                                        Formula::ge(num.clone(), LinExpr::constant(0)),
                                                        Formula::le(cq.clone(), num.clone()),
                                                        Formula::le(num.clone(), cq_plus),
                                                        Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)),
                                                    ]),
                                                    Formula::And(vec![
                                                        Formula::lt(num.clone(), LinExpr::constant(0)),
                                                        Formula::ge(cq, num.clone()),
                                                        Formula::ge(num.clone(), cq_minus),
                                                        Formula::le(LinExpr::var(&tmp), LinExpr::constant(0)),
                                                    ]),
                                                ]));
                                            }
                                        }
                                        handled_const_div = true;
                                    }
                                }
                            }
                            if !handled_const_div {
                                let num_nn = prove_implication(&st.path_conds, &Formula::ge(num.clone(), LinExpr::constant(0))).is_ok();
                                let den_pos = prove_implication(&st.path_conds, &Formula::gt(denom.clone(), LinExpr::constant(0))).is_ok();
                                if num_nn && den_pos {
                                    st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                    st.path_conds.push(Formula::le(LinExpr::var(&tmp), num.clone()));
                                }
                            }
                        }
                        Some(LinExpr::var(tmp))
                    }
                    BinOp::BitAnd => {
                        let tmp = st.fresh("band");
                        st.assume_i64_range(&tmp);
                        if let Some(ref b) = re {
                            if let Some(mask) = b.as_const() {
                                if mask >= 0 {
                                    st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                    st.path_conds.push(Formula::le(LinExpr::var(&tmp), LinExpr::constant(mask)));
                                }
                            }
                        }
                        Some(LinExpr::var(tmp))
                    }
                    BinOp::Shl | BinOp::Shr => {
                        // WORD v2.0 soundness hardening: require SMT proof 0 <= rhs && rhs < 64!
                        if let Some(ref shift_amt) = re {
                            let shift_goal = Formula::And(vec![
                                Formula::ge(shift_amt.clone(), LinExpr::constant(0)),
                                Formula::lt(shift_amt.clone(), LinExpr::constant(64)),
                            ]);
                            self.check_obligation(
                                f,
                                st,
                                &shift_goal,
                                "E_SHIFT_OVERFLOW",
                                &format!("shift amount `{}` out of bounds [0, 64) in `{}`", r.to_source(), expr.to_source()),
                                Some(format!("0 <= {} && {} < 64", r.to_source(), r.to_source())),
                                &expr.span,
                                &format!("add `req {0} >= 0 && {0} < 64` or mask shift amount with `({0} & 63)`", r.to_source()),
                            );
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_SHIFT_OVERFLOW",
                                &expr.span,
                                format!("cannot prove non-linear shift amount `{}` is in [0, 64)", r.to_source()),
                                Some(format!("0 <= {} && {} < 64", r.to_source(), r.to_source())),
                                None,
                                format!("mask shift amount with `({} & 63)` or prove `0 <= rhs && rhs < 64`", r.to_source()),
                            );
                        }
                        let tmp = st.fresh("bit");
                        st.assume_i64_range(&tmp);
                        if matches!(op, BinOp::Shr) {
                            if let Some(ref a) = le {
                                let a_nn = prove_implication(&st.path_conds, &Formula::ge(a.clone(), LinExpr::constant(0))).is_ok();
                                if a_nn {
                                    st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                    st.path_conds.push(Formula::le(LinExpr::var(&tmp), a.clone()));
                                }
                            }
                        }
                        Some(LinExpr::var(tmp))
                    }
                    BinOp::BitOr | BinOp::BitXor => {
                        let tmp = st.fresh("bit");
                        st.assume_i64_range(&tmp);
                        Some(LinExpr::var(tmp))
                    }
                    _ => None,
                };
                let res_ty = match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Type::Bool,
                    _ => Type::I64,
                };
                ExprInfo {
                    lin,
                    ty: Some(res_ty),
                    ..ExprInfo::none()
                }
            }
            ExprKind::ArrayLit(elems) => {
                let mut elem_ty = Type::I64;
                for (i, el) in elems.iter().enumerate() {
                    let info = self.verify_expr_info(f, el, st);
                    if i == 0 {
                        if let Some(t) = info.ty {
                            elem_ty = t;
                        }
                    }
                }
                ExprInfo::with_ty(Type::Array(Box::new(elem_ty), elems.len()))
            }
            ExprKind::ArrayRepeat(val, n) => {
                let val_info = self.verify_expr_info(f, val, st);
                let elem_ty = val_info.ty.unwrap_or(Type::I64);
                ExprInfo::with_ty(Type::Array(Box::new(elem_ty), *n))
            }
            ExprKind::ArrayRepeatConst(val, const_name) => {
                let val_info = self.verify_expr_info(f, val, st);
                let elem_ty = val_info.ty.unwrap_or(Type::I64);
                match self.const_env.get(const_name) {
                    Some(ConstVal::Int(n)) if *n >= 0 && (*n as i128) <= MAX_SLICE_LEN => {
                        ExprInfo::with_ty(Type::Array(Box::new(elem_ty), *n as usize))
                    }
                    Some(ConstVal::Int(n)) => {
                        self.emit_fn_diag(
                            f,
                            "E_UNRESOLVED_CONST",
                            &expr.span,
                            format!("array repeat length const `{}` = {} must be in [0, {}]", const_name, n, MAX_SLICE_LEN),
                            Some(format!("0 <= {} <= {}", const_name, MAX_SLICE_LEN)),
                            None,
                            format!("set `const {}` to a non-negative integer <= {}", const_name, MAX_SLICE_LEN),
                        );
                        ExprInfo::none()
                    }
                    _ => {
                        self.emit_fn_diag(
                            f,
                            "E_UNRESOLVED_CONST",
                            &expr.span,
                            format!("unresolved constant `{}` in array repeat `[ {}; {} ]`", const_name, val.to_source(), const_name),
                            None,
                            None,
                            format!("define `const {}: i64 = <N>` before using it in array repeat", const_name),
                        );
                        ExprInfo::none()
                    }
                }
            }
            ExprKind::Index(arr_expr, idx_expr) => {
                let arr_info = self.verify_expr_info(f, arr_expr, st);
                let idx_info = self.verify_expr_info(f, idx_expr, st);
                match arr_info.ty {
                    Some(Type::Array(elem_ty, n)) => {
                        if let Some(idx_e) = idx_info.lin {
                            let bounds_goal = Formula::And(vec![
                                Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                                Formula::lt(idx_e, LinExpr::constant(n as i128)),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &bounds_goal,
                                "E_BOUNDS_UNPROVEN",
                                &format!("array index `{}[{}]` out-of-bounds (len = {})", arr_expr.to_source(), idx_expr.to_source(), n),
                                Some(format!("0 <= {} < {}", idx_expr.to_source(), n)),
                                &expr.span,
                                &format!("add `req {} >= 0 && {} < {}` or loop invariant", idx_expr.to_source(), idx_expr.to_source(), n),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_BOUNDS_UNPROVEN",
                                &expr.span,
                                format!("non-linear array index `{}` cannot be proven in [0, {})", idx_expr.to_source(), n),
                                Some(format!("0 <= {} < {}", idx_expr.to_source(), n)),
                                None,
                                "mask or guard index with a decidable linear bound".to_string(),
                            );
                        }
                        let elem = st.fresh("elem");
                        self.assume_range_for_type(st, &elem_ty, &elem);
                        ExprInfo::with_lin(LinExpr::var(elem), *elem_ty)
                    }
                    Some(Type::Slice(elem_ty)) => {
                        if arr_info.is_freed_slice {
                            self.emit_fn_diag(
                                f,
                                "E_USE_AFTER_FREE",
                                &expr.span,
                                format!(
                                    "use-after-free: slice `{}` derives from a buffer freed via `mem.free`",
                                    arr_expr.to_source()
                                ),
                                Some(format!("backing buffer of `{}` live", arr_expr.to_source())),
                                None,
                                format!("do not index `{}` after freeing its backing buffer", arr_expr.to_source()),
                            );
                        }
                        if let (Some(idx_e), Some(slen)) = (idx_info.lin, arr_info.slice_len) {
                            let bounds_goal = Formula::And(vec![
                                Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                                Formula::lt(idx_e, slen),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &bounds_goal,
                                "E_SLICE_BOUNDS",
                                &format!("slice index `{}[{}]` out of bounds (must prove `0 <= idx && idx < {}.len`)", arr_expr.to_source(), idx_expr.to_source(), arr_expr.to_source()),
                                Some(format!("0 <= {} && {} < {}.len", idx_expr.to_source(), idx_expr.to_source(), arr_expr.to_source())),
                                &expr.span,
                                &format!("guard `if {0} >= 0 && {0} < {1}.len` or iterate with `for {0} in 0..{1}.len`", idx_expr.to_source(), arr_expr.to_source()),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_SLICE_BOUNDS",
                                &expr.span,
                                format!("non-linear slice index `{}` cannot be proven in [0, {}.len)", idx_expr.to_source(), arr_expr.to_source()),
                                Some(format!("0 <= {} && {} < {}.len", idx_expr.to_source(), idx_expr.to_source(), arr_expr.to_source())),
                                None,
                                format!("guard index with `0 <= idx && idx < {}.len`", arr_expr.to_source()),
                            );
                        }
                        let elem = st.fresh("slice_elem");
                        self.assume_range_for_type(st, &elem_ty, &elem);
                        let slice_len = if matches!(*elem_ty, Type::Slice(_)) {
                            let l = st.fresh("nested_slice_len");
                            st.assume_slice_len_range(&l);
                            Some(LinExpr::var(l))
                        } else {
                            None
                        };
                        ExprInfo {
                            lin: Some(LinExpr::var(elem)),
                            ty: Some(*elem_ty),
                            slice_len,
                            is_view: arr_info.is_view,
                            ..ExprInfo::none()
                        }
                    }
                    _ => {
                        let elem = st.fresh("elem");
                        st.assume_i64_range(&elem);
                        ExprInfo::with_lin(LinExpr::var(elem), Type::I64)
                    }
                }
            }
            ExprKind::Call { callee, args } => {
                let mut arg_infos = Vec::with_capacity(args.len());
                for a in args {
                    arg_infos.push(self.verify_expr_info(f, a, st));
                }
                let arg_lins: Vec<Option<LinExpr>> = arg_infos.iter().map(|i| i.lin.clone()).collect();

                // Explicit 64-bit wrapping arithmetic intrinsics
                if matches!(callee.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 2 {
                    let r = st.fresh("wrap");
                    st.assume_i64_range(&r);
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }

                if callee == "min" && args.len() == 2 {
                    let r = st.fresh("min");
                    st.assume_i64_range(&r);
                    if let (Some(a), Some(b)) = (&arg_lins[0], &arg_lins[1]) {
                        st.path_conds.push(Formula::Or(vec![
                            Formula::And(vec![Formula::le(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), a.clone())]),
                            Formula::And(vec![Formula::gt(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), b.clone())]),
                        ]));
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee == "max" && args.len() == 2 {
                    let r = st.fresh("max");
                    st.assume_i64_range(&r);
                    if let (Some(a), Some(b)) = (&arg_lins[0], &arg_lins[1]) {
                        st.path_conds.push(Formula::Or(vec![
                            Formula::And(vec![Formula::ge(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), a.clone())]),
                            Formula::And(vec![Formula::lt(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), b.clone())]),
                        ]));
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee == "sat_sub" && args.len() == 2 {
                    let r = st.fresh("satsub");
                    st.assume_i64_range(&r);
                    if let (Some(a), Some(b)) = (&arg_lins[0], &arg_lins[1]) {
                        if let Some(diff) = a.checked_sub(b) {
                            let no_ovf = Formula::Or(vec![
                                Formula::lt(a.clone(), b.clone()),
                                Formula::le(diff.clone(), LinExpr::constant(i64::MAX as i128)),
                            ]);
                            self.check_obligation(
                                f,
                                st,
                                &no_ovf,
                                "E_INT_OVERFLOW",
                                &format!("signed 64-bit overflow possible in `sat_sub({}, {})`", args[0].to_source(), args[1].to_source()),
                                Some(format!("{} < {} || {} - {} <= INT64_MAX", args[0].to_source(), args[1].to_source(), args[0].to_source(), args[1].to_source())),
                                &expr.span,
                                "ensure second argument to `sat_sub` is non-negative (`req b >= 0`)",
                            );
                            st.path_conds.push(Formula::Or(vec![
                                Formula::And(vec![Formula::ge(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), diff)]),
                                Formula::And(vec![Formula::lt(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), LinExpr::constant(0))]),
                            ]));
                        }
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee == "str.ptr" || callee == "str.len" {
                    if callee == "str.len" {
                        if let Some(Expr { kind: ExprKind::Str(s), .. }) = args.first() {
                            return ExprInfo::with_lin(LinExpr::constant(s.len() as i128), Type::I64);
                        }
                    }
                    let r = st.fresh("str");
                    st.assume_i64_range(&r);
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }

                // =========================================================================
                // WORD v2.0 First-Class Verified Zero-Copy Slice Intrinsics (ZERO raw_mem!)
                // =========================================================================
                if callee.starts_with("slice.") {
                    return self.verify_slice_intrinsic(f, callee, args, &arg_infos, &arg_lins, &expr.span, st);
                }

                if callee == "io.println"
                    || callee == "io.print"
                    || callee == "io.write_str"
                    || callee == "io.write_slice"
                    || callee == "io.write"
                    || callee == "io.print_i64"
                {
                    if matches!(
                        self.target.as_str(),
                        "baremetal-x64" | "wasm32" | "macos-arm64" | "ios-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("`{}` is not supported on target `{}`", callee, self.target),
                            Some(format!("target {} excludes host io.*", self.target)),
                            None,
                            "use pure return values / verified Slice buffers or platform host bridge on baremetal/wasm/apple-object targets".to_string(),
                        );
                    }
                    self.require_effect(f, "io", callee, &expr.span);
                    if callee == "io.write_slice" {
                        if args.len() != 2 {
                            self.emit_fn_diag(
                                f,
                                "E_ARITY_MISMATCH",
                                &expr.span,
                                format!("`io.write_slice` expects 2 args (fd, slice), got {}", args.len()),
                                None,
                                None,
                                "call `io.write_slice(fd, s)` with an fd and a `Slice<u8>`".to_string(),
                            );
                        } else {
                            if arg_infos[1].is_freed_slice {
                                self.emit_fn_diag(
                                    f,
                                    "E_USE_AFTER_FREE",
                                    &args[1].span,
                                    format!(
                                        "use-after-free: slice `{}` passed to `io.write_slice` derives from a freed buffer",
                                        args[1].to_source()
                                    ),
                                    Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                    None,
                                    "call `io.write_slice` before freeing the backing buffer".to_string(),
                                );
                            }
                            if !matches!(arg_infos[1].ty, Some(Type::Slice(_)))
                                && !matches!(args[1].kind, ExprKind::Str(_))
                            {
                                self.emit_fn_diag(
                                    f,
                                    "E_TYPE_MISMATCH",
                                    &args[1].span,
                                    "`io.write_slice` second argument must be a `Slice<u8>`".to_string(),
                                    None,
                                    None,
                                    "pass a `Slice<u8>` (e.g. `slice.from_str(...)` or `slice.from_buf(...)`)".to_string(),
                                );
                            }
                        }
                    }
                    let r = st.fresh("io");
                    st.assume_i64_range(&r);
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee == "clock.now_ns" {
                    if matches!(
                        self.target.as_str(),
                        "baremetal-x64" | "wasm32" | "macos-arm64" | "ios-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("`{}` is unsupported on target `{}`", callee, self.target),
                            Some(format!("target {} excludes host clock.*", self.target)),
                            None,
                            "use `hw.rdtsc()` on baremetal-x64 or inject timestamps as function arguments".to_string(),
                        );
                    }
                    self.require_effect(f, "clock", callee, &expr.span);
                    let r = st.fresh("ns");
                    st.assume_i64_range(&r);
                    st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(0)));
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee.starts_with("mem.") {
                    if self.target == "wasm32" {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("raw memory intrinsic `{}` is not supported on target `wasm32`", callee),
                            Some("target wasm32 excludes mem.*".to_string()),
                            None,
                            "use verified fixed arrays `[i64; N]`, `Slice<u8>`, or structs on wasm32".to_string(),
                        );
                    } else if matches!(
                        self.target.as_str(),
                        "baremetal-x64" | "macos-arm64" | "ios-arm64"
                    ) && (callee == "mem.alloc" || callee == "mem.free")
                    {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("`{}` invokes OS allocation syscall and is forbidden on `{}`", callee, self.target),
                            Some(format!("target {} excludes OS mmap/munmap syscalls", self.target)),
                            None,
                            "use stack arrays/structs, caller-owned `Slice<T>`, or `slice.from_array`".to_string(),
                        );
                    }
                    if callee == "mem.alloc" && args.len() == 1 {
                        self.require_effect(f, "mem", callee, &expr.span);
                        if let Some(ref cap) = arg_lins[0] {
                            let cap_goal = Formula::And(vec![
                                Formula::gt(cap.clone(), LinExpr::constant(0)),
                                Formula::le(cap.clone(), LinExpr::constant(MAX_SLICE_LEN)),
                            ]);
                            self.check_obligation(
                                f,
                                st,
                                &cap_goal,
                                "E_MEM_BOUNDS_UNPROVEN",
                                &format!("`mem.alloc({})` capacity must be proven in (0, 268435456]", args[0].to_source()),
                                Some(format!("0 < {} <= 268435456", args[0].to_source())),
                                &expr.span,
                                "pass a statically bounded positive allocation size",
                            );
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_MEM_BOUNDS_UNPROVEN",
                                &expr.span,
                                format!("non-linear `mem.alloc({})` capacity cannot be proven positive/bounded", args[0].to_source()),
                                Some(format!("0 < {} <= 268435456", args[0].to_source())),
                                None,
                                "pass a linear statically bounded allocation size".to_string(),
                            );
                        }
                    } else if callee == "mem.free" {
                        self.require_effect(f, "mem", callee, &expr.span);
                        if args.len() != 2 {
                            self.emit_fn_diag(
                                f,
                                "E_ARITY_MISMATCH",
                                &expr.span,
                                format!("`mem.free` expects 2 args (ptr, size), got {}", args.len()),
                                None,
                                None,
                                "call `mem.free(ptr, size)` with size > 0".to_string(),
                            );
                        } else {
                            if let Some(ref sz) = arg_lins[1] {
                                let goal = Formula::gt(sz.clone(), LinExpr::constant(0));
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_MEM_BOUNDS_UNPROVEN",
                                    &format!("`mem.free` size `{}` must be proven > 0", args[1].to_source()),
                                    Some(format!("{} > 0", args[1].to_source())),
                                    &expr.span,
                                    &format!("prove `{} > 0` before calling `mem.free`", args[1].to_source()),
                                );
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_MEM_BOUNDS_UNPROVEN",
                                    &expr.span,
                                    format!("non-linear `mem.free` size `{}` cannot be proven > 0", args[1].to_source()),
                                    Some(format!("{} > 0", args[1].to_source())),
                                    None,
                                    "pass a proven positive linear size to `mem.free`".to_string(),
                                );
                            }
                            if let ExprKind::Var(ptr_var) = &args[0].kind {
                                if st.freed_bufs.contains(ptr_var) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &expr.span,
                                        format!(
                                            "double-free / use-after-free: buffer `{}` was already freed (or possibly freed in an earlier branch/iteration)",
                                            ptr_var
                                        ),
                                        Some(format!("`{}` live before mem.free", ptr_var)),
                                        None,
                                        format!("free `{}` at most once and outside repeating loops", ptr_var),
                                    );
                                }
                                // Invalidate tracked buffer capacity AND every derived slice!
                                st.mark_buf_freed(ptr_var);
                            }
                        }
                    } else if matches!(callee.as_str(), "mem.load_u8" | "mem.store_u8" | "mem.load_i64" | "mem.store_i64" | "mem.load_u64" | "mem.store_u64") {
                        let expected_arity = if callee.starts_with("mem.store_") { 3 } else { 2 };
                        if args.len() != expected_arity {
                            self.emit_fn_diag(
                                f,
                                "E_ARITY_MISMATCH",
                                &expr.span,
                                format!("`{}` expects {} arguments, got {}", callee, expected_arity, args.len()),
                                None,
                                None,
                                format!("pass {} arguments to `{}`", expected_arity, callee),
                            );
                        }
                        if args.len() >= 2 {
                            let width: i128 = if callee.ends_with("64") { 8 } else { 1 };
                            if let ExprKind::Var(bname) = &args[0].kind {
                                if st.freed_bufs.contains(bname) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &expr.span,
                                        format!(
                                            "use-after-free: buffer `{}` was freed (or possibly freed along a branch/loop) before `{}`",
                                            bname, callee
                                        ),
                                        Some(format!("`{}` live before {}", bname, callee)),
                                        None,
                                        format!("access `{}` before calling `mem.free({}, ...)`", bname, bname),
                                    );
                                }
                            }
                            let tracked_cap = if let ExprKind::Var(bname) = &args[0].kind {
                                st.buf_caps.get(bname).cloned()
                            } else {
                                None
                            };
                            if tracked_cap.is_some() {
                                self.require_effect(f, "mem", callee, &expr.span);
                            } else {
                                self.require_effect(f, "raw_mem", callee, &expr.span);
                            }
                            if let Some(ref off) = arg_lins[1] {
                                let (goal, cap_desc) = if let Some(cap) = tracked_cap {
                                    if let Some(end_off) = off.checked_add(&LinExpr::constant(width)) {
                                        (
                                            Formula::And(vec![
                                                Formula::ge(off.clone(), LinExpr::constant(0)),
                                                Formula::le(end_off, cap),
                                            ]),
                                            format!("0 <= {} && {} + {} <= cap({})", args[1].to_source(), args[1].to_source(), width, args[0].to_source()),
                                        )
                                    } else {
                                        (Formula::Unknown("i128 overflow in memory offset".to_string()), format!("0 <= {}", args[1].to_source()))
                                    }
                                } else {
                                    (Formula::ge(off.clone(), LinExpr::constant(0)), format!("{} >= 0", args[1].to_source()))
                                };
                                if self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_MEM_BOUNDS_UNPROVEN",
                                    &format!("memory access `{}` offset `{}` out of bounds", callee, args[1].to_source()),
                                    Some(cap_desc),
                                    &expr.span,
                                    "prove `0 <= offset` (and `< capacity` for allocated buffers) via `req`/`inv`/`if`",
                                ) {
                                    st.eliminated_bounds_checks += 1;
                                }
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_MEM_BOUNDS_UNPROVEN",
                                    &expr.span,
                                    format!("non-linear memory offset `{}` in `{}` cannot be proven non-negative/in-bounds", args[1].to_source(), callee),
                                    Some(format!("{} >= 0", args[1].to_source())),
                                    None,
                                    "guard memory offset with linear bounds".to_string(),
                                );
                            }
                        } else {
                            self.require_effect(f, "raw_mem", callee, &expr.span);
                        }
                        if callee == "mem.store_u8" && args.len() >= 3 {
                            self.check_u8_narrowing(f, st, &arg_infos[2], &args[2], &args[2].span);
                        }
                    } else {
                        self.require_effect(f, "mem", callee, &expr.span);
                    }
                    let r = st.fresh("mem");
                    st.assume_i64_range(&r);
                    if callee == "mem.load_u8" {
                        st.assume_u8_range(&r);
                        return ExprInfo::with_lin(LinExpr::var(r), Type::U8);
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                // =========================================================================
                // WORD v2.1 Verified POSIX `fs.*` and `net.*` Intrinsics (ZERO raw_mem!)
                // =========================================================================
                if callee.starts_with("fs.") {
                    if !matches!(
                        self.target.as_str(),
                        "linux-x64" | "linux-arm64" | "android-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("POSIX filesystem intrinsic `{}` is forbidden on target `{}`", callee, self.target),
                            Some(format!("target {} has no Linux POSIX fs.* ABI", self.target)),
                            None,
                            "restrict `fs.*` calls to linux-x64/linux-arm64/android-arm64 targets".to_string(),
                        );
                    }
                    self.require_effect(f, "fs", callee, &expr.span);
                    match callee.as_str() {
                        "fs.open" => {
                            if args.len() != 3 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`fs.open` expects 3 args (path, flags, mode), got {}", args.len()),
                                    None,
                                    None,
                                    "call `fs.open(path, flags, mode)` with a `Slice<u8>` path".to_string(),
                                );
                            } else {
                                if arg_infos[0].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[0].span,
                                        format!("use-after-free: path slice `{}` passed to `fs.open` derives from a freed buffer", args[0].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[0].to_source())),
                                        None,
                                        "call `fs.open` before freeing the backing buffer".to_string(),
                                    );
                                }
                                let is_u8_slice = matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8)
                                    || matches!(args[0].kind, ExprKind::Str(_));
                                if !is_u8_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[0].span,
                                        "`fs.open` first argument `path` must be a `Slice<u8>` or string literal".to_string(),
                                        None,
                                        None,
                                        "pass a `Slice<u8>` (e.g. `slice.from_str(\"/tmp/a\")`) to `fs.open`".to_string(),
                                    );
                                }
                            }
                            let r = st.fresh("fs_open");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "fs.read" => {
                            self.require_effect(f, "mem", callee, &expr.span);
                            let mut out_len: Option<LinExpr> = None;
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`fs.read` expects 2 args (fd, out), got {}", args.len()),
                                    None,
                                    None,
                                    "call `fs.read(fd, out)` with an fd and mutable `Slice<u8>`".to_string(),
                                );
                            } else {
                                if arg_infos[1].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[1].span,
                                        format!("use-after-free: output slice `{}` passed to `fs.read` derives from a freed buffer", args[1].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                        None,
                                        "call `fs.read` before freeing the backing buffer".to_string(),
                                    );
                                }
                                if arg_infos[1].is_view || matches!(args[1].kind, ExprKind::Str(_)) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_VIEW_MUTATE",
                                        &args[1].span,
                                        format!("cannot read into read-only `view` slice `{}` via `fs.read`", args[1].to_source()),
                                        Some(format!("mutable Slice<u8> for {}", args[1].to_source())),
                                        None,
                                        "pass a mutable `Slice<u8>` buffer (e.g. from `slice.from_buf` or `slice.from_array`) to `fs.read`".to_string(),
                                    );
                                }
                                let is_u8_slice = matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8);
                                if !is_u8_slice && !matches!(args[1].kind, ExprKind::Str(_)) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[1].span,
                                        "`fs.read` second argument `out` must be a mutable `Slice<u8>`".to_string(),
                                        None,
                                        None,
                                        "pass a mutable `Slice<u8>` buffer to `fs.read`".to_string(),
                                    );
                                }
                                out_len = arg_infos[1].slice_len.clone();
                            }
                            let r = st.fresh("fs_read");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            if let Some(olen) = out_len {
                                st.path_conds.push(Formula::le(LinExpr::var(&r), olen));
                            }
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "fs.write" => {
                            let mut data_len: Option<LinExpr> = None;
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`fs.write` expects 2 args (fd, data), got {}", args.len()),
                                    None,
                                    None,
                                    "call `fs.write(fd, data)` with an fd and a `Slice<u8>`".to_string(),
                                );
                            } else {
                                if arg_infos[1].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[1].span,
                                        format!("use-after-free: data slice `{}` passed to `fs.write` derives from a freed buffer", args[1].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                        None,
                                        "call `fs.write` before freeing the backing buffer".to_string(),
                                    );
                                }
                                if let ExprKind::Str(lit) = &args[1].kind {
                                    data_len = Some(LinExpr::constant(lit.len() as i128));
                                } else if matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                                    data_len = arg_infos[1].slice_len.clone();
                                } else {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[1].span,
                                        "`fs.write` second argument `data` must be a `Slice<u8>` or string literal".to_string(),
                                        None,
                                        None,
                                        "pass a `Slice<u8>` (e.g. `slice.from_str(...)` or `slice.from_buf(...)`) to `fs.write`".to_string(),
                                    );
                                }
                            }
                            let r = st.fresh("fs_write");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            if let Some(dlen) = data_len {
                                st.path_conds.push(Formula::le(LinExpr::var(&r), dlen));
                            }
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "fs.close" => {
                            if args.len() != 1 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`fs.close` expects 1 arg (fd), got {}", args.len()),
                                    None,
                                    None,
                                    "call `fs.close(fd)` with a file descriptor `i64`".to_string(),
                                );
                            }
                            let r = st.fresh("fs_close");
                            st.assume_i64_range(&r);
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        _ => {
                            self.emit_fn_diag(
                                f,
                                "E_UNKNOWN_FN",
                                &expr.span,
                                format!("unknown filesystem intrinsic `{}`", callee),
                                None,
                                None,
                                "use `fs.open`, `fs.read`, `fs.write`, or `fs.close`".to_string(),
                            );
                            return ExprInfo::none();
                        }
                    }
                }
                if callee.starts_with("net.") {
                    if !matches!(
                        self.target.as_str(),
                        "linux-x64" | "linux-arm64" | "android-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("POSIX network intrinsic `{}` is forbidden on target `{}`", callee, self.target),
                            Some(format!("target {} has no Linux POSIX net.* ABI", self.target)),
                            None,
                            "restrict `net.*` calls to linux-x64/linux-arm64/android-arm64 targets".to_string(),
                        );
                    }
                    self.require_effect(f, "net", callee, &expr.span);
                    match callee.as_str() {
                        "net.tcp_listen" => {
                            if args.len() != 1 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.tcp_listen` expects 1 arg (port), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.tcp_listen(port)` with `0 <= port && port <= 65535`".to_string(),
                                );
                            } else if let Some(ref port_lin) = arg_lins[0] {
                                let port_goal = Formula::And(vec![
                                    Formula::ge(port_lin.clone(), LinExpr::constant(0)),
                                    Formula::le(port_lin.clone(), LinExpr::constant(65535)),
                                ]);
                                self.check_obligation(
                                    f,
                                    st,
                                    &port_goal,
                                    "E_PORT_RANGE",
                                    &format!("`net.tcp_listen({})` port out of valid range [0, 65535]", args[0].to_source()),
                                    Some(format!("0 <= {} && {} <= 65535", args[0].to_source(), args[0].to_source())),
                                    &args[0].span,
                                    &format!("prove `0 <= {0} && {0} <= 65535` via `req` or `if` before calling `net.tcp_listen`", args[0].to_source()),
                                );
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_PORT_RANGE",
                                    &args[0].span,
                                    format!("cannot prove non-linear port `{}` in [0, 65535] for `net.tcp_listen`", args[0].to_source()),
                                    Some(format!("0 <= {} && {} <= 65535", args[0].to_source(), args[0].to_source())),
                                    None,
                                    "pass a statically bounded port in [0, 65535]".to_string(),
                                );
                            }
                            let r = st.fresh("net_listen");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "net.tcp_accept" => {
                            if args.len() != 1 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.tcp_accept` expects 1 arg (listen_fd), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.tcp_accept(listen_fd)`".to_string(),
                                );
                            }
                            let r = st.fresh("net_accept");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "net.tcp_connect" => {
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.tcp_connect` expects 2 args (ip_packed, port), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.tcp_connect(ip_packed, port)` with `1 <= port && port <= 65535`".to_string(),
                                );
                            } else if let Some(ref port_lin) = arg_lins[1] {
                                let port_goal = Formula::And(vec![
                                    Formula::ge(port_lin.clone(), LinExpr::constant(1)),
                                    Formula::le(port_lin.clone(), LinExpr::constant(65535)),
                                ]);
                                self.check_obligation(
                                    f,
                                    st,
                                    &port_goal,
                                    "E_PORT_RANGE",
                                    &format!("`net.tcp_connect(..., {})` port out of valid range [1, 65535]", args[1].to_source()),
                                    Some(format!("1 <= {} && {} <= 65535", args[1].to_source(), args[1].to_source())),
                                    &args[1].span,
                                    &format!("prove `1 <= {0} && {0} <= 65535` via `req` or `if` before calling `net.tcp_connect`", args[1].to_source()),
                                );
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_PORT_RANGE",
                                    &args[1].span,
                                    format!("cannot prove non-linear port `{}` in [1, 65535] for `net.tcp_connect`", args[1].to_source()),
                                    Some(format!("1 <= {} && {} <= 65535", args[1].to_source(), args[1].to_source())),
                                    None,
                                    "pass a statically bounded port in [1, 65535]".to_string(),
                                );
                            }
                            let r = st.fresh("net_connect");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "net.send" => {
                            let mut data_len: Option<LinExpr> = None;
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.send` expects 2 args (fd, data), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.send(fd, data)` with a socket fd and `Slice<u8>`".to_string(),
                                );
                            } else {
                                if arg_infos[1].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[1].span,
                                        format!("use-after-free: data slice `{}` passed to `net.send` derives from a freed buffer", args[1].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                        None,
                                        "call `net.send` before freeing the backing buffer".to_string(),
                                    );
                                }
                                if let ExprKind::Str(lit) = &args[1].kind {
                                    data_len = Some(LinExpr::constant(lit.len() as i128));
                                } else if matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                                    data_len = arg_infos[1].slice_len.clone();
                                } else {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[1].span,
                                        "`net.send` second argument `data` must be a `Slice<u8>` or string literal".to_string(),
                                        None,
                                        None,
                                        "pass a `Slice<u8>` to `net.send`".to_string(),
                                    );
                                }
                            }
                            let r = st.fresh("net_send");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            if let Some(dlen) = data_len {
                                st.path_conds.push(Formula::le(LinExpr::var(&r), dlen));
                            }
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "net.recv" => {
                            self.require_effect(f, "mem", callee, &expr.span);
                            let mut out_len: Option<LinExpr> = None;
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.recv` expects 2 args (fd, out), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.recv(fd, out)` with a socket fd and mutable `Slice<u8>`".to_string(),
                                );
                            } else {
                                if arg_infos[1].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[1].span,
                                        format!("use-after-free: output slice `{}` passed to `net.recv` derives from a freed buffer", args[1].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                        None,
                                        "call `net.recv` before freeing the backing buffer".to_string(),
                                    );
                                }
                                if arg_infos[1].is_view || matches!(args[1].kind, ExprKind::Str(_)) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_VIEW_MUTATE",
                                        &args[1].span,
                                        format!("cannot receive into read-only `view` slice `{}` via `net.recv`", args[1].to_source()),
                                        Some(format!("mutable Slice<u8> for {}", args[1].to_source())),
                                        None,
                                        "pass a mutable `Slice<u8>` buffer to `net.recv`".to_string(),
                                    );
                                }
                                let is_u8_slice = matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8);
                                if !is_u8_slice && !matches!(args[1].kind, ExprKind::Str(_)) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[1].span,
                                        "`net.recv` second argument `out` must be a mutable `Slice<u8>`".to_string(),
                                        None,
                                        None,
                                        "pass a mutable `Slice<u8>` buffer to `net.recv`".to_string(),
                                    );
                                }
                                out_len = arg_infos[1].slice_len.clone();
                            }
                            let r = st.fresh("net_recv");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            if let Some(olen) = out_len {
                                st.path_conds.push(Formula::le(LinExpr::var(&r), olen));
                            }
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "net.close" => {
                            if args.len() != 1 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.close` expects 1 arg (fd), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.close(fd)` with a socket descriptor `i64`".to_string(),
                                );
                            }
                            let r = st.fresh("net_close");
                            st.assume_i64_range(&r);
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        _ => {
                            self.emit_fn_diag(
                                f,
                                "E_UNKNOWN_FN",
                                &expr.span,
                                format!("unknown network intrinsic `{}`", callee),
                                None,
                                None,
                                "use `net.tcp_listen`, `net.tcp_accept`, `net.tcp_connect`, `net.send`, `net.recv`, or `net.close`".to_string(),
                            );
                            return ExprInfo::none();
                        }
                    }
                }
                if callee.starts_with("os.") {
                    if !matches!(
                        self.target.as_str(),
                        "linux-x64" | "linux-arm64" | "android-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("POSIX/Linux OS syscall `{}` is forbidden on target `{}`", callee, self.target),
                            Some(format!("target {} has no Linux os.* ABI", self.target)),
                            None,
                            "isolate OS calls behind linux-x64/linux-arm64/android-arm64 modules".to_string(),
                        );
                    }
                    self.require_effect(f, "os", callee, &expr.span);
                    if callee == "os.exec_sh" {
                        if args.len() != 1 {
                            self.emit_fn_diag(
                                f,
                                "E_ARITY_MISMATCH",
                                &expr.span,
                                format!("`os.exec_sh` expects 1 arg (cmd), got {}", args.len()),
                                None,
                                None,
                                "call `os.exec_sh(cmd)` with a `Slice<u8>` command (len <= 4096)".to_string(),
                            );
                        } else {
                            if arg_infos[0].is_freed_slice {
                                self.emit_fn_diag(
                                    f,
                                    "E_USE_AFTER_FREE",
                                    &args[0].span,
                                    format!("use-after-free: command slice `{}` passed to `os.exec_sh` derives from a freed buffer", args[0].to_source()),
                                    Some(format!("backing buffer of `{}` live", args[0].to_source())),
                                    None,
                                    "call `os.exec_sh` before freeing the backing buffer".to_string(),
                                );
                            }
                            let cmd_len = if let ExprKind::Str(lit) = &args[0].kind {
                                Some(LinExpr::constant(lit.len() as i128))
                            } else if matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                                arg_infos[0].slice_len.clone()
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_TYPE_MISMATCH",
                                    &args[0].span,
                                    "`os.exec_sh` argument `cmd` must be a `Slice<u8>` or string literal".to_string(),
                                    None,
                                    None,
                                    "pass a `Slice<u8>` command (e.g. `slice.from_str(\"echo hi\")`) to `os.exec_sh`".to_string(),
                                );
                                None
                            };
                            if let Some(clen) = cmd_len {
                                let len_goal = Formula::le(clen, LinExpr::constant(4096));
                                self.check_obligation(
                                    f,
                                    st,
                                    &len_goal,
                                    "E_SLICE_BOUNDS",
                                    &format!("`os.exec_sh({})` command length must be proven <= 4096", args[0].to_source()),
                                    Some(format!("{}.len <= 4096", args[0].to_source())),
                                    &args[0].span,
                                    &format!("guard `if {}.len <= 4096` or add `req {}.len <= 4096` before `os.exec_sh`", args[0].to_source(), args[0].to_source()),
                                );
                            } else if matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                                self.emit_fn_diag(
                                    f,
                                    "E_SLICE_BOUNDS",
                                    &args[0].span,
                                    format!("cannot prove `{}.len <= 4096` for `os.exec_sh`", args[0].to_source()),
                                    Some(format!("{}.len <= 4096", args[0].to_source())),
                                    None,
                                    "pass a `Slice<u8>` with statically bounded length <= 4096".to_string(),
                                );
                            }
                        }
                        let r = st.fresh("os_exec");
                        st.assume_i64_range(&r);
                        return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                    }
                    if callee == "os.argv" && args.len() == 1 {
                        if let (Some(ref idx), Some(ref argc_v)) = (&arg_lins[0], &st.argc_ssa) {
                            let goal = Formula::And(vec![
                                Formula::ge(idx.clone(), LinExpr::constant(0)),
                                Formula::lt(idx.clone(), LinExpr::var(argc_v)),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &goal,
                                "E_ARGV_BOUNDS",
                                &format!("`os.argv({})` index out of bounds (must prove `0 <= idx < os.argc()`)", args[0].to_source()),
                                Some(format!("0 <= {} < argc", args[0].to_source())),
                                &expr.span,
                                "guard `if idx >= 0 && idx < argc` before `os.argv(idx)`",
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_ARGV_BOUNDS",
                                &expr.span,
                                format!("`os.argv({})` requires binding `let argc = os.argc()` and proving `0 <= idx < argc`", args[0].to_source()),
                                Some(format!("0 <= {} < os.argc()", args[0].to_source())),
                                None,
                                "bind `let argc = os.argc()` and guard `if idx >= 0 && idx < argc` before calling `os.argv(idx)`".to_string(),
                            );
                        }
                    }
                    let r = st.fresh("os");
                    st.assume_i64_range(&r);
                    if callee == "os.argc" {
                        st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(0)));
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee.starts_with("hw.") {
                    if !matches!(
                        self.target.as_str(),
                        "baremetal-x64" | "linux-x64" | "linux-arm64" | "android-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("bare-metal hardware intrinsic `{}` is forbidden on target `{}`", callee, self.target),
                            Some(format!("target {} forbids hw.*", self.target)),
                            None,
                            "restrict `hw.*` calls to baremetal-x64/linux-x64/linux-arm64 targets".to_string(),
                        );
                    }
                    self.require_effect(f, "hw", callee, &expr.span);
                    let r = st.fresh("hw");
                    st.assume_i64_range(&r);
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }

                // Resolve user function callee (prefer same-crate match when unqualified)
                let resolved_sig = self.resolve_callee_sig(f, callee);

                if let Some(sig) = resolved_sig {
                    // Cross-crate visibility check (only when both caller & callee belong to named crates)
                    if !f.crate_name.is_empty()
                        && !sig.crate_name.is_empty()
                        && f.crate_name != sig.crate_name
                        && !sig.is_pub
                    {
                        self.emit_fn_diag(
                            f,
                            "E_PRIVATE_ACCESS",
                            &expr.span,
                            format!(
                                "cannot call private function `{}::{}` from crate `{}`",
                                sig.crate_name, sig.name, f.crate_name
                            ),
                            Some(format!("pub fn {}::{}", sig.crate_name, sig.name)),
                            None,
                            format!("mark `fn {}` in crate `{}` as `pub fn`", sig.name, sig.crate_name),
                        );
                    }

                    // Direct effect check
                    for req_eff in &sig.effects {
                        if !f.effects.iter().any(|e| e == req_eff || (req_eff == "io" && e == "io.out")) {
                            self.emit_fn_diag(
                                f,
                                "E_EFFECT_DENIED",
                                &expr.span,
                                format!("capability violation: calling '{}' requires effect `{}` not declared in '{}'", callee, req_eff, f.name),
                                Some(format!("eff {{ {} }}", req_eff)),
                                None,
                                format!("declare `eff {{ {} }}` on `{}` or inject a pure handler", req_eff, f.name),
                            );
                        }
                    }

                    // Per-crate capability budget check for EVERY direct + transitive effect of callee!
                    let callee_key = fn_canonical_key(sig);
                    let mut all_callee_effs: BTreeSet<String> = sig.effects.iter().cloned().collect();
                    if let Some(trans) = self.fn_trans_effects.get(&callee_key) {
                        all_callee_effs.extend(trans.iter().cloned());
                    }
                    for req_eff in all_callee_effs {
                        self.check_crate_cap_budget(f, &req_eff, Some(callee), &expr.span);
                    }

                    if args.len() != sig.params.len() {
                        self.emit_fn_diag(
                            f,
                            "E_ARITY_MISMATCH",
                            &expr.span,
                            format!("'{}' expects {} args, got {}", callee, sig.params.len(), args.len()),
                            None,
                            None,
                            format!("pass {} arguments to '{}'", sig.params.len(), callee),
                        );
                        return ExprInfo::none();
                    }

                    let mut seen_struct_args: Vec<(String, bool)> = Vec::new();
                    let mut mutated_struct_args: Vec<(String, String, String, usize)> = Vec::new();
                    let mut any_view_slice_arg = false;
                    let mut any_view_struct_arg = false;
                    let mut any_view_enum_arg = false;

                    let mut subst = HashMap::new();
                    for (i, (param, arg)) in sig.params.iter().zip(args.iter()).enumerate() {
                        let p_ty = self.resolve_type(&param.ty, &sig.name, &sig.crate_name, &param.span);
                        if let Some(ref le) = arg_lins[i] {
                            subst.insert(param.name.clone(), le.clone());
                        }
                        if arg_infos[i].is_freed_slice {
                            self.emit_fn_diag(
                                f,
                                "E_USE_AFTER_FREE",
                                &arg.span,
                                format!(
                                    "use-after-free: slice `{}` passed to `{}` derives from a freed buffer",
                                    arg.to_source(),
                                    callee
                                ),
                                Some(format!("backing buffer of `{}` live", arg.to_source())),
                                None,
                                format!("do not pass `{}` to `{}` after freeing its backing buffer", arg.to_source(), callee),
                            );
                        }
                        if p_ty == Type::U8 {
                            self.check_u8_narrowing(f, st, &arg_infos[i], arg, &arg.span);
                        }
                        if let Type::Slice(ref p_elem) = p_ty {
                            let (arg_slen, arg_is_view) = if let ExprKind::Str(lit) = &arg.kind {
                                if **p_elem == Type::U8 {
                                    (Some(LinExpr::constant(lit.len() as i128)), true)
                                } else {
                                    (None, true)
                                }
                            } else {
                                (arg_infos[i].slice_len.clone(), arg_infos[i].is_view)
                            };
                            if arg_is_view {
                                any_view_slice_arg = true;
                            }
                            if param.ownership != Ownership::View && arg_is_view {
                                self.emit_fn_diag(
                                    f,
                                    "E_VIEW_MUTATE",
                                    &arg.span,
                                    format!("cannot pass read-only `view` slice `{}` into mutable parameter `{}` of `{}`", arg.to_source(), param.name, callee),
                                    Some(format!("view {}", arg.to_source())),
                                    None,
                                    format!("mark parameter `{}` in `{}` as `view Slice<{}>`", param.name, callee, p_elem.display()),
                                );
                            }
                            if let Some(slen) = arg_slen {
                                subst.insert(format!("{}.len", param.name), slen);
                            }
                        }
                        if let Type::Struct(sname) = &p_ty {
                            let is_mut_param = param.ownership != Ownership::View;
                            let arg_has_view = arg_infos[i].is_view || !arg_infos[i].ro_struct_fields.is_empty();
                            if arg_has_view {
                                any_view_struct_arg = true;
                            }
                            if is_mut_param && arg_has_view {
                                self.emit_fn_diag(
                                    f,
                                    "E_VIEW_MUTATE",
                                    &arg.span,
                                    format!(
                                        "cannot pass struct `{}` containing read-only `view` borrow/field into mutable parameter `{}` of `{}`",
                                        arg.to_source(),
                                        param.name,
                                        callee
                                    ),
                                    Some(format!("view {}", arg.to_source())),
                                    None,
                                    format!("mark parameter `{}` in `{}` as `view`", param.name, callee),
                                );
                            }
                            if let Some(arg_path) = field_path(arg) {
                                let mut alias_conflict = false;
                                for (prev_path, prev_mut) in &seen_struct_args {
                                    if paths_overlap(prev_path, &arg_path) && (*prev_mut || is_mut_param) {
                                        alias_conflict = true;
                                        break;
                                    }
                                }
                                if alias_conflict {
                                    self.emit_fn_diag(
                                        f,
                                        "E_ALIAS_CONFLICT",
                                        &arg.span,
                                        format!("mutable struct alias conflict: `{}` aliases another argument passed to `{}`", arg_path, callee),
                                        Some(format!("no mutable aliasing of {}", arg_path)),
                                        None,
                                        format!("mark read-only struct parameters of `{}` as `view` or pass disjoint structs", callee),
                                    );
                                }
                                seen_struct_args.push((arg_path.clone(), is_mut_param));
                                if is_mut_param {
                                    mutated_struct_args.push((arg_path.clone(), param.name.clone(), sname.clone(), i));
                                }
                                self.bind_struct_arg_subst(st, &arg_path, &param.name, sname, &mut subst, 0);
                            } else if let ExprKind::StructLit { name: lit_name, fields: lit_fields } = &arg.kind {
                                self.bind_struct_lit_subst(st, &param.name, lit_name, lit_fields, &mut subst, 0);
                            }
                        }
                        if let Type::Enum(_) = &p_ty {
                            if arg_infos[i].is_view {
                                any_view_enum_arg = true;
                                if param.ownership != Ownership::View {
                                    self.emit_fn_diag(
                                        f,
                                        "E_VIEW_MUTATE",
                                        &arg.span,
                                        format!(
                                            "cannot pass enum `{}` carrying a read-only `view` payload into mutable parameter `{}` of `{}`",
                                            arg.to_source(),
                                            param.name,
                                            callee
                                        ),
                                        Some(format!("view {}", arg.to_source())),
                                        None,
                                        format!("mark parameter `{}` in `{}` as `view`", param.name, callee),
                                    );
                                }
                            }
                        }
                        if let Some(ref p_ref) = param.refinement {
                            if let Some(ref le) = arg_lins[i] {
                                let mut p_subst = subst.clone();
                                p_subst.insert("v".to_string(), le.clone());
                                match self.expr_to_formula(p_ref, st, &p_subst) {
                                    Some(goal) => {
                                        self.check_obligation(
                                            f,
                                            st,
                                            &goal,
                                            "E_PRECOND_FAIL",
                                            &format!("argument `{}` violates parameter refinement `{}` of `{}`", arg.to_source(), p_ref.to_source(), callee),
                                            Some(p_ref.to_source()),
                                            &arg.span,
                                            &format!("guard `{}` to satisfy `{}` before calling `{}`", arg.to_source(), p_ref.to_source(), callee),
                                        );
                                    }
                                    None => self.push_undecidable(f, p_ref),
                                }
                            } else {
                                self.push_undecidable(f, p_ref);
                            }
                        }

                        if let Type::Resource { name: exp_r, state: exp_s } = &p_ty {
                            if let ExprKind::Var(vname) = &arg.kind {
                                if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                                    if param.ownership == Ownership::Own && own == Ownership::View {
                                        self.emit_fn_diag(
                                            f,
                                            "E_VIEW_MOVE",
                                            &arg.span,
                                            format!("cannot move `view` resource '{}' into `own` parameter '{}'", vname, param.name),
                                            Some(format!("own {}", param.name)),
                                            None,
                                            format!("change '{}' to `own` or pass to a `view` function", vname),
                                        );
                                    }
                                    if let ResourceStatus::Live(cur_s) = status {
                                        if &rname != exp_r || &cur_s != exp_s {
                                            self.emit_fn_diag(
                                                f,
                                                "E_PROTOCOL_VIOLATION",
                                                &arg.span,
                                                format!("protocol state violation: `{}` is {}@{}, but `{}` requires {}@{}", vname, rname, cur_s, callee, exp_r, exp_s),
                                                Some(format!("{}: {}@{}", param.name, exp_r, exp_s)),
                                                None,
                                                format!("transition `{}` to `{}` before calling `{}`", vname, exp_s, callee),
                                            );
                                        }
                                        if param.ownership == Ownership::Own {
                                            st.linear_state.insert(
                                                vname.clone(),
                                                (rname, own, ResourceStatus::Consumed(arg.span.line)),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }

                    for req in &sig.requires {
                        match self.expr_to_formula(req, st, &subst) {
                            Some(goal) => {
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_PRECOND_FAIL",
                                    &format!("precondition `req {}` of `{}` not satisfied at call site", req.to_source(), callee),
                                    Some(format!("req {}", req.to_source())),
                                    &expr.span,
                                    &format!("prove `{}` holds before calling `{}`", req.to_source(), callee),
                                );
                            }
                            None => self.push_undecidable(f, req),
                        }
                    }

                    // Invalidate any buffer argument that the callee frees via `mem.free`.
                    if let Some(freed_idxs) = self.fn_frees_params.get(&callee_key).cloned() {
                        for idx in freed_idxs {
                            if let Some(Expr { kind: ExprKind::Var(bname), span: aspan }) = args.get(idx) {
                                if st.freed_bufs.contains(bname) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        aspan,
                                        format!(
                                            "double-free / use-after-free: buffer `{}` already freed before calling `{}`",
                                            bname, callee
                                        ),
                                        Some(format!("`{}` live before {}", bname, callee)),
                                        None,
                                        format!("do not pass already-freed buffer `{}` to `{}`", bname, callee),
                                    );
                                }
                                st.mark_buf_freed(bname);
                            }
                        }
                    }

                    // Invalidate caller field SSA for every mutable struct argument passed by pointer,
                    // AND bind post-call `ens_subst` to the NEW post-call SSA!
                    let mut ens_subst = subst;
                    for (av, param_name, sname, param_idx) in mutated_struct_args {
                        self.havoc_struct_fields_with_subst(st, &av, &param_name, &sname, &mut ens_subst, 0);
                        if let Some(ro_rels) = self
                            .fn_writes_ro_to_param_fields
                            .get(&callee_key)
                            .and_then(|m| m.get(&param_idx))
                        {
                            for rel in ro_rels {
                                st.view_fields.insert(format!("{}.{}", av, rel));
                            }
                        }
                    }

                    let callee_ret_ty = self.resolve_type(&sig.ret_ty, &sig.name, &sig.crate_name, &sig.span);
                    let ret_var = st.fresh(&format!("ret_{}", callee));
                    self.assume_range_for_type(st, &callee_ret_ty, &ret_var);
                    ens_subst.insert("ret".to_string(), LinExpr::var(&ret_var));
                    ens_subst.insert("v".to_string(), LinExpr::var(&ret_var));

                    let ret_slice_len = if matches!(callee_ret_ty, Type::Slice(_)) {
                        let rlen_var = st.fresh(&format!("ret_{}.len", callee));
                        st.assume_slice_len_range(&rlen_var);
                        ens_subst.insert("ret.len".to_string(), LinExpr::var(&rlen_var));
                        ens_subst.insert("v.len".to_string(), LinExpr::var(&rlen_var));
                        Some(LinExpr::var(rlen_var))
                    } else {
                        None
                    };

                    // Opus #3: Bind `ret.<field>` SSAs for struct-returning calls so callers inherit `ens ret.<field>`!
                    let mut ret_struct_field_ssas = BTreeMap::new();
                    if let Type::Struct(ref ret_sname) = callee_ret_ty {
                        self.create_ret_struct_field_ssas(
                            st,
                            &ret_var,
                            "",
                            ret_sname,
                            &mut ens_subst,
                            &mut ret_struct_field_ssas,
                            0,
                        );
                    }

                    if let Some(ref rref) = sig.ret_refinement {
                        if let Some(fact) = self.expr_to_formula(rref, st, &ens_subst) {
                            st.path_conds.push(fact);
                        }
                    }
                    for ens in &sig.ensures {
                        if let Some(fact) = self.expr_to_formula(ens, st, &ens_subst) {
                            st.path_conds.push(fact);
                        }
                    }

                    // Mythos #1: Mark returned Slice as immutable `Ownership::View` if callee may return
                    // `.rodata` or a `view` slice (regardless of whether `eff { mem }` is declared!),
                    // OR if any argument was a `view` slice or struct containing `view` fields!
                    let ret_is_view = (matches!(callee_ret_ty, Type::Slice(_))
                        && (self.fn_returns_ro_slice.get(&callee_key) == Some(&true)
                            || any_view_slice_arg
                            || any_view_struct_arg
                            || any_view_enum_arg))
                        || (matches!(callee_ret_ty, Type::Enum(_))
                            && (self.fn_returns_ro_enum.get(&callee_key) == Some(&true)
                                || any_view_slice_arg
                                || any_view_struct_arg
                                || any_view_enum_arg));
                    let ret_ro_struct_fields = if matches!(callee_ret_ty, Type::Struct(_)) {
                        self.fn_returns_ro_struct_fields
                            .get(&callee_key)
                            .cloned()
                            .unwrap_or_default()
                    } else {
                        BTreeSet::new()
                    };

                    ExprInfo {
                        lin: Some(LinExpr::var(ret_var)),
                        ty: Some(callee_ret_ty),
                        slice_len: ret_slice_len,
                        is_view: ret_is_view,
                        ro_struct_fields: ret_ro_struct_fields,
                        struct_field_ssas: ret_struct_field_ssas,
                        buf_origins: BTreeSet::new(),
                        is_freed_slice: false,
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_UNKNOWN_FN",
                        &expr.span,
                        format!("undefined function '{}'", callee),
                        None,
                        None,
                        format!("define `fn {}` or check spelling", callee),
                    );
                    ExprInfo::none()
                }
            }
        }
    }

    fn verify_slice_intrinsic(
        &mut self,
        f: &FnDecl,
        callee: &str,
        args: &[Expr],
        arg_infos: &[ExprInfo],
        arg_lins: &[Option<LinExpr>],
        span: &Span,
        st: &mut VerifyState,
    ) -> ExprInfo {
        match callee {
            "slice.len" => {
                if args.len() != 1 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        span,
                        format!("`slice.len` expects 1 arg, got {}", args.len()),
                        None,
                        None,
                        "call `slice.len(s)` with a single `Slice<T>`".to_string(),
                    );
                    return ExprInfo::none();
                }
                if let Some(ref slen) = arg_infos[0].slice_len {
                    ExprInfo::with_lin(slen.clone(), Type::I64)
                } else if let ExprKind::Str(lit) = &args[0].kind {
                    ExprInfo::with_lin(LinExpr::constant(lit.len() as i128), Type::I64)
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &args[0].span,
                        format!("`slice.len` requires a `Slice<T>` argument, got `{}`", args[0].to_source()),
                        None,
                        None,
                        "pass a `Slice<T>` value to `slice.len`".to_string(),
                    );
                    let r = st.fresh("slice_len");
                    st.assume_slice_len_range(&r);
                    ExprInfo::with_lin(LinExpr::var(r), Type::I64)
                }
            }
            "slice.from_str" => {
                if args.len() != 1 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        span,
                        format!("`slice.from_str` expects 1 string literal arg, got {}", args.len()),
                        None,
                        None,
                        "call `slice.from_str(\"...\")`".to_string(),
                    );
                    return ExprInfo::none();
                }
                if let ExprKind::Str(lit) = &args[0].kind {
                    ExprInfo {
                        lin: None,
                        ty: Some(Type::Slice(Box::new(Type::U8))),
                        slice_len: Some(LinExpr::constant(lit.len() as i128)),
                        is_view: true,
                        ..ExprInfo::none()
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &args[0].span,
                        "`slice.from_str` requires a string literal".to_string(),
                        None,
                        None,
                        "pass a string literal like `slice.from_str(\"hello\")`".to_string(),
                    );
                    ExprInfo::none()
                }
            }
            "slice.from_buf" => {
                // ONLY needs `eff { mem }`, NOT `raw_mem`!
                self.require_effect(f, "mem", callee, span);
                if args.len() != 3 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        span,
                        format!("`slice.from_buf` expects 3 args (buf, off, len), got {}", args.len()),
                        None,
                        None,
                        "call `slice.from_buf(buf, off, len)`".to_string(),
                    );
                    return ExprInfo::none();
                }
                let mut buf_origins = BTreeSet::new();
                let mut is_freed_slice = false;
                let tracked_cap = if let ExprKind::Var(bname) = &args[0].kind {
                    buf_origins.insert(bname.clone());
                    if st.freed_bufs.contains(bname) {
                        is_freed_slice = true;
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            span,
                            format!(
                                "use-after-free: buffer `{}` was freed before `slice.from_buf`",
                                bname
                            ),
                            Some(format!("`{}` live before slice.from_buf", bname)),
                            None,
                            format!("create slice from `{}` before calling `mem.free({}, ...)`", bname, bname),
                        );
                    }
                    st.buf_caps.get(bname).cloned()
                } else {
                    None
                };
                if let Some(cap) = tracked_cap {
                    if let (Some(ref off), Some(ref len)) = (&arg_lins[1], &arg_lins[2]) {
                        if let Some(end) = off.checked_add(len) {
                            let goal = Formula::And(vec![
                                Formula::ge(off.clone(), LinExpr::constant(0)),
                                Formula::ge(len.clone(), LinExpr::constant(0)),
                                Formula::le(end, cap),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &goal,
                                "E_SLICE_BOUNDS",
                                &format!("`slice.from_buf({}, {}, {})` exceeds tracked buffer capacity", args[0].to_source(), args[1].to_source(), args[2].to_source()),
                                Some(format!("0 <= {1} && 0 <= {2} && {1} + {2} <= cap({0})", args[0].to_source(), args[1].to_source(), args[2].to_source())),
                                span,
                                &format!("prove `0 <= {0} && 0 <= {1} && {0} + {1} <= cap` via `req`/`if`", args[1].to_source(), args[2].to_source()),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_SLICE_BOUNDS",
                                span,
                                "`slice.from_buf` offset + len overflow".to_string(),
                                None,
                                None,
                                "constrain `off` and `len` within buffer capacity".to_string(),
                            );
                        }
                    } else {
                        self.emit_fn_diag(
                            f,
                            "E_SLICE_BOUNDS",
                            span,
                            "`slice.from_buf` requires linear `off` and `len` expressions".to_string(),
                            None,
                            None,
                            "bind `off` and `len` with linear bounds <= buffer capacity".to_string(),
                        );
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SLICE_BOUNDS",
                        span,
                        format!("`slice.from_buf` buffer `{}` has no statically proven capacity", args[0].to_source()),
                        Some(format!("buf_cap({}) known", args[0].to_source())),
                        None,
                        format!("allocate `{}` via `let {} = mem.alloc(cap)` in the same scope before calling `slice.from_buf`", args[0].to_source(), args[0].to_source()),
                    );
                }
                let res_len = arg_lins[2].clone().unwrap_or_else(|| {
                    let l = st.fresh("buf_slice_len");
                    st.assume_slice_len_range(&l);
                    LinExpr::var(l)
                });
                ExprInfo {
                    lin: None,
                    ty: Some(Type::Slice(Box::new(Type::U8))),
                    slice_len: Some(res_len),
                    is_view: false,
                    buf_origins,
                    is_freed_slice,
                    ..ExprInfo::none()
                }
            }
            "slice.from_array" => {
                // PURE — needs NO effects!
                if args.len() != 3 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        span,
                        format!("`slice.from_array` expects 3 args (arr, off, len), got {}", args.len()),
                        None,
                        None,
                        "call `slice.from_array(arr, off, len)`".to_string(),
                    );
                    return ExprInfo::none();
                }
                let (elem_ty, arr_n) = match &arg_infos[0].ty {
                    Some(Type::Array(et, n)) => ((**et).clone(), *n),
                    _ => {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[0].span,
                            format!("`slice.from_array` first argument `{}` must be a fixed array `[T; N]`", args[0].to_source()),
                            None,
                            None,
                            "pass a `[T; N]` array variable to `slice.from_array`".to_string(),
                        );
                        return ExprInfo::none();
                    }
                };
                if let (Some(ref off), Some(ref len)) = (&arg_lins[1], &arg_lins[2]) {
                    if let Some(end) = off.checked_add(len) {
                        let goal = Formula::And(vec![
                            Formula::ge(off.clone(), LinExpr::constant(0)),
                            Formula::ge(len.clone(), LinExpr::constant(0)),
                            Formula::le(end, LinExpr::constant(arr_n as i128)),
                        ]);
                        if self.check_obligation(
                            f,
                            st,
                            &goal,
                            "E_SLICE_BOUNDS",
                            &format!("`slice.from_array({}, {}, {})` out of array bounds (len = {})", args[0].to_source(), args[1].to_source(), args[2].to_source(), arr_n),
                            Some(format!("0 <= {0} && 0 <= {1} && {0} + {1} <= {2}", args[1].to_source(), args[2].to_source(), arr_n)),
                            span,
                            &format!("prove `0 <= {0} && 0 <= {1} && {0} + {1} <= {2}` via `req`/`if`", args[1].to_source(), args[2].to_source(), arr_n),
                        ) {
                            st.eliminated_bounds_checks += 1;
                        }
                    } else {
                        self.emit_fn_diag(
                            f,
                            "E_SLICE_BOUNDS",
                            span,
                            "`slice.from_array` offset + len overflow".to_string(),
                            None,
                            None,
                            format!("constrain `off` and `len` within [0, {}]", arr_n),
                        );
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SLICE_BOUNDS",
                        span,
                        "`slice.from_array` requires linear `off` and `len` expressions".to_string(),
                        None,
                        None,
                        format!("guard `0 <= off && 0 <= len && off + len <= {}`", arr_n),
                    );
                }
                let res_len = arg_lins[2].clone().unwrap_or_else(|| {
                    let l = st.fresh("arr_slice_len");
                    st.assume_slice_len_range(&l);
                    LinExpr::var(l)
                });
                ExprInfo {
                    lin: None,
                    ty: Some(Type::Slice(Box::new(elem_ty))),
                    slice_len: Some(res_len),
                    is_view: arg_infos[0].is_view,
                    ..ExprInfo::none()
                }
            }
            "slice.sub" | "slice.subslice" => {
                // PURE / zero-copy!
                if args.len() != 3 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        span,
                        format!("`{}` expects 3 args (s, lo, hi), got {}", callee, args.len()),
                        None,
                        None,
                        format!("call `{}(s, lo, hi)`", callee),
                    );
                    return ExprInfo::none();
                }
                if arg_infos[0].is_freed_slice {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        span,
                        format!(
                            "use-after-free: slice `{}` passed to `{}` derives from a freed buffer",
                            args[0].to_source(),
                            callee
                        ),
                        Some(format!("backing buffer of `{}` live", args[0].to_source())),
                        None,
                        format!("do not subslice `{}` after freeing its backing buffer", args[0].to_source()),
                    );
                }
                let elem_ty = match &arg_infos[0].ty {
                    Some(Type::Slice(et)) => (**et).clone(),
                    _ => {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[0].span,
                            format!("`{}` first argument `{}` must be a `Slice<T>`", callee, args[0].to_source()),
                            None,
                            None,
                            "pass a `Slice<T>` value to `slice.sub`".to_string(),
                        );
                        return ExprInfo::none();
                    }
                };
                let mut res_len = None;
                if let (Some(ref slen), Some(ref lo), Some(ref hi)) = (&arg_infos[0].slice_len, &arg_lins[1], &arg_lins[2]) {
                    let goal = Formula::And(vec![
                        Formula::ge(lo.clone(), LinExpr::constant(0)),
                        Formula::le(lo.clone(), hi.clone()),
                        Formula::le(hi.clone(), slen.clone()),
                    ]);
                    if self.check_obligation(
                        f,
                        st,
                        &goal,
                        "E_SLICE_BOUNDS",
                        &format!("`{}({}, {}, {})` subslice bounds unproven (must prove `0 <= lo <= hi <= s.len`)", callee, args[0].to_source(), args[1].to_source(), args[2].to_source()),
                        Some(format!("0 <= {1} && {1} <= {2} && {2} <= {0}.len", args[0].to_source(), args[1].to_source(), args[2].to_source())),
                        span,
                        &format!("guard `0 <= {1} && {1} <= {2} && {2} <= {0}.len` via `req` or `if`", args[0].to_source(), args[1].to_source(), args[2].to_source()),
                    ) {
                        st.eliminated_bounds_checks += 1;
                    }
                    res_len = hi.checked_sub(lo);
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SLICE_BOUNDS",
                        span,
                        format!("`{}` requires linear `lo` and `hi` bounds", callee),
                        Some(format!("0 <= lo && lo <= hi && hi <= {}.len", args[0].to_source())),
                        None,
                        format!("guard `0 <= lo && lo <= hi && hi <= {}.len`", args[0].to_source()),
                    );
                }
                let final_len = res_len.unwrap_or_else(|| {
                    let l = st.fresh("sub_len");
                    st.assume_slice_len_range(&l);
                    LinExpr::var(l)
                });
                ExprInfo {
                    lin: None,
                    ty: Some(Type::Slice(Box::new(elem_ty))),
                    slice_len: Some(final_len),
                    is_view: arg_infos[0].is_view,
                    buf_origins: arg_infos[0].buf_origins.clone(),
                    is_freed_slice: arg_infos[0].is_freed_slice,
                    ..ExprInfo::none()
                }
            }
            "slice.load_u8" | "slice.load_i64" | "slice.get" => {
                // PURE — ZERO raw_mem!
                if args.len() != 2 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        span,
                        format!("`{}` expects 2 args (s, idx), got {}", callee, args.len()),
                        None,
                        None,
                        format!("call `{}(s, idx)`", callee),
                    );
                    return ExprInfo::none();
                }
                if arg_infos[0].is_freed_slice {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        span,
                        format!(
                            "use-after-free: slice `{}` read via `{}` derives from a freed buffer",
                            args[0].to_source(),
                            callee
                        ),
                        Some(format!("backing buffer of `{}` live", args[0].to_source())),
                        None,
                        format!("read from `{}` before calling `mem.free` on its backing buffer", args[0].to_source()),
                    );
                }
                let elem_ty = match &arg_infos[0].ty {
                    Some(Type::Slice(et)) => (**et).clone(),
                    _ => {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[0].span,
                            format!("`{}` first argument `{}` must be a `Slice<T>`", callee, args[0].to_source()),
                            None,
                            None,
                            format!("pass a `Slice<T>` to `{}`", callee),
                        );
                        return ExprInfo::none();
                    }
                };
                if callee == "slice.load_u8" && elem_ty != Type::U8 {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &args[0].span,
                        format!("`slice.load_u8` expects `Slice<u8>`, got `Slice<{}>`", elem_ty.display()),
                        None,
                        None,
                        "use `slice.load_i64` for `Slice<i64>` or pass a `Slice<u8>`".to_string(),
                    );
                } else if callee == "slice.load_i64" && elem_ty != Type::I64 {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &args[0].span,
                        format!("`slice.load_i64` expects `Slice<i64>`, got `Slice<{}>`", elem_ty.display()),
                        None,
                        None,
                        "use `slice.load_u8` for `Slice<u8>` or pass a `Slice<i64>`".to_string(),
                    );
                }
                if let (Some(ref slen), Some(ref idx)) = (&arg_infos[0].slice_len, &arg_lins[1]) {
                    let goal = Formula::And(vec![
                        Formula::ge(idx.clone(), LinExpr::constant(0)),
                        Formula::lt(idx.clone(), slen.clone()),
                    ]);
                    if self.check_obligation(
                        f,
                        st,
                        &goal,
                        "E_SLICE_BOUNDS",
                        &format!("`{}({}, {})` out of bounds (must prove `0 <= idx && idx < {}.len`)", callee, args[0].to_source(), args[1].to_source(), args[0].to_source()),
                        Some(format!("0 <= {1} && {1} < {0}.len", args[0].to_source(), args[1].to_source())),
                        span,
                        &format!("guard `if {1} >= 0 && {1} < {0}.len` or iterate with `for {1} in 0..{0}.len`", args[0].to_source(), args[1].to_source()),
                    ) {
                        st.eliminated_bounds_checks += 1;
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SLICE_BOUNDS",
                        span,
                        format!("non-linear slice index `{}` in `{}` cannot be proven in [0, {}.len)", args[1].to_source(), callee, args[0].to_source()),
                        Some(format!("0 <= {1} && {1} < {0}.len", args[0].to_source(), args[1].to_source())),
                        None,
                        format!("guard index with `0 <= idx && idx < {}.len`", args[0].to_source()),
                    );
                }
                let r = st.fresh("slice_load");
                let ret_ty = match callee {
                    "slice.load_u8" => Type::U8,
                    "slice.load_i64" => Type::I64,
                    _ => elem_ty,
                };
                self.assume_range_for_type(st, &ret_ty, &r);
                ExprInfo::with_lin(LinExpr::var(r), ret_ty)
            }
            "slice.store_u8" | "slice.store_i64" | "slice.set" => {
                // Requires `eff { mem }` (NOT `raw_mem`!) and mutable (non-view) slice!
                self.require_effect(f, "mem", callee, span);
                if args.len() != 3 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        span,
                        format!("`{}` expects 3 args (s, idx, val), got {}", callee, args.len()),
                        None,
                        None,
                        format!("call `{}(s, idx, val)`", callee),
                    );
                    return ExprInfo::none();
                }
                if arg_infos[0].is_freed_slice {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        span,
                        format!(
                            "use-after-free: slice `{}` written via `{}` derives from a freed buffer",
                            args[0].to_source(),
                            callee
                        ),
                        Some(format!("backing buffer of `{}` live", args[0].to_source())),
                        None,
                        format!("write to `{}` before calling `mem.free` on its backing buffer", args[0].to_source()),
                    );
                }
                if arg_infos[0].is_view {
                    self.emit_fn_diag(
                        f,
                        "E_VIEW_MUTATE",
                        span,
                        format!("cannot mutate read-only `view` slice `{}` via `{}`", args[0].to_source(), callee),
                        Some(format!("view {}", args[0].to_source())),
                        None,
                        format!("remove `view` from `{}` to allow slice writes", args[0].to_source()),
                    );
                }
                let elem_ty = match &arg_infos[0].ty {
                    Some(Type::Slice(et)) => (**et).clone(),
                    _ => {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[0].span,
                            format!("`{}` first argument `{}` must be a `Slice<T>`", callee, args[0].to_source()),
                            None,
                            None,
                            format!("pass a mutable `Slice<T>` to `{}`", callee),
                        );
                        return ExprInfo::none();
                    }
                };
                if callee == "slice.store_u8" && elem_ty != Type::U8 {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &args[0].span,
                        format!("`slice.store_u8` expects `Slice<u8>`, got `Slice<{}>`", elem_ty.display()),
                        None,
                        None,
                        "use `slice.store_i64` for `Slice<i64>` or pass a `Slice<u8>`".to_string(),
                    );
                } else if callee == "slice.store_i64" && elem_ty != Type::I64 {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &args[0].span,
                        format!("`slice.store_i64` expects `Slice<i64>`, got `Slice<{}>`", elem_ty.display()),
                        None,
                        None,
                        "use `slice.store_u8` for `Slice<u8>` or pass a `Slice<i64>`".to_string(),
                    );
                }
                if let (Some(ref slen), Some(ref idx)) = (&arg_infos[0].slice_len, &arg_lins[1]) {
                    let goal = Formula::And(vec![
                        Formula::ge(idx.clone(), LinExpr::constant(0)),
                        Formula::lt(idx.clone(), slen.clone()),
                    ]);
                    if self.check_obligation(
                        f,
                        st,
                        &goal,
                        "E_SLICE_BOUNDS",
                        &format!("`{}({}, {}, ...)` out of bounds (must prove `0 <= idx && idx < {}.len`)", callee, args[0].to_source(), args[1].to_source(), args[0].to_source()),
                        Some(format!("0 <= {1} && {1} < {0}.len", args[0].to_source(), args[1].to_source())),
                        span,
                        &format!("guard `if {1} >= 0 && {1} < {0}.len` or iterate with `for {1} in 0..{0}.len`", args[0].to_source(), args[1].to_source()),
                    ) {
                        st.eliminated_bounds_checks += 1;
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SLICE_BOUNDS",
                        span,
                        format!("non-linear slice write index `{}` in `{}` cannot be proven in [0, {}.len)", args[1].to_source(), callee, args[0].to_source()),
                        Some(format!("0 <= {1} && {1} < {0}.len", args[0].to_source(), args[1].to_source())),
                        None,
                        format!("guard index with `0 <= idx && idx < {}.len`", args[0].to_source()),
                    );
                }
                if callee == "slice.store_u8" || (callee == "slice.set" && elem_ty == Type::U8) {
                    self.check_u8_narrowing(f, st, &arg_infos[2], &args[2], &args[2].span);
                }
                ExprInfo::with_lin(LinExpr::constant(0), Type::Unit)
            }
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_FN",
                    span,
                    format!("unknown slice intrinsic `{}`", callee),
                    None,
                    None,
                    "use `slice.len`, `slice.from_buf`, `slice.from_array`, `slice.from_str`, `slice.sub`, `slice.load_u8`, `slice.load_i64`, `slice.store_u8`, or `slice.store_i64`".to_string(),
                );
                ExprInfo::none()
            }
        }
    }

    fn require_effect(&mut self, f: &FnDecl, eff: &str, callee: &str, span: &Span) {
        let declared = f.effects.iter().any(|e| e == eff || (eff == "io" && e == "io.out"));
        if !declared {
            self.emit_fn_diag(
                f,
                "E_EFFECT_DENIED",
                span,
                format!(
                    "undeclared capability effect: '{}' requires `eff {{ {} }}`, but '{}' only declares `eff {{ {} }}`",
                    callee, eff, f.name, f.effects.join(", ")
                ),
                Some(format!("eff {{ {} }}", eff)),
                None,
                format!("add `eff {{ {} }}` to `{}` signature or keep function pure", eff, f.name),
            );
            // Also check crate capability budget if undeclared effect would exceed crate policy
            self.check_crate_cap_budget(f, eff, Some(callee), span);
        }
    }

    fn check_obligation(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        goal: &Formula,
        code: &'static str,
        msg: &str,
        violated: Option<String>,
        span: &Span,
        hint: &str,
    ) -> bool {
        match prove_implication(&st.path_conds, goal) {
            Ok(()) => {
                st.proven_obligations += 1;
                true
            }
            Err(ProveErr::Counterexample(raw_model)) => {
                let mut clean_ce = BTreeMap::new();
                for p in &f.params {
                    if let Some(&v) = raw_model.get(&p.name) {
                        clean_ce.insert(p.name.clone(), v);
                    }
                    let plen = format!("{}.len", p.name);
                    if let Some(&v) = raw_model.get(&plen) {
                        clean_ce.insert(plen, v);
                    }
                }
                for (src_name, ssa_name) in &st.ssa_map {
                    if let Some(&v) = raw_model.get(ssa_name) {
                        clean_ce.insert(src_name.clone(), v);
                    }
                }
                if clean_ce.is_empty() {
                    clean_ce = raw_model;
                }
                self.emit_fn_diag(
                    f,
                    code,
                    span,
                    msg.to_string(),
                    violated,
                    Some(clean_ce),
                    hint.to_string(),
                );
                false
            }
            Err(ProveErr::Unknown(reason)) => {
                self.emit_fn_diag(
                    f,
                    "E_PROOF_UNKNOWN",
                    span,
                    format!("{} (solver returned Unknown: {})", msg, reason),
                    violated,
                    None,
                    "simplify constraint or split into smaller verified helper functions".to_string(),
                );
                false
            }
        }
    }

    fn expr_to_lin(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        match &e.kind {
            ExprKind::Int(n) => Some(LinExpr::constant(*n as i128)),
            ExprKind::Bool(b) => Some(LinExpr::constant(if *b { 1 } else { 0 })),
            ExprKind::EnumVariant { enum_name, variant, .. } => {
                let tag = self.enums.get(enum_name)?.get(variant)?.discriminant;
                Some(LinExpr::constant(tag as i128))
            }
            ExprKind::FieldAccess(_, _) => {
                if let Some(key) = field_path(e) {
                    if let Some(s) = subst.get(&key) {
                        return Some(s.clone());
                    }
                    return Some(LinExpr::var(st.current_ssa(&key)));
                }
                None
            }
            ExprKind::Call { callee, args } => {
                if callee == "slice.len" && args.len() == 1 {
                    if let Some(path) = field_path(&args[0]) {
                        let key = format!("{}.len", path);
                        if let Some(s) = subst.get(&key) {
                            return Some(s.clone());
                        }
                        return Some(LinExpr::var(st.current_ssa(&key)));
                    }
                    if let ExprKind::Str(s) = &args[0].kind {
                        return Some(LinExpr::constant(s.len() as i128));
                    }
                } else if callee == "str.len" && args.len() == 1 {
                    if let ExprKind::Str(s) = &args[0].kind {
                        return Some(LinExpr::constant(s.len() as i128));
                    }
                }
                None
            }
            ExprKind::Var(name) => {
                if let Some(s) = subst.get(name) {
                    Some(s.clone())
                } else if st.var_types.contains_key(name) || st.ssa_map.contains_key(name) {
                    Some(LinExpr::var(st.current_ssa(name)))
                } else if let Some(&cval) = self.const_env.get(name) {
                    match cval {
                        ConstVal::Int(v) => Some(LinExpr::constant(v as i128)),
                        ConstVal::Bool(b) => Some(LinExpr::constant(if b { 1 } else { 0 })),
                    }
                } else {
                    Some(LinExpr::var(st.current_ssa(name)))
                }
            }
            ExprKind::UnOp(UnOp::Neg, inner) => self.expr_to_lin(inner, st, subst)?.checked_scale(-1),
            ExprKind::BinOp(BinOp::Add, l, r) => {
                self.expr_to_lin(l, st, subst)?.checked_add(&self.expr_to_lin(r, st, subst)?)
            }
            ExprKind::BinOp(BinOp::Sub, l, r) => {
                self.expr_to_lin(l, st, subst)?.checked_sub(&self.expr_to_lin(r, st, subst)?)
            }
            ExprKind::BinOp(BinOp::Mul, l, r) => {
                let a = self.expr_to_lin(l, st, subst)?;
                let b = self.expr_to_lin(r, st, subst)?;
                if let Some(c) = a.as_const() {
                    b.checked_scale(c)
                } else if let Some(c) = b.as_const() {
                    a.checked_scale(c)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn expr_to_formula(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        match &e.kind {
            ExprKind::Bool(true) => Some(Formula::True),
            ExprKind::Bool(false) => Some(Formula::False),
            ExprKind::Var(name) => {
                if !subst.contains_key(name) && !st.var_types.contains_key(name) {
                    if let Some(ConstVal::Bool(b)) = self.const_env.get(name) {
                        return Some(if *b { Formula::True } else { Formula::False });
                    }
                }
                None
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                Some(Formula::not(self.expr_to_formula(inner, st, subst)?))
            }
            ExprKind::BinOp(BinOp::And, l, r) => Some(Formula::And(vec![
                self.expr_to_formula(l, st, subst)?,
                self.expr_to_formula(r, st, subst)?,
            ])),
            ExprKind::BinOp(BinOp::Or, l, r) => Some(Formula::Or(vec![
                self.expr_to_formula(l, st, subst)?,
                self.expr_to_formula(r, st, subst)?,
            ])),
            ExprKind::BinOp(op, l, r) => {
                let a = self.expr_to_lin(l, st, subst)?;
                let b = self.expr_to_lin(r, st, subst)?;
                match op {
                    BinOp::Eq => Some(Formula::eq(a, b)),
                    BinOp::Ne => Some(Formula::ne(a, b)),
                    BinOp::Lt => Some(Formula::lt(a, b)),
                    BinOp::Le => Some(Formula::le(a, b)),
                    BinOp::Gt => Some(Formula::gt(a, b)),
                    BinOp::Ge => Some(Formula::ge(a, b)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn extract_then_conjuncts(&self, e: &Expr, st: &VerifyState, out: &mut Vec<Formula>) {
        if let ExprKind::BinOp(BinOp::And, l, r) = &e.kind {
            self.extract_then_conjuncts(l, st, out);
            self.extract_then_conjuncts(r, st, out);
        } else if let Some(f) = self.expr_to_formula(e, st, &HashMap::new()) {
            out.push(f);
        }
    }

    fn collect_struct_field_keys(&self, prefix: &str, sname: &str, out: &mut BTreeSet<String>, depth: usize) {
        if depth > 16 {
            return;
        }
        if let Some(fields) = self.structs.get(sname) {
            for (fname, fty, _) in fields {
                let key = format!("{}.{}", prefix, fname);
                out.insert(key.clone());
                match fty {
                    Type::Struct(sub) => self.collect_struct_field_keys(&key, sub, out, depth + 1),
                    Type::Slice(_) => {
                        out.insert(format!("{}.len", key));
                    }
                    _ => {}
                }
            }
        }
    }

    fn collect_assigned_vars_deep(&self, f: &FnDecl, stmts: &[Stmt], out: &mut BTreeSet<String>) {
        for s in stmts {
            match &s.kind {
                StmtKind::Let { value, .. } => {
                    self.collect_expr_mutated_structs(f, value, out);
                }
                StmtKind::LetMatch { scrutinee, arms, .. } => {
                    self.collect_expr_mutated_structs(f, scrutinee, out);
                    for a in arms {
                        self.collect_assigned_vars_deep(f, &a.body, out);
                    }
                }
                StmtKind::Assign { name, value } => {
                    out.insert(name.clone());
                    self.collect_expr_mutated_structs(f, value, out);
                }
                StmtKind::FieldAssign { target, fields, value } => {
                    let key = if fields.is_empty() {
                        target.clone()
                    } else {
                        format!("{}.{}", target, fields.join("."))
                    };
                    out.insert(key);
                    self.collect_expr_mutated_structs(f, value, out);
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.collect_expr_mutated_structs(f, index, out);
                    self.collect_expr_mutated_structs(f, value, out);
                }
                StmtKind::If { cond, then_body, else_body } => {
                    self.collect_expr_mutated_structs(f, cond, out);
                    self.collect_assigned_vars_deep(f, then_body, out);
                    self.collect_assigned_vars_deep(f, else_body, out);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.collect_expr_mutated_structs(f, scrutinee, out);
                    for a in arms {
                        self.collect_assigned_vars_deep(f, &a.body, out);
                    }
                }
                StmtKind::While { cond, body, .. } => {
                    self.collect_expr_mutated_structs(f, cond, out);
                    self.collect_assigned_vars_deep(f, body, out);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.collect_expr_mutated_structs(f, e, out);
                }
                _ => {}
            }
        }
    }

    fn collect_expr_mutated_structs(&self, f: &FnDecl, e: &Expr, out: &mut BTreeSet<String>) {
        match &e.kind {
            ExprKind::BinOp(_, l, r) => {
                self.collect_expr_mutated_structs(f, l, out);
                self.collect_expr_mutated_structs(f, r, out);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.collect_expr_mutated_structs(f, x, out);
            }
            ExprKind::Index(a, i) => {
                self.collect_expr_mutated_structs(f, a, out);
                self.collect_expr_mutated_structs(f, i, out);
            }
            ExprKind::ArrayLit(es) => {
                for el in es {
                    self.collect_expr_mutated_structs(f, el, out);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, fe) in fields {
                    self.collect_expr_mutated_structs(f, fe, out);
                }
            }
            ExprKind::Call { callee, args } => {
                for a in args {
                    self.collect_expr_mutated_structs(f, a, out);
                }
                if let Some(sig) = self.resolve_callee_sig(f, callee) {
                    for (param, arg) in sig.params.iter().zip(args.iter()) {
                        if let Type::Struct(sname) = &param.ty {
                            if param.ownership != Ownership::View {
                                if let Some(arg_path) = field_path(arg) {
                                    self.collect_struct_field_keys(&arg_path, sname, out, 0);
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => {
                self.collect_expr_mutated_structs(f, p, out);
            }
            _ => {}
        }
    }

    /// Pre-scans a `while` loop body before single-pass verification to propagate:
    /// 1. 2nd-iteration `view`/`.rodata` slice/struct/enum taint into outer variables (`body_st`),
    /// 2. loop-local freed buffer slices that escape into outer variables/fields (`body_st.freed_slices`).
    fn prescan_while_body_taint(
        &self,
        f: &FnDecl,
        body: &[Stmt],
        outer_st: &VerifyState,
        freed_in_loop: &BTreeSet<String>,
        body_st: &mut VerifyState,
    ) {
        // Pass 1: RO / `view` taint fixed-point over `body`
        let mut ro_vars: BTreeSet<String> = BTreeSet::new();
        let mut ro_struct_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (k, own) in &outer_st.var_ownership {
            if *own == Ownership::View {
                ro_vars.insert(k.clone());
            }
        }
        for v in &outer_st.ro_enum_vars {
            ro_vars.insert(v.clone());
        }
        for vf in &outer_st.view_fields {
            if let Some((root, rel)) = vf.split_once('.') {
                ro_struct_fields
                    .entry(root.to_string())
                    .or_default()
                    .insert(rel.to_string());
            }
        }
        let ctx = RoSummaryCtx {
            caller_crate: &f.crate_name,
            structs: &self.structs,
            enums: &self.enums,
            name_to_key: &self.fn_name_to_key,
            fn_returns_ro_slice: &self.fn_returns_ro_slice,
            fn_returns_ro_struct_fields: &self.fn_returns_ro_struct_fields,
            fn_returns_ro_enum: &self.fn_returns_ro_enum,
            fn_writes_ro_to_param_fields: &self.fn_writes_ro_to_param_fields,
        };
        let mut dummy_s = false;
        let mut dummy_f = BTreeSet::new();
        let mut dummy_e = false;
        loop {
            let prev_v = ro_vars.len();
            let prev_sf: usize = ro_struct_fields.values().map(|s| s.len()).sum();
            ctx.scan_stmts(
                body,
                &Type::Unit,
                &mut ro_vars,
                &mut ro_struct_fields,
                &mut dummy_s,
                &mut dummy_f,
                &mut dummy_e,
            );
            let cur_sf: usize = ro_struct_fields.values().map(|s| s.len()).sum();
            if ro_vars.len() == prev_v && cur_sf == prev_sf {
                break;
            }
        }
        for v in &ro_vars {
            if let Some(vty) = outer_st.var_types.get(v) {
                match vty {
                    Type::Slice(_) | Type::Struct(_) => {
                        body_st.var_ownership.insert(v.clone(), Ownership::View);
                    }
                    Type::Enum(_) => {
                        body_st.ro_enum_vars.insert(v.clone());
                    }
                    _ => {}
                }
            }
        }
        for (root, rels) in &ro_struct_fields {
            if outer_st.var_types.contains_key(root) {
                for rel in rels {
                    body_st.view_fields.insert(format!("{}.{}", root, rel));
                }
            }
        }

        // Pass 2: Loop-local UAF escape (slice derived from any `freed_in_loop` buffer escaping to an outer var/field)
        if !freed_in_loop.is_empty() {
            let mut origins: BTreeMap<String, BTreeSet<String>> = outer_st.slice_buf_origin.clone();
            let mut tainted: BTreeSet<String> = outer_st.freed_slices.clone();
            for (k, origs) in &origins {
                if origs.iter().any(|b| freed_in_loop.contains(b)) {
                    tainted.insert(k.clone());
                }
            }
            loop {
                let prev_t = tainted.len();
                let prev_o: usize = origins.values().map(|s| s.len()).sum();
                scan_stmts_loop_uaf_escape(body, freed_in_loop, &mut origins, &mut tainted);
                let cur_o: usize = origins.values().map(|s| s.len()).sum();
                if tainted.len() == prev_t && cur_o == prev_o {
                    break;
                }
            }
            for tk in &tainted {
                let root = tk.split('.').next().unwrap_or(tk);
                if outer_st.var_types.contains_key(root) {
                    body_st.freed_slices.insert(tk.clone());
                }
            }
        }
    }

    fn collect_freed_bufs_deep(&self, f: &FnDecl, stmts: &[Stmt], out: &mut BTreeSet<String>) {
        for s in stmts {
            match &s.kind {
                StmtKind::Let { value, .. } => {
                    self.collect_expr_freed_bufs(f, value, out);
                }
                StmtKind::LetMatch { scrutinee, arms, .. } => {
                    self.collect_expr_freed_bufs(f, scrutinee, out);
                    for a in arms {
                        self.collect_freed_bufs_deep(f, &a.body, out);
                    }
                }
                StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                    self.collect_expr_freed_bufs(f, value, out);
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.collect_expr_freed_bufs(f, index, out);
                    self.collect_expr_freed_bufs(f, value, out);
                }
                StmtKind::If { cond, then_body, else_body } => {
                    self.collect_expr_freed_bufs(f, cond, out);
                    self.collect_freed_bufs_deep(f, then_body, out);
                    self.collect_freed_bufs_deep(f, else_body, out);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.collect_expr_freed_bufs(f, scrutinee, out);
                    for a in arms {
                        self.collect_freed_bufs_deep(f, &a.body, out);
                    }
                }
                StmtKind::While { cond, body, .. } => {
                    self.collect_expr_freed_bufs(f, cond, out);
                    self.collect_freed_bufs_deep(f, body, out);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.collect_expr_freed_bufs(f, e, out);
                }
                _ => {}
            }
        }
    }

    fn collect_expr_freed_bufs(&self, f: &FnDecl, e: &Expr, out: &mut BTreeSet<String>) {
        match &e.kind {
            ExprKind::BinOp(_, l, r) => {
                self.collect_expr_freed_bufs(f, l, out);
                self.collect_expr_freed_bufs(f, r, out);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.collect_expr_freed_bufs(f, x, out);
            }
            ExprKind::Index(a, i) => {
                self.collect_expr_freed_bufs(f, a, out);
                self.collect_expr_freed_bufs(f, i, out);
            }
            ExprKind::ArrayLit(es) => {
                for el in es {
                    self.collect_expr_freed_bufs(f, el, out);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, fe) in fields {
                    self.collect_expr_freed_bufs(f, fe, out);
                }
            }
            ExprKind::Call { callee, args } => {
                for a in args {
                    self.collect_expr_freed_bufs(f, a, out);
                }
                if callee == "mem.free" {
                    if let Some(Expr { kind: ExprKind::Var(bname), .. }) = args.first() {
                        out.insert(bname.clone());
                    }
                } else if let Some(sig) = self.resolve_callee_sig(f, callee) {
                    let ckey = fn_canonical_key(sig);
                    if let Some(freed_idxs) = self.fn_frees_params.get(&ckey) {
                        for &idx in freed_idxs {
                            if let Some(Expr { kind: ExprKind::Var(bname), .. }) = args.get(idx) {
                                out.insert(bname.clone());
                            }
                        }
                    }
                }
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => {
                self.collect_expr_freed_bufs(f, p, out);
            }
            _ => {}
        }
    }
}

fn paths_overlap(a: &str, b: &str) -> bool {
    a == b
        || (a.len() < b.len() && b.as_bytes().get(a.len()) == Some(&b'.') && b.starts_with(a))
        || (b.len() < a.len() && a.as_bytes().get(b.len()) == Some(&b'.') && a.starts_with(b))
}

fn collect_all_struct_slice_fields(
    sname: &str,
    prefix: &str,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    out: &mut BTreeSet<String>,
    depth: usize,
) {
    if depth > 16 {
        return;
    }
    if let Some(fields) = structs.get(sname) {
        for (fname, fty, _) in fields {
            let rel = if prefix.is_empty() {
                fname.clone()
            } else {
                format!("{}.{}", prefix, fname)
            };
            match fty {
                Type::Slice(_) | Type::Enum(_) => {
                    out.insert(rel);
                }
                Type::Struct(sub) => {
                    collect_all_struct_slice_fields(sub, &rel, structs, out, depth + 1);
                }
                _ => {}
            }
        }
    }
}

fn enum_may_contain_slice(
    ename: &str,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enums: &HashMap<String, HashMap<String, EnumVariantDecl>>,
    depth: usize,
) -> bool {
    if depth > 16 {
        return true;
    }
    if let Some(vmap) = enums.get(ename) {
        for vdecl in vmap.values() {
            if let Some(ref pty) = vdecl.payload {
                match pty {
                    Type::Slice(_) => return true,
                    Type::Struct(sname) => {
                        let mut sf = BTreeSet::new();
                        collect_all_struct_slice_fields(sname, "", structs, &mut sf, 0);
                        if !sf.is_empty() {
                            return true;
                        }
                    }
                    Type::Enum(sub) => {
                        if enum_may_contain_slice(sub, structs, enums, depth + 1) {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

fn resolve_summary_callee_key(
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

fn expr_contains_ro_slice_source(
    e: &Expr,
    caller_crate: &str,
    name_to_key: &BTreeMap<String, String>,
    fn_returns_ro_slice: &BTreeMap<String, bool>,
) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if callee == "slice.from_str" {
                return true;
            }
            if let Some(ckey) = resolve_summary_callee_key(caller_crate, callee, name_to_key) {
                if fn_returns_ro_slice.get(&ckey) == Some(&true) {
                    return true;
                }
            }
            args.iter()
                .any(|a| expr_contains_ro_slice_source(a, caller_crate, name_to_key, fn_returns_ro_slice))
        }
        ExprKind::BinOp(_, l, r) => {
            expr_contains_ro_slice_source(l, caller_crate, name_to_key, fn_returns_ro_slice)
                || expr_contains_ro_slice_source(r, caller_crate, name_to_key, fn_returns_ro_slice)
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            expr_contains_ro_slice_source(x, caller_crate, name_to_key, fn_returns_ro_slice)
        }
        ExprKind::Index(a, i) => {
            expr_contains_ro_slice_source(a, caller_crate, name_to_key, fn_returns_ro_slice)
                || expr_contains_ro_slice_source(i, caller_crate, name_to_key, fn_returns_ro_slice)
        }
        ExprKind::ArrayLit(xs) => xs
            .iter()
            .any(|x| expr_contains_ro_slice_source(x, caller_crate, name_to_key, fn_returns_ro_slice)),
        ExprKind::StructLit { fields, .. } => fields
            .iter()
            .any(|(_, v)| expr_contains_ro_slice_source(v, caller_crate, name_to_key, fn_returns_ro_slice)),
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            expr_contains_ro_slice_source(p, caller_crate, name_to_key, fn_returns_ro_slice)
        }
        _ => false,
    }
}

fn stmts_contain_ro_slice_source(
    stmts: &[Stmt],
    caller_crate: &str,
    name_to_key: &BTreeMap<String, String>,
    fn_returns_ro_slice: &BTreeMap<String, bool>,
) -> bool {
    for s in stmts {
        let hit = match &s.kind {
            StmtKind::Let { value, .. } => {
                expr_contains_ro_slice_source(value, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::LetMatch { scrutinee, arms, .. } => {
                expr_contains_ro_slice_source(scrutinee, caller_crate, name_to_key, fn_returns_ro_slice)
                    || arms.iter().any(|a| {
                        stmts_contain_ro_slice_source(&a.body, caller_crate, name_to_key, fn_returns_ro_slice)
                    })
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                expr_contains_ro_slice_source(value, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::IndexAssign { index, value, .. } => {
                expr_contains_ro_slice_source(index, caller_crate, name_to_key, fn_returns_ro_slice)
                    || expr_contains_ro_slice_source(value, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::If { cond, then_body, else_body } => {
                expr_contains_ro_slice_source(cond, caller_crate, name_to_key, fn_returns_ro_slice)
                    || stmts_contain_ro_slice_source(then_body, caller_crate, name_to_key, fn_returns_ro_slice)
                    || stmts_contain_ro_slice_source(else_body, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::Match { scrutinee, arms } => {
                expr_contains_ro_slice_source(scrutinee, caller_crate, name_to_key, fn_returns_ro_slice)
                    || arms.iter().any(|a| {
                        stmts_contain_ro_slice_source(&a.body, caller_crate, name_to_key, fn_returns_ro_slice)
                    })
            }
            StmtKind::While { cond, body, .. } => {
                expr_contains_ro_slice_source(cond, caller_crate, name_to_key, fn_returns_ro_slice)
                    || stmts_contain_ro_slice_source(body, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                expr_contains_ro_slice_source(e, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            _ => false,
        };
        if hit {
            return true;
        }
    }
    false
}

fn expr_loop_uaf_origins(
    e: &Expr,
    freed_in_loop: &BTreeSet<String>,
    origins: &BTreeMap<String, BTreeSet<String>>,
    tainted: &BTreeSet<String>,
) -> (BTreeSet<String>, bool) {
    match &e.kind {
        ExprKind::Var(v) => {
            let mut orig = origins.get(v).cloned().unwrap_or_default();
            let mut t = tainted.contains(v);
            let dot = format!("{}.", v);
            for (k, o) in origins {
                if k.starts_with(&dot) {
                    orig.extend(o.iter().cloned());
                }
            }
            for k in tainted {
                if k.starts_with(&dot) {
                    t = true;
                }
            }
            if orig.iter().any(|b| freed_in_loop.contains(b)) {
                t = true;
            }
            (orig, t)
        }
        ExprKind::FieldAccess(_, _) => {
            if let Some(full) = field_path(e) {
                let orig = origins.get(&full).cloned().unwrap_or_default();
                let t = tainted.contains(&full) || orig.iter().any(|b| freed_in_loop.contains(b));
                return (orig, t);
            }
            (BTreeSet::new(), false)
        }
        ExprKind::Call { callee, args } => match callee.as_str() {
            "slice.from_buf" => {
                if let Some(Expr { kind: ExprKind::Var(b), .. }) = args.first() {
                    let mut orig = BTreeSet::new();
                    orig.insert(b.clone());
                    let t = freed_in_loop.contains(b);
                    return (orig, t);
                }
                (BTreeSet::new(), false)
            }
            "slice.sub" | "slice.subslice" => {
                if let Some(a0) = args.first() {
                    return expr_loop_uaf_origins(a0, freed_in_loop, origins, tainted);
                }
                (BTreeSet::new(), false)
            }
            _ => (BTreeSet::new(), false),
        },
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            expr_loop_uaf_origins(p, freed_in_loop, origins, tainted)
        }
        ExprKind::StructLit { fields, .. } => {
            let mut orig = BTreeSet::new();
            let mut t = false;
            for (_, v) in fields {
                let (fo, ft) = expr_loop_uaf_origins(v, freed_in_loop, origins, tainted);
                orig.extend(fo);
                t |= ft;
            }
            (orig, t)
        }
        _ => (BTreeSet::new(), false),
    }
}

fn scan_stmts_loop_uaf_escape(
    stmts: &[Stmt],
    freed_in_loop: &BTreeSet<String>,
    origins: &mut BTreeMap<String, BTreeSet<String>>,
    tainted: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value } => {
                let (orig, t) = expr_loop_uaf_origins(value, freed_in_loop, origins, tainted);
                if !orig.is_empty() {
                    origins.entry(name.clone()).or_default().extend(orig);
                }
                if t {
                    tainted.insert(name.clone());
                }
            }
            StmtKind::FieldAssign { target, fields, value } => {
                let full = if fields.is_empty() {
                    target.clone()
                } else {
                    format!("{}.{}", target, fields.join("."))
                };
                let (orig, t) = expr_loop_uaf_origins(value, freed_in_loop, origins, tainted);
                if !orig.is_empty() {
                    origins.entry(full.clone()).or_default().extend(orig);
                }
                if t {
                    tainted.insert(full);
                }
            }
            StmtKind::LetMatch { name, scrutinee, arms, .. } => {
                let (so, st_t) = expr_loop_uaf_origins(scrutinee, freed_in_loop, origins, tainted);
                for a in arms {
                    if let Some(ref bname) = a.binding {
                        if !so.is_empty() {
                            origins.entry(bname.clone()).or_default().extend(so.iter().cloned());
                        }
                        if st_t {
                            tainted.insert(bname.clone());
                        }
                    }
                    scan_stmts_loop_uaf_escape(&a.body, freed_in_loop, origins, tainted);
                    if let Some(Stmt { kind: StmtKind::Expr(val_e), .. }) = a.body.last() {
                        let (vo, vt) = expr_loop_uaf_origins(val_e, freed_in_loop, origins, tainted);
                        if !vo.is_empty() {
                            origins.entry(name.clone()).or_default().extend(vo);
                        }
                        if vt {
                            tainted.insert(name.clone());
                        }
                    }
                }
            }
            StmtKind::If { then_body, else_body, .. } => {
                scan_stmts_loop_uaf_escape(then_body, freed_in_loop, origins, tainted);
                scan_stmts_loop_uaf_escape(else_body, freed_in_loop, origins, tainted);
            }
            StmtKind::Match { scrutinee, arms } => {
                let (so, st_t) = expr_loop_uaf_origins(scrutinee, freed_in_loop, origins, tainted);
                for a in arms {
                    if let Some(ref bname) = a.binding {
                        if !so.is_empty() {
                            origins.entry(bname.clone()).or_default().extend(so.iter().cloned());
                        }
                        if st_t {
                            tainted.insert(bname.clone());
                        }
                    }
                    scan_stmts_loop_uaf_escape(&a.body, freed_in_loop, origins, tainted);
                }
            }
            StmtKind::While { body, .. } => {
                scan_stmts_loop_uaf_escape(body, freed_in_loop, origins, tainted);
            }
            _ => {}
        }
    }
}

struct RoSummaryCtx<'a> {
    caller_crate: &'a str,
    structs: &'a HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enums: &'a HashMap<String, HashMap<String, EnumVariantDecl>>,
    name_to_key: &'a BTreeMap<String, String>,
    fn_returns_ro_slice: &'a BTreeMap<String, bool>,
    fn_returns_ro_struct_fields: &'a BTreeMap<String, BTreeSet<String>>,
    fn_returns_ro_enum: &'a BTreeMap<String, bool>,
    fn_writes_ro_to_param_fields: &'a BTreeMap<String, BTreeMap<usize, BTreeSet<String>>>,
}

impl<'a> RoSummaryCtx<'a> {
    fn scan_expr_call_ro_writes(
        &self,
        e: &Expr,
        ro_struct_fields: &mut BTreeMap<String, BTreeSet<String>>,
    ) {
        match &e.kind {
            ExprKind::Call { callee, args } => {
                for a in args {
                    self.scan_expr_call_ro_writes(a, ro_struct_fields);
                }
                if let Some(ckey) = resolve_summary_callee_key(self.caller_crate, callee, self.name_to_key) {
                    if let Some(param_map) = self.fn_writes_ro_to_param_fields.get(&ckey) {
                        for (&pidx, rels) in param_map {
                            if let Some(arg) = args.get(pidx) {
                                if let (Some(root), Some(full)) = (field_root(arg), field_path(arg)) {
                                    let prefix = full.strip_prefix(&format!("{}.", root)).unwrap_or("");
                                    let entry = ro_struct_fields.entry(root.to_string()).or_default();
                                    for rel in rels {
                                        if prefix.is_empty() {
                                            entry.insert(rel.clone());
                                        } else {
                                            entry.insert(format!("{}.{}", prefix, rel));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::BinOp(_, l, r) => {
                self.scan_expr_call_ro_writes(l, ro_struct_fields);
                self.scan_expr_call_ro_writes(r, ro_struct_fields);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.scan_expr_call_ro_writes(x, ro_struct_fields);
            }
            ExprKind::Index(a, i) => {
                self.scan_expr_call_ro_writes(a, ro_struct_fields);
                self.scan_expr_call_ro_writes(i, ro_struct_fields);
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    self.scan_expr_call_ro_writes(x, ro_struct_fields);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    self.scan_expr_call_ro_writes(v, ro_struct_fields);
                }
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => {
                self.scan_expr_call_ro_writes(p, ro_struct_fields);
            }
            _ => {}
        }
    }

    fn expr_is_ro_slice(
        &self,
        e: &Expr,
        ro_vars: &BTreeSet<String>,
        ro_struct_fields: &BTreeMap<String, BTreeSet<String>>,
    ) -> bool {
        match &e.kind {
            ExprKind::Str(_) => true,
            ExprKind::Var(v) => ro_vars.contains(v),
            ExprKind::EnumVariant { payload: Some(p), .. } => {
                self.expr_is_ro_slice(p, ro_vars, ro_struct_fields)
                    || !self.expr_ro_struct_fields(p, ro_vars, ro_struct_fields).is_empty()
            }
            ExprKind::FieldAccess(_, _) => {
                if let Some(root) = field_root(e) {
                    if ro_vars.contains(root) {
                        return true;
                    }
                    if let Some(full) = field_path(e) {
                        if let Some(rest) = full.strip_prefix(&format!("{}.", root)) {
                            if ro_struct_fields
                                .get(root)
                                .map(|s| s.contains(rest))
                                .unwrap_or(false)
                            {
                                return true;
                            }
                        }
                    }
                }
                false
            }
            ExprKind::Call { callee, args } => match callee.as_str() {
                "slice.from_str" => true,
                "slice.sub" | "slice.subslice" | "slice.from_array" => args
                    .first()
                    .map(|a| self.expr_is_ro_slice(a, ro_vars, ro_struct_fields))
                    .unwrap_or(false),
                _ => {
                    if let Some(ckey) = resolve_summary_callee_key(self.caller_crate, callee, self.name_to_key) {
                        if self.fn_returns_ro_slice.get(&ckey) == Some(&true)
                            || self.fn_returns_ro_enum.get(&ckey) == Some(&true)
                        {
                            return true;
                        }
                    }
                    args.iter().any(|a| {
                        self.expr_is_ro_slice(a, ro_vars, ro_struct_fields)
                            || !self.expr_ro_struct_fields(a, ro_vars, ro_struct_fields).is_empty()
                    })
                }
            },
            _ => false,
        }
    }

    fn expr_ro_struct_fields(
        &self,
        e: &Expr,
        ro_vars: &BTreeSet<String>,
        ro_struct_fields: &BTreeMap<String, BTreeSet<String>>,
    ) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        match &e.kind {
            ExprKind::StructLit { name: sname, fields } => {
                let provided_map: HashMap<&str, &Expr> =
                    fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
                if let Some(decl_fields) = self.structs.get(sname) {
                    for (fname, fty, def_opt) in decl_fields {
                        if let Some(init_e) = provided_map.get(fname.as_str()).copied().or(def_opt.as_ref()) {
                            match fty {
                                Type::Slice(_) | Type::Enum(_) => {
                                    if self.expr_is_ro_slice(init_e, ro_vars, ro_struct_fields) {
                                        out.insert(fname.clone());
                                    }
                                }
                                Type::Struct(_) => {
                                    for sub in self.expr_ro_struct_fields(init_e, ro_vars, ro_struct_fields) {
                                        out.insert(format!("{}.{}", fname, sub));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            ExprKind::Var(v) => {
                if let Some(s) = ro_struct_fields.get(v) {
                    out.extend(s.iter().cloned());
                }
            }
            ExprKind::FieldAccess(_, _) => {
                if let (Some(root), Some(full)) = (field_root(e), field_path(e)) {
                    if let Some(prefix) = full.strip_prefix(&format!("{}.", root)) {
                        let dot = format!("{}.", prefix);
                        if let Some(s) = ro_struct_fields.get(root) {
                            for rel in s {
                                if let Some(stripped) = rel.strip_prefix(&dot) {
                                    out.insert(stripped.to_string());
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::Call { callee, .. } => {
                if let Some(ckey) = resolve_summary_callee_key(self.caller_crate, callee, self.name_to_key) {
                    if let Some(s) = self.fn_returns_ro_struct_fields.get(&ckey) {
                        out.extend(s.iter().cloned());
                    }
                }
            }
            _ => {}
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_stmts(
        &self,
        stmts: &[Stmt],
        ret_ty: &Type,
        ro_vars: &mut BTreeSet<String>,
        ro_struct_fields: &mut BTreeMap<String, BTreeSet<String>>,
        ret_ro_slice: &mut bool,
        ret_ro_fields: &mut BTreeSet<String>,
        ret_ro_enum: &mut bool,
    ) {
        for s in stmts {
            match &s.kind {
                StmtKind::Let { name, ownership, value, .. } => {
                    self.scan_expr_call_ro_writes(value, ro_struct_fields);
                    if *ownership == Ownership::View || self.expr_is_ro_slice(value, ro_vars, ro_struct_fields) {
                        ro_vars.insert(name.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    if !rf.is_empty() {
                        ro_struct_fields.entry(name.clone()).or_default().extend(rf);
                    }
                }
                StmtKind::LetMatch { name, ownership, scrutinee, arms, .. } => {
                    self.scan_expr_call_ro_writes(scrutinee, ro_struct_fields);
                    if *ownership == Ownership::View {
                        ro_vars.insert(name.clone());
                    }
                    let scr_ro = self.expr_is_ro_slice(scrutinee, ro_vars, ro_struct_fields);
                    for a in arms {
                        if scr_ro {
                            if let Some(ref bname) = a.binding {
                                ro_vars.insert(bname.clone());
                                if let Some(Expr {
                                    kind: ExprKind::EnumVariant { enum_name, variant, .. },
                                    ..
                                }) = &a.pattern
                                {
                                    if let Some(Type::Struct(sname)) = self
                                        .enums
                                        .get(enum_name)
                                        .and_then(|m| m.get(variant))
                                        .and_then(|v| v.payload.as_ref())
                                    {
                                        let mut sf = BTreeSet::new();
                                        collect_all_struct_slice_fields(sname, "", self.structs, &mut sf, 0);
                                        if !sf.is_empty() {
                                            ro_struct_fields.entry(bname.clone()).or_default().extend(sf);
                                        }
                                    }
                                }
                            }
                        }
                        self.scan_stmts(&a.body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                        if let Some(Stmt { kind: StmtKind::Expr(val_e), .. }) = a.body.last() {
                            if self.expr_is_ro_slice(val_e, ro_vars, ro_struct_fields) {
                                ro_vars.insert(name.clone());
                            }
                            let rf = self.expr_ro_struct_fields(val_e, ro_vars, ro_struct_fields);
                            if !rf.is_empty() {
                                ro_struct_fields.entry(name.clone()).or_default().extend(rf);
                            }
                        }
                    }
                }
                StmtKind::Assign { name, value } => {
                    self.scan_expr_call_ro_writes(value, ro_struct_fields);
                    if self.expr_is_ro_slice(value, ro_vars, ro_struct_fields) {
                        ro_vars.insert(name.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    if !rf.is_empty() {
                        ro_struct_fields.entry(name.clone()).or_default().extend(rf);
                    }
                }
                StmtKind::FieldAssign { target, fields, value } => {
                    self.scan_expr_call_ro_writes(value, ro_struct_fields);
                    let rel = fields.join(".");
                    if self.expr_is_ro_slice(value, ro_vars, ro_struct_fields) {
                        ro_struct_fields.entry(target.clone()).or_default().insert(rel.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    for sub in rf {
                        let path = if rel.is_empty() { sub } else { format!("{}.{}", rel, sub) };
                        ro_struct_fields.entry(target.clone()).or_default().insert(path);
                    }
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.scan_expr_call_ro_writes(index, ro_struct_fields);
                    self.scan_expr_call_ro_writes(value, ro_struct_fields);
                }
                StmtKind::If { cond, then_body, else_body } => {
                    self.scan_expr_call_ro_writes(cond, ro_struct_fields);
                    self.scan_stmts(then_body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                    self.scan_stmts(else_body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.scan_expr_call_ro_writes(scrutinee, ro_struct_fields);
                    let scr_ro = self.expr_is_ro_slice(scrutinee, ro_vars, ro_struct_fields);
                    for a in arms {
                        if scr_ro {
                            if let Some(ref bname) = a.binding {
                                ro_vars.insert(bname.clone());
                                if let Some(Expr {
                                    kind: ExprKind::EnumVariant { enum_name, variant, .. },
                                    ..
                                }) = &a.pattern
                                {
                                    if let Some(Type::Struct(sname)) = self
                                        .enums
                                        .get(enum_name)
                                        .and_then(|m| m.get(variant))
                                        .and_then(|v| v.payload.as_ref())
                                    {
                                        let mut sf = BTreeSet::new();
                                        collect_all_struct_slice_fields(sname, "", self.structs, &mut sf, 0);
                                        if !sf.is_empty() {
                                            ro_struct_fields.entry(bname.clone()).or_default().extend(sf);
                                        }
                                    }
                                }
                            }
                        }
                        self.scan_stmts(&a.body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                    }
                }
                StmtKind::While { cond, body, .. } => {
                    self.scan_expr_call_ro_writes(cond, ro_struct_fields);
                    self.scan_stmts(body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                }
                StmtKind::Return(expr) => {
                    self.scan_expr_call_ro_writes(expr, ro_struct_fields);
                    if matches!(ret_ty, Type::Slice(_))
                        && self.expr_is_ro_slice(expr, ro_vars, ro_struct_fields)
                    {
                        *ret_ro_slice = true;
                    }
                    if matches!(ret_ty, Type::Struct(_)) {
                        let rf = self.expr_ro_struct_fields(expr, ro_vars, ro_struct_fields);
                        ret_ro_fields.extend(rf);
                    }
                    if matches!(ret_ty, Type::Enum(_))
                        && self.expr_is_ro_slice(expr, ro_vars, ro_struct_fields)
                    {
                        *ret_ro_enum = true;
                    }
                }
                StmtKind::Expr(expr) => {
                    self.scan_expr_call_ro_writes(expr, ro_struct_fields);
                }
                _ => {}
            }
        }
    }
}

/// Conservative deterministic fixed-point computation of:
/// 1. `fn_returns_ro_slice`: functions returning `Slice<T>` that may return `.rodata` or a `view` slice
/// 2. `fn_returns_ro_struct_fields`: functions returning `Struct` whose fields may hold a `view`/`.rodata` slice
/// 3. `fn_returns_ro_enum`: functions returning `Enum` that may embed a `view`/`.rodata` slice payload
/// 4. `fn_writes_ro_to_param_fields`: functions that may write a `view`/`.rodata` slice into a mutable struct param's field
#[allow(clippy::type_complexity)]
fn compute_ro_return_summaries(
    program: &Program,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enums: &HashMap<String, HashMap<String, EnumVariantDecl>>,
) -> (
    BTreeMap<String, bool>,
    BTreeMap<String, BTreeSet<String>>,
    BTreeMap<String, bool>,
    BTreeMap<String, BTreeMap<usize, BTreeSet<String>>>,
) {
    let mut name_to_key: BTreeMap<String, String> = BTreeMap::new();
    for f in &program.functions {
        let key = fn_canonical_key(f);
        name_to_key.insert(key.clone(), key.clone());
        name_to_key.entry(f.name.clone()).or_insert(key);
    }

    let mut fn_returns_ro_slice: BTreeMap<String, bool> = BTreeMap::new();
    let mut fn_returns_ro_struct_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut fn_returns_ro_enum: BTreeMap<String, bool> = BTreeMap::new();
    let mut fn_writes_ro_to_param_fields: BTreeMap<String, BTreeMap<usize, BTreeSet<String>>> =
        BTreeMap::new();

    for f in &program.functions {
        let key = fn_canonical_key(f);
        let is_opaque_stub = f.body.is_empty() && (!f.crate_name.is_empty() || !matches!(f.ret_ty, Type::Unit));
        let init_ro = matches!(f.ret_ty, Type::Slice(_))
            && (is_opaque_stub || f.params.iter().any(|p| p.ownership == Ownership::View));
        fn_returns_ro_slice.insert(key.clone(), init_ro);
        let mut init_ro_fields = BTreeSet::new();
        if is_opaque_stub {
            if let Type::Struct(ref sname) = f.ret_ty {
                collect_all_struct_slice_fields(sname, "", structs, &mut init_ro_fields, 0);
            }
        }
        fn_returns_ro_struct_fields.insert(key.clone(), init_ro_fields);
        let init_ro_enum = match &f.ret_ty {
            Type::Enum(ename) => {
                (is_opaque_stub && enum_may_contain_slice(ename, structs, enums, 0))
                    || (f.params.iter().any(|p| p.ownership == Ownership::View)
                        && enum_may_contain_slice(ename, structs, enums, 0))
            }
            _ => false,
        };
        fn_returns_ro_enum.insert(key.clone(), init_ro_enum);
        let mut init_param_writes: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        if is_opaque_stub {
            for (idx, p) in f.params.iter().enumerate() {
                if p.ownership != Ownership::View {
                    if let Type::Struct(ref sname) = p.ty {
                        let mut sf = BTreeSet::new();
                        collect_all_struct_slice_fields(sname, "", structs, &mut sf, 0);
                        if !sf.is_empty() {
                            init_param_writes.insert(idx, sf);
                        }
                    }
                }
            }
        }
        fn_writes_ro_to_param_fields.insert(key, init_param_writes);
    }

    loop {
        let mut changed = false;
        for f in &program.functions {
            let key = fn_canonical_key(f);
            let mut ret_ro_slice = fn_returns_ro_slice.get(&key).copied().unwrap_or(false);
            let mut ret_ro_fields = fn_returns_ro_struct_fields
                .get(&key)
                .cloned()
                .unwrap_or_default();
            let mut ret_ro_enum = fn_returns_ro_enum.get(&key).copied().unwrap_or(false);

            if matches!(f.ret_ty, Type::Slice(_))
                && !ret_ro_slice
                && stmts_contain_ro_slice_source(
                    &f.body,
                    &f.crate_name,
                    &name_to_key,
                    &fn_returns_ro_slice,
                )
            {
                ret_ro_slice = true;
            }

            let mut ro_vars: BTreeSet<String> = BTreeSet::new();
            let mut ro_struct_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for p in &f.params {
                if p.ownership == Ownership::View {
                    ro_vars.insert(p.name.clone());
                    if let Type::Struct(ref sname) = p.ty {
                        let mut sf = BTreeSet::new();
                        collect_all_struct_slice_fields(sname, "", structs, &mut sf, 0);
                        if !sf.is_empty() {
                            ro_struct_fields.insert(p.name.clone(), sf);
                        }
                    }
                }
            }

            let ctx = RoSummaryCtx {
                caller_crate: &f.crate_name,
                structs,
                enums,
                name_to_key: &name_to_key,
                fn_returns_ro_slice: &fn_returns_ro_slice,
                fn_returns_ro_struct_fields: &fn_returns_ro_struct_fields,
                fn_returns_ro_enum: &fn_returns_ro_enum,
                fn_writes_ro_to_param_fields: &fn_writes_ro_to_param_fields,
            };
            // Local fixed-point (handles loops / multi-pass assignments within `f.body`).
            loop {
                let prev_vars = ro_vars.len();
                let prev_sf: usize = ro_struct_fields.values().map(|s| s.len()).sum();
                let prev_ret_s = ret_ro_slice;
                let prev_ret_f = ret_ro_fields.len();
                let prev_ret_e = ret_ro_enum;
                ctx.scan_stmts(
                    &f.body,
                    &f.ret_ty,
                    &mut ro_vars,
                    &mut ro_struct_fields,
                    &mut ret_ro_slice,
                    &mut ret_ro_fields,
                    &mut ret_ro_enum,
                );
                let cur_sf: usize = ro_struct_fields.values().map(|s| s.len()).sum();
                if ro_vars.len() == prev_vars
                    && cur_sf == prev_sf
                    && ret_ro_slice == prev_ret_s
                    && ret_ro_fields.len() == prev_ret_f
                    && ret_ro_enum == prev_ret_e
                {
                    break;
                }
            }

            let mut param_writes = fn_writes_ro_to_param_fields
                .get(&key)
                .cloned()
                .unwrap_or_default();
            for (idx, p) in f.params.iter().enumerate() {
                if p.ownership != Ownership::View && matches!(p.ty, Type::Struct(_)) {
                    if let Some(sf) = ro_struct_fields.get(&p.name) {
                        if !sf.is_empty() {
                            param_writes.entry(idx).or_default().extend(sf.iter().cloned());
                        }
                    }
                }
            }

            if fn_returns_ro_slice.get(&key).copied().unwrap_or(false) != ret_ro_slice {
                fn_returns_ro_slice.insert(key.clone(), ret_ro_slice);
                changed = true;
            }
            if fn_returns_ro_struct_fields
                .get(&key)
                .map(|s| s.len() != ret_ro_fields.len())
                .unwrap_or(!ret_ro_fields.is_empty())
            {
                fn_returns_ro_struct_fields.insert(key.clone(), ret_ro_fields);
                changed = true;
            }
            if fn_returns_ro_enum.get(&key).copied().unwrap_or(false) != ret_ro_enum {
                fn_returns_ro_enum.insert(key.clone(), ret_ro_enum);
                changed = true;
            }
            let prev_pw_count: usize = fn_writes_ro_to_param_fields
                .get(&key)
                .map(|m| m.values().map(|s| s.len()).sum())
                .unwrap_or(0);
            let cur_pw_count: usize = param_writes.values().map(|s| s.len()).sum();
            if cur_pw_count != prev_pw_count {
                fn_writes_ro_to_param_fields.insert(key, param_writes);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    (
        fn_returns_ro_slice,
        fn_returns_ro_struct_fields,
        fn_returns_ro_enum,
        fn_writes_ro_to_param_fields,
    )
}

fn scan_expr_param_frees(
    e: &Expr,
    caller_crate: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    fn_frees_params: &BTreeMap<String, BTreeSet<usize>>,
    out: &mut BTreeSet<usize>,
) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            for a in args {
                scan_expr_param_frees(a, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            if callee == "mem.free" {
                if let Some(Expr { kind: ExprKind::Var(v), .. }) = args.first() {
                    if let Some(&idx) = param_idx.get(v.as_str()) {
                        out.insert(idx);
                    }
                }
            } else if let Some(ckey) = resolve_summary_callee_key(caller_crate, callee, name_to_key) {
                if let Some(callee_frees) = fn_frees_params.get(&ckey) {
                    for &cidx in callee_frees {
                        if let Some(Expr { kind: ExprKind::Var(v), .. }) = args.get(cidx) {
                            if let Some(&idx) = param_idx.get(v.as_str()) {
                                out.insert(idx);
                            }
                        }
                    }
                }
            }
        }
        ExprKind::BinOp(_, l, r) => {
            scan_expr_param_frees(l, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            scan_expr_param_frees(r, caller_crate, param_idx, name_to_key, fn_frees_params, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_expr_param_frees(x, caller_crate, param_idx, name_to_key, fn_frees_params, out);
        }
        ExprKind::Index(a, i) => {
            scan_expr_param_frees(a, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            scan_expr_param_frees(i, caller_crate, param_idx, name_to_key, fn_frees_params, out);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_expr_param_frees(x, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_param_frees(v, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            scan_expr_param_frees(p, caller_crate, param_idx, name_to_key, fn_frees_params, out);
        }
        _ => {}
    }
}

fn scan_stmts_param_frees(
    stmts: &[Stmt],
    caller_crate: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    fn_frees_params: &BTreeMap<String, BTreeSet<usize>>,
    out: &mut BTreeSet<usize>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. } => {
                scan_expr_param_frees(value, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            StmtKind::LetMatch { scrutinee, arms, .. } => {
                scan_expr_param_frees(scrutinee, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                for a in arms {
                    scan_stmts_param_frees(&a.body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                }
            }
            StmtKind::IndexAssign { index, value, .. } => {
                scan_expr_param_frees(index, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                scan_expr_param_frees(value, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            StmtKind::If { cond, then_body, else_body } => {
                scan_expr_param_frees(cond, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                scan_stmts_param_frees(then_body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                scan_stmts_param_frees(else_body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                scan_expr_param_frees(scrutinee, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                for a in arms {
                    scan_stmts_param_frees(&a.body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                }
            }
            StmtKind::While { cond, body, .. } => {
                scan_expr_param_frees(cond, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                scan_stmts_param_frees(body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                scan_expr_param_frees(e, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            _ => {}
        }
    }
}

fn compute_fn_frees_params(program: &Program) -> BTreeMap<String, BTreeSet<usize>> {
    let mut name_to_key: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_frees_params: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for f in &program.functions {
        let key = fn_canonical_key(f);
        name_to_key.insert(key.clone(), key.clone());
        name_to_key.entry(f.name.clone()).or_insert_with(|| key.clone());
        let mut init_freed = BTreeSet::new();
        if f.body.is_empty()
            && !f.crate_name.is_empty()
            && f.effects.iter().any(|e| e == "mem" || e == "raw_mem")
        {
            for (i, p) in f.params.iter().enumerate() {
                if matches!(p.ty, Type::I64) {
                    init_freed.insert(i);
                }
            }
        }
        fn_frees_params.insert(key, init_freed);
    }

    loop {
        let mut changed = false;
        for f in &program.functions {
            let key = fn_canonical_key(f);
            let param_idx: HashMap<&str, usize> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| (p.name.as_str(), i))
                .collect();
            let mut freed = fn_frees_params.get(&key).cloned().unwrap_or_default();
            let before = freed.len();
            scan_stmts_param_frees(
                &f.body,
                &f.crate_name,
                &param_idx,
                &name_to_key,
                &fn_frees_params,
                &mut freed,
            );
            if freed.len() != before {
                fn_frees_params.insert(key, freed);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    fn_frees_params
}

fn field_path(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.clone()),
        ExprKind::FieldAccess(base, field) => {
            let mut p = field_path(base)?;
            p.push('.');
            p.push_str(field);
            Some(p)
        }
        _ => None,
    }
}

fn field_root(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.as_str()),
        ExprKind::FieldAccess(base, _) => field_root(base),
        _ => None,
    }
}

fn op_kind_of(e: &Expr) -> Option<BinOp> {
    if let ExprKind::BinOp(op, _, _) = &e.kind {
        Some(*op)
    } else {
        None
    }
}

fn stmts_contain_break(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Break => return true,
            StmtKind::If { then_body, else_body, .. } => {
                if stmts_contain_break(then_body) || stmts_contain_break(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                if arms.iter().any(|a| stmts_contain_break(&a.body)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Exact checked floor division `floor(a / b)` for `b > 0`.
fn checked_i128_div_floor(a: i128, b: i128) -> Option<i128> {
    if b <= 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r < 0 {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

/// Exact checked ceiling division `ceil(a / b)` for `b > 0`.
fn checked_i128_div_ceil(a: i128, b: i128) -> Option<i128> {
    if b <= 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r > 0 {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

#[derive(Clone, Default)]
struct IntervalEnv {
    lo: BTreeMap<String, i128>,
    hi: BTreeMap<String, i128>,
    /// Direct upper bounds `coeffs <= bound` (from `Formula::Le(coeffs + c)` => `coeffs <= -c`).
    direct_le: BTreeMap<BTreeMap<String, i128>, i128>,
    inconsistent: bool,
}

impl IntervalEnv {
    fn tighten_lo(&mut self, var: &str, v: i128) -> bool {
        let entry = self.lo.entry(var.to_string()).or_insert(v);
        let changed = if v > *entry {
            *entry = v;
            true
        } else {
            false
        };
        if let Some(&h) = self.hi.get(var) {
            if *entry > h {
                self.inconsistent = true;
            }
        }
        changed
    }

    fn tighten_hi(&mut self, var: &str, v: i128) -> bool {
        let entry = self.hi.entry(var.to_string()).or_insert(v);
        let changed = if v < *entry {
            *entry = v;
            true
        } else {
            false
        };
        if let Some(&l) = self.lo.get(var) {
            if l > *entry {
                self.inconsistent = true;
            }
        }
        changed
    }

    fn record_direct_le(&mut self, lin: &LinExpr) {
        if lin.coeffs.is_empty() {
            if lin.constant > 0 {
                self.inconsistent = true;
            }
            return;
        }
        if let Some(bound) = lin.constant.checked_neg() {
            let entry = self.direct_le.entry(lin.coeffs.clone()).or_insert(bound);
            if bound < *entry {
                *entry = bound;
            }
        }
    }

    fn eval_lin_bounds(&self, lin: &LinExpr) -> (Option<i128>, Option<i128>) {
        let mut lo_acc: Option<i128> = Some(lin.constant);
        let mut hi_acc: Option<i128> = Some(lin.constant);
        for (v, &c) in &lin.coeffs {
            if c > 0 {
                lo_acc = lo_acc
                    .and_then(|acc| self.lo.get(v).and_then(|&vl| c.checked_mul(vl)).and_then(|t| acc.checked_add(t)));
                hi_acc = hi_acc
                    .and_then(|acc| self.hi.get(v).and_then(|&vh| c.checked_mul(vh)).and_then(|t| acc.checked_add(t)));
            } else if c < 0 {
                lo_acc = lo_acc
                    .and_then(|acc| self.hi.get(v).and_then(|&vh| c.checked_mul(vh)).and_then(|t| acc.checked_add(t)));
                hi_acc = hi_acc
                    .and_then(|acc| self.lo.get(v).and_then(|&vl| c.checked_mul(vl)).and_then(|t| acc.checked_add(t)));
            }
        }
        if !lin.coeffs.is_empty() {
            if let Some(&ub) = self.direct_le.get(&lin.coeffs) {
                if let Some(direct_hi) = ub.checked_add(lin.constant) {
                    hi_acc = Some(match hi_acc {
                        Some(prev) => prev.min(direct_hi),
                        None => direct_hi,
                    });
                }
            }
            let mut neg_coeffs = BTreeMap::new();
            let mut neg_ok = true;
            for (v, &c) in &lin.coeffs {
                if let Some(nc) = c.checked_neg() {
                    neg_coeffs.insert(v.clone(), nc);
                } else {
                    neg_ok = false;
                    break;
                }
            }
            if neg_ok {
                if let Some(&neg_ub) = self.direct_le.get(&neg_coeffs) {
                    if let Some(direct_lo) = neg_ub.checked_neg().and_then(|x| x.checked_add(lin.constant)) {
                        lo_acc = Some(match lo_acc {
                            Some(prev) => prev.max(direct_lo),
                            None => direct_lo,
                        });
                    }
                }
            }
        }
        (lo_acc, hi_acc)
    }

    fn apply_le(&mut self, lin: &LinExpr) -> bool {
        self.record_direct_le(lin);
        if lin.coeffs.is_empty() {
            if lin.constant > 0 {
                self.inconsistent = true;
            }
            return false;
        }
        let mut changed = false;
        for (v, &c) in &lin.coeffs {
            // Compute lower bound on `rest = lin - c * v`:
            let mut rest_coeffs = lin.coeffs.clone();
            rest_coeffs.remove(v);
            let rest = LinExpr {
                coeffs: rest_coeffs,
                constant: lin.constant,
            };
            let (rest_lo_opt, _) = self.eval_lin_bounds(&rest);
            if let Some(rest_lo) = rest_lo_opt {
                if c > 0 {
                    // c * v <= -rest_lo => v <= floor(-rest_lo / c)
                    if let Some(ub) = rest_lo.checked_neg().and_then(|n| checked_i128_div_floor(n, c)) {
                        if self.tighten_hi(v, ub) {
                            changed = true;
                        }
                    }
                } else if c < 0 {
                    // (-c) * v >= rest_lo => v >= ceil(rest_lo / (-c))
                    if let Some(lb) = c.checked_neg().and_then(|d| checked_i128_div_ceil(rest_lo, d)) {
                        if self.tighten_lo(v, lb) {
                            changed = true;
                        }
                    }
                }
            }
        }
        changed
    }

    fn apply_nnf(&mut self, f: &Formula, depth: usize) -> bool {
        if self.inconsistent || depth > 8 {
            return false;
        }
        match f {
            Formula::True | Formula::Unknown(_) => false,
            Formula::False => {
                self.inconsistent = true;
                false
            }
            Formula::Le(lin) => self.apply_le(lin),
            Formula::And(fs) => {
                let mut changed = false;
                for sub in fs {
                    if self.apply_nnf(sub, depth) {
                        changed = true;
                    }
                }
                changed
            }
            Formula::Or(fs) => {
                if fs.is_empty() {
                    self.inconsistent = true;
                    return false;
                }
                let mut branches: Vec<IntervalEnv> = Vec::with_capacity(fs.len());
                for sub in fs {
                    let mut b = self.clone();
                    for _ in 0..4 {
                        if !b.apply_nnf(sub, depth + 1) || b.inconsistent {
                            break;
                        }
                    }
                    if !b.inconsistent {
                        branches.push(b);
                    }
                }
                if branches.is_empty() {
                    self.inconsistent = true;
                    return false;
                }
                let mut changed = false;
                let mut all_vars: BTreeSet<String> = BTreeSet::new();
                for b in &branches {
                    for k in b.lo.keys().chain(b.hi.keys()) {
                        all_vars.insert(k.clone());
                    }
                }
                for v in all_vars {
                    let mut merged_lo: Option<i128> = None;
                    let mut all_have_lo = true;
                    for b in &branches {
                        if let Some(&bl) = b.lo.get(&v) {
                            merged_lo = Some(match merged_lo {
                                Some(prev) => prev.min(bl),
                                None => bl,
                            });
                        } else {
                            all_have_lo = false;
                            break;
                        }
                    }
                    if all_have_lo {
                        if let Some(ml) = merged_lo {
                            if self.tighten_lo(&v, ml) {
                                changed = true;
                            }
                        }
                    }
                    let mut merged_hi: Option<i128> = None;
                    let mut all_have_hi = true;
                    for b in &branches {
                        if let Some(&bh) = b.hi.get(&v) {
                            merged_hi = Some(match merged_hi {
                                Some(prev) => prev.max(bh),
                                None => bh,
                            });
                        } else {
                            all_have_hi = false;
                            break;
                        }
                    }
                    if all_have_hi {
                        if let Some(mh) = merged_hi {
                            if self.tighten_hi(&v, mh) {
                                changed = true;
                            }
                        }
                    }
                }
                changed
            }
            Formula::Not(_) => false,
        }
    }
}

/// Soundly extracts finite constant bounds `[lo, hi]` for `expr` implied by `path_conds`
/// using checked `i128` interval propagation (DX #4).
fn extract_lin_bounds(path_conds: &[Formula], expr: &LinExpr) -> Option<(i128, i128)> {
    if let Some(c) = expr.as_const() {
        return Some((c, c));
    }
    let nnfs: Vec<Formula> = path_conds.iter().map(|f| f.to_nnf()).collect();
    let mut env = IntervalEnv::default();
    for _ in 0..12 {
        let mut changed = false;
        for f in &nnfs {
            if env.apply_nnf(f, 0) {
                changed = true;
            }
            if env.inconsistent {
                return None;
            }
        }
        if !changed {
            break;
        }
    }
    let (lo, hi) = env.eval_lin_bounds(expr);
    match (lo, hi) {
        (Some(l), Some(h)) if l <= h => Some((l, h)),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
