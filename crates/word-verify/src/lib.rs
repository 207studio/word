pub use word_cap as cap;
mod array_alias;
mod array_ssa;
mod bitwise;
mod borrow;
mod call;
mod call_args;
mod call_fs_net;
mod call_mem;
mod call_numeric;
mod call_os;
mod call_post;
mod call_user;
mod carry;
mod confirm;
mod construct;
mod consts;
mod defaults;
pub mod diag;
mod enum_eq;
mod escape;
mod expr;
mod facts;
mod float_order;
mod iface;
mod interval;
mod intrinsics;
mod invariant;
mod loops;
mod names;
mod projection;
mod prov;
mod scope;
mod shadow;
mod shapes;
mod shared;
mod thread;
mod typecheck;
pub(crate) use word_cap::items;
mod nonlinear;
mod numeric;
mod old;
mod prove;
pub(crate) use word_own as own;
mod fn_checks;
mod hir_view;
mod slice;
mod smt_bridge;
mod state;
mod stmt;
mod stmt_assign;
mod stmt_branch;
mod stmt_let;
mod stmt_loop;
mod struct_ssa;
mod summary;
mod termination;

pub use cap::{
    audit_program_effects, audit_program_effects_sealed, effect_permitted_by_budget,
    CrateCapPolicy, CrateEffectAudit, EffectAuditReport, EffectBudgetViolation,
};
pub use diag::{DiagCause, Diagnostic, VerifyReport};

use crate::names::{in_source_terms, in_source_witness};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::*;
use word_ast::SourceMap;
use word_hash::{cap_policy_hash, CrateProofCache, ProgramIndex, ProofCache};

use crate::cap::{compute_transitive_effects, fn_canonical_key};
use crate::own::TypeTable;
use crate::state::ConstVal;
use crate::summary::collect_all_struct_slice_fields;
use crate::termination::CallGraph;
use word_ir::layout::TypeLayouts;

/// Maximum statically allowed slice/allocation length (256 MiB).
pub const MAX_SLICE_LEN: i128 = 268_435_456;

/// Part of every proof cache key; bump when a change makes earlier proofs untrustworthy.
const RULES_VERSION: &str = "m2b-hir-v12";

pub(crate) struct Owner<'a> {
    pub(crate) function: &'a str,
    pub(crate) crate_hint: &'a str,
}

pub(crate) struct Report<'a> {
    pub(crate) code: &'static str,
    pub(crate) cause: DiagCause,
    pub(crate) owner: Owner<'a>,
    pub(crate) span: &'a Span,
    pub(crate) message: String,
    pub(crate) violated_contract: Option<String>,
    pub(crate) counterexample: Option<BTreeMap<String, i128>>,
    pub(crate) known: Vec<String>,
    pub(crate) missing: Option<String>,
    pub(crate) hint: String,
}

pub(crate) type StructDecls = HashMap<String, Vec<(String, Type, Option<Expr>)>>;

pub struct Verifier<'a> {
    program: &'a Program,
    program_index: ProgramIndex<'a>,
    target: String,
    sourcemap: Option<SourceMap>,
    cap_policy: CrateCapPolicy,
    dep_abi_hashes: BTreeMap<String, String>,
    items: items::Items,
    item_diags: Vec<items::ItemDiag>,
    drop_info: DropInfo,
    fn_effects: BTreeMap<String, cap::FnEffects>,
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
    view: hir_view::HirView<'a>,
    /// Conservative fixed-point summary: parameter indices freed via `mem.free` inside a function.
    fn_frees_params: BTreeMap<String, BTreeSet<usize>>,
    fn_explicit_frees: BTreeMap<String, BTreeSet<usize>>,
    fn_replaces_params: BTreeMap<String, BTreeSet<usize>>,
    fn_returns_params: BTreeMap<String, BTreeSet<usize>>,
    call_graph: CallGraph,
    resource_states: HashMap<String, HashSet<String>>,
    structs: StructDecls,
    enums: HashMap<String, HashMap<String, EnumVariantDecl>>,
    enum_order: HashMap<String, Vec<String>>,
    enum_discs: HashMap<String, Vec<i64>>,
    const_env: BTreeMap<String, ConstVal>,
    const_types: BTreeMap<String, Type>,
    consts_evaluated: bool,
    diagnostics: Vec<Diagnostic>,
    types: TypeTable<'a>,
    layouts: Option<TypeLayouts>,
    untracked: HashSet<Span>,
    entry_ssa: HashMap<String, String>,
    /// Type invariants and contract-position definitions that proofs may rely on indirectly.
    contract_digest: String,
    opaque_counter: std::cell::Cell<usize>,
    named_bools: usize,
    shapes: shapes::Shapes,
    defaults: defaults::Defaults,
    placed: Option<borrow::Placed>,
    param_writes: Option<std::rc::Rc<array_alias::WriteTable>>,
    definitions: BTreeMap<String, word_smt::Formula>,
    unmodeled_assumption: bool,
    wanted: std::cell::RefCell<Option<Vec<nonlinear::Wanted>>>,
}

fn contract_digest(program: &Program) -> String {
    let mut text = String::new();
    for s in program.structs.iter().filter(|s| s.is_opaque) {
        let invariants: Vec<String> = s.invariants.iter().map(Expr::to_source).collect();
        let models: Vec<String> = s
            .models
            .iter()
            .map(|m| format!("{}:{}={}", m.name, m.ty.display(), m.expr.to_source()))
            .collect();
        text.push_str(&format!(
            "{}::{}[{}][{}];",
            s.crate_name,
            s.name,
            invariants.join("&&"),
            models.join(",")
        ));
    }
    for iface in &program.ifaces {
        text.push_str(&format!("iface {}::{}<", iface.crate_name, iface.name));
        text.push_str(&iface.type_params.join(","));
        text.push_str(">{");
        for m in &iface.methods {
            let ps: Vec<String> = m
                .params
                .iter()
                .map(|p| {
                    let ref_s = p
                        .refinement
                        .as_ref()
                        .map_or_else(String::new, |r| format!("{{{}}}", r.to_source()));
                    format!("{:?}:{}:{}{}", p.ownership, p.name, p.ty.display(), ref_s)
                })
                .collect();
            let ret_ref = m
                .ret_refinement
                .as_ref()
                .map_or_else(String::new, |r| format!("{{{}}}", r.to_source()));
            let reqs: Vec<String> = m.requires.iter().map(Expr::to_source).collect();
            let enss: Vec<String> = m.ensures.iter().map(Expr::to_source).collect();
            let dec_s = m
                .decreases
                .as_ref()
                .map_or_else(String::new, Expr::to_source);
            text.push_str(&format!(
                "fn {}({})->{:?} {}{} eff[{}] req[{}] ens[{}] dec[{}];",
                m.name,
                ps.join(","),
                m.ret_ownership,
                m.ret_ty.display(),
                ret_ref,
                m.effects.join(","),
                reqs.join("&&"),
                enss.join("&&"),
                dec_s
            ));
        }
        text.push_str("};");
    }
    for imp in &program.iface_impls {
        let iargs: Vec<String> = imp.iface_args.iter().map(Type::display).collect();
        let mfs: Vec<String> = imp
            .method_fns
            .iter()
            .map(|(m, f)| format!("{}={}", m, f))
            .collect();
        let ibs: Vec<String> = imp
            .type_bounds
            .iter()
            .map(|(tp, list)| {
                let names: Vec<String> = list
                    .iter()
                    .map(|b| {
                        let ba: Vec<String> = b.args.iter().map(Type::display).collect();
                        format!("{}<{}>", b.iface, ba.join(","))
                    })
                    .collect();
                format!("{}:{}", tp, names.join("+"))
            })
            .collect();
        text.push_str(&format!(
            "impl<{}>[{}] {}::{}<{}> for {}[{}];",
            imp.type_params.join(","),
            ibs.join(","),
            imp.crate_name,
            imp.iface_name,
            iargs.join(","),
            imp.target_ty.display(),
            mfs.join(",")
        ));
    }
    for f in &program.functions {
        if !f.type_bounds.is_empty() {
            let bs: Vec<String> = f
                .type_bounds
                .iter()
                .map(|(tp, list)| {
                    let names: Vec<String> = list
                        .iter()
                        .map(|b| {
                            let ba: Vec<String> = b.args.iter().map(Type::display).collect();
                            format!("{}<{}>", b.iface, ba.join(","))
                        })
                        .collect();
                    format!("{}:{}", tp, names.join("+"))
                })
                .collect();
            text.push_str(&format!(
                "bounds {}::{}[{}];",
                f.crate_name,
                f.name,
                bs.join(",")
            ));
        }
        if f.ret_ownership != Ownership::Copy {
            text.push_str(&format!(
                "{}::{} {:?};",
                f.crate_name, f.name, f.ret_ownership
            ));
        } else if f.effects.is_empty() && f.requires.is_empty() && !f.ensures.is_empty() {
            let ensures: Vec<String> = f.ensures.iter().map(Expr::to_source).collect();
            text.push_str(&format!(
                "{}::{}={};",
                f.crate_name,
                f.name,
                ensures.join("&&")
            ));
        }
    }
    text
}

impl<'a> Verifier<'a> {
    pub fn new(program: &'a Program) -> Self {
        Self::new_for_target(program, "linux-x64")
    }

    pub fn new_for_target(program: &'a Program, target: &str) -> Self {
        Self::with_hir_source(program, Cow::Owned(word_hir::build_hir(program)), target)
    }

    pub fn new_with_hir(program: &'a Program, hir: &'a word_hir::HirProgram, target: &str) -> Self {
        Self::with_hir_source(program, Cow::Borrowed(hir), target)
    }

    fn with_hir_source(
        program: &'a Program,
        hir: Cow<'a, word_hir::HirProgram>,
        target: &str,
    ) -> Self {
        let (items, item_diags) = items::build(program);
        let view = hir_view::HirView::new(program, &items.externs, hir);
        let mut resource_states = HashMap::new();
        resource_states.insert(
            thread::THREAD.to_string(),
            ["Running", "Joined"]
                .iter()
                .map(|s| s.to_string())
                .collect(),
        );
        for r in builtin_os_resources() {
            let states: HashSet<String> = r.states.iter().cloned().collect();
            resource_states.insert(r.name.clone(), states);
        }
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
        for e in builtin_os_result_enums() {
            let mut map = HashMap::new();
            let mut order = Vec::with_capacity(e.variants.len());
            let mut discs = Vec::with_capacity(e.variants.len());
            for vdecl in &e.variants {
                map.insert(vdecl.name.clone(), vdecl.clone());
                order.push(vdecl.name.clone());
                discs.push(vdecl.discriminant);
            }
            enums.insert(e.name.clone(), map);
            enum_order.insert(e.name.clone(), order);
            enum_discs.insert(e.name.clone(), discs);
        }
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
        let (_, fn_effects) =
            compute_transitive_effects(&items.shadow, &BTreeMap::new(), "", &items.generics);
        let mut fn_returns_ro_slice: BTreeMap<String, bool> = BTreeMap::new();
        let mut fn_returns_ro_struct_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut fn_returns_ro_enum: BTreeMap<String, bool> = BTreeMap::new();
        let mut fn_writes_ro_to_param_fields: BTreeMap<String, BTreeMap<usize, BTreeSet<String>>> =
            BTreeMap::new();
        let mut fn_frees_params: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        let mut fn_explicit_frees: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        let mut fn_replaces_params: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        let mut fn_returns_params: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        let shapes = shapes::Shapes::default();
        for f in &program.functions {
            let key = fn_canonical_key(f);
            if let Some(s) = view.program.summaries.by_key.get(&key) {
                let whole_ro = matches!(s.ret_ro, word_hir::RoReturn::Whole);
                fn_returns_ro_slice.insert(key.clone(), whole_ro);
                fn_returns_ro_enum.insert(key.clone(), whole_ro);
                let ro_fields = match &s.ret_ro {
                    word_hir::RoReturn::StructFields(fs) => fs.clone(),
                    word_hir::RoReturn::Whole => {
                        let mut sf = BTreeSet::new();
                        if let Type::Struct(ref sn) | Type::Generic { name: ref sn, .. } = f.ret_ty
                        {
                            collect_all_struct_slice_fields(sn, "", &structs, &mut sf, &shapes);
                        }
                        sf
                    }
                    word_hir::RoReturn::None => BTreeSet::new(),
                };
                fn_returns_ro_struct_fields.insert(key.clone(), ro_fields);
                let mut pw_map: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
                for (&pidx, pw) in &s.param_ro_writes {
                    match pw {
                        word_hir::RoWrite::StructFields(fs) if !fs.is_empty() => {
                            pw_map.insert(pidx, fs.clone());
                        }
                        word_hir::RoWrite::Whole => {
                            if let Some(p) = f.params.get(pidx) {
                                if let Type::Struct(ref sn) | Type::Generic { name: ref sn, .. } =
                                    p.ty
                                {
                                    let mut sf = BTreeSet::new();
                                    collect_all_struct_slice_fields(
                                        sn, "", &structs, &mut sf, &shapes,
                                    );
                                    if !sf.is_empty() {
                                        pw_map.insert(pidx, sf);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                fn_writes_ro_to_param_fields.insert(key.clone(), pw_map);
                fn_frees_params.insert(key.clone(), s.frees_params.clone());
                fn_explicit_frees.insert(key.clone(), s.explicit_frees.clone());
                fn_replaces_params.insert(key.clone(), s.replaces_params.clone());
                fn_returns_params.insert(key.clone(), s.returns_params.clone());
            }
        }
        let call_graph = CallGraph::build(&items.shadow);
        Self {
            program,
            program_index: ProgramIndex::new(program),
            target: target.to_string(),
            sourcemap: None,
            cap_policy: CrateCapPolicy::unrestricted(),
            dep_abi_hashes: BTreeMap::new(),
            items,
            item_diags,
            drop_info: DropInfo::new(program),
            fn_effects,
            fn_returns_ro_slice,
            fn_returns_ro_struct_fields,
            fn_returns_ro_enum,
            fn_writes_ro_to_param_fields,
            view,
            fn_frees_params,
            fn_explicit_frees,
            fn_replaces_params,
            fn_returns_params,
            call_graph,
            resource_states,
            structs,
            enums,
            enum_order,
            enum_discs,
            const_env: BTreeMap::new(),
            const_types: BTreeMap::new(),
            consts_evaluated: false,
            diagnostics: Vec::new(),
            types: TypeTable::new(program),
            layouts: TypeLayouts::build(program).ok(),
            untracked: HashSet::new(),
            entry_ssa: HashMap::new(),
            contract_digest: contract_digest(program),
            opaque_counter: std::cell::Cell::new(0),
            named_bools: 0,
            shapes,
            defaults: defaults::Defaults::default(),
            placed: None,
            param_writes: None,
            definitions: BTreeMap::new(),
            unmodeled_assumption: false,
            wanted: std::cell::RefCell::new(None),
        }
    }

    pub fn with_sourcemap(mut self, sm: &SourceMap) -> Self {
        self.sourcemap = Some(sm.clone());
        self
    }

    pub fn with_cap_policy(mut self, policy: CrateCapPolicy) -> Self {
        self.cap_policy = policy;
        let (_, effects) = compute_transitive_effects(
            &self.items.shadow,
            &self.cap_policy.sealed,
            &self.cap_policy.crate_name,
            &self.items.generics,
        );
        self.fn_effects = effects;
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

    pub(crate) fn resolve_location(&self, fallback_crate: &str, span: &Span) -> (String, String) {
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

    pub(crate) fn emit_diag(
        &mut self,
        code: &'static str,
        owner: Owner<'_>,
        span: &Span,
        message: String,
        violated_contract: Option<String>,
        hint: String,
    ) {
        self.emit_diag_structured(Report {
            code,
            cause: DiagCause::Semantic,
            owner,
            span,
            message,
            violated_contract,
            counterexample: None,
            known: Vec::new(),
            missing: None,
            hint,
        });
    }

    pub(crate) fn emit_diag_structured(&mut self, report: Report<'_>) {
        let Report {
            code,
            cause,
            owner,
            span,
            message,
            violated_contract,
            counterexample,
            known,
            missing,
            hint,
        } = report;
        let Owner {
            function: fn_name,
            crate_hint,
        } = owner;
        let (crate_name, file) = self.resolve_location(crate_hint, span);
        let owner_crate = if !crate_hint.is_empty() {
            crate_hint.to_string()
        } else {
            self.cap_policy.crate_name.clone()
        };
        let hint = in_source_terms(hint);
        self.diagnostics.push(Diagnostic {
            code,
            cause,
            crate_name,
            owner_crate,
            file,
            function: fn_name.to_string(),
            line: span.line,
            col: span.col,
            span: *span,
            message: in_source_terms(message),
            violated_contract: violated_contract.map(in_source_terms),
            counterexample: counterexample
                .map(in_source_witness)
                .filter(|w| !w.is_empty()),
            known: known.into_iter().map(in_source_terms).collect(),
            missing: missing.map(in_source_terms),
            repair_hint: hint.clone(),
            fix_hint: Some(hint),
        });
    }

    pub(crate) fn emit_fn_diag(
        &mut self,
        f: &FnDecl,
        code: &'static str,
        span: &Span,
        message: String,
        violated_contract: Option<String>,
        hint: String,
    ) {
        self.emit_diag(
            code,
            Owner {
                function: &f.name,
                crate_hint: &f.crate_name,
            },
            span,
            message,
            violated_contract,
            hint,
        );
    }

    pub(crate) fn owning_crate_for<'b>(&'b self, f: &'b FnDecl) -> &'b str {
        if !f.crate_name.is_empty() {
            &f.crate_name
        } else {
            &self.cap_policy.crate_name
        }
    }

    fn cap_hash_for_fn(&self, f: &FnDecl) -> String {
        let cname = self.owning_crate_for(f);
        let budget = cap_policy_hash(self.cap_policy.budget_for_crate(cname));
        format!(
            "{}|{}|{:?}|{}",
            RULES_VERSION, budget, self.cap_policy.sealed, self.contract_digest
        )
    }

    fn proof_hash_for_fn(&self, f: &FnDecl) -> String {
        let mut cap_hash = self.cap_hash_for_fn(f);
        if let Some(placed) = &self.placed {
            for key in placed.asked.get(&fn_canonical_key(f)).into_iter().flatten() {
                cap_hash.push_str(&format!("|{key}={:?}", placed.placements.get(key)));
            }
        }
        cap_hash.push_str(&self.param_writes_digest(f));
        self.program_index
            .proof_unit_hash_v2(f, &self.target, &cap_hash, &self.dep_abi_hashes)
    }

    fn emit_item_diags(&mut self, only_crate: &str) {
        let mut diags = std::mem::take(&mut self.item_diags);
        diags.extend(self.invariant_item_errors().into_iter().map(|(code, item, crate_name, span, message)| {
            items::ItemDiag {
                code,
                item,
                crate_name,
                span,
                message,
                hint: if code == "E_OPAQUE_FIELD_IN_CONTRACT" {
                    "expose a `model` property on the opaque struct instead of accessing private fields"
                } else {
                    "express invariants and non-recursive models linearly over fields"
                },
            }
        }));
        diags.extend(self.oversized_structs().into_iter().map(|(item, crate_name, span)| items::ItemDiag {
            code: "E_TYPE_TOO_LARGE",
            message: format!("struct `{}` holds more than {} slice-carrying field paths", item, shapes::SLICE_PATH_LIMIT),
            item,
            crate_name,
            span,
            hint: "store repeated data in a slice or array instead of duplicating nested struct fields",
        }));
        for d in &diags {
            let is_mono_item = self
                .program
                .structs
                .iter()
                .any(|s| s.mono_origin.is_some() && s.name == d.item)
                || self
                    .program
                    .enums
                    .iter()
                    .any(|e| e.mono_origin.is_some() && e.name == d.item)
                || self
                    .program
                    .drops
                    .iter()
                    .any(|x| x.mono_origin.is_some() && d.item.ends_with(&x.type_name));
            if only_crate.is_empty()
                || d.crate_name.is_empty()
                || d.crate_name == only_crate
                || is_mono_item
            {
                self.emit_diag(
                    d.code,
                    Owner {
                        function: &d.item,
                        crate_hint: &d.crate_name,
                    },
                    &d.span,
                    d.message.clone(),
                    None,
                    d.hint.to_string(),
                );
            }
        }
        self.item_diags = diags;
    }

    pub fn verify_program(&mut self, cache: &mut ProofCache, use_cache: bool) -> VerifyReport {
        self.ensure_consts_evaluated();

        self.emit_item_diags("");
        if self
            .diagnostics
            .iter()
            .any(|d| d.code == "E_RECURSIVE_TYPE")
        {
            return VerifyReport {
                total_functions: 0,
                cached_hits: 0,
                proven_obligations: 0,
                eliminated_bounds_checks: 0,
                eliminated_div_checks: 0,
                proof_hashes: BTreeMap::new(),
                diagnostics: self.diagnostics.clone(),
            };
        }
        self.verify_iface_impls("");

        let mut cached_hits = 0usize;
        let mut total_obligations = 0usize;
        let mut total_bounds = 0usize;
        let mut total_divs = 0usize;
        let mut proof_hashes = BTreeMap::new();

        let mut units: Vec<FnDecl> = self.program.functions.clone();
        let root = self.cap_policy.crate_name.clone();
        units.extend(
            self.items
                .units
                .iter()
                .map(|u| u.function.clone())
                .filter(|u| {
                    let stripped = u.body.is_empty()
                        && !root.is_empty()
                        && !u.crate_name.is_empty()
                        && u.crate_name != root;
                    !stripped
                }),
        );
        let total_functions = units.len();

        self.ensure_placed();
        for f in &units {
            let phash = self.proof_hash_for_fn(f);
            proof_hashes.insert(fn_canonical_key(f), phash.clone());
            if !f.crate_name.is_empty() {
                proof_hashes
                    .entry(f.name.clone())
                    .or_insert_with(|| phash.clone());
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
            total_functions,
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
        self.emit_item_diags(crate_name);
        if self
            .diagnostics
            .iter()
            .any(|d| d.code == "E_RECURSIVE_TYPE")
        {
            return VerifyReport {
                total_functions: 0,
                cached_hits: 0,
                proven_obligations: 0,
                eliminated_bounds_checks: 0,
                eliminated_div_checks: 0,
                proof_hashes: BTreeMap::new(),
                diagnostics: self.diagnostics.clone(),
            };
        }
        self.verify_iface_impls(crate_name);
        let mut total_functions = 0usize;
        let mut cached_hits = 0usize;
        let mut total_obligations = 0usize;
        let mut total_bounds = 0usize;
        let mut total_divs = 0usize;
        let mut proof_hashes = BTreeMap::new();

        let mut units: Vec<FnDecl> = self.program.functions.clone();
        units.extend(self.items.units.iter().map(|u| {
            let mut f = u.function.clone();
            let instance = self.program.drops.iter().any(|d| {
                d.mono_origin.is_some()
                    && d.type_name == u.type_name
                    && d.crate_name == f.crate_name
            });
            if instance {
                f.mono_origin = Some(u.type_name.clone());
            }
            f
        }));

        self.ensure_placed();
        for f in &units {
            // Neon #4: Skip external imported dep `pub fn` empty-body stubs (verified in their own crate).
            if !crate_name.is_empty()
                && !f.crate_name.is_empty()
                && f.crate_name != crate_name
                && f.mono_origin.is_none()
            {
                continue;
            }
            total_functions += 1;

            let phash = self.proof_hash_for_fn(f);
            proof_hashes.insert(fn_canonical_key(f), phash.clone());
            if !f.crate_name.is_empty() {
                proof_hashes
                    .entry(f.name.clone())
                    .or_insert_with(|| phash.clone());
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

    /// Effects `f` must itself declare because it calls (or drops through) `callee_key`.
    pub(crate) fn required_from(&self, f: &FnDecl, callee_key: &str) -> Option<BTreeSet<String>> {
        let sources = self.fn_effects.get(callee_key)?;
        let caller_key = fn_canonical_key(f);
        Some(
            sources
                .keys()
                .filter(|s| !self.cap_policy.hides(&f.crate_name, &s.origin, &s.effect))
                .filter(|s| !self.items.generics.inherited(&caller_key, s))
                .map(|s| s.effect.clone())
                .collect(),
        )
    }

    pub(crate) fn check_transitive_budget(&mut self, f: &FnDecl) {
        let owning = self.owning_crate_for(f).to_string();
        let Some(allowed) = self.cap_policy.budget_for_crate(&owning) else {
            return;
        };
        let label = if owning.is_empty() { "root" } else { &owning };
        let violations =
            cap::fn_budget_violations(f, label, allowed, &self.fn_effects, &self.items.generics);
        for v in violations {
            self.check_crate_cap_budget(f, &v.effect, v.via_callee.as_deref(), &v.span);
        }
    }

    pub(crate) fn check_crate_cap_budget(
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
                    Some(format!(
                        "crate `{}` allowed_effects permits `{}`",
                        crate_display, eff
                    )),
                    hint,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod tests_gate_v11;

#[cfg(test)]
mod tests_gate_v12;

#[cfg(test)]
mod tests_v3;

#[cfg(test)]
mod tests_p3;

#[cfg(test)]
mod tests_p3b;

#[cfg(test)]
mod tests_p3c;

#[cfg(test)]
mod tests_hir;
#[cfg(test)]
mod tests_m1;
#[cfg(test)]
mod tests_m2;
#[cfg(test)]
mod tests_p4_arr;
#[cfg(test)]
mod tests_p4_float;
#[cfg(test)]
mod tests_p4_int;
#[cfg(test)]
mod tests_witness;
