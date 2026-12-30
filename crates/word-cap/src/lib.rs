mod drops;
mod flow;
pub mod items;
pub mod pal;
pub use pal::PalAudit;

use flow::{enum_variants, EnumVariants, Exits};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::*;

/// Per-crate capability budget policy enforced by the WORD v2.0 verifier.
///
/// Supports both single-crate mode (`crate_name` + `allowed_effects`) and multi-crate
/// merged workspace mode (`crate_budgets`, keyed by each function's owning `f.crate_name`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CrateCapPolicy {
    pub crate_name: String,
    pub allowed_effects: Option<BTreeSet<String>>,
    pub crate_budgets: BTreeMap<String, BTreeSet<String>>,
    pub sealed: BTreeMap<String, BTreeSet<String>>,
    pub model_sources: BTreeMap<String, BTreeSet<String>>,
    pub pal_constructors: pal::Constructors,
}

impl CrateCapPolicy {
    /// True when `eff` is sealed by `callee_crate` and therefore invisible to `caller_crate`.
    pub fn hides(&self, caller_crate: &str, callee_crate: &str, eff: &str) -> bool {
        let named = |c: &str| {
            if c.is_empty() {
                self.crate_name.clone()
            } else {
                c.to_string()
            }
        };
        sealed_across(
            &self.sealed,
            &named(caller_crate),
            &named(callee_crate),
            eff,
        )
    }

    pub fn unrestricted() -> Self {
        Self::default()
    }

    pub fn for_crate(crate_name: impl Into<String>, allowed_effects: BTreeSet<String>) -> Self {
        Self {
            crate_name: crate_name.into(),
            allowed_effects: Some(allowed_effects),
            crate_budgets: BTreeMap::new(),
            sealed: BTreeMap::new(),
            model_sources: BTreeMap::new(),
            pal_constructors: Default::default(),
        }
    }

    pub fn from_budgets(crate_budgets: BTreeMap<String, BTreeSet<String>>) -> Self {
        Self {
            crate_name: String::new(),
            allowed_effects: None,
            crate_budgets,
            sealed: BTreeMap::new(),
            model_sources: BTreeMap::new(),
            pal_constructors: Default::default(),
        }
    }

    /// Returns the active capability budget for `crate_name`, if any.
    /// `None` means unrestricted; `Some(empty)` means strictly pure (zero effects allowed).
    pub fn budget_for_crate(&self, crate_name: &str) -> Option<&BTreeSet<String>> {
        if let Some(budget) = self.crate_budgets.get(crate_name) {
            return Some(budget);
        }
        if crate_name.is_empty() {
            if let Some(budget) = self.crate_budgets.get("root") {
                return Some(budget);
            }
        }
        if let Some(ref allowed) = self.allowed_effects {
            if self.crate_name.is_empty() || crate_name.is_empty() || self.crate_name == crate_name
            {
                return Some(allowed);
            }
        }
        None
    }
}

fn sealed_across(
    sealed: &BTreeMap<String, BTreeSet<String>>,
    caller_crate: &str,
    callee_crate: &str,
    eff: &str,
) -> bool {
    if matches!(eff, "diverge" | "block") {
        return false;
    }
    caller_crate != callee_crate && sealed.get(callee_crate).is_some_and(|s| s.contains(eff))
}

/// Checks whether a required effect `eff` is permitted by an `allowed_effects` budget.
pub fn effect_permitted_by_budget(allowed: &BTreeSet<String>, eff: &str) -> bool {
    allowed.contains(eff)
        || (eff == "io.out" && allowed.contains("io"))
        || (eff == "io" && allowed.contains("io.out"))
}

/// Single capability budget violation discovered during `audit_program_effects`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectBudgetViolation {
    pub crate_name: String,
    pub fn_name: String,
    pub effect: String,
    pub via_callee: Option<String>,
    pub span: Span,
    pub fix_hint: String,
}

/// Per-crate summary in an [`EffectAuditReport`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrateEffectAudit {
    pub crate_name: String,
    pub direct_effects: BTreeSet<String>,
    pub transitive_effects: BTreeSet<String>,
    pub allowed_effects: Option<BTreeSet<String>>,
    pub sealed: BTreeSet<String>,
    pub violations: Vec<EffectBudgetViolation>,
}

/// Deterministic workspace-wide capability audit report (used by `wordc ws audit`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectAuditReport {
    pub pal: BTreeMap<String, PalAudit>,
    pub crates: BTreeMap<String, CrateEffectAudit>,
    pub fn_direct_effects: BTreeMap<String, BTreeSet<String>>,
    pub fn_transitive_effects: BTreeMap<String, BTreeSet<String>>,
    pub violations: Vec<EffectBudgetViolation>,
    /// Crates whose own functions use `raw_mem`, sealed or not.
    pub raw_mem_crates: BTreeSet<String>,
}

impl EffectAuditReport {
    pub fn is_clean(&self) -> bool {
        self.violations.is_empty()
    }
}

/// One capability a function needs: where it originates and, when it only enters through the drop
/// of a generic type argument, that argument's type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct EffectSource {
    pub effect: String,
    pub origin: String,
    pub via_type: Option<String>,
}

/// Effect sources of one function, each with the first callee that introduced it.
pub type FnEffects = BTreeMap<EffectSource, Option<String>>;

/// Which functions are monomorphic instances, and which are drop glue.
#[derive(Debug, Clone, Default)]
pub struct Generics {
    /// Function key -> mangled instance name (generic function or drop of a generic type).
    pub instances: BTreeMap<String, String>,
    /// Drop glue function key -> dropped type key.
    pub drop_types: BTreeMap<String, String>,
}

impl Generics {
    /// True when `type_key` is (part of) a type argument of the instance `fn_key`.
    pub fn is_type_argument(&self, fn_key: &str, type_key: &str) -> bool {
        let Some(instance) = self.instances.get(fn_key) else {
            return false;
        };
        let instance = instance
            .rsplit_once("::")
            .map_or(instance.as_str(), |(_, n)| n);
        let Some(start) = instance.find("__") else {
            return false;
        };
        let arguments = &instance[start..];
        let short = type_key.rsplit_once("::").map_or(type_key, |(_, n)| n);
        [short.to_string(), type_key.replace("::", "__")]
            .iter()
            .any(|name| {
                arguments.match_indices(name.as_str()).any(|(at, _)| {
                    let before = &arguments[..at];
                    let after = &arguments[at + name.len()..];
                    (before.ends_with("__") || before.ends_with("arr_"))
                        && (after.is_empty()
                            || after.starts_with("__")
                            || after
                                .strip_prefix('_')
                                .is_some_and(|r| r.starts_with(|c: char| c.is_ascii_digit())))
                })
            })
    }

    /// The dropped type when `caller -> callee` drops a value of one of `caller`'s type arguments.
    fn dropped_argument(&self, caller: &str, callee: &str) -> Option<&str> {
        let dropped = self.drop_types.get(callee)?;
        self.is_type_argument(caller, dropped)
            .then_some(dropped.as_str())
    }

    /// True when `source` is charged to the users of the instance `fn_key` rather than to it.
    pub fn inherited(&self, fn_key: &str, source: &EffectSource) -> bool {
        source
            .via_type
            .as_deref()
            .is_some_and(|t| self.is_type_argument(fn_key, t))
    }
}

/// Canonical unique key for a function inside a (possibly multi-crate) `Program`.
pub fn fn_canonical_key(f: &FnDecl) -> String {
    if f.crate_name.is_empty() {
        f.name.clone()
    } else {
        format!("{}::{}", f.crate_name, f.name)
    }
}

/// Intrinsic capabilities required by a direct built-in call (used for effect auditing).
pub fn intrinsic_required_effects(callee: &str) -> &'static [&'static str] {
    if let Some(effects) = synchronization_effects(callee) {
        return effects;
    }
    match callee {
        "io.println" | "io.print" | "io.write_str" | "io.write_slice" | "io.write"
        | "io.print_i64" | "io.stdin" | "io.read" | "io.read_line" => &["io"],
        "clock.now_ns" | "time.sleep_ms" => &["clock"],
        "mem.alloc" | "mem.free" | "slice.from_buf" | "slice.store_u8" | "slice.store_i64"
        | "slice.set" => &["mem"],
        "mem.size_of" | "rt.trap" => &[],
        "mem.try_alloc" | "mem.realloc" | "mem.take" | "mem.copy" | "mem.place" | "mem.put"
        | "mem.slice" | "mem.move_bytes" => &["mem", "raw_mem"],
        "os.syscall6" => &["os", "raw_mem"],
        "fs.read" => &["fs", "mem"],
        "net.recv" => &["net", "mem"],
        c if c.starts_with("fs.") => &["fs"],
        c if c.starts_with("net.") => &["net"],
        c if c.starts_with("mem.") => &["mem"],
        c if c.starts_with("os.") => &["os"],
        c if c.starts_with("hw.") => &["hw"],
        _ => &[],
    }
}

#[derive(Default)]
struct DefaultQueue<'a> {
    seen: BTreeSet<(&'a str, &'a str)>,
    pending: Vec<&'a Expr>,
}

#[derive(Clone, Default)]
struct MayFacts {
    slice_vars: BTreeSet<String>,
    var_structs: BTreeMap<String, String>,
}

impl MayFacts {
    fn union_into(
        self,
        slice_vars: &mut BTreeSet<String>,
        var_structs: &mut BTreeMap<String, String>,
    ) {
        slice_vars.extend(self.slice_vars);
        for (k, v) in self.var_structs {
            var_structs.entry(k).or_insert(v);
        }
    }
}

#[derive(Clone)]
struct CapCollectCtx<'a> {
    function: &'a FnDecl,
    callbacks: BTreeMap<String, Vec<String>>,
    proofs: &'a word_own::ProofCalls<'a>,
    fn_crate: &'a str,
    fn_declares_raw_mem: bool,
    fn_ret_is_slice: &'a BTreeSet<String>,
    fn_ret_struct: &'a BTreeMap<String, String>,
    name_to_key: &'a BTreeMap<String, String>,
    enum_slice_variants: &'a BTreeSet<(String, String)>,
    enum_struct_variants: &'a BTreeMap<(String, String), String>,
    struct_fields: &'a BTreeMap<String, BTreeMap<String, Type>>,
    struct_defaults: &'a BTreeMap<String, Vec<(String, Expr)>>,
    enum_variants: &'a EnumVariants,
    default_queue: &'a RefCell<DefaultQueue<'a>>,
    slice_vars: BTreeSet<String>,
    var_structs: BTreeMap<String, String>,
    alloc_vars: BTreeSet<String>,
    shadowed_allocs: BTreeMap<String, bool>,
    breaks: MayFacts,
}

impl<'a> CapCollectCtx<'a> {
    fn exits(&self) -> Exits<'a> {
        Exits {
            proofs: self.proofs,
            enums: self.enum_variants,
            fn_crate: self.fn_crate,
        }
    }

    fn enter_branch(&self) -> Self {
        let mut branch = self.clone();
        branch.shadowed_allocs.clear();
        branch
    }

    fn bind_callback(&mut self, name: &str, ty: &Type, value: Option<&Expr>) {
        let effects = callable_bound(self.function, ty)
            .map(|b| b.allowed_effects.clone())
            .or_else(|| ty.stored_signature().map(|b| b.allowed_effects))
            .or_else(|| match &value?.kind {
                ExprKind::Var(v) => self.callbacks.get(v).cloned(),
                _ => None,
            });
        if let Some(effects) = effects {
            self.callbacks.insert(name.to_owned(), effects);
        } else {
            self.callbacks.remove(name);
        }
    }

    fn shadow_alloc(&mut self, name: &str) {
        self.shadowed_allocs
            .entry(name.to_string())
            .or_insert_with(|| self.alloc_vars.contains(name));
    }

    fn join(&mut self, branches: Vec<(Self, &[Stmt])>, may_skip_all: bool) {
        let mut merged = may_skip_all.then(|| self.alloc_vars.clone());
        for (mut branch, body) in branches {
            std::mem::take(&mut branch.breaks)
                .union_into(&mut self.breaks.slice_vars, &mut self.breaks.var_structs);
            if self.exits().definitely_exits(body) {
                continue;
            }
            for (name, outer_live) in &branch.shadowed_allocs {
                if *outer_live {
                    branch.alloc_vars.insert(name.clone());
                } else {
                    branch.alloc_vars.remove(name);
                }
            }
            merged = Some(match merged {
                Some(prev) => prev.intersection(&branch.alloc_vars).cloned().collect(),
                None => branch.alloc_vars,
            });
            let facts = MayFacts {
                slice_vars: branch.slice_vars,
                var_structs: branch.var_structs,
            };
            facts.union_into(&mut self.slice_vars, &mut self.var_structs);
        }
        if let Some(alloc_vars) = merged {
            self.alloc_vars = alloc_vars;
        }
    }

    fn lookup_struct_field(&self, sname: &str, field: &str) -> Option<&Type> {
        if let Some(fields) = self.struct_fields.get(sname) {
            return fields.get(field);
        }
        if !sname.contains("::") && !self.fn_crate.is_empty() {
            let qual = format!("{}::{}", self.fn_crate, sname);
            if let Some(fields) = self.struct_fields.get(&qual) {
                return fields.get(field);
            }
        }
        None
    }

    fn expr_struct_name(&self, expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Var(v) => self.var_structs.get(v).cloned(),
            ExprKind::StructLit { name, .. } => Some(name.clone()),
            ExprKind::FieldAccess(base, field) => {
                let sname = self.expr_struct_name(base)?;
                match self.lookup_struct_field(&sname, field)? {
                    Type::Struct(sub) => Some(sub.clone()),
                    _ => None,
                }
            }
            ExprKind::Call { callee, .. } => {
                if !callee.contains("::") && !self.fn_crate.is_empty() {
                    let same = format!("{}::{}", self.fn_crate, callee);
                    if let Some(s) = self.fn_ret_struct.get(&same) {
                        return Some(s.clone());
                    }
                }
                if let Some(k) = self.name_to_key.get(callee) {
                    if let Some(s) = self.fn_ret_struct.get(k) {
                        return Some(s.clone());
                    }
                }
                self.fn_ret_struct.get(callee).cloned()
            }
            _ => None,
        }
    }

    fn is_slice_expr(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Var(v) => self.slice_vars.contains(v),
            ExprKind::FieldAccess(base, field) => {
                if let Some(sname) = self.expr_struct_name(base) {
                    if let Some(fty) = self.lookup_struct_field(&sname, field) {
                        return matches!(fty, Type::Slice(_));
                    }
                }
                false
            }
            ExprKind::Call { callee, .. } => {
                if matches!(
                    callee.as_str(),
                    "slice.from_buf"
                        | "mem.slice"
                        | "os.env"
                        | "slice.from_array"
                        | "slice.from_str"
                        | "slice.sub"
                        | "slice.subslice"
                ) {
                    return true;
                }
                if !callee.contains("::") && !self.fn_crate.is_empty() {
                    let same = format!("{}::{}", self.fn_crate, callee);
                    if self.fn_ret_is_slice.contains(&same) {
                        return true;
                    }
                }
                if let Some(k) = self.name_to_key.get(callee) {
                    if self.fn_ret_is_slice.contains(k) {
                        return true;
                    }
                }
                self.fn_ret_is_slice.contains(callee)
            }
            _ => false,
        }
    }

    fn is_mem_alloc_expr(expr: &Expr) -> bool {
        matches!(&expr.kind, ExprKind::Call { callee, .. } if matches!(callee.as_str(), "mem.alloc" | "mem.realloc"))
    }
}

fn collect_stmts_invalidated_allocs(stmts: &[Stmt], exits: &Exits<'_>, out: &mut BTreeSet<String>) {
    if exits.never_continues(stmts) {
        return;
    }
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::GhostLet { .. } => {}
            StmtKind::Expr(e) if exits.proofs.contains(exits.fn_crate, e) => {}
            StmtKind::Let { value, .. } => collect_expr_freed_allocs(value, out),
            StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                collect_expr_freed_allocs(scrutinee, out);
                for arm in arms {
                    collect_stmts_invalidated_allocs(&arm.body, exits, out);
                }
            }
            StmtKind::Assign { name, value } => {
                out.insert(name.clone());
                collect_expr_freed_allocs(value, out);
            }
            StmtKind::FieldAssign { value, .. } => collect_expr_freed_allocs(value, out),
            StmtKind::PlaceAssign {
                target: index,
                value,
            }
            | StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_freed_allocs(index, out);
                collect_expr_freed_allocs(value, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_freed_allocs(cond, out);
                collect_stmts_invalidated_allocs(then_body, exits, out);
                collect_stmts_invalidated_allocs(else_body, exits, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                collect_expr_freed_allocs(scrutinee, out);
                for arm in arms {
                    collect_stmts_invalidated_allocs(&arm.body, exits, out);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                collect_stmts_invalidated_allocs(test_prefix, exits, out);
                collect_expr_freed_allocs(cond, out);
                collect_stmts_invalidated_allocs(body, exits, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => collect_expr_freed_allocs(e, out),
            StmtKind::Continue
            | StmtKind::Break
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }
}

fn collect_expr_freed_allocs(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            if matches!(callee.as_str(), "mem.free" | "mem.realloc") {
                if let Some(Expr {
                    kind: ExprKind::Var(b),
                    ..
                }) = args.first()
                {
                    out.insert(b.clone());
                }
            }
            for a in args {
                collect_expr_freed_allocs(a, out);
            }
        }
        ExprKind::BinOp(_, l, r) => {
            collect_expr_freed_allocs(l, out);
            collect_expr_freed_allocs(r, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => collect_expr_freed_allocs(x, out),
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                collect_expr_freed_allocs(x, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_freed_allocs(v, out);
            }
        }
        ExprKind::Index(a, i) => {
            collect_expr_freed_allocs(a, out);
            collect_expr_freed_allocs(i, out);
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            collect_expr_freed_allocs(p, out);
        }
        _ => {}
    }
}

fn collect_stmt_direct_calls_and_effects(
    stmt: &Stmt,
    ctx: &mut CapCollectCtx<'_>,
    callees: &mut BTreeSet<String>,
    intrinsic_effs: &mut BTreeSet<String>,
) {
    match &stmt.kind {
        StmtKind::GhostLet { .. } => {}
        StmtKind::Expr(e) if ctx.proofs.contains(ctx.fn_crate, e) => {}
        StmtKind::Let {
            name, ty, value, ..
        } => {
            collect_expr_direct_calls_and_effects(value, ctx, callees, intrinsic_effs);
            if matches!(ty, Type::Slice(_)) || ctx.is_slice_expr(value) {
                ctx.slice_vars.insert(name.clone());
            } else {
                ctx.slice_vars.remove(name);
            }
            if let Type::Struct(sname) = ty {
                ctx.var_structs.insert(name.clone(), sname.clone());
            } else if let Some(sname) = ctx.expr_struct_name(value) {
                ctx.var_structs.insert(name.clone(), sname);
            } else {
                ctx.var_structs.remove(name);
            }
            ctx.bind_callback(name, ty, Some(value));
            ctx.shadow_alloc(name);
            if CapCollectCtx::is_mem_alloc_expr(value) {
                ctx.alloc_vars.insert(name.clone());
            } else {
                ctx.alloc_vars.remove(name);
            }
        }
        StmtKind::LetMatch {
            name,
            ty,
            scrutinee,
            arms,
            ..
        } => {
            collect_expr_direct_calls_and_effects(scrutinee, ctx, callees, intrinsic_effs);
            let mut branches = Vec::new();
            let mut any_arm_slice = matches!(ty, Type::Slice(_));
            let mut inferred_struct = match ty {
                Type::Struct(s) => Some(s.clone()),
                _ => None,
            };
            let mut any_falling_arm = false;
            let mut all_arms_alloc = true;
            for arm in arms {
                if let Some(p) = &arm.pattern {
                    collect_expr_direct_calls_and_effects(p, ctx, callees, intrinsic_effs);
                }
                let mut arm_ctx = ctx.enter_branch();
                if let Some(bname) = &arm.binding {
                    arm_ctx.callbacks.remove(bname);
                    arm_ctx.shadow_alloc(bname);
                    arm_ctx.alloc_vars.remove(bname);
                }
                if let (
                    Some(Expr {
                        kind:
                            ExprKind::EnumVariant {
                                enum_name, variant, ..
                            },
                        ..
                    }),
                    Some(bname),
                ) = (&arm.pattern, &arm.binding)
                {
                    let key = (enum_name.clone(), variant.clone());
                    if ctx.enum_slice_variants.contains(&key) {
                        arm_ctx.slice_vars.insert(bname.clone());
                    }
                    if let Some(sname) = ctx.enum_struct_variants.get(&key) {
                        arm_ctx.var_structs.insert(bname.clone(), sname.clone());
                    }
                }
                for s in &arm.body {
                    collect_stmt_direct_calls_and_effects(s, &mut arm_ctx, callees, intrinsic_effs);
                }
                if !ctx.exits().definitely_exits(&arm.body) {
                    any_falling_arm = true;
                    if let Some(Stmt {
                        kind: StmtKind::Expr(val_e),
                        ..
                    }) = arm.body.last()
                    {
                        if arm_ctx.is_slice_expr(val_e) {
                            any_arm_slice = true;
                        }
                        if inferred_struct.is_none() {
                            inferred_struct = arm_ctx.expr_struct_name(val_e);
                        }
                        if !CapCollectCtx::is_mem_alloc_expr(val_e) {
                            all_arms_alloc = false;
                        }
                    } else {
                        all_arms_alloc = false;
                    }
                }
                branches.push((arm_ctx, arm.body.as_slice()));
            }
            let may_skip = !ctx.exits().is_exhaustive(arms);
            ctx.join(branches, may_skip);
            ctx.bind_callback(name, ty, None);
            ctx.shadow_alloc(name);
            if !may_skip && any_falling_arm && all_arms_alloc {
                ctx.alloc_vars.insert(name.clone());
            } else {
                ctx.alloc_vars.remove(name);
            }
            if any_arm_slice {
                ctx.slice_vars.insert(name.clone());
            } else {
                ctx.slice_vars.remove(name);
            }
            if let Some(sname) = inferred_struct {
                ctx.var_structs.insert(name.clone(), sname);
            } else {
                ctx.var_structs.remove(name);
            }
        }
        StmtKind::Assign { name, value } => {
            collect_expr_direct_calls_and_effects(value, ctx, callees, intrinsic_effs);
            if ctx.is_slice_expr(value) {
                ctx.slice_vars.insert(name.clone());
            }
            if let Some(sname) = ctx.expr_struct_name(value) {
                ctx.var_structs.insert(name.clone(), sname);
            }
            if CapCollectCtx::is_mem_alloc_expr(value) {
                ctx.alloc_vars.insert(name.clone());
            } else {
                ctx.alloc_vars.remove(name);
            }
        }
        StmtKind::FieldAssign { value, .. } => {
            collect_expr_direct_calls_and_effects(value, ctx, callees, intrinsic_effs);
        }
        StmtKind::PlaceAssign { target, value } => {
            let mut base = target;
            while let ExprKind::FieldAccess(inner, _) | ExprKind::Index(inner, _) = &base.kind {
                if matches!(base.kind, ExprKind::Index(..)) && ctx.is_slice_expr(inner) {
                    intrinsic_effs.insert("mem".into());
                }
                base = inner;
            }
            collect_expr_direct_calls_and_effects(target, ctx, callees, intrinsic_effs);
            collect_expr_direct_calls_and_effects(value, ctx, callees, intrinsic_effs);
        }
        StmtKind::IndexAssign {
            array,
            index,
            value,
            ..
        } => {
            if ctx.slice_vars.contains(array) {
                intrinsic_effs.insert("mem".to_string());
            }
            collect_expr_direct_calls_and_effects(index, ctx, callees, intrinsic_effs);
            collect_expr_direct_calls_and_effects(value, ctx, callees, intrinsic_effs);
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_direct_calls_and_effects(cond, ctx, callees, intrinsic_effs);
            let mut then_ctx = ctx.enter_branch();
            for s in then_body {
                collect_stmt_direct_calls_and_effects(s, &mut then_ctx, callees, intrinsic_effs);
            }
            let mut else_ctx = ctx.enter_branch();
            for s in else_body {
                collect_stmt_direct_calls_and_effects(s, &mut else_ctx, callees, intrinsic_effs);
            }
            ctx.join(vec![(then_ctx, then_body), (else_ctx, else_body)], false);
        }
        StmtKind::Match { scrutinee, arms } => {
            collect_expr_direct_calls_and_effects(scrutinee, ctx, callees, intrinsic_effs);
            let mut branches = Vec::new();
            for arm in arms {
                if let Some(p) = &arm.pattern {
                    collect_expr_direct_calls_and_effects(p, ctx, callees, intrinsic_effs);
                }
                let mut arm_ctx = ctx.enter_branch();
                if let Some(bname) = &arm.binding {
                    arm_ctx.callbacks.remove(bname);
                    arm_ctx.shadow_alloc(bname);
                    arm_ctx.alloc_vars.remove(bname);
                }
                if let (
                    Some(Expr {
                        kind:
                            ExprKind::EnumVariant {
                                enum_name, variant, ..
                            },
                        ..
                    }),
                    Some(bname),
                ) = (&arm.pattern, &arm.binding)
                {
                    let key = (enum_name.clone(), variant.clone());
                    if ctx.enum_slice_variants.contains(&key) {
                        arm_ctx.slice_vars.insert(bname.clone());
                    }
                    if let Some(sname) = ctx.enum_struct_variants.get(&key) {
                        arm_ctx.var_structs.insert(bname.clone(), sname.clone());
                    }
                }
                for s in &arm.body {
                    collect_stmt_direct_calls_and_effects(s, &mut arm_ctx, callees, intrinsic_effs);
                }
                branches.push((arm_ctx, arm.body.as_slice()));
            }
            ctx.join(branches, !ctx.exits().is_exhaustive(arms));
        }
        StmtKind::While {
            test_prefix,
            cond,
            body,
            ..
        } => {
            let mut invalidated = BTreeSet::new();
            collect_stmts_invalidated_allocs(test_prefix, &ctx.exits(), &mut invalidated);
            collect_expr_freed_allocs(cond, &mut invalidated);
            collect_stmts_invalidated_allocs(body, &ctx.exits(), &mut invalidated);
            for b in &invalidated {
                ctx.alloc_vars.remove(b);
            }
            let entry_callbacks = ctx.callbacks.clone();
            let entry_allocs = ctx.alloc_vars.clone();
            let outer_breaks = std::mem::take(&mut ctx.breaks);

            for s in test_prefix {
                collect_stmt_direct_calls_and_effects(s, ctx, callees, intrinsic_effs);
            }
            collect_expr_direct_calls_and_effects(cond, ctx, callees, intrinsic_effs);
            for s in body {
                collect_stmt_direct_calls_and_effects(s, ctx, callees, intrinsic_effs);
            }
            ctx.callbacks = entry_callbacks;
            ctx.alloc_vars = entry_allocs;
            let breaks = std::mem::replace(&mut ctx.breaks, outer_breaks);
            breaks.union_into(&mut ctx.slice_vars, &mut ctx.var_structs);
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => {
            collect_expr_direct_calls_and_effects(e, ctx, callees, intrinsic_effs);
        }
        StmtKind::Break | StmtKind::Continue => {
            let facts = MayFacts {
                slice_vars: ctx.slice_vars.clone(),
                var_structs: ctx.var_structs.clone(),
            };
            facts.union_into(&mut ctx.breaks.slice_vars, &mut ctx.breaks.var_structs);
        }
        StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
    }
}

fn collect_expr_direct_calls_and_effects(
    expr: &Expr,
    ctx: &mut CapCollectCtx<'_>,
    callees: &mut BTreeSet<String>,
    intrinsic_effs: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } if method == INVOKE_METHOD => {
            collect_expr_direct_calls_and_effects(receiver, ctx, callees, intrinsic_effs);
            for arg in args {
                collect_expr_direct_calls_and_effects(arg, ctx, callees, intrinsic_effs);
            }
            if let ExprKind::Var(name) = &receiver.kind {
                if let Some(effects) = ctx.callbacks.get(name) {
                    intrinsic_effs.extend(effects.iter().cloned());
                }
            }
        }
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                collect_expr_direct_calls_and_effects(a, ctx, callees, intrinsic_effs);
            }
            if let Some((target, _)) = items::spawn_target(callee, args) {
                callees.insert(target.to_string());
            }
            if matches!(callee.as_str(), "mem.free" | "mem.realloc") {
                intrinsic_effs.insert("mem".to_string());
                let owned = match args.first().map(|a| &a.kind) {
                    Some(ExprKind::Var(b)) => ctx.alloc_vars.remove(b),
                    _ => false,
                };
                if !owned || callee == "mem.realloc" {
                    intrinsic_effs.insert("raw_mem".to_string());
                }
            } else if matches!(
                callee.as_str(),
                "mem.load_u8"
                    | "mem.store_u8"
                    | "mem.load_i64"
                    | "mem.store_i64"
                    | "mem.load_u64"
                    | "mem.store_u64"
            ) {
                let is_tracked_alloc = matches!(
                    args.first().map(|a| &a.kind),
                    Some(ExprKind::Var(b)) if ctx.alloc_vars.contains(b)
                );
                if ctx.fn_declares_raw_mem || !is_tracked_alloc {
                    intrinsic_effs.insert("raw_mem".to_string());
                } else {
                    intrinsic_effs.insert("mem".to_string());
                }
            } else {
                let reqs = intrinsic_required_effects(callee);
                if pal::system_call(callee) {
                    callees.insert(callee.clone());
                }
                if !reqs.is_empty() {
                    for eff in reqs {
                        intrinsic_effs.insert((*eff).to_string());
                    }
                } else {
                    callees.insert(callee.clone());
                }
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut stack = vec![expr];
            while let Some(cur) = stack.pop() {
                if let ExprKind::BinOp(_, l, r) = &cur.kind {
                    stack.push(r);
                    stack.push(l);
                } else {
                    collect_expr_direct_calls_and_effects(cur, ctx, callees, intrinsic_effs);
                }
            }
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            collect_expr_direct_calls_and_effects(x, ctx, callees, intrinsic_effs);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                collect_expr_direct_calls_and_effects(x, ctx, callees, intrinsic_effs);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            let mut provided = BTreeSet::new();
            for (fname, v) in fields {
                provided.insert(fname.as_str());
                collect_expr_direct_calls_and_effects(v, ctx, callees, intrinsic_effs);
            }
            let qualified = format!("{}::{}", ctx.fn_crate, name);
            let struct_defaults = ctx.struct_defaults;
            let defaults = struct_defaults
                .get_key_value(&qualified)
                .or_else(|| struct_defaults.get_key_value(name));
            if let Some((key, defaults)) = defaults {
                let mut queue = ctx.default_queue.borrow_mut();
                for (field, value) in defaults {
                    if !provided.contains(field.as_str()) && queue.seen.insert((key, field)) {
                        queue.pending.push(value);
                    }
                }
            }
        }
        ExprKind::Index(a, i) => {
            collect_expr_direct_calls_and_effects(a, ctx, callees, intrinsic_effs);
            collect_expr_direct_calls_and_effects(i, ctx, callees, intrinsic_effs);
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            collect_expr_direct_calls_and_effects(p, ctx, callees, intrinsic_effs);
        }
        ExprKind::Quantifier { .. }
        | ExprKind::Closure(_)
        | ExprKind::Int(_)
        | ExprKind::RefSubject(_)
        | ExprKind::SpecInt(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::EnumVariant { payload: None, .. }
        | ExprKind::NewResource { .. }
        | ExprKind::MethodCall { .. }
        | ExprKind::Try(_)
        | ExprKind::IfExpr { .. }
        | ExprKind::MatchExpr { .. } => {}
    }
}

pub fn callable_bound<'a>(f: &'a FnDecl, ty: &Type) -> Option<&'a CallableBound> {
    let Type::TypeParam(param) = ty else {
        return None;
    };
    f.type_bounds
        .iter()
        .find(|(name, _)| name == param)?
        .1
        .iter()
        .find_map(Bound::callable)
}

const IFACE_CALL: &str = "__iface::";

fn iface_method_key(iface: &IfaceDecl, method: &str) -> String {
    let callee = format!("{}{}::{}", IFACE_CALL, iface.name, method);
    if iface.crate_name.is_empty() {
        callee
    } else {
        format!("{}::{}", iface.crate_name, callee)
    }
}

fn iface_method_keys(prog: &Program, caller_crate: &str, callee: &str) -> Vec<String> {
    let Some((name, method)) = callee
        .strip_prefix(IFACE_CALL)
        .and_then(|c| c.rsplit_once("::"))
    else {
        return Vec::new();
    };
    let flat = |n: &str| n.replace("::", "__");
    let named: Vec<&IfaceDecl> = prog
        .ifaces
        .iter()
        .filter(|i| {
            flat(&i.name) == flat(name)
                || flat(&format!("{}::{}", i.crate_name, i.name)) == flat(name)
        })
        .collect();
    let own: Vec<&IfaceDecl> = named
        .iter()
        .copied()
        .filter(|i| i.crate_name == caller_crate)
        .collect();
    let chosen = if own.is_empty() { named } else { own };
    chosen
        .into_iter()
        .map(|i| iface_method_key(i, method))
        .collect()
}

/// Computes deterministic direct & transitive effect maps for every function in `prog`.
///
/// Each function is indexed by its canonical key (`crate::name` when `crate_name` is non-empty,
/// else `name`) as well as its unqualified `name` when unambiguous.
pub fn compute_transitive_effects(
    prog: &Program,
    sealed: &BTreeMap<String, BTreeSet<String>>,
    root_crate: &str,
    generics: &Generics,
) -> (
    BTreeMap<String, BTreeSet<String>>,
    BTreeMap<String, FnEffects>,
) {
    effects_of(
        prog,
        prog.functions.iter().map(|f| (f, &[][..])),
        sealed,
        root_crate,
        generics,
        &CrateCapPolicy::default(),
    )
    .maps()
}

pub struct EffectAnalysis {
    pub direct: BTreeMap<String, BTreeSet<String>>,
    pub transitive: BTreeMap<String, FnEffects>,
    pub pal: pal::Boundaries,
}

impl EffectAnalysis {
    fn maps(
        self,
    ) -> (
        BTreeMap<String, BTreeSet<String>>,
        BTreeMap<String, FnEffects>,
    ) {
        (self.direct, self.transitive)
    }
}

impl items::Items<'_> {
    pub fn effects(
        &self,
        sealed: &BTreeMap<String, BTreeSet<String>>,
        root_crate: &str,
    ) -> (
        BTreeMap<String, BTreeSet<String>>,
        BTreeMap<String, FnEffects>,
    ) {
        effects_of(
            self.program,
            self.functions(),
            sealed,
            root_crate,
            &self.generics,
            &CrateCapPolicy::default(),
        )
        .maps()
    }

    pub fn analyze_effects(&self, policy: &CrateCapPolicy) -> EffectAnalysis {
        effects_of(
            self.program,
            self.functions(),
            &policy.sealed,
            &policy.crate_name,
            &self.generics,
            policy,
        )
    }
}

fn effects_of<'p>(
    prog: &'p Program,
    functions: impl Iterator<Item = (&'p FnDecl, &'p [Stmt])> + Clone,
    sealed: &BTreeMap<String, BTreeSet<String>>,
    root_crate: &str,
    generics: &Generics,
    policy: &CrateCapPolicy,
) -> EffectAnalysis {
    // Map lookup names (both `crate::name` and unqualified `name`) -> canonical key.
    let mut name_to_key: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_ret_is_slice: BTreeSet<String> = BTreeSet::new();
    let mut fn_ret_struct: BTreeMap<String, String> = BTreeMap::new();
    for (f, _) in functions.clone() {
        let key = fn_canonical_key(f);
        name_to_key.insert(key.clone(), key.clone());
        name_to_key
            .entry(f.name.clone())
            .or_insert_with(|| key.clone());
        if matches!(f.ret_ty, Type::Slice(_)) {
            fn_ret_is_slice.insert(key);
        } else if let Type::Struct(ref sname) = f.ret_ty {
            fn_ret_struct.insert(key, sname.clone());
        }
    }

    let mut struct_fields: BTreeMap<String, BTreeMap<String, Type>> = BTreeMap::new();
    let mut struct_defaults: BTreeMap<String, Vec<(String, Expr)>> = BTreeMap::new();
    for s in &prog.structs {
        let mut fmap = BTreeMap::new();
        for (fname, fty) in &s.fields {
            fmap.insert(fname.clone(), fty.clone());
        }
        struct_fields.insert(s.name.clone(), fmap.clone());
        if !s.crate_name.is_empty() {
            struct_fields.insert(format!("{}::{}", s.crate_name, s.name), fmap);
        }
        let defs: Vec<(String, Expr)> = s
            .fields
            .iter()
            .zip(s.defaults.iter())
            .filter_map(|((fname, _), def_opt)| {
                def_opt.as_ref().map(|e| (fname.clone(), e.clone()))
            })
            .collect();
        if !defs.is_empty() {
            struct_defaults.insert(s.name.clone(), defs.clone());
            if !s.crate_name.is_empty() {
                struct_defaults.insert(format!("{}::{}", s.crate_name, s.name), defs);
            }
        }
    }

    let mut enum_slice_variants: BTreeSet<(String, String)> = BTreeSet::new();
    let mut enum_struct_variants: BTreeMap<(String, String), String> = BTreeMap::new();
    for e in &prog.enums {
        for v in &e.variants {
            if matches!(v.payload, Some(Type::Slice(_))) {
                enum_slice_variants.insert((e.name.clone(), v.name.clone()));
                if !e.crate_name.is_empty() {
                    enum_slice_variants
                        .insert((format!("{}::{}", e.crate_name, e.name), v.name.clone()));
                }
            } else if let Some(Type::Struct(ref sname)) = v.payload {
                enum_struct_variants.insert((e.name.clone(), v.name.clone()), sname.clone());
                if !e.crate_name.is_empty() {
                    enum_struct_variants.insert(
                        (format!("{}::{}", e.crate_name, e.name), v.name.clone()),
                        sname.clone(),
                    );
                }
            }
        }
    }

    let proofs = word_own::ProofCalls::new(prog);
    let enum_variants = enum_variants(prog);
    let mut direct_effs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut direct_callees: BTreeMap<String, BTreeSet<(String, bool)>> = BTreeMap::new();
    let mut instances_of: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for (f, _) in functions.clone() {
        if let Some(origin) = &f.mono_origin {
            instances_of
                .entry(origin)
                .or_default()
                .push(fn_canonical_key(f));
        }
    }

    for (f, implicit) in functions.clone() {
        let key = fn_canonical_key(f);
        if f.is_proof() {
            direct_effs.insert(key.clone(), BTreeSet::new());
            direct_callees.insert(key, BTreeSet::new());
            continue;
        }
        let mut effs: BTreeSet<String> = f.effects.iter().cloned().collect();
        if let Some(op) = policy.pal_constructors.get(&key) {
            effs.insert(op.effect().to_owned());
        }
        let mut raw_callees = BTreeSet::new();
        let mut slice_vars = BTreeSet::new();
        let mut var_structs = BTreeMap::new();
        for p in &f.params {
            if matches!(p.ty, Type::Slice(_)) {
                slice_vars.insert(p.name.clone());
            } else if let Type::Struct(ref sname) = p.ty {
                var_structs.insert(p.name.clone(), sname.clone());
            }
        }
        let default_queue = RefCell::new(DefaultQueue::default());
        let mut ctx = CapCollectCtx {
            function: f,
            callbacks: BTreeMap::new(),
            proofs: &proofs,
            fn_crate: &f.crate_name,
            fn_declares_raw_mem: effs.contains("raw_mem"),
            fn_ret_is_slice: &fn_ret_is_slice,
            fn_ret_struct: &fn_ret_struct,
            name_to_key: &name_to_key,
            enum_slice_variants: &enum_slice_variants,
            enum_struct_variants: &enum_struct_variants,
            struct_fields: &struct_fields,
            struct_defaults: &struct_defaults,
            enum_variants: &enum_variants,
            default_queue: &default_queue,
            slice_vars,
            var_structs,
            alloc_vars: BTreeSet::new(),
            shadowed_allocs: BTreeMap::new(),
            breaks: MayFacts::default(),
        };
        for p in &f.params {
            ctx.bind_callback(&p.name, &p.ty, None);
        }
        for s in f.body.iter().chain(implicit) {
            collect_stmt_direct_calls_and_effects(s, &mut ctx, &mut raw_callees, &mut effs);
        }
        loop {
            let Some(value) = default_queue.borrow_mut().pending.pop() else {
                break;
            };
            collect_expr_direct_calls_and_effects(value, &mut ctx, &mut raw_callees, &mut effs);
        }
        let mut resolved: BTreeSet<(String, bool)> = BTreeSet::new();
        for c in raw_callees {
            if pal::system_call(&c) {
                resolved.insert((c, false));
                continue;
            }
            let same_crate = format!("{}::{}", f.crate_name, c);
            if !f.crate_name.is_empty()
                && !c.contains("::")
                && name_to_key.contains_key(&same_crate)
            {
                resolved.insert((same_crate, false));
            } else if let Some(target) = name_to_key.get(&c) {
                resolved.insert((target.clone(), false));
            } else if c.starts_with(IFACE_CALL) {
                resolved.extend(
                    iface_method_keys(prog, &f.crate_name, &c)
                        .into_iter()
                        .map(|k| (k, false)),
                );
            } else {
                let instances = instances_of.get(c.as_str()).into_iter().flatten();
                resolved.extend(instances.map(|k| (k.clone(), true)));
            }
        }
        direct_effs.insert(key.clone(), effs);
        direct_callees.insert(key, resolved);
    }

    let crate_of: BTreeMap<String, &str> = functions
        .map(|(f, _)| {
            let name = if f.crate_name.is_empty() {
                root_crate
            } else {
                &f.crate_name
            };
            (fn_canonical_key(f), name)
        })
        .collect();

    let mut effects: BTreeMap<String, FnEffects> = BTreeMap::new();
    for (k, effs) in &direct_effs {
        let origin = crate_of.get(k).copied().unwrap_or(root_crate);
        let own = effs
            .iter()
            .map(|e| {
                (
                    EffectSource {
                        effect: e.clone(),
                        origin: origin.to_string(),
                        via_type: None,
                    },
                    None,
                )
            })
            .collect();
        effects.insert(k.clone(), own);
    }

    for iface in &prog.ifaces {
        let origin = if iface.crate_name.is_empty() {
            root_crate
        } else {
            &iface.crate_name
        };
        for m in &iface.methods {
            let declared = m.effects.iter().map(|e| {
                (
                    EffectSource {
                        effect: e.clone(),
                        origin: origin.to_string(),
                        via_type: None,
                    },
                    None,
                )
            });
            effects
                .entry(iface_method_key(iface, &m.name))
                .or_default()
                .extend(declared);
        }
    }

    let mut callers: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (k, callees) in &direct_callees {
        for (callee_key, _) in callees {
            callers.entry(callee_key).or_default().push(k);
        }
    }
    let mut current: BTreeSet<&str> = direct_callees.keys().map(String::as_str).collect();
    let mut next: BTreeSet<&str> = BTreeSet::new();
    while !current.is_empty() {
        while let Some(k) = current.pop_first() {
            let caller = crate_of.get(k).copied().unwrap_or(root_crate);
            let mut additions: Vec<(EffectSource, String)> = Vec::new();
            for (callee_key, for_template) in &direct_callees[k] {
                let Some(callee_effects) = effects.get(callee_key) else {
                    continue;
                };
                let argument = generics.dropped_argument(k, callee_key);
                for source in callee_effects.keys() {
                    if sealed_across(sealed, caller, &source.origin, &source.effect)
                        || (*for_template && generics.inherited(callee_key, source))
                    {
                        continue;
                    }
                    let mut source = source.clone();
                    if let Some(dropped) = argument.filter(|_| !generics.inherited(k, &source)) {
                        source.via_type = Some(dropped.to_string());
                    }
                    additions.push((source, callee_key.clone()));
                }
            }
            let mut changed = false;
            let mine = effects.entry(k.to_string()).or_default();
            for (source, via) in additions {
                mine.entry(source).or_insert_with(|| {
                    changed = true;
                    Some(via)
                });
            }
            if changed {
                for caller_key in callers.get(k).into_iter().flatten().copied() {
                    if caller_key > k {
                        current.insert(caller_key);
                    } else {
                        next.insert(caller_key);
                    }
                }
            }
        }
        std::mem::swap(&mut current, &mut next);
    }

    let pal = pal::Boundaries::inspect(prog, policy, &direct_callees, &effects);
    EffectAnalysis {
        direct: direct_effs,
        transitive: effects,
        pal,
    }
}

fn charged_effects(
    fn_key: &str,
    fn_effects: &BTreeMap<String, FnEffects>,
    generics: &Generics,
) -> BTreeMap<String, Option<String>> {
    let mut charged = BTreeMap::new();
    for (source, via) in fn_effects.get(fn_key).into_iter().flatten() {
        if !generics.inherited(fn_key, source) {
            let first = charged
                .entry(source.effect.clone())
                .or_insert_with(|| via.clone());
            if via.is_none() {
                *first = None;
            }
        }
    }
    charged
}

pub fn fn_budget_violations(
    f: &FnDecl,
    crate_label: &str,
    allowed: &BTreeSet<String>,
    fn_effects: &BTreeMap<String, FnEffects>,
    generics: &Generics,
) -> Vec<EffectBudgetViolation> {
    charged_effects(&fn_canonical_key(f), fn_effects, generics)
        .into_iter()
        .filter(|(effect, _)| !effect_permitted_by_budget(allowed, effect))
        .map(|(effect, via_callee)| {
            let action = match &via_callee {
                Some(callee) => format!("remove call to `{}` from `{}`", callee, f.name),
                None => format!("remove `eff {{ {} }}` from `{}`", effect, f.name),
            };
            let fix_hint = format!(
                "{} or add \"{}\" to crate `{}` allowed_effects in word.toml",
                action, effect, crate_label
            );
            EffectBudgetViolation {
                crate_name: crate_label.to_string(),
                fn_name: f.name.clone(),
                effect,
                via_callee,
                span: f.span,
                fix_hint,
            }
        })
        .collect()
}

/// Audits direct & transitive effects per crate across a program and flags every capability budget violation.
///
/// Intended for `wordc ws audit` and security policy verification.
pub fn audit_program_effects(
    prog: &Program,
    budgets: &BTreeMap<String, BTreeSet<String>>,
) -> EffectAuditReport {
    audit_program_effects_sealed(prog, budgets, &BTreeMap::new())
}

/// [`audit_program_effects`] for a workspace in which some crates seal effects.
pub fn audit_program_effects_sealed(
    prog: &Program,
    budgets: &BTreeMap<String, BTreeSet<String>>,
    sealed: &BTreeMap<String, BTreeSet<String>>,
) -> EffectAuditReport {
    let mut policy = CrateCapPolicy::from_budgets(budgets.clone());
    policy.sealed = sealed.clone();
    audit_program_effects_with_policy(prog, &policy)
}

pub fn audit_program_effects_with_policy(
    prog: &Program,
    policy: &CrateCapPolicy,
) -> EffectAuditReport {
    let budgets = &policy.crate_budgets;
    let sealed = &policy.sealed;
    let (items, _) = crate::items::build(prog);
    let EffectAnalysis {
        direct: fn_direct_effects,
        transitive: fn_effects,
        pal,
    } = items.analyze_effects(policy);
    let mut fn_transitive_effects: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for key in fn_direct_effects.keys() {
        let charged = charged_effects(key, &fn_effects, &items.generics);
        fn_transitive_effects.insert(key.clone(), charged.keys().cloned().collect());
    }
    let mut crates: BTreeMap<String, CrateEffectAudit> = BTreeMap::new();
    let mut all_violations: Vec<EffectBudgetViolation> = Vec::new();

    // Ensure every crate listed in `budgets` appears in the report even if it has zero functions.
    for (cname, allowed) in budgets {
        crates.insert(
            cname.clone(),
            CrateEffectAudit {
                crate_name: cname.clone(),
                direct_effects: BTreeSet::new(),
                transitive_effects: BTreeSet::new(),
                allowed_effects: Some(allowed.clone()),
                sealed: sealed.get(cname).cloned().unwrap_or_default(),
                violations: Vec::new(),
            },
        );
    }

    let externs: BTreeSet<String> = items.externs.iter().map(|f| fn_canonical_key(f)).collect();
    for (f, _) in items.functions() {
        let key = fn_canonical_key(f);
        if externs.contains(&key) {
            continue;
        }
        let crate_label = if f.crate_name.is_empty() {
            if budgets.contains_key("") {
                String::new()
            } else {
                "root".to_string()
            }
        } else {
            f.crate_name.clone()
        };

        let budget = policy.budget_for_crate(&f.crate_name);

        let entry = crates
            .entry(crate_label.clone())
            .or_insert_with(|| CrateEffectAudit {
                crate_name: crate_label.clone(),
                direct_effects: BTreeSet::new(),
                transitive_effects: BTreeSet::new(),
                allowed_effects: budget.cloned(),
                sealed: sealed.get(&crate_label).cloned().unwrap_or_default(),
                violations: Vec::new(),
            });

        if let Some(d_effs) = fn_direct_effects.get(&key) {
            entry.direct_effects.extend(d_effs.iter().cloned());
        }
        if let Some(t_effs) = fn_transitive_effects.get(&key) {
            entry.transitive_effects.extend(t_effs.iter().cloned());
        }

        if let Some(allowed) = budget {
            let found =
                fn_budget_violations(f, &crate_label, allowed, &fn_effects, &items.generics);
            entry.violations.extend(found.iter().cloned());
            all_violations.extend(found);
        }
    }

    for violation in pal.violations {
        if let Some(entry) = crates.get_mut(&violation.crate_name) {
            entry.violations.push(violation.clone());
        }
        all_violations.push(violation);
    }
    let mut entries = pal.entries;
    if !all_violations.is_empty() {
        for entry in entries.values_mut() {
            entry.services.clear();
        }
    }
    let raw_mem_crates = crates
        .values()
        .filter(|c| c.direct_effects.contains("raw_mem"))
        .map(|c| c.crate_name.clone())
        .collect();

    EffectAuditReport {
        pal: entries,
        raw_mem_crates,
        crates,
        fn_direct_effects,
        fn_transitive_effects,
        violations: all_violations,
    }
}

#[cfg(test)]
mod tests;
