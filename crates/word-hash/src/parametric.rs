use crate::{proof_name, ProgramIndex};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    ops::Range,
    sync::Arc,
};
use word_ast::{DropInfo, FnDecl, Ownership, Type};
use word_hir::{
    canonical_key, DefId, HirCallTarget, HirDrop, HirExpr, HirExprKind as E, HirFn, HirLocal,
    HirParam, HirProgram, HirStmt, HirStmtKind as S, HirTy,
};

#[derive(Clone, Default)]
struct Symbols {
    types: BTreeMap<String, String>,
    functions: BTreeMap<String, String>,
    local: Option<(String, String)>,
    abstracted: BTreeSet<String>,
    layouts: BTreeMap<String, (u64, u64)>,
    callbacks: BTreeSet<String>,
    forwarded: BTreeMap<String, Range<usize>>,
}

#[derive(Clone, Default)]
pub struct ProofTypes(Option<Arc<Symbols>>);

impl ProofTypes {
    pub fn with_local_owner(mut self, f: &FnDecl) -> Self {
        let symbols = Arc::make_mut(self.0.get_or_insert_with(Arc::default));
        symbols.local = Some((f.crate_name.clone(), f.name.clone()));
        self
    }

    pub fn owner<'a>(&self, owner: &'a str, name: &str) -> &'a str {
        if self.local(owner, name) {
            "$local"
        } else {
            owner
        }
    }

    fn local(&self, owner: &str, name: &str) -> bool {
        self.0
            .as_ref()
            .and_then(|s| s.local.as_ref())
            .is_some_and(|(c, n)| c == owner && n == name)
    }

    pub fn with_forwarded_captures(mut self, slots: BTreeMap<String, Range<usize>>) -> Self {
        if !slots.is_empty() {
            Arc::make_mut(self.0.get_or_insert_with(Arc::default)).forwarded = slots;
        }
        self
    }

    pub fn forwarded_captures(&self, key: &str) -> Range<usize> {
        self.0
            .as_ref()
            .and_then(|s| s.forwarded.get(key))
            .cloned()
            .unwrap_or_default()
    }

    pub fn forwarded_callback_owner(&self, owner: &str) -> bool {
        self.0.as_ref().is_some_and(|symbols| {
            symbols.forwarded.keys().any(|key| {
                let (origin, name) = key.split_once("::").unwrap_or(("", key));
                origin == owner && word_ast::is_closure_body_name(name)
            })
        })
    }

    pub(crate) fn capture_slots(&self, f: &FnDecl) -> Range<usize> {
        if self.0.as_ref().is_none_or(|s| s.forwarded.is_empty()) {
            return 0..0;
        }
        let slots = self.forwarded_captures(&canonical_key(&f.crate_name, &f.name));
        if (slots.start == 0 && word_ast::is_closure_body_name(&f.name)
            || slots.end == f.params.len() && word_ast::is_static_instance_name(&f.name))
            && f.params.get(slots.clone()).is_some_and(|params| {
                params.iter().all(|p| {
                    matches!(p.ownership, Ownership::Copy | Ownership::View)
                        && p.refinement.is_none()
                })
            })
        {
            slots
        } else {
            0..0
        }
    }

    pub(crate) fn proof_params<'a>(&self, f: &'a FnDecl) -> &'a [word_ast::Param] {
        let slots = self.capture_slots(f);
        if slots.start == 0 {
            &f.params[slots.end..]
        } else {
            &f.params[..slots.start]
        }
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    pub fn ty<'a>(&'a self, key: &'a str) -> &'a str {
        self.0
            .as_ref()
            .and_then(|s| s.types.get(key))
            .map_or(key, String::as_str)
    }

    pub(crate) fn abstracted(&self, key: &str) -> bool {
        self.0.as_ref().is_some_and(|s| s.abstracted.contains(key))
    }

    pub(crate) fn layout(&self, key: &str) -> Option<(u64, u64)> {
        self.0.as_ref()?.layouts.get(self.ty(key)).copied()
    }

    pub(crate) fn erased(&self, key: &str) -> bool {
        self.0.as_ref().is_some_and(|s| s.callbacks.contains(key))
    }

    pub fn function<'a>(&self, key: &'a str) -> Cow<'a, str> {
        if let Some((owner, name)) = key.rsplit_once("::") {
            if self.local(owner, name) {
                return format!("$local::{}", proof_name(name)).into();
            }
            if word_ast::is_closure_body_name(name) && !self.erased(key) {
                return format!("{owner}::$closure").into();
            }
        }
        self.0
            .as_ref()
            .and_then(|s| s.functions.get(key))
            .map_or_else(|| proof_name(key), |s| Cow::Owned(s.clone()))
    }

    pub fn summary(&self, summary: &word_hir::FnSummary) -> Vec<u8> {
        let name = self.function(&summary.canonical_key);
        if name == summary.canonical_key
            && summary.scc_members.iter().all(|k| self.function(k) == *k)
        {
            return summary.canonical_bytes();
        }
        let mut normalized = summary.clone();
        let slots = self.forwarded_captures(&summary.canonical_key);
        if !slots.is_empty() {
            normalized.derefs_params.retain(|i| !slots.contains(i));
            normalized
                .derefs_param_fields
                .retain(|i, _| !slots.contains(i));
            if self.erased(&summary.canonical_key) {
                normalized.direct_effects.clear();
                normalized.transitive_effects.clear();
            }
        }
        normalized.canonical_key = name.into_owned();
        normalized.scc_members = summary
            .scc_members
            .iter()
            .map(|s| self.function(s).into_owned())
            .collect();
        if normalized.scc_members.len() != summary.scc_members.len() {
            return summary.canonical_bytes();
        }
        normalized.canonical_bytes()
    }
}

fn nominal(ty: &HirTy) -> Option<DefId> {
    match ty {
        HirTy::Struct(id, _) | HirTy::Enum(id, _) => Some(*id),
        _ => None,
    }
}

fn observes_statements(
    hir: &HirProgram,
    body: &[HirStmt],
    locals: &[HirLocal],
    params: &[HirParam],
    id: DefId,
) -> bool {
    let mut stack = vec![body];
    while let Some(block) = stack.pop() {
        for stmt in block {
            match &stmt.kind {
                S::Match { scrutinee, arms }
                | S::LetMatch {
                    scrutinee, arms, ..
                } => {
                    if nominal(&scrutinee.ty) == Some(id) {
                        return true;
                    }
                    stack.extend(arms.iter().map(|a| a.body.as_slice()));
                }
                S::FieldAssign { root, fields, .. } | S::ElemStore { root, fields, .. } => {
                    let word_hir::HirVarRef::Local(local) = root else {
                        return true;
                    };
                    let Some(mut ty) = locals
                        .iter()
                        .find(|x| x.id == *local)
                        .map(|x| &x.ty)
                        .or_else(|| params.iter().find(|x| x.local == *local).map(|x| &x.ty))
                    else {
                        return true;
                    };
                    for field in fields {
                        let Some(base) = nominal(ty) else { return true };
                        if base == id {
                            return true;
                        }
                        let Some((_, next)) = hir
                            .struct_by_def(base)
                            .and_then(|s| s.fields.iter().find(|(n, _)| n == field))
                        else {
                            return true;
                        };
                        ty = next;
                    }
                }
                S::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    stack.push(then_body);
                    stack.push(else_body);
                }
                S::While {
                    test_prefix, body, ..
                } => {
                    stack.push(test_prefix);
                    stack.push(body);
                }
                _ => {}
            }
        }
    }
    false
}

#[derive(Clone, Copy)]
enum Observer<'a> {
    Function(&'a HirFn),
    Drop(&'a HirDrop),
}

enum Observation {
    None,
    Layout,
    Semantic,
}

pub(crate) fn layout_operation(name: &str) -> bool {
    name.starts_with("mem.") || matches!(name, "slice.ptr" | "str.ptr" | "slice.as_bytes")
}

fn observation(
    index: &ProgramIndex<'_>,
    hir: &HirProgram,
    roots: &[Observer<'_>],
    id: DefId,
    erased: &impl Fn(&HirFn, &HirFn) -> bool,
) -> Observation {
    let mut stack = roots.to_vec();
    let mut seen = BTreeSet::new();
    let mut result = Observation::None;
    while let Some(observer) = stack.pop() {
        let (def, body, locals, params) = match observer {
            Observer::Function(f) => (f.def_id, &f.body, &f.locals, f.params.as_slice()),
            Observer::Drop(d) => (d.def, &d.body, &d.locals, &[][..]),
        };
        if !seen.insert(def) {
            continue;
        }
        if observes_statements(hir, body, locals, params, id) {
            return Observation::Semantic;
        }
        let mut unsafe_use = false;
        let mut layout_use = false;
        let mut visit = |e: &HirExpr| {
            let is = |t: &HirTy| nominal(t) == Some(id);
            unsafe_use |= match &e.kind {
                E::FieldAccess(base, _)
                | E::Match {
                    scrutinee: base, ..
                } => is(&base.ty),
                E::StructLit { def, .. } | E::EnumVariant { def, .. } => {
                    *def == Some(id) || is(&e.ty)
                }
                E::BinOp(_, l, r) => is(&l.ty) || is(&r.ty),
                E::Call { target, .. } | E::MethodCall { target, .. } => match target {
                    HirCallTarget::Direct(callee, _) => {
                        if let Some(next) = hir.fn_by_def(*callee) {
                            if !matches!(observer, Observer::Function(caller) if erased(caller, next))
                            {
                                stack.push(Observer::Function(next));
                            }
                            false
                        } else {
                            true
                        }
                    }
                    HirCallTarget::Intrinsic(_, name, _) => {
                        layout_use |= layout_operation(name);
                        false
                    }
                    _ => true,
                },
                E::Closure { .. } => true,
                _ => false,
            };
        };
        match observer {
            Observer::Function(f) => f.visit_proof_expressions(&mut visit),
            Observer::Drop(d) => d.visit_proof_expressions(&mut visit),
        }
        if unsafe_use {
            return Observation::Semantic;
        }
        if layout_use {
            let modular = matches!(observer, Observer::Function(f)
                if !roots.iter().any(|root| matches!(root, Observer::Function(r) if r.def_id == def))
                && !f.is_proof()
                && f.type_params.is_empty()
                && f.ret_ownership != Ownership::Inout
                && !matches!(f.ret_ty, HirTy::Slice(_))
                && index.fn_by_name.get(&canonical_key(&f.crate_name, &f.name))
                    .is_some_and(|decls| matches!(decls.as_slice(), [(decl, _)] if !decl.effects.is_empty())));
            if !modular {
                result = Observation::Layout;
            }
        }
    }
    result
}

impl ProgramIndex<'_> {
    pub fn proof_types(&self, hir: &HirProgram, drop_info: &DropInfo, f: &FnDecl) -> ProofTypes {
        self.proof_types_with_layout(hir, drop_info, f, |_| None)
    }

    pub fn proof_types_with_layout(
        &self,
        hir: &HirProgram,
        drop_info: &DropInfo,
        f: &FnDecl,
        layout: impl Fn(&Type) -> Option<(u64, u64)>,
    ) -> ProofTypes {
        self.proof_types_with_callbacks(hir, drop_info, f, layout, |_, _| false)
    }

    pub fn proof_types_with_callbacks(
        &self,
        hir: &HirProgram,
        drop_info: &DropInfo,
        f: &FnDecl,
        layout: impl Fn(&Type) -> Option<(u64, u64)>,
        erased: impl Fn(&HirFn, &HirFn) -> bool,
    ) -> ProofTypes {
        let erasable = |caller: &HirFn, next: &HirFn| {
            word_ast::is_closure_body_name(&next.name)
                && !next.is_proof()
                && next.requires.is_empty()
                && next.ensures.is_empty()
                && next.decreases.is_none()
                && next.ret_refinement.is_none()
                && next.params.iter().all(|p| p.refinement.is_none())
                && self
                    .fn_by_name
                    .get(&next.name)
                    .is_some_and(|v| v.len() == 1 && v[0].0.effects.iter().all(|e| e == "mem"))
                && erased(caller, next)
        };
        let mut roots = Vec::new();
        let mut client = word_ast::is_closure_body_name(&f.name);
        let mut locals = Vec::new();
        if f.name.starts_with("drop$") {
            let Some(Type::Struct(name) | Type::Enum(name)) = f.params.first().map(|p| &p.ty)
            else {
                return ProofTypes::default();
            };
            let Some(id) = hir.defs.lookup_type(&f.crate_name, name) else {
                return ProofTypes::default();
            };
            if !f.body.is_empty() && hir.drop_for_type(id).is_none() {
                return ProofTypes::default();
            }
            let mut pending = vec![id];
            let mut visited = BTreeSet::new();
            while let Some(base) = pending.pop() {
                if !visited.insert(base) {
                    continue;
                }
                if let Some(drop) = hir.drop_for_type(base) {
                    roots.push(Observer::Drop(drop));
                }
                if let Some(s) = hir.struct_by_def(base) {
                    pending.extend(s.fields.iter().filter_map(|(_, ty)| nominal(ty)));
                }
                if let Some(e) = hir.enum_by_def(base) {
                    pending.extend(
                        e.variants
                            .iter()
                            .filter_map(|v| nominal(v.payload.as_ref()?)),
                    );
                }
            }
        } else {
            let Some(root) = hir.fn_by_name(&f.crate_name, &f.name) else {
                return ProofTypes::default();
            };
            if f.mono_origin.is_none() {
                root.visit_proof_expressions(|expr| {
                    if let E::Call {
                        target: HirCallTarget::Direct(id, _),
                        ..
                    } = &expr.kind
                    {
                        client |= word_ast::is_static_instance_name(&hir.defs.get(*id).name);
                    }
                });
                if !client {
                    return ProofTypes::default();
                }
            }
            if client {
                locals.extend(root.locals.iter().map(|l| l.ty.to_ast(&hir.defs)));
            }
            roots.push(Observer::Function(root));
        }
        let mut pending: Vec<_> = f
            .params
            .iter()
            .map(|p| &p.ty)
            .chain([&f.ret_ty])
            .chain(&locals)
            .rev()
            .collect();
        let mut seen = BTreeSet::new();
        let mut symbols = Symbols::default();
        let mut params = BTreeMap::new();
        while let Some(ty) = pending.pop() {
            let name = match ty {
                Type::Array(t, _) | Type::Slice(t) => {
                    pending.push(t);
                    continue;
                }
                Type::Generic { args, .. } => {
                    pending.extend(args.iter().rev());
                    continue;
                }
                Type::Struct(n) | Type::Enum(n) => n,
                _ => continue,
            };
            if !seen.insert(name) {
                continue;
            }
            let Some(id) = hir.defs.lookup_type(&f.crate_name, name) else {
                continue;
            };
            let def = hir.defs.get(id);
            let short = &def.name;
            let scalar = |t: &Type| t.is_numeric() || matches!(t, Type::Bool | Type::Unit);
            let opaque = if let Some([s]) = self.struct_map.get(short).map(Vec::as_slice) {
                if s.mono_origin.is_some() {
                    pending.extend(s.instance_args.iter().rev());
                    continue;
                }
                if !s.invariants.is_empty()
                    || !s.models.is_empty()
                    || s.field_ranges.iter().any(Option::is_some)
                    || s.defaults.iter().any(Option::is_some)
                    || !s.view_fields.is_empty()
                    || !s.fields.iter().all(|(_, t)| scalar(t))
                {
                    continue;
                }
                s.is_opaque
            } else if let Some([e]) = self.enum_map.get(short).map(Vec::as_slice) {
                if e.mono_origin.is_some() {
                    pending.extend(e.variants.iter().rev().filter_map(|v| v.payload.as_ref()));
                    continue;
                }
                if !e
                    .variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .all(scalar)
                {
                    continue;
                }
                false
            } else {
                continue;
            };
            if self.drop_map.contains_key(short.as_str())
                || drop_info.needs_drop(ty)
                || self
                    .iface_impls
                    .iter()
                    .any(|i| crate::index::last_segment(&i.target_base) == short)
                || drop_info.is_move_only(ty)
            {
                continue;
            }
            let concrete = layout(ty);
            let slot = if client {
                let Some([s]) = self.struct_map.get(short).map(Vec::as_slice) else {
                    continue;
                };
                if opaque || s.crate_name != f.crate_name {
                    continue;
                }
                let mut shape = (*s).clone();
                shape.name.clear();
                shape.crate_name.clear();
                let mut hash = crate::DomainHasher::new("WORD_LOCAL_RECORD_1");
                crate::decls::hash_struct_decl(&mut hash, &shape);
                format!("$record{}_{}", params.len(), hash.finish_hex())
            } else {
                match observation(self, hir, &roots, id, &erasable) {
                    Observation::Semantic => continue,
                    Observation::None => {
                        format!("$T{}:true:{opaque}:{}", params.len(), ty.is_linear())
                    }
                    Observation::Layout => {
                        if !matches!(ty, Type::Struct(_)) {
                            continue;
                        }
                        let Some((size @ 1.., align @ 1..)) = concrete else {
                            continue;
                        };
                        format!("$opaque_sz{size}_al{align}_{}:{opaque}", params.len())
                    }
                }
            };
            if let Some(pair @ (1.., 1..)) = concrete {
                symbols.layouts.insert(slot.clone(), pair);
            }
            params.insert(short.as_str(), slot.clone());
            for original in [short.clone(), canonical_key(&def.crate_name, short)] {
                symbols.abstracted.insert(original.clone());
                symbols.types.insert(original, slot.clone());
            }
        }
        if let [Observer::Function(caller)] = roots.as_slice() {
            caller.visit_proof_expressions(|expr| {
                let E::Call {
                    target: HirCallTarget::Direct(id, _),
                    ..
                } = &expr.kind
                else {
                    return;
                };
                let Some(next) = hir.fn_by_def(*id) else {
                    return;
                };
                if erasable(caller, next) {
                    symbols.callbacks.insert(next.name.clone());
                    symbols
                        .callbacks
                        .insert(canonical_key(&next.crate_name, &next.name));
                }
            });
        }
        if params.is_empty() {
            return if symbols.callbacks.is_empty() {
                ProofTypes::default()
            } else {
                ProofTypes(Some(Arc::new(symbols)))
            };
        }
        let rename = |name: &str, origin: &str| -> Option<String> {
            let suffix = name.strip_prefix(origin)?.strip_prefix("__")?;
            let mut rest = suffix;
            let mut mapped = String::new();
            while !rest.is_empty() {
                if let Some((name, slot)) = params
                    .iter()
                    .filter(|(name, _)| {
                        rest.strip_prefix(**name)
                            .is_some_and(|tail| tail.is_empty() || tail.starts_with("__"))
                    })
                    .max_by_key(|(name, _)| name.len())
                {
                    mapped.push_str(slot);
                    rest = &rest[name.len()..];
                } else {
                    let (part, tail) = rest.split_at(rest.find("__").unwrap_or(rest.len()));
                    mapped.push_str(part);
                    rest = tail;
                }
                if let Some(tail) = rest.strip_prefix("__") {
                    mapped.push_str("__");
                    rest = tail;
                }
            }
            (mapped != suffix).then(|| format!("{origin}__{mapped}"))
        };
        for (name, owner, origin) in self
            .program
            .structs
            .iter()
            .map(|s| (&s.name, &s.crate_name, &s.mono_origin))
            .chain(
                self.program
                    .enums
                    .iter()
                    .map(|e| (&e.name, &e.crate_name, &e.mono_origin)),
            )
        {
            if let Some(mapped) = origin.as_ref().and_then(|o| rename(name, o)) {
                symbols
                    .types
                    .insert(canonical_key(owner, name), canonical_key(owner, &mapped));
                let drop_name =
                    |ty: &str| format!("drop${}", canonical_key(owner, ty).replace("::", "$"));
                let drop = drop_name(name);
                let alias = drop_name(&mapped);
                symbols
                    .functions
                    .insert(canonical_key(owner, &drop), canonical_key(owner, &alias));
                symbols.functions.insert(drop, alias);
                symbols.types.insert(name.clone(), mapped);
            }
        }
        for decl in &self.program.functions {
            if let Some(mapped) = decl
                .mono_origin
                .as_ref()
                .and_then(|o| rename(&decl.name, o))
            {
                symbols.functions.insert(
                    canonical_key(&decl.crate_name, &decl.name),
                    canonical_key(&decl.crate_name, &mapped),
                );
                symbols.functions.insert(decl.name.clone(), mapped);
            }
        }
        ProofTypes(Some(Arc::new(symbols)))
    }
}
