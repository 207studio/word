use crate::{proof_name, ProgramIndex};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use word_ast::{DropInfo, FnDecl, Type};
use word_hir::{
    canonical_key, DefId, HirCallTarget, HirExprKind as E, HirFn, HirProgram, HirStmtKind as S,
    HirTy,
};

#[derive(Default)]
struct Symbols {
    types: BTreeMap<String, String>,
    functions: BTreeMap<String, String>,
    abstracted: BTreeSet<String>,
}

#[derive(Clone, Default)]
pub struct ProofTypes(Option<Arc<Symbols>>);

impl ProofTypes {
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

    pub fn function<'a>(&self, key: &'a str) -> Cow<'a, str> {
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

fn observes_statements(hir: &HirProgram, f: &HirFn, id: DefId) -> bool {
    let mut stack = vec![f.body.as_slice()];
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
                    let Some(mut ty) = f
                        .locals
                        .iter()
                        .find(|x| x.id == *local)
                        .map(|x| &x.ty)
                        .or_else(|| f.params.iter().find(|x| x.local == *local).map(|x| &x.ty))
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

fn observes(hir: &HirProgram, root: &HirFn, id: DefId) -> bool {
    let mut stack = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(f) = stack.pop() {
        if !seen.insert(f.def_id) {
            continue;
        }
        if observes_statements(hir, f, id) {
            return true;
        }
        let mut layout = false;
        let mut unsafe_use = false;
        f.visit_proof_expressions(|e| {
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
                            stack.push(next);
                            false
                        } else {
                            true
                        }
                    }
                    HirCallTarget::Intrinsic(_, name, _) => {
                        layout |= matches!(name.as_str(), "mem.size_of" | "mem.align_of");
                        false
                    }
                    _ => true,
                },
                E::Closure { .. } => true,
                _ => false,
            };
        });
        if layout {
            if f.def_id == root.def_id
                || f.is_proof()
                || f.ensures.is_empty()
                || hir
                    .summaries
                    .get_for_callee(&f.crate_name, &f.name)
                    .is_none_or(|s| s.transitive_effects.is_empty())
            {
                return true;
            }
            let mut signature = f.clone();
            signature.body.clear();
            signature.visit_proof_expressions(|e|{
                unsafe_use|=matches!(&e.kind,E::Call{target:HirCallTarget::Intrinsic(_,name,_),..} if matches!(name.as_str(),"mem.size_of"|"mem.align_of"));
            });
        }
        if unsafe_use {
            return true;
        }
    }
    false
}

impl ProgramIndex<'_> {
    pub fn proof_types(&self, hir: &HirProgram, drop_info: &DropInfo, f: &FnDecl) -> ProofTypes {
        if f.mono_origin.is_none() || word_ast::is_closure_body_name(&f.name) {
            return ProofTypes::default();
        }
        let Some(root) = hir.fn_by_name(&f.crate_name, &f.name) else {
            return ProofTypes::default();
        };
        let mut pending: Vec<_> = f
            .params
            .iter()
            .map(|p| &p.ty)
            .chain([&f.ret_ty])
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
                || observes(hir, root, id)
            {
                continue;
            }
            let copy = !drop_info.is_move_only(ty);
            let slot = format!("$T{}:{copy}:{opaque}:{}", params.len(), ty.is_linear());
            params.insert(short.as_str(), slot.clone());
            for original in [short.clone(), canonical_key(&def.crate_name, short)] {
                symbols.abstracted.insert(original.clone());
                symbols.types.insert(original, slot.clone());
            }
        }
        if params.is_empty() {
            return ProofTypes::default();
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
