use std::collections::HashMap;

use word_ast::ast::*;

use super::{
    bind_ty, expr_needs_context, impl_names, is_open_owner, may_be_same_type, nominal_type_name,
    strip_module_path, strip_qualifier, substitute_type, ty_has_type_param, unify_type_params,
    BoundMethod, CallSite, MethodImpl, SurfaceResolver,
};

impl SurfaceResolver {
    pub(super) fn lookup_bound_method(
        &self,
        tp_name: &str,
        method: &str,
        bounds: &HashMap<String, Vec<Bound>>,
        span: Span,
    ) -> Result<Option<BoundMethod<'_>>, String> {
        let Some(bs) = bounds.get(tp_name) else {
            return Ok(None);
        };
        let mut found: Vec<BoundMethod<'_>> = Vec::new();
        for b in bs.iter().filter_map(Bound::interface) {
            if b.iface == "Copy" {
                continue;
            }
            let qualified = b.iface.contains("::") || b.iface.contains("__");
            let Some(iface) = self.ifaces.get(&b.iface).or_else(|| {
                if qualified {
                    self.ifaces.get(&b.iface.replace("::", "__"))
                } else {
                    self.ifaces.get(strip_qualifier(&b.iface))
                }
            }) else {
                continue;
            };
            if let Some(m) = iface.methods.iter().find(|m| m.name == method) {
                if !found
                    .iter()
                    .any(|(prev, prev_args, _)| prev.name == iface.name && prev_args == &b.args)
                {
                    found.push((iface, b.args.clone(), m));
                }
            }
        }
        if found.len() > 1 {
            let names: Vec<String> = found.iter().map(|(i, _, _)| i.name.clone()).collect();
            return Err(format!(
                "line {}:{}: ambiguous method `{}` on bounded type parameter `{}` (declared in: {})",
                span.line,
                span.col,
                method,
                tp_name,
                names.join(", ")
            ));
        }
        Ok(found.into_iter().next())
    }

    fn fn_visible_from(&self, fname: &str, caller_crate: &str) -> bool {
        let Some(sig) = self.fn_sigs.get(fname) else {
            return true;
        };
        sig.is_pub
            || sig.crate_name.is_empty()
            || caller_crate.is_empty()
            || sig.crate_name == caller_crate
    }

    fn same_type_name(&self, declared: &str, used: &str) -> bool {
        declared == used
            || declared == used.replace("::", "__")
            || (strip_module_path(declared) == used
                && !self.structs.contains_key(used)
                && !self.enums.contains_key(used))
    }

    fn type_arity(&self, name: &str) -> Option<usize> {
        let mangled = name.replace("::", "__");
        self.lookup_struct(&mangled)
            .map(|s| s.type_params.len())
            .or_else(|| self.lookup_enum(&mangled).map(|e| e.type_params.len()))
    }

    fn open_owner(&self, name: &str) -> Type {
        match self.type_arity(name) {
            Some(n) if n > 0 => Type::Generic {
                name: name.to_string(),
                args: vec![Type::Infer; n],
            },
            _ => Type::Struct(name.to_string()),
        }
    }

    fn owner_instance(&self, ty: &Type) -> Type {
        match ty {
            Type::Struct(name) | Type::Enum(name) => self.open_owner(name),
            other => other.clone(),
        }
    }

    fn unify_owner(&self, owner: &Type, actual: &Type, subst: &mut HashMap<String, Type>) -> bool {
        match (owner, actual) {
            (_, Type::Infer) => true,
            (Type::TypeParam(p), t) => match subst.get(p) {
                Some(prev) => may_be_same_type(prev, t),
                None => {
                    subst.insert(p.clone(), t.clone());
                    true
                }
            },
            (Type::NamedArray(pe, pn), Type::Array(ae, an)) => {
                *pn == an.to_string() && self.unify_owner(pe, ae, subst)
            }
            (Type::NamedArray(pe, pn), Type::NamedArray(ae, an)) => {
                pn == an && self.unify_owner(pe, ae, subst)
            }
            (Type::Slice(pe), Type::Slice(ae)) => self.unify_owner(pe, ae, subst),
            (Type::Generic { name: pn, args: pa }, Type::Generic { name: an, args: aa }) => {
                self.same_type_name(pn, an)
                    && pa.len() == aa.len()
                    && pa
                        .iter()
                        .zip(aa)
                        .all(|(p, a)| self.unify_owner(p, a, subst))
            }
            (Type::Struct(p) | Type::Generic { name: p, .. }, Type::Struct(a) | Type::Enum(a)) => {
                self.same_type_name(p, a)
            }
            (Type::Struct(p), other) => *p == other.display(),
            _ => false,
        }
    }

    fn impl_covers(&self, owner: &Type, actual: &Type, subst: &mut HashMap<String, Type>) -> bool {
        match (owner, nominal_type_name(actual)) {
            (Type::Struct(p), Some(name)) => self.same_type_name(p, name),
            _ => self.unify_owner(owner, actual, subst),
        }
    }

    fn owner_candidates(&self, owner: &Type, method: &str, crate_name: &str) -> Vec<&MethodImpl> {
        if *owner == Type::Infer {
            return Vec::new();
        }
        self.methods
            .get(method)
            .into_iter()
            .flatten()
            .filter(|m| {
                self.fn_visible_from(&m.fname, crate_name)
                    && self.impl_covers(&m.owner, owner, &mut HashMap::new())
            })
            .collect()
    }

    fn implied_owner(
        &self,
        candidate: &MethodImpl,
        type_part: &str,
        arg_tys: &[Option<Type>],
        expected: Option<&Type>,
    ) -> Option<Type> {
        let sig = self.fn_sigs.get(&candidate.fname)?;
        let names_owner =
            |ty: &Type| nominal_type_name(ty).is_some_and(|n| self.same_type_name(n, type_part));
        let mut subst = HashMap::new();
        let mut self_ty = None;
        let flows = std::iter::once((&sig.ret_ty, expected))
            .chain(sig.param_tys.iter().zip(arg_tys.iter().map(Option::as_ref)));
        for (declared, actual) in flows {
            if names_owner(declared) {
                self_ty = Some(declared);
            }
            let Some(actual) = actual else { continue };
            if names_owner(declared) && names_owner(actual) {
                let owner = self.owner_instance(actual);
                if !is_open_owner(&owner) {
                    return Some(owner);
                }
            }
            unify_type_params(declared, actual, &mut subst);
        }
        for tp in &sig.type_params {
            subst.entry(tp.clone()).or_insert(Type::Infer);
        }
        let owner = match (&candidate.owner, self_ty, sig.type_params.first()) {
            (Type::Struct(_), Some(ty), _) => substitute_type(ty, &subst),
            (Type::Struct(name), None, Some(tp)) if self.type_arity(name) == Some(1) => {
                Type::Generic {
                    name: name.clone(),
                    args: vec![subst[tp].clone()],
                }
            }
            (Type::Struct(_), None, _) => return None,
            (pattern, _, _) if ty_has_type_param(pattern) => substitute_type(pattern, &subst),
            _ => return None,
        };
        (!is_open_owner(&owner)).then_some(owner)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_associated(
        &self,
        type_part: &str,
        method: &str,
        args: &mut [Expr],
        type_args: &[Type],
        expected: Option<&Type>,
        site: &CallSite<'_>,
        settled: &mut [bool],
    ) -> Result<Option<(String, Vec<Type>)>, String> {
        let names_owner = !type_args.is_empty()
            && self
                .type_arity(type_part)
                .is_none_or(|n| n == type_args.len());
        let owner = if names_owner {
            Type::Generic {
                name: type_part.to_string(),
                args: type_args.to_vec(),
            }
        } else {
            self.open_owner(type_part)
        };
        let mut matched = self.owner_candidates(&owner, method, site.crate_name);
        if matched.len() > 1 && is_open_owner(&owner) {
            for (arg, done) in args.iter_mut().zip(settled.iter_mut()) {
                if !expr_needs_context(arg) {
                    self.resolve_expr(
                        arg,
                        None,
                        site.fn_ret_ty,
                        site.env,
                        site.bounds,
                        site.crate_name,
                    )?;
                    *done = true;
                }
            }
            let arg_tys: Vec<Option<Type>> = args
                .iter()
                .map(|a| self.infer_expr_ty(a, site.env))
                .collect();
            let implied: Vec<Type> = matched
                .iter()
                .filter_map(|m| self.implied_owner(m, type_part, &arg_tys, expected))
                .collect();
            if !implied.is_empty() {
                matched.retain(|m| {
                    implied
                        .iter()
                        .any(|o| self.impl_covers(&m.owner, o, &mut HashMap::new()))
                });
            }
        }
        if matched.len() > 1 {
            return Err(format!(
                "line {}:{}: ambiguous associated method `{}::{}` (matches: {})",
                site.span.line,
                site.span.col,
                type_part,
                method,
                impl_names(&matched)
            ));
        }
        let Some(found) = matched.first() else {
            return Ok(None);
        };
        let targs = if names_owner && !matches!(found.owner, Type::Struct(_)) {
            let mut subst = HashMap::new();
            self.impl_covers(&found.owner, &owner, &mut subst);
            self.fn_sigs
                .get(&found.fname)
                .into_iter()
                .flat_map(|sig| &sig.type_params)
                .filter_map(|tp| subst.get(tp).cloned())
                .collect()
        } else {
            type_args.to_vec()
        };
        Ok(Some((found.fname.clone(), targs)))
    }

    pub(super) fn lookup_impl_method(
        &self,
        recv_ty: Option<&Type>,
        method: &str,
        crate_name: &str,
        span: Span,
    ) -> Result<Option<String>, String> {
        if let Some(ty) = recv_ty {
            let matched = self.owner_candidates(&self.owner_instance(ty), method, crate_name);
            if matched.len() > 1 {
                return Err(format!(
                    "line {}:{}: ambiguous method `{}` for receiver of type `{}` (matches: {})",
                    span.line,
                    span.col,
                    method,
                    ty.display(),
                    impl_names(&matched)
                ));
            }
            if let Some(one) = matched.first() {
                return Ok(Some(one.fname.clone()));
            }
        }
        Ok(None)
    }

    pub(super) fn lookup_method(
        &self,
        recv_ty: Option<&Type>,
        method: &str,
        crate_name: &str,
        span: Span,
    ) -> Result<Option<String>, String> {
        if let Some(callee) = self.lookup_impl_method(recv_ty, method, crate_name, span)? {
            return Ok(Some(callee));
        }
        if !crate_name.is_empty() {
            let prefix = crate_name.replace('-', "_");
            let qname = format!("{}__{}", prefix, method);
            if self.fn_sigs.contains_key(&qname) {
                return Ok(Some(qname));
            }
            return Ok(None);
        }
        if let Some(cands) = self.free_fns.get(method) {
            if cands.len() == 1 {
                return Ok(Some(cands[0].clone()));
            }
        }
        Ok(None)
    }

    pub(super) fn callee_param_subst(
        &self,
        callee: &str,
        recv_ty: Option<&Type>,
        method_targs: &[Type],
    ) -> HashMap<String, Type> {
        let mut subst = HashMap::new();
        let Some(sig) = self.fn_sigs.get(callee) else {
            return subst;
        };
        if let (Some(self_param_ty), Some(rty)) = (sig.param_tys.first(), recv_ty) {
            unify_type_params(self_param_ty, rty, &mut subst);
        }
        let mut m_iter = method_targs.iter();
        for tp in &sig.type_params {
            if !subst.contains_key(tp) {
                if let Some(ta) = m_iter.next() {
                    subst.insert(tp.clone(), ta.clone());
                }
            }
        }
        subst
    }

    pub(super) fn lookup_struct(&self, name: &str) -> Option<&StructDecl> {
        self.structs.get(name).or_else(|| {
            let short = strip_qualifier(name);
            self.structs
                .values()
                .find(|s| strip_qualifier(&s.name) == short)
        })
    }

    pub(super) fn lookup_enum(&self, name: &str) -> Option<&EnumDecl> {
        self.enums.get(name).or_else(|| {
            let short = strip_qualifier(name);
            self.enums
                .values()
                .find(|e| strip_qualifier(&e.name) == short)
        })
    }

    pub(super) fn collection_type(&self, base: &Type, kind: CollectionKind) -> Option<Type> {
        let name = super::nominal_type_name(base)?;
        let decl = self.structs.get(name)?;
        let model = crate::proof::model(decl, kind)?;
        self.lookup_field_ty(base, &model.name)
    }

    pub(super) fn proof_source(
        &self,
        callee: &str,
        arg: &Expr,
        env: &super::LocalTypes,
    ) -> Option<Type> {
        let ty = self.infer_expr_ty(arg, env)?;
        match crate::proof::projection(callee) {
            Some(kind)
                if matches!(&ty, Type::Struct(_) | Type::Generic { .. })
                    && !matches!(&ty, Type::Generic { name, .. } if name == "Seq" || name == "Map") =>
            {
                self.collection_type(&ty, kind)
            }
            _ => Some(ty),
        }
    }

    pub(super) fn lookup_field_chain_ty(
        &self,
        base: Option<&Type>,
        fields: &[String],
    ) -> Option<Type> {
        let mut cur = base?.clone();
        for f in fields {
            cur = self.lookup_field_ty(&cur, f)?;
        }
        Some(cur)
    }

    pub(super) fn lookup_field_ty(&self, base: &Type, field: &str) -> Option<Type> {
        if matches!(
            base,
            Type::Slice(_) | Type::Array(..) | Type::NamedArray(..)
        ) && field == "len"
        {
            return Some(Type::I64);
        }
        let (sname, targs) = match base {
            Type::Struct(n) => (n.as_str(), &[][..]),
            Type::Generic { name, args } => (name.as_str(), args.as_slice()),
            _ => return None,
        };
        if tuple_arity(sname).is_some() {
            return targs.get(field.parse::<usize>().ok()?).cloned();
        }
        let decl = self.lookup_struct(sname)?;
        let mut subst = HashMap::new();
        for (tp, ta) in decl.type_params.iter().zip(targs.iter()) {
            subst.insert(tp.clone(), ta.clone());
        }
        if let Some((_, fty)) = decl.fields.iter().find(|(k, _)| k == field) {
            return self.sanitize_expected_for_callee(
                substitute_type(fty, &subst),
                &decl.type_params,
                &subst,
            );
        }
        if let Some(m) = decl.models.iter().find(|m| m.name == field) {
            return self.sanitize_expected_for_callee(
                substitute_type(&m.ty, &subst),
                &decl.type_params,
                &subst,
            );
        }
        None
    }

    pub(super) fn variant_payload_ty(
        &self,
        enum_name: &str,
        variant: &str,
        type_args: &[Type],
        expected: Option<&Type>,
        payload: Option<(&Expr, &super::LocalTypes)>,
    ) -> Option<Type> {
        let decl = self.lookup_enum(enum_name)?;
        let v = decl.variants.iter().find(|v| v.name == variant)?;
        let raw_pty = v.payload.as_ref()?;
        let mut subst = HashMap::new();
        let args = if !type_args.is_empty() {
            type_args
        } else if let Some(Type::Generic { args, .. }) = expected {
            args.as_slice()
        } else {
            &[][..]
        };
        for (tp, ta) in decl.type_params.iter().zip(args.iter()) {
            subst.insert(tp.clone(), ta.clone());
        }
        if subst.len() < decl.type_params.len() {
            if let Some((value, env)) = payload {
                if matches!(&value.kind,ExprKind::StructLit { name,.. } if tuple_arity(name).is_some())
                {
                    self.infer_argument_params(raw_pty, value, env, &mut subst);
                }
            }
        }
        self.sanitize_expected_for_callee(
            substitute_type(raw_pty, &subst),
            &decl.type_params,
            &subst,
        )
    }

    pub(super) fn bind_arm(
        &self,
        env: &mut super::LocalTypes,
        arm: &MatchArm,
        scr_ty: Option<&Type>,
    ) {
        if let Some(name) = &arm.binding {
            let payload = arm
                .pattern
                .as_ref()
                .and_then(|pat| self.pattern_payload_ty(pat, scr_ty));
            bind_ty(env, name, payload);
        }
    }

    fn pattern_payload_ty(&self, pat: &Expr, scr_ty: Option<&Type>) -> Option<Type> {
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            type_args,
            ..
        } = &pat.kind
        else {
            return None;
        };
        self.variant_payload_ty(enum_name, variant, type_args, scr_ty, None)
    }
}
