use super::*;
use word_ast::{DropInfo, Ownership, Program, StructDecl};
use word_hash::ProgramIndex;
use word_hir::{HirExpr, HirNodeIndex, HirProgram};

pub(super) struct Borrowed<'a> {
    pub index: ProgramIndex<'a>,
    pub drops: DropInfo,
    pub name: &'a str,
    pub scalar: Option<DefId>,
    pub hir: &'a HirProgram,
    pub program: &'a Program,
    pub comparator_captures: &'a BTreeMap<String, usize>,
    pub placements: crate::prov::Placements,
}

impl Frozen<'_> {
    pub(super) fn forwarded_memory(
        &self,
        key: &str,
        source: &word_cap::EffectSource,
        aliases: &ProofTypes,
        specs: &BTreeSet<String>,
    ) -> bool {
        if source.effect != "mem"
            || source.via_type.is_some()
            || aliases.is_empty()
            || !word_ast::is_static_instance_name(key)
        {
            return false;
        }
        let Some((crate_name, function)) = key.split_once("::") else {
            return false;
        };
        let Some(root) = self.view.contracts().function(crate_name, function) else {
            return false;
        };
        let mut caller = key;
        let mut via = key;
        let mut visited = BTreeSet::new();
        while visited.insert(via) && word_ast::is_static_instance_name(via) {
            let Some(Some(next)) = self
                .fn_effects
                .get(via)
                .and_then(|effects| effects.get(source))
            else {
                return false;
            };
            caller = via;
            via = next;
        }
        let Some((owner, name)) = via.split_once("::") else {
            return false;
        };
        if !word_ast::is_closure_body_name(name)
            || !self
                .fn_effects
                .get(via)
                .is_some_and(|effects| effects.contains_key(source))
        {
            return false;
        }
        let Some((c, n)) = caller.split_once("::") else {
            return false;
        };
        let hir = &self.view.program;
        let (Some(last), Some(callback)) = (hir.fn_by_name(c, n), hir.fn_by_name(owner, name))
        else {
            return false;
        };
        self.erased_callback(root, last, callback, specs)
    }

    pub(super) fn borrowed_container(&self, f: &FnDecl) -> Option<&StructDecl> {
        if f.mono_origin.is_none()
            || f.is_proof()
            || f.body.is_empty()
            || word_ast::is_closure_body_name(&f.name)
        {
            return None;
        }
        let first = f.params.first()?;
        if !matches!(first.ownership, Ownership::Inout | Ownership::View) {
            return None;
        }
        let Type::Struct(container) = &first.ty else {
            return None;
        };
        let s = self.types.struct_decl(&f.crate_name, container)?;
        let [element] = s.instance_args.as_slice() else {
            return None;
        };
        let specialized = word_ast::is_static_instance_name(&f.name);
        let storage_field = |ty: &Type| match ty {
            Type::Struct(n) => self
                .types
                .struct_decl(&s.crate_name, n)
                .is_some_and(|inner| {
                    inner.is_opaque
                        && inner.instance_args == s.instance_args
                        && inner.fields.iter().all(|(_, t)| t.is_numeric())
                }),
            _ => ty.is_numeric(),
        };
        if !matches!(element, Type::Struct(_) | Type::F64 | Type::I64)
            || specialized && *element == Type::I64
            || !s.is_opaque
            || s.mono_origin.is_none()
            || !s.fields.iter().all(|(_, ty)| storage_field(ty))
            || f.params.iter().any(|p| p.ownership == Ownership::Own)
            || f.ret_ownership == Ownership::Own
        {
            return None;
        }
        let key = fn_canonical_key(f);
        let own = self.items.own.get(&key)?;
        if own
            .effect_drops()
            .iter()
            .any(|(n, _)| n == container || n == &element.display())
            || own
                .exits
                .values()
                .flat_map(|e| &e.cleanup_lifo)
                .any(|action| action.type_key.ends_with(container))
        {
            return None;
        }
        let hir = &self.view.program;
        let typed = hir.fn_by_name(&f.crate_name, &f.name)?;
        let nodes = HirNodeIndex::for_fn(f, typed).ok()?;
        if *element == Type::F64 && !parametric_f64_contract(hir, f, typed) {
            return None;
        }
        let mut views = BTreeSet::new();
        let mut arguments = BTreeSet::new();
        let mut leaf = false;
        for (_, expr) in nodes.expressions() {
            let element_value = expr.ty.to_ast(&hir.defs) == *element;
            match &expr.kind {
                HirExprKind::Call {
                    target: HirCallTarget::Direct(id, _),
                    args,
                } if specialized => {
                    let target = hir.fn_by_def(*id)?;
                    if element_value {
                        if target.ret_ownership != Ownership::View {
                            return None;
                        }
                        views.insert(expr as *const _);
                    }
                    if word_ast::is_closure_body_name(&target.name) {
                        for (arg, p) in args.iter().zip(&target.params) {
                            if p.ownership == Ownership::View && p.ty.to_ast(&hir.defs) == *element
                            {
                                arguments.insert(arg as *const _);
                            }
                        }
                    }
                }
                HirExprKind::Call {
                    target: HirCallTarget::Intrinsic(_, op, types),
                    ..
                } if !types.is_empty() => {
                    if specialized && types.iter().any(|t| t.to_ast(&hir.defs) == *element) {
                        return None;
                    }
                    if !specialized
                        && !matches!(
                            op.as_str(),
                            "mem.place" | "mem.take" | "mem.put" | "mem.size_of"
                        )
                    {
                        return None;
                    }
                    leaf |= matches!(op.as_str(), "mem.place" | "mem.put");
                }
                _ if element_value && specialized => return None,
                _ => {}
            }
        }
        if specialized {
            if views != arguments
                || typed
                    .locals
                    .iter()
                    .any(|l| l.ty.to_ast(&hir.defs) == *element)
            {
                return None;
            }
        } else if !leaf
            || !(view(f, element) || f.ret_ty == Type::Unit && exchange(f, element))
            || !self.call_graph.edges.get(&key)?.is_empty()
            || f.params.iter().skip(1).any(|p| !p.ty.is_integer())
            || own.exits.values().any(|e| !e.cleanup_lifo.is_empty())
        {
            return None;
        }
        Some(s)
    }

    fn plain_storage(&self, root: &StructDecl) -> bool {
        let mut pending = vec![root];
        let mut visited = BTreeSet::new();
        while let Some(s) = pending.pop() {
            if !visited.insert(&s.name) {
                continue;
            }
            for (_, ty) in &s.fields {
                let mut scalar = ty;
                while let Type::Array(inner, _) = scalar {
                    scalar = inner;
                }
                if (scalar.is_numeric() || *scalar == Type::Bool)
                    && !self.drop_info.is_move_only(ty)
                {
                    continue;
                }
                let Type::Struct(n) = ty else { return false };
                let Some(inner) = self.types.struct_decl(&s.crate_name, n) else {
                    return false;
                };
                if !inner.is_opaque
                    || !inner.view_fields.is_empty()
                    || inner.field_ranges.iter().any(Option::is_some)
                    || inner.mono_origin.is_none() && !inner.invariants.is_empty()
                {
                    return false;
                }
                pending.push(inner);
            }
        }
        true
    }

    fn borrowed_element(&self, f: &FnDecl) -> Option<&str> {
        let container = self.borrowed_container(f)?;
        let [element] = container.instance_args.as_slice() else {
            return None;
        };
        let Type::Struct(name) = element else {
            return match element {
                Type::F64 => Some("f64"),
                Type::I64 if !word_ast::is_static_instance_name(&f.name) => Some("i64"),
                _ => None,
            };
        };
        let s = self.types.struct_decl(&f.crate_name, name)?;
        let array_record = s.fields.iter().any(|(_, ty)| matches!(ty, Type::Array(..)));
        if s.mono_origin.is_some()
            || array_record && !s.models.is_empty()
            || !(self.drop_info.needs_drop(element)
                || array_record && !self.drop_info.is_move_only(element))
            || !self.plain_storage(s)
            || !s.invariants.is_empty()
            || !s.view_fields.is_empty()
            || s.field_ranges.iter().any(Option::is_some)
            || s.defaults.iter().any(Option::is_some)
            || self.program.drops.iter().any(|d| d.type_name == *name)
        {
            return None;
        }
        Some(name)
    }

    fn borrowed_comparator(
        &self,
        f: &FnDecl,
        element: &str,
        specs: &BTreeSet<String>,
    ) -> Option<(String, bool, usize)> {
        if !word_ast::is_static_instance_name(&f.name) || f.crate_name.is_empty() {
            return None;
        }
        let mut callbacks = self
            .call_graph
            .edges
            .get(&fn_canonical_key(f))?
            .iter()
            .filter(|key| word_ast::is_closure_body_name(key.rsplit("::").next().unwrap()));
        let key = callbacks.next()?;
        let (owner, name) = key.split_once("::")?;
        let hir = &self.view.program;
        let callback = hir.fn_by_name(owner, name)?;
        let decl = self.view.contracts().function(owner, name)?;
        let effects = self.mem_effects(decl)?;
        let required = self.mem_effects(f)?;
        let summary = hir.summaries.by_key.get(key)?;
        let operands = captures::comparator_operands(callback)?;
        let parameter = if element == "f64" {
            Type::F64
        } else {
            Type::Struct(element.into())
        };
        if callbacks.next().is_some()
            || callback.is_proof()
            || decl.params.len() != callback.params.len()
            || specs.contains(name)
            || specs.contains(&f.name)
            || !effects.keys().all(|s| required.contains_key(s))
            || callback.params[operands.clone()].iter().any(|p| {
                p.ownership != Ownership::View
                    || p.ty.to_ast(&hir.defs) != parameter
                    || p.refinement.is_some()
            })
            || !callback.requires.is_empty()
            || !callback.ensures.is_empty()
            || callback.decreases.is_some()
            || callback.ret_refinement.is_some()
            || callback.ret_ownership != Ownership::Copy
            || !matches!(callback.ret_ty, HirTy::Enum(..))
            || !self
                .placed
                .placements
                .get(key)?
                .only_reads(|i| operands.contains(&i))
            || summary.derefs_params.iter().any(|i| !operands.contains(i))
            || summary
                .derefs_param_fields
                .keys()
                .any(|i| !operands.contains(i))
        {
            return None;
        }
        if summary.direct_effects.contains("raw_mem") {
            let nodes = HirNodeIndex::for_fn(decl, callback).ok()?;
            if nodes.expressions().any(|(_, expr)| {
                matches!(&expr.kind, HirExprKind::Call {target, ..} if !matches!(target, HirCallTarget::Direct(..)))
            }) || !callback.locals.iter().skip(callback.params.len()).any(|local| {
                let ty = local.ty.to_ast(&hir.defs);
                self.drop_info.effects(&ty).contains("raw_mem")
                    && !self.drop_info.visible_effects(&ty, owner, &self.cap_policy.sealed).contains("raw_mem")
            }) {
                return None;
            }
        }
        let local = summary.derefs_params.is_empty()
            && summary.derefs_param_fields.is_empty()
            && self.placed.placements[key] == Default::default()
            && self.erased_callback(f, hir.fn_by_name(&f.crate_name, &f.name)?, callback, specs);
        Some((key.clone(), local, operands.start))
    }

    fn comparator_inputs(
        &self,
        callbacks: &BTreeSet<String>,
        local: &BTreeSet<String>,
    ) -> Frozen<'_> {
        let mut inputs =
            crate::Verifier::new_with_hir(self.program, &self.view.program, &self.target)
                .with_options(&self.options)
                .with_dep_abi_hashes(self.dep_abi_hashes.clone())
                .frozen;
        inputs.cap_policy.clone_from(&self.cap_policy);
        inputs.fn_effects.clone_from(&self.fn_effects);
        inputs.param_writes = UnitCx::new(self).compute_param_writes();
        inputs.placed = self.placed.without_reads(callbacks);
        let summaries = std::sync::Arc::make_mut(&mut inputs.view.program.to_mut().summaries);
        for key in callbacks {
            let summary = summaries.by_key.get_mut(key).unwrap();
            summary.derefs_params.clear();
            summary.derefs_param_fields.clear();
            summary.direct_effects.remove("raw_mem");
            if local.contains(key) {
                summary.direct_effects.clear();
                summary.transitive_effects.clear();
            }
        }
        inputs
    }

    fn projected_placements(&self, name: &str, program: &Program) -> crate::prov::Placements {
        if name != "f64" {
            return BTreeMap::new();
        }
        let mut functions: Vec<_> = self
            .program
            .functions
            .iter()
            .zip(&program.functions)
            .filter_map(|(f, projected)| {
                if self.borrowed_element(f) != Some(name) {
                    return None;
                }
                let key = fn_canonical_key(f);
                if self.call_graph.is_recursive(&key)
                    || !clean_borrows(self.placed.reports.get(&key)?)
                    || !self.fn_frees_params.get(&key)?.is_empty()
                    || !self.fn_fallback_frees.get(&key)?.is_empty()
                {
                    return None;
                }
                Some((self.call_graph.fn_scc_id.get(&key)?, key, f, projected))
            })
            .collect();
        functions.sort_by_key(|&(scc, ..)| scc);
        let analyze = self.projection_analyzer();
        let mut placements = self.placed.placements.clone();
        let mut changed = BTreeSet::new();
        let mut views = BTreeMap::new();
        for (_, key, f, projected) in functions {
            let (Some(actual), Some(asked)) = (
                self.placed.placements.get(&key),
                self.placed.asked.get(&key),
            ) else {
                continue;
            };
            let caller = word_ast::is_static_instance_name(&f.name);
            let view = !caller && f.ret_ownership == Ownership::View;
            if caller {
                if asked.is_disjoint(&changed) {
                    continue;
                }
            } else if !view && (f.ret_ty != Type::Unit || !actual.only_accesses()) {
                continue;
            }
            if !analyze(f, &self.placed.placements)
                .is_some_and(|(p, q)| &p == actual && &q == asked)
            {
                continue;
            }
            let Some((placement, queries)) = analyze(projected, &placements) else {
                continue;
            };
            if &queries != asked {
                continue;
            }
            if view {
                views.insert(key, placement);
            } else if placement.adds_entry_cells_to(actual) {
                placements.insert(key.clone(), placement);
                changed.insert(key);
            }
        }
        placements.retain(|key, _| changed.contains(key));
        placements.extend(views);
        placements
    }

    pub(super) fn members(&self, units: Vec<UnitId>, reads: &mut ProofReads) -> Vec<Member<'_>> {
        let mut pending = BTreeMap::<_, Vec<_>>::new();
        let mut callbacks = BTreeSet::new();
        let mut local = BTreeSet::new();
        let mut comparator_captures = BTreeMap::new();
        for (i, unit) in units.into_iter().enumerate() {
            let f = unit.declaration(self);
            let name = match unit {
                UnitId::Function(_) => self.borrowed_element(f),
                _ => None,
            };
            let callback = name.and_then(|n| self.borrowed_comparator(f, n, &reads.spec_calls));
            if let Some((key, local_only, count)) = callback {
                if local_only {
                    local.insert(key.clone());
                } else if count > 0 {
                    comparator_captures.insert(key.clone(), count);
                }
                callbacks.insert(key);
            }
            pending.entry(name).or_default().push((i, unit));
        }
        let inputs = (!callbacks.is_empty()).then(|| self.comparator_inputs(&callbacks, &local));
        let mut members = Vec::new();
        let mut scalar_hir = None;
        for (name, batch) in pending {
            let program = name.map(|name| {
                let mut program = self.borrowed_inputs(name);
                if !local.is_empty() || !comparator_captures.is_empty() {
                    for f in &mut program.functions {
                        if !word_ast::is_closure_body_name(&f.name) {
                            continue;
                        }
                        let key = fn_canonical_key(f);
                        if local.contains(&key) {
                            f.effects.clear();
                        } else if let Some(&count) = comparator_captures.get(&key) {
                            f.params.drain(..count);
                        }
                    }
                }
                program
            });
            let (hir, scalar) = if let Some(n @ ("i64" | "f64")) = name {
                let projected = scalar_hir.get_or_insert_with(|| (*self.view.program).clone());
                let id = projected.defs.insert(
                    "$scalar",
                    n,
                    word_hir::Visibility::Private,
                    word_hir::DefKind::Struct,
                    word_ast::Span::new(1, 1),
                );
                (&*projected, Some(id))
            } else {
                (&*self.view.program, None)
            };
            let projected = name.zip(program.as_ref()).map(|(name, program)| Borrowed {
                name,
                program,
                comparator_captures: &comparator_captures,
                scalar,
                hir,
                index: ProgramIndex::with_hir(program, &self.view.program),
                drops: DropInfo::new(program),
                placements: self.projected_placements(name, program),
            });
            for (i, unit) in batch {
                let f = unit.declaration(self);
                let project = name.is_some()
                    && !f.crate_name.is_empty()
                    && word_ast::is_static_instance_name(&f.name);
                let member = if let Some(inputs) = inputs.as_ref().filter(|_| project) {
                    Member {
                        owner: &f.crate_name,
                        ..inputs.member(unit, reads, projected.as_ref())
                    }
                } else {
                    self.member(unit, reads, projected.as_ref())
                };
                members.push((i, member));
            }
        }
        members.sort_by_key(|(i, _)| *i);
        members.into_iter().map(|(_, m)| m).collect()
    }

    fn borrowed_inputs(&self, name: &str) -> Program {
        let mut program = self.program.clone();
        if matches!(name, "i64" | "f64") {
            let scalar = if name == "i64" { Type::I64 } else { Type::F64 };
            let element = Type::Struct(name.to_owned());
            program.structs.push(StructDecl {
                name: name.to_owned(),
                crate_name: "$scalar".into(),
                is_pub: false,
                is_opaque: false,
                type_params: vec![],
                instance_args: vec![],
                mono_origin: None,
                fields: vec![],
                field_ranges: vec![],
                defaults: vec![],
                models: vec![],
                invariants: vec![],
                view_fields: vec![],
                span: word_ast::Span::new(1, 1),
            });
            for s in &mut program.structs {
                if s.instance_args.as_slice() == std::slice::from_ref(&scalar) {
                    s.instance_args[0] = element.clone();
                    for model in &mut s.models {
                        if let Type::Generic { args, .. } = &mut model.ty {
                            if args.as_slice() == std::slice::from_ref(&scalar) {
                                args[0] = element.clone();
                            }
                        }
                    }
                }
            }
            for d in &mut program.drops {
                if d.type_name
                    .strip_suffix(name)
                    .is_some_and(|s| s.ends_with("__"))
                {
                    scalar_layout(&mut d.body, &scalar, &element);
                }
            }
            if scalar == Type::F64 {
                for f in &mut program.functions {
                    if f.mono_origin.is_some() {
                        let slot = if word_ast::is_static_instance_name(&f.name) {
                            &element
                        } else {
                            &Type::I64
                        };
                        scalar_layout(&mut f.body, &scalar, slot);
                    }
                    if f.ret_ty == Type::F64 && f.ret_ownership == Ownership::View {
                        f.ret_ty = element.clone();
                    }
                    if word_ast::is_closure_body_name(&f.name) {
                        for p in &mut f.params {
                            if p.ty == Type::F64 && p.ownership == Ownership::View {
                                p.ty = element.clone();
                            }
                        }
                    }
                }
            }
        }
        for s in &mut program.structs {
            if s.name == name {
                s.fields.clear();
                s.models.clear();
                s.defaults.clear();
                s.field_ranges.clear();
                s.is_opaque = false;
            }
        }
        program.iface_impls.retain(|i| i.target_base != name);
        program
    }
}

fn parametric_f64_contract(hir: &HirProgram, f: &FnDecl, typed: &HirFn) -> bool {
    let HirTy::Struct(id, _) = &typed.params[0].ty else {
        return false;
    };
    let Some(container) = hir.struct_by_def(*id) else {
        return false;
    };
    typed.ret_refinement.is_none()
        && typed
            .params
            .iter()
            .filter_map(|p| p.refinement.as_ref())
            .chain(&typed.requires)
            .chain(&typed.decreases)
            .chain(&container.invariants)
            .all(parametric_f64_clause)
        && f.ensures.iter().zip(&typed.ensures).all(|(ast, clause)| {
            crate::content::trusted_clause(ast).is_some() || parametric_f64_clause(clause)
        })
        && container.fields.iter().all(|(_, ty)| match ty {
            HirTy::Struct(id, _) => hir
                .struct_by_def(*id)
                .is_some_and(|s| s.invariants.iter().all(parametric_f64_clause)),
            _ => true,
        })
}

fn parametric_f64_clause(expr: &HirExpr) -> bool {
    #[derive(Clone, Copy)]
    enum SequenceUse {
        Other,
        PermOrLen,
        Old,
    }

    fn visit(expr: &HirExpr, usage: SequenceUse) -> bool {
        use HirExprKind as E;
        use SequenceUse::*;
        match &expr.ty {
            HirTy::F64 | HirTy::Unknown(_) => return false,
            HirTy::Seq(inner) if **inner == HirTy::F64 && matches!(usage, Other) => return false,
            _ => {}
        }
        match &expr.kind {
            E::Int(_) | E::SpecInt(_) | E::Bool(_) | E::Var { .. } | E::RefSubject(_) => true,
            E::UnOp(_, e) | E::Cast(e, _) | E::FieldAccess(e, _) => visit(e, Other),
            E::BinOp(_, a, b) => visit(a, Other) && visit(b, Other),
            E::Quantifier {
                lower, upper, body, ..
            } => visit(lower, Other) && visit(upper, Other) && visit(body, Other),
            E::Call { target, args } => {
                let child = match target {
                    HirCallTarget::Intrinsic(_, op, _) => match op.as_str() {
                        "perm" | "seq_len" => PermOrLen,
                        "old" if matches!(usage, PermOrLen) => Old,
                        _ => Other,
                    },
                    _ => Other,
                };
                args.iter().all(|arg| visit(arg, child))
            }
            _ => false,
        }
    }
    visit(expr, SequenceUse::Other)
}

fn scalar_layout(body: &mut [word_ast::Stmt], scalar: &Type, element: &Type) {
    use word_ast::{ExprKind as E, StmtKind as S};
    fn expression(e: &mut word_ast::Expr, scalar: &Type, element: &Type) {
        match &mut e.kind {
            E::Call {
                callee,
                type_args,
                args,
            } => {
                if callee.starts_with("mem.")
                    && type_args.as_slice() == std::slice::from_ref(scalar)
                {
                    type_args[0] = element.clone();
                }
                for e in args {
                    expression(e, scalar, element);
                }
            }
            E::BinOp(_, l, r) => {
                expression(l, scalar, element);
                expression(r, scalar, element);
            }
            _ => {}
        }
    }
    for s in body {
        match &mut s.kind {
            S::While { body, .. } => scalar_layout(body, scalar, element),
            S::If {
                then_body,
                else_body,
                ..
            } => {
                scalar_layout(then_body, scalar, element);
                scalar_layout(else_body, scalar, element);
            }
            S::GhostLet {
                ty: Type::Generic { args, .. },
                ..
            } if args == &[Type::F64] => {
                args[0] = element.clone();
            }
            S::Let { value, ty, .. } => {
                if ty == scalar {
                    *ty = element.clone();
                }
                expression(value, scalar, element);
            }
            S::Expr(e) | S::Return(e) => expression(e, scalar, element),
            _ => {}
        }
    }
}

fn view(f: &FnDecl, element: &Type) -> bool {
    if f.ret_ownership != Ownership::View || f.ret_ty != *element || f.ret_refinement.is_some() {
        return false;
    }
    let [stmt] = f.body.as_slice() else {
        return false;
    };
    let word_ast::StmtKind::Return(expr) = &stmt.kind else {
        return false;
    };
    matches!(&expr.kind,word_ast::ExprKind::Call{callee,type_args,..} if callee=="mem.place" && type_args.as_slice()==std::slice::from_ref(element))
}

fn exchange(f: &FnDecl, element: &Type) -> bool {
    use word_ast::{ExprKind as E, StmtKind as S};
    let [prefix @ .., a, b, x, y] = f.body.as_slice() else {
        return false;
    };
    let take = |stmt: &word_ast::Stmt| match &stmt.kind {
        S::Let { name, value, .. } if matches!(&value.kind,E::Call{callee,type_args,..} if callee=="mem.take" && type_args.as_slice()==std::slice::from_ref(element)) => {
            Some(name.clone())
        }
        _ => None,
    };
    let put = |stmt: &word_ast::Stmt| match &stmt.kind {
        S::Expr(e) => match &e.kind {
            E::Call {
                callee,
                type_args,
                args,
            } if callee == "mem.put" && type_args.as_slice() == std::slice::from_ref(element) => {
                match args.as_slice() {
                    [_, _, word_ast::Expr {
                        kind: E::Var(n), ..
                    }] => Some(n.clone()),
                    _ => None,
                }
            }
            _ => None,
        },
        _ => None,
    };
    prefix.iter().all(|s| matches!(s.kind, S::Let { .. }))
        && take(a).is_some()
        && take(b).is_some()
        && take(a) != take(b)
        && put(x) == take(b)
        && put(y) == take(a)
}

pub(super) fn declaration<'a>(
    f: &'a FnDecl,
    unit: UnitId,
    borrowed: Option<&'a Borrowed>,
    container: Option<&StructDecl>,
) -> std::borrow::Cow<'a, FnDecl> {
    let mut decl = std::borrow::Cow::Borrowed(match (borrowed, unit) {
        (Some(b), UnitId::Function(i)) => &b.program.functions[i],
        _ => f,
    });
    if word_ast::is_static_instance_name(&f.name) {
        if let Some(s) = container.filter(|s| s.mono_origin == f.method_of) {
            decl.to_mut().method_of = Some(s.name.clone());
        }
    } else if borrowed.is_some_and(|b| b.scalar.is_some()) && f.ret_ownership == Ownership::View {
        decl.to_mut().ret_ty = Type::I64;
    }
    decl
}

impl Borrowed<'_> {
    pub(super) fn typed_body(&self, i: usize, input: &mut ProofBody<'_>) -> bool {
        let body = &self.hir.fns[i];
        let slot = if word_ast::is_static_instance_name(&body.name) {
            HirTy::Struct(self.scalar.unwrap(), vec![])
        } else {
            HirTy::I64
        };
        let normalize = |ty: &HirTy| match ty {
            HirTy::F64 => Some(slot.clone()),
            HirTy::Seq(inner) if **inner == HirTy::F64 => Some(HirTy::Seq(Box::new(slot.clone()))),
            _ => None,
        };
        let mut locals = body.locals.clone();
        for local in &mut locals {
            if let Some(ty) = normalize(&local.ty) {
                local.ty = ty;
            }
        }
        input.locals(&locals);
        input.ty(normalize(&body.ret_ty).as_ref().unwrap_or(&body.ret_ty));
        body.visit_proof_expressions(|e| {
            let intrinsic = match &e.kind {
                HirExprKind::Call {
                    target: HirCallTarget::Intrinsic(_, _, args),
                    ..
                } => args == &[HirTy::F64],
                _ => false,
            };
            let ty = normalize(&e.ty);
            if ty.is_none() && !intrinsic {
                input.expression(e);
                return;
            }
            let mut projected = e.clone();
            if let Some(ty) = ty {
                projected.ty = ty;
            }
            if let HirExprKind::Call {
                target: HirCallTarget::Intrinsic(_, _, args),
                ..
            } = &mut projected.kind
            {
                if intrinsic {
                    args[0] = slot.clone();
                }
            }
            input.expression(&projected);
        });
        HirNodeIndex::for_fn(&self.program.functions[i], body).is_ok()
    }
}
