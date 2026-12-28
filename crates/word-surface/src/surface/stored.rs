use super::*;

type Selection = BTreeMap<String, Type>;
type Adapter = (String, Selection);

#[derive(Default)]
pub(super) struct Functions {
    tables: BTreeMap<Type, Table>,
    literals: Vec<FnDecl>,
    open_calls: HashSet<String>,
    adapters: BTreeMap<Adapter, String>,
    pub(super) pending: BTreeMap<String, Adapter>,
    pub(super) signatures: HashMap<String, FnSigInfo>,
    pub(super) results: HashMap<String, Type>,
}

struct Table {
    owner: String,
    span: Span,
    targets: Vec<String>,
    shared: bool,
    dispatcher: Option<String>,
}

pub(super) fn error(span: Span, reason: &str) -> String {
    format!(
        "line {}:{}: {reason} [file_id={}]",
        span.line, span.col, span.file_id
    )
}

fn var(name: &str, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Var(name.into()),
        span,
    }
}

fn tag(ty: &Type, i: usize) -> ExprKind {
    let Type::Generic { name, args } = ty else {
        unreachable!()
    };
    ExprKind::EnumVariant {
        enum_name: name.clone(),
        variant: format!("Slot{i}"),
        type_args: args.clone(),
        payload: None,
    }
}

pub(super) fn function(name: String, owner: &str, span: Span, sig: CallableBound) -> FnDecl {
    FnDecl {
        name,
        crate_name: owner.into(),
        params: sig
            .inputs
            .into_iter()
            .enumerate()
            .map(|(i, p)| Param {
                name: format!("$arg{i}"),
                ty: p.ty,
                ownership: p.ownership,
                refinement: None,
                span,
            })
            .collect(),
        ret_ty: sig.result.ty,
        ret_ownership: Ownership::Copy,
        ret_refinement: None,
        effects: sig.allowed_effects,
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        body: Vec::new(),
        is_pub: false,
        is_ghost: false,
        is_lemma: false,
        is_extern_c: false,
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        span,
    }
}

fn with_selector(mut f: FnDecl, ty: Type) -> FnDecl {
    f.params.insert(
        0,
        Param {
            name: "$target".into(),
            ty,
            ownership: Ownership::Copy,
            refinement: None,
            span: f.span,
        },
    );
    f
}

pub fn dispatch_declaration(
    name: String,
    owner: &str,
    span: Span,
    selector: Type,
    sig: CallableBound,
) -> FnDecl {
    with_selector(function(name, owner, span, sig), selector)
}

pub(super) fn family(name: &str, arity: usize, owner: &str, span: Span) -> EnumDecl {
    EnumDecl {
        name: name.into(),
        crate_name: owner.into(),
        is_pub: true,
        variants: Vec::new(),
        type_params: (0..arity).map(|i| format!("T{i}")).collect(),
        mono_origin: None,
        span,
    }
}

impl Functions {
    fn adapted(&mut self, name: &str, sig: &FnSigInfo, selected: Selection) -> String {
        if selected.is_empty() {
            return name.into();
        }
        let key = (name.to_owned(), selected);
        if let Some(adapter) = self.adapters.get(&key) {
            return adapter.clone();
        }
        let adapter = format!("$adapter{}", self.adapters.len());
        let mut signature = sig.clone();
        materialize_types(
            signature.param_tys.iter_mut(),
            &mut signature.type_params,
            &mut signature.type_bounds,
            &key.1,
        );
        self.signatures.insert(adapter.clone(), signature);
        self.adapters.insert(key.clone(), adapter.clone());
        self.pending.insert(adapter.clone(), key);
        adapter
    }

    fn table(&mut self, ty: &Type, site: &CallSite) -> &mut Table {
        let table = self.tables.entry(ty.clone()).or_insert_with(|| Table {
            owner: site.crate_name.into(),
            span: site.span,
            targets: Vec::new(),
            shared: false,
            dispatcher: None,
        });
        table.shared |= table.owner != site.crate_name;
        table
    }

    fn store(&mut self, ty: &Type, name: &str, site: &CallSite) -> ExprKind {
        let targets = &mut self.table(ty, site).targets;
        let i = targets.iter().position(|n| n == name).unwrap_or_else(|| {
            targets.push(name.into());
            targets.len() - 1
        });
        tag(ty, i)
    }

    fn dispatch(&mut self, ty: &Type, site: &CallSite) -> String {
        let name = format!("{DISPATCH_PREFIX}{}", self.results.len());
        let table = self.table(ty, site);
        if let Some(name) = &table.dispatcher {
            return name.clone();
        }
        table.dispatcher = Some(name.clone());
        self.results
            .insert(name.clone(), ty.stored_signature().unwrap().result.ty);
        name
    }

    pub(super) fn emit(self, program: &mut Program) -> Result<(), String> {
        program.functions.extend(self.literals);
        let mut enums = BTreeMap::new();
        for (index, (ty, table)) in self.tables.into_iter().enumerate() {
            let Type::Generic { name, args } = &ty else {
                unreachable!()
            };
            let Table {
                owner,
                span,
                mut targets,
                shared,
                dispatcher,
            } = table;
            let decl = enums
                .entry(name.clone())
                .or_insert_with(|| family(name, args.len(), &owner, span));
            for i in decl.variants.len()..targets.len() {
                decl.variants.push(EnumVariantDecl {
                    name: format!("Slot{i}"),
                    discriminant: i as i64,
                    payload: None,
                });
            }
            let dispatcher = dispatcher.or_else(|| {
                self.open_calls
                    .contains(name)
                    .then(|| format!("{DISPATCH_PREFIX}_generic{index}"))
            });
            let Some(dispatcher) = dispatcher else {
                continue;
            };
            let mut f = function(dispatcher, &owner, span, ty.stored_signature().unwrap());
            f.is_pub = shared || self.open_calls.contains(name);
            let args: Vec<_> = f.params.iter().map(|p| var(&p.name, span)).collect();
            for (i, target) in targets.iter_mut().enumerate() {
                let Some(decl) = program.functions.iter().find(|d| {
                    d.name == *target
                        && (!d.type_params.is_empty() || (d.crate_name != owner && !d.is_pub))
                }) else {
                    continue;
                };
                let mut entry = f.clone();
                entry.name = format!("$entry{index}_{i}");
                entry.crate_name.clone_from(&decl.crate_name);
                entry.is_pub = entry.crate_name != owner;
                let call = Expr {
                    kind: ExprKind::Call {
                        callee: std::mem::replace(target, entry.name.clone()),
                        args: args.clone(),
                        type_args: Vec::new(),
                    },
                    span,
                };
                entry.body.push(Stmt {
                    kind: StmtKind::Return(call),
                    span,
                });
                program.functions.push(entry);
            }
            if program
                .dispatch_tables
                .insert(f.name.clone(), targets.clone())
                .is_some()
            {
                return Err(error(span, "E_DUPLICATE: stored function dispatcher"));
            }
            let count = targets.len();
            let arms = targets
                .into_iter()
                .enumerate()
                .map(|(i, callee)| {
                    let call = Expr {
                        kind: ExprKind::Call {
                            callee,
                            args: args.clone(),
                            type_args: Vec::new(),
                        },
                        span,
                    };
                    MatchArm {
                        origin: Default::default(),
                        inout: false,
                        binding: None,
                        pattern: (i + 1 < count).then(|| Expr {
                            kind: tag(&ty, i),
                            span,
                        }),
                        body: vec![Stmt {
                            kind: StmtKind::Return(call),
                            span,
                        }],
                    }
                })
                .collect();
            let mut f = with_selector(f, ty);
            if count > 0 {
                f.body.push(Stmt {
                    kind: StmtKind::Match {
                        scrutinee: var("$target", span),
                        arms,
                    },
                    span,
                });
            }
            program.functions.push(f);
        }
        program.enums.extend(enums.into_values());
        Ok(())
    }
}

pub(super) fn promote(
    program: &mut Program,
    storage: &std::collections::BTreeSet<super::detect::Parameter>,
) -> Result<(), String> {
    if storage.is_empty() {
        return Ok(());
    }
    for f in &mut program.functions {
        let params = f
            .type_bounds
            .iter()
            .filter(|(tp, _)| storage.contains(&(f.name.clone(), tp.clone())))
            .map(|(tp, bounds)| {
                let bound = super::resolve_calls::unique_callable(bounds)
                    .ok_or_else(|| error(f.span, "E_CLOSURE_INFER: missing callback signature"))?;
                Ok((tp.clone(), signature_type(bound)?))
            })
            .collect::<Result<Selection, String>>()?;
        if !params.is_empty() {
            materialize(f, &params);
            if f.type_params.is_empty() {
                f.mono_origin = Some(f.name.clone());
            }
        }
    }
    Ok(())
}

fn signature_type(sig: &CallableBound) -> Result<Type, String> {
    if sig.result.refinement.is_some() || sig.inputs.iter().any(|p| p.refinement.is_some()) {
        return Err(error(
            sig.span,
            "E_CLOSURE_RANGE: refined callback requires static verification",
        ));
    }
    Ok(Type::stored_fn(
        &sig.inputs
            .iter()
            .map(|p| (p.ownership, p.ty.clone()))
            .collect::<Vec<_>>(),
        sig.result.ty.clone(),
        sig.allowed_effects.clone(),
    ))
}

pub(super) fn adapter(source: &FnDecl, name: String, selected: &Selection) -> FnDecl {
    let mut f = source.clone();
    f.name = name;
    f.method_name = None;
    f.method_of = None;
    materialize(&mut f, selected);
    if selected.keys().any(|tp| !tp.starts_with("$callback")) {
        let span = f.span;
        let call = Expr {
            kind: ExprKind::Call {
                callee: source.name.clone(),
                args: f.params.iter().map(|p| var(&p.name, span)).collect(),
                type_args: Vec::new(),
            },
            span,
        };
        f.body = vec![Stmt {
            kind: StmtKind::Return(call),
            span,
        }];
    } else if f.type_params.is_empty() {
        f.mono_origin = Some(source.name.clone());
    }
    f
}

fn materialize(f: &mut FnDecl, selected: &Selection) {
    materialize_types(
        f.params.iter_mut().map(|p| &mut p.ty),
        &mut f.type_params,
        &mut f.type_bounds,
        selected,
    );
}

fn materialize_types<'a>(
    params: impl Iterator<Item = &'a mut Type>,
    type_params: &mut Vec<String>,
    bounds: &mut Vec<(String, Vec<Bound>)>,
    selected: &Selection,
) {
    for param in params {
        if let Type::TypeParam(tp) = param {
            if let Some(ty) = selected.get(tp) {
                *param = ty.clone();
            }
        }
    }
    bounds.retain(|(tp, _)| !selected.contains_key(tp));
    type_params.retain(|tp| !selected.contains_key(tp));
}

fn callback_type(bound: &CallableBound, actual: &Type, span: Span) -> Result<Type, String> {
    let actual = actual
        .stored_signature()
        .ok_or_else(|| error(span, "E_TYPE_MISMATCH: expected a stored callback"))?;
    if actual
        .allowed_effects
        .iter()
        .any(|e| !bound.permits_effect(e))
    {
        return Err(error(
            span,
            "E_CLOSURE_EFFECT: callback exceeds its effect bound",
        ));
    }
    signature_type(&CallableBound {
        allowed_effects: actual.allowed_effects,
        ..bound.clone()
    })
}

impl SurfaceResolver {
    pub(super) fn runtime_callee(
        &self,
        name: &str,
        args: &[Expr],
        site: &CallSite,
    ) -> Result<String, String> {
        let Some(sig) = self
            .fn_sigs
            .get(name)
            .filter(|sig| !sig.type_bounds.is_empty())
        else {
            return Ok(name.into());
        };
        let mut params = Selection::new();
        for (ty, arg) in sig.param_tys.iter().zip(args) {
            let Type::TypeParam(tp) = ty else { continue };
            let Some(bound) = sig.callback(ty) else {
                continue;
            };
            let Some(actual) = self
                .infer_expr_ty(arg, site.env)
                .filter(|t| t.is_stored_fn())
            else {
                continue;
            };
            let required = callback_type(bound, &actual, arg.span)?;
            if !ty_has_type_param(&required) && actual != required {
                return Err(error(
                    arg.span,
                    "E_TYPE_MISMATCH: incompatible stored callback signature",
                ));
            }
            params.insert(tp.clone(), required);
        }
        Ok(self.stored.borrow_mut().adapted(name, sig, params))
    }

    pub(super) fn store_item(
        &self,
        name: &str,
        item: &FnSigInfo,
        expected: Option<&Type>,
        site: &CallSite,
    ) -> Result<ExprKind, String> {
        let fail = |message| error(site.span, message);
        if item.is_proof || site.env.proof {
            return Err(fail("E_PROOF_PURITY: expected a runtime function"));
        }
        if item.crate_name != site.crate_name && !item.is_pub {
            return Err(fail("E_PRIVATE_ACCESS: private function"));
        }
        if item.constrained || item.ret_mode != Ownership::Copy {
            return Err(fail(
                "E_CLOSURE_ESCAPE: function requires a contract or a borrowed result",
            ));
        }
        let ty = expected
            .filter(|t| t.is_stored_fn())
            .cloned()
            .unwrap_or_else(|| {
                Type::stored_fn(
                    &item
                        .param_modes
                        .iter()
                        .copied()
                        .zip(item.param_tys.iter().cloned())
                        .collect::<Vec<_>>(),
                    item.ret_ty.clone(),
                    item.effects.clone(),
                )
            });
        let sig = ty.stored_signature().unwrap();
        if sig.inputs.len() != item.param_tys.len() {
            return Err(fail("E_CLOSURE_ARITY: incompatible stored function arity"));
        }
        if sig
            .inputs
            .iter()
            .zip(&item.param_modes)
            .any(|(p, mode)| p.ownership != *mode)
        {
            return Err(fail(
                "E_CLOSURE_MODE: incompatible stored parameter ownership",
            ));
        }
        if item
            .effects
            .iter()
            .any(|e| !sig.allowed_effects.contains(e))
            || sig
                .allowed_effects
                .iter()
                .any(|e| !item.effects.contains(e))
        {
            return Err(fail(
                "E_CLOSURE_EFFECT: incompatible stored function effects",
            ));
        }
        let mut subst = HashMap::new();
        let mut selected = Selection::new();
        for (param, expected) in item.param_tys.iter().zip(&sig.inputs) {
            unify_type_params(param, &expected.ty, &mut subst);
            if let (Type::TypeParam(tp), Some(bound)) = (param, item.callback(param)) {
                let required = callback_type(bound, &expected.ty, site.span)?;
                unify_type_params(&required, &expected.ty, &mut subst);
                selected.insert(tp.clone(), required);
            }
        }
        unify_type_params(&item.ret_ty, &sig.result.ty, &mut subst);
        if ty_has_type_param(&ty)
            || item.type_params.iter().any(|p| !subst.contains_key(p))
            || selected
                .iter()
                .any(|(tp, required)| subst.get(tp) != Some(&substitute_type(required, &subst)))
            || item
                .param_tys
                .iter()
                .zip(&sig.inputs)
                .any(|(t, p)| substitute_type(t, &subst) != p.ty)
            || substitute_type(&item.ret_ty, &subst) != sig.result.ty
        {
            return Err(fail(
                "E_TYPE_MISMATCH: incompatible stored function signature",
            ));
        }
        let mut registry = self.stored.borrow_mut();
        let target = registry.adapted(name, item, selected);
        Ok(registry.store(&ty, &target, site))
    }

    pub(super) fn store_literal(
        &self,
        closure: &mut ClosureExpr,
        ty: &Type,
        site: &CallSite,
    ) -> Result<ExprKind, String> {
        let sig = ty.stored_signature().unwrap();
        let fail = |message| error(site.span, message);
        if closure.params.len() != sig.inputs.len() {
            return Err(fail("E_CLOSURE_ARITY: incompatible stored literal arity"));
        }
        if site.env.proof
            || ty_has_type_param(ty)
            || closure
                .result_hint
                .as_ref()
                .is_some_and(|r| r != &sig.result)
            || closure.params.iter().zip(&sig.inputs).any(|(p, input)| {
                p.ty.as_ref().is_some_and(|ty| ty != &input.ty)
                    || p.refinement.is_some()
                    || p.ownership != input.ownership
            })
        {
            return Err(fail(
                "E_TYPE_MISMATCH: incompatible stored literal signature",
            ));
        }
        let mut env = self.consts.clone();
        env.forbidden.extend(
            site.env
                .bindings
                .iter()
                .filter(|(_, binding)| !matches!(binding, LocalType::Constant(_)))
                .map(|(name, _)| name.clone()),
        );
        env.forbidden.extend(site.env.forbidden.iter().cloned());
        self.resolve_closure(
            closure,
            &CallSite { env: &env, ..*site },
            sig.inputs.iter().map(|p| Some(p.ty.clone())),
            Some(sig.result.ty.clone()),
        )?;
        let mut registry = self.stored.borrow_mut();
        let name = format!("$literal{}", registry.literals.len());
        let mut f = function(name.clone(), site.crate_name, site.span, sig);
        for (p, param) in f.params.iter_mut().zip(&closure.params) {
            p.name.clone_from(&param.name);
            p.span = param.origin;
        }
        f.body = match &mut closure.body {
            ClosureBody::Expr(e) => vec![Stmt {
                kind: StmtKind::Return(take_expr(e)),
                span: site.span,
            }],
            ClosureBody::Block(body) => std::mem::take(body),
        };
        registry.literals.push(f);
        Ok(registry.store(ty, &name, site))
    }

    pub(super) fn invoke_stored(
        &self,
        target: Expr,
        ty: &Type,
        args: &mut Vec<Expr>,
        type_args: &[Type],
        site: &CallSite,
    ) -> Result<ExprKind, String> {
        let sig = ty.stored_signature().unwrap();
        if !type_args.is_empty() || args.len() != sig.inputs.len() {
            return Err(error(
                site.span,
                "E_CLOSURE_ARITY: incompatible stored call arguments",
            ));
        }
        if site.env.proof {
            return Err(error(
                site.span,
                "E_PROOF_PURITY: indirect call in a proof expression",
            ));
        }
        for (arg, input) in args.iter_mut().zip(&sig.inputs) {
            if input.ownership == Ownership::View && self.needs_index_borrow(arg, site) {
                self.resolve_receiver(arg, input.ownership, site)?;
                continue;
            }
            self.resolve_expr(
                arg,
                Some(&input.ty),
                site.fn_ret_ty,
                site.env,
                site.bounds,
                site.crate_name,
            )?;
        }
        args.insert(0, target);
        if ty_has_type_param(ty) {
            let Type::Generic { name, .. } = ty else {
                unreachable!()
            };
            self.stored.borrow_mut().open_calls.insert(name.clone());
            return Ok(ExprKind::Call {
                callee: INVOKE_METHOD.into(),
                args: std::mem::take(args),
                type_args: vec![ty.clone()],
            });
        }
        Ok(ExprKind::Call {
            callee: self.stored.borrow_mut().dispatch(ty, site),
            args: std::mem::take(args),
            type_args: Vec::new(),
        })
    }
}
