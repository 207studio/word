use crate::nodes::{Expr, ExprKind, Origin, Stmt, StmtKind};
use std::collections::{BTreeMap, BTreeSet};

use word_ast::*;
use word_hir::{RuntimeCheck, RuntimeChecks};
use word_ir::ConstEnv;
use word_own::{BodyPlan, ExitIndex};

use super::{ModuleLowerCtx, Origins, Session, LOWER};
use crate::hir_types::BodyTypes;

#[derive(Default)]
struct Input<'a> {
    checks: Option<&'a RuntimeChecks>,
    encoded_sites: usize,
    bytes: Vec<u8>,
    calls: BTreeSet<String>,
    spans: Vec<Origin>,
    locations: Vec<Span>,
    edges: BTreeMap<NodeKey, Span>,
    unsupported: bool,
}

impl Input<'_> {
    fn len(&mut self, n: usize) {
        self.bytes.extend((n as u64).to_le_bytes());
    }

    fn text(&mut self, value: &str) {
        self.len(value.len());
        self.bytes.extend(value.as_bytes());
    }

    fn strings(&mut self, values: &[String]) {
        self.len(values.len());
        for value in values {
            self.text(value);
        }
    }

    fn ty(&mut self, ty: &Type) {
        match ty {
            Type::Array(t, n) => {
                self.bytes.push(1);
                self.ty(t);
                self.len(*n);
            }
            Type::NamedArray(t, n) => {
                self.bytes.push(2);
                self.ty(t);
                self.text(n);
            }
            Type::Slice(t) => {
                self.bytes.push(3);
                self.ty(t);
            }
            Type::Struct(n) => {
                self.bytes.push(4);
                self.text(n);
            }
            Type::Enum(n) => {
                self.bytes.push(5);
                self.text(n);
            }
            Type::Resource { name, state } => {
                self.bytes.push(6);
                self.text(name);
                self.text(state);
            }
            Type::Generic { name, args } => {
                self.bytes.push(7);
                self.text(name);
                self.types(args);
            }
            Type::TypeParam(n) => {
                self.bytes.push(8);
                self.text(n);
            }
            _ => {
                self.bytes.push(0);
                self.text(&ty.display());
            }
        }
    }

    fn types(&mut self, types: &[Type]) {
        self.len(types.len());
        for t in types {
            self.ty(t);
        }
    }

    fn params(&mut self, params: &[Param], ret: &Type) {
        self.len(params.len());
        for p in params {
            self.text(&p.name);
            self.bytes.push(p.ownership as u8);
            self.ty(&p.ty);
        }
        self.ty(ret);
    }

    fn span(&mut self, origin: Origin, span: &Span) {
        self.spans.push(origin);
        self.locations.push(*span);
    }

    fn optional(&mut self, e: Option<&Expr>, types: Option<&BodyTypes>) {
        self.bytes.push(e.is_some() as u8);
        if let Some(e) = e {
            self.expr(e, types);
        }
    }

    fn runtime_sites(&mut self, e: &Expr, types: Option<&BodyTypes>) {
        if let Some(checks) = self.checks {
            for (&(owner, id, kind), file) in
                checks.range((e.owner, e.id, RuntimeCheck::Arithmetic)..)
            {
                if (owner, id) != (e.owner, e.id) {
                    break;
                }
                self.encoded_sites += 1;
                match kind {
                    RuntimeCheck::Arithmetic => self.bytes.push(1),
                    RuntimeCheck::Index => self.bytes.push(2),
                    RuntimeCheck::VecIndex => {
                        self.bytes.push(3);
                        if let Some(path) = types.and_then(|t| t.index_length_path(e)) {
                            self.strings(&path);
                        } else {
                            self.unsupported = true;
                        }
                    }
                    RuntimeCheck::SliceRange => self.bytes.push(4),
                    RuntimeCheck::Narrow { min, max } => {
                        self.bytes.push(5);
                        self.bytes.extend(min.to_le_bytes());
                        self.bytes.extend(max.to_le_bytes());
                    }
                }
                self.bytes.push(file.is_some() as u8);
                if let Some(path) = file {
                    self.text(path);
                    self.len(e.span.line);
                }
            }
        }
        self.bytes.push(0);
    }

    fn expr(&mut self, e: &Expr, types: Option<&BodyTypes>) {
        use ExprKind::*;
        self.runtime_sites(e, types);
        if let Some(types) = types {
            self.ty(&types.ty(e).unwrap_or(Type::Infer));
        }
        match &e.kind {
            Int(n) => {
                self.bytes.push(0);
                self.bytes.extend(n.to_le_bytes());
            }
            U64(n) => {
                self.bytes.push(18);
                self.bytes.extend(n.to_le_bytes());
            }
            Float(n) => {
                self.bytes.push(1);
                self.bytes.extend(n.to_le_bytes());
            }
            Bool(b) => self.bytes.extend([2, *b as u8]),
            Str(s) => {
                self.bytes.push(3);
                self.text(s);
            }
            Unit => self.bytes.push(4),
            Var(v) => {
                self.bytes.push(5);
                self.text(v);
            }
            BinOp(op, l, r) => {
                self.bytes.extend([6, *op as u8]);
                self.expr(l, types);
                self.expr(r, types);
            }
            UnOp(op, v) => {
                self.bytes.extend([7, *op as u8]);
                self.expr(v, types);
            }
            Cast(v, t) => {
                self.bytes.push(8);
                self.expr(v, types);
                self.ty(t);
            }
            Call {
                callee,
                args,
                type_args,
            } => {
                self.span(Origin::Expression(e.owner, e.id), &e.span);
                self.calls.insert(callee.clone());
                if let Some(types) = types {
                    match types.target(e) {
                        Some(word_hir::HirCallTarget::Direct(..)) => {
                            if let Some(f) = types.callee(e) {
                                self.bytes.push(types.extern_callee(e).is_some() as u8);
                                self.text(&f.crate_name);
                                self.text(&f.name);
                            } else {
                                self.unsupported = true;
                            }
                        }
                        Some(word_hir::HirCallTarget::Intrinsic(kind, name, _)) => {
                            self.bytes.extend([2, *kind as u8]);
                            self.text(name);
                        }
                        _ => self.unsupported = true,
                    }
                }
                if callee == "thread.spawn" {
                    if let Some(Var(name)) = args.first().map(|a| &a.kind) {
                        self.calls.insert(name.clone());
                        if let Some(types) = types {
                            if let Some((_, f)) = types.thread_target(&args[0], name) {
                                self.text(&f.crate_name);
                            } else {
                                self.unsupported = true;
                            }
                        }
                    }
                }
                self.bytes.push(9);
                self.text(callee);
                self.types(type_args);
                self.len(args.len());
                for arg in args {
                    self.expr(arg, types);
                }
            }
            ArrayLit(es) => {
                self.bytes.push(10);
                self.len(es.len());
                for v in es {
                    self.expr(v, types);
                }
            }
            ArrayRepeat(v, n) => {
                self.bytes.push(11);
                self.expr(v, types);
                self.len(*n);
            }
            ArrayRepeatConst(v, n) => {
                self.bytes.push(12);
                self.expr(v, types);
                self.text(n);
            }
            Index(v, i) => {
                self.bytes.push(13);
                self.expr(v, types);
                self.expr(i, types);
            }
            StructLit {
                name,
                fields,
                type_args,
            } => {
                self.bytes.push(14);
                self.text(name);
                self.types(type_args);
                self.len(fields.len());
                for (n, v) in fields {
                    self.text(n);
                    self.expr(v, types);
                }
            }
            FieldAccess(v, n) => {
                self.bytes.push(15);
                self.expr(v, types);
                self.text(n);
            }
            EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                self.bytes.push(16);
                self.text(enum_name);
                self.text(variant);
                self.types(type_args);
                self.optional(payload.as_deref(), types);
            }
            NewResource { name, state } => {
                self.bytes.push(17);
                self.text(name);
                self.text(state);
            }
            _ => self.unsupported = true,
        }
    }

    fn block(&mut self, body: &[Stmt], types: &BodyTypes, index: &ExitIndex) {
        use StmtKind::*;
        self.len(body.len());
        for stmt in body {
            self.span(Origin::Statement(types.owner, stmt.id), &stmt.span);
            self.edges.insert(index.at(&stmt.path), stmt.span);
            if types.proof_stmt(stmt) {
                self.bytes.push(0);
                continue;
            }
            match &stmt.kind {
                GhostLet { .. } => unreachable!(),
                Let {
                    name,
                    ownership,
                    ty,
                    ..
                }
                | LetMatch {
                    name,
                    ownership,
                    ty,
                    ..
                } => {
                    self.bytes.extend([1, *ownership as u8]);
                    self.text(name);
                    self.ty(ty);
                    self.ty(&types.local_ty(stmt).unwrap_or(Type::Infer));
                }
                Assign { name, .. } => {
                    self.bytes.push(2);
                    self.text(name);
                }
                PlaceAssign { target, .. } => {
                    self.bytes.push(16);
                    self.expr(target, Some(types));
                }
                FieldAssign { target, fields, .. } => {
                    self.bytes.push(3);
                    self.text(target);
                    self.strings(fields);
                }
                IndexAssign {
                    array,
                    fields,
                    index,
                    ..
                } => {
                    self.bytes.push(4);
                    self.text(array);
                    self.strings(fields);
                    self.expr(index, Some(types));
                }
                If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.bytes.push(5);
                    self.expr(cond, Some(types));
                    self.block(then_body, types, index);
                    self.block(else_body, types, index);
                }
                Match { .. } => self.bytes.push(6),
                While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.bytes.push(7);
                    self.block(test_prefix, types, index);
                    self.expr(cond, Some(types));
                    self.block(body, types, index);
                }
                Break => self.bytes.push(8),
                Continue => self.bytes.push(9),
                Return(e) => {
                    self.bytes.push(10);
                    self.expr(e, Some(types));
                }
                Expr(e) => {
                    self.bytes.push(11);
                    self.expr(e, Some(types));
                }
                Transition { var, new_state } => {
                    self.bytes.push(12);
                    self.text(var);
                    self.text(new_state);
                }
                Consume { var } => {
                    self.bytes.push(13);
                    self.text(var);
                }
            }
            match &stmt.kind {
                Let { value, .. }
                | Assign { value, .. }
                | PlaceAssign { value, .. }
                | FieldAssign { value, .. }
                | IndexAssign { value, .. } => {
                    self.bytes.push(14);
                    self.expr(value, Some(types));
                }
                LetMatch {
                    scrutinee, arms, ..
                }
                | Match { scrutinee, arms } => {
                    self.bytes.push(15);
                    self.expr(scrutinee, Some(types));
                    self.len(arms.len());
                    let hir = types.arms(stmt).ok();
                    for (i, arm) in arms.iter().enumerate() {
                        self.bytes.push(arm.inout as u8);
                        self.edges.insert(index.at(&arm.path), scrutinee.span);
                        let binding = hir.and_then(|a| a.get(i)).and_then(|a| types.binding(a));
                        self.bytes.push(binding.is_some() as u8);
                        if let Some((name, ty)) = binding {
                            self.text(&name);
                            self.ty(&ty);
                        }
                        self.optional(arm.pattern.as_ref(), Some(types));
                        self.text(arm.binding.as_deref().unwrap_or_default());
                        self.block(&arm.body, types, index);
                    }
                }
                _ => {}
            }
        }
    }

    fn node(&mut self, node: &NodeKey, root: &NodeKey) {
        if node.source_item != root.source_item
            || node.expansion_role != ExpansionRole::Written
            || !node
                .lexical_child_path
                .starts_with(&root.lexical_child_path)
        {
            self.unsupported = true;
        }
        self.len(node.lexical_child_path.len());
        for part in node.lexical_child_path.iter().skip(1) {
            self.bytes.extend(part.to_le_bytes());
        }
    }

    fn plan(&mut self, plan: &BodyPlan, root: &NodeKey) {
        self.len(plan.len());
        for ((edge, kind), p) in plan {
            if edge != &p.edge || kind != &p.kind || self.edges.get(edge) != Some(&p.span) {
                self.unsupported = true;
            }
            self.node(edge, root);
            self.bytes.push(*kind as u8);
            for actions in [&p.transfer, &p.live_flags] {
                self.len(actions.len());
                for k in actions {
                    self.node(k, root);
                }
            }
            self.len(p.cleanup_lifo.len());
            for action in &p.cleanup_lifo {
                self.node(&action.binding, root);
                self.text(&action.name);
                self.text(&action.type_key);
            }
            self.strings(&p.writebacks);
        }
    }

    fn signatures(&mut self, signatures: &BTreeMap<String, Vec<u8>>) {
        self.len(self.calls.len());
        for name in std::mem::take(&mut self.calls) {
            self.text(&name);
            let bytes = signatures.get(&name).map_or(&[][..], Vec::as_slice);
            self.len(bytes.len());
            self.bytes.extend(bytes);
        }
    }

    fn markers(&mut self, origins: &mut Origins, key: String) {
        if !origins.enabled {
            return;
        }
        self.len(self.locations.len());
        for loc in &self.locations {
            self.bytes.push((loc.line != 0) as u8);
        }
        origins.add(
            key,
            std::mem::take(&mut self.spans),
            std::mem::take(&mut self.locations),
        );
    }
}

impl Session<'_> {
    pub(crate) fn prepare(
        &mut self,
        program: &Program,
        consts: &ConstEnv,
        origins: &mut Origins,
        types: &BodyTypes,
    ) {
        let Some(cache) = self.cache else { return };
        for f in &program.functions {
            let mut s = Input::default();
            s.text(&f.crate_name);
            s.bytes.extend([
                0,
                f.is_pub as u8,
                f.is_extern_c as u8,
                f.is_proof() as u8,
                f.ret_ownership as u8,
            ]);
            s.params(&f.params, &f.ret_ty);
            s.strings(&f.effects);
            if let Some(targets) = program.dispatch_tables.get(&f.name) {
                s.strings(targets);
            }
            self.signatures.insert(f.name.clone(), s.bytes);
        }
        for f in &program.extern_fns {
            let mut s = Input::default();
            s.text(&f.crate_name);
            s.bytes.push(1);
            s.params(&f.params, &f.ret_ty);
            self.signatures.insert(f.name.clone(), s.bytes);
        }
        let mut input = Input {
            checks: Some(&self.runtime_checks),
            ..Input::default()
        };
        input.len(consts.types.len());
        for (name, t) in &consts.types {
            input.text(name);
            input.ty(t);
            if let Some(v) = consts.ints.get(name) {
                input.bytes.push(0);
                input.bytes.extend(v.to_le_bytes());
            } else if let Some(v) = consts.bools.get(name) {
                input.bytes.extend([1, *v as u8]);
            } else if let Some(v) = consts.strs.get(name) {
                input.bytes.push(2);
                input.text(v);
            } else if let Some(v) = consts.floats.get(name) {
                input.bytes.push(3);
                input.bytes.extend(v.to_le_bytes());
            } else if let Some(data) = consts.arrays.get(name) {
                input.bytes.push(4);
                input.len(data.as_bytes().len());
                input.bytes.extend(data.as_bytes());
            } else {
                input.unsupported = true;
            }
        }
        let mut structs: Vec<_> = program.structs.iter().collect();
        structs.sort_by_key(|s| &s.name);
        input.len(structs.len());
        for s in structs {
            input.text(&s.name);
            input.text(&s.crate_name);
            input.strings(&s.view_fields);
            input.len(s.fields.len());
            for (name, ty) in &s.fields {
                input.text(name);
                input.ty(ty);
            }
            input.len(s.defaults.len());
            for value in types.defaults(&s.name).expect("validated struct") {
                input.optional(value.as_ref(), None);
            }
            input.markers(origins, format!("default:{}", s.name));
        }
        let mut enums: Vec<_> = program.enums.iter().collect();
        enums.sort_by_key(|e| &e.name);
        input.len(enums.len());
        for e in enums {
            input.text(&e.name);
            input.text(&e.crate_name);
            input.len(e.variants.len());
            for v in &e.variants {
                input.text(&v.name);
                input.bytes.extend(v.discriminant.to_le_bytes());
                input.bytes.push(v.payload.is_some() as u8);
                if let Some(t) = &v.payload {
                    input.ty(t);
                }
            }
        }
        let mut drops: Vec<_> = program.drops.iter().collect();
        drops.sort_by_key(|d| &d.type_name);
        input.len(drops.len());
        for d in drops {
            input.text(&d.crate_name);
            input.text(&d.type_name);
            input.text(&d.self_name);
            input.strings(&d.effects);
        }
        input.signatures(&self.signatures);
        self.layout = (!input.unsupported).then(|| {
            cache.digest(
                LOWER,
                &[
                    b"layout-v3",
                    cache.target().as_bytes(),
                    &[origins.enabled as u8],
                    &input.bytes,
                ],
            )
        });
    }

    pub(crate) fn body_key(
        &mut self,
        name: &str,
        proof_name: &str,
        decl: (&Span, &[Stmt]),
        types: &BodyTypes,
        exits: (&ExitIndex, &BodyPlan),
        module: &mut ModuleLowerCtx,
    ) {
        let Some(cache) = self.cache else { return };
        let sites = module.runtime_sites(types.owner).count();
        let mut input = Input {
            checks: (sites != 0).then_some(&module.runtime_checks),
            ..Input::default()
        };
        input.span(Origin::Declaration(types.owner), decl.0);
        input.edges.insert(exits.0.root(), *decl.0);
        input.block(decl.1, types, exits.0);
        input.plan(exits.1, &exits.0.root());
        input.calls.insert(name.to_owned());
        input.signatures(&self.signatures);
        input.markers(&mut module.origins, name.to_owned());
        let Some(proof) = cache.proof(proof_name).filter(|s| !s.is_empty()) else {
            return;
        };
        if input.unsupported || input.encoded_sites != sites {
            return;
        }
        let exec = cache.digest(
            "WORD_EXEC_3",
            &[proof_name.as_bytes(), proof.as_bytes(), &input.bytes],
        );
        self.derive(name, exec.as_bytes());
    }

    pub(crate) fn derive(&mut self, name: &str, dependencies: &[u8]) {
        if let (Some(cache), Some(layout)) = (self.cache, &self.layout) {
            self.keys.insert(
                name.into(),
                cache.digest(
                    LOWER,
                    &[b"ir-v5", name.as_bytes(), layout.as_bytes(), dependencies],
                ),
            );
        }
    }
}
