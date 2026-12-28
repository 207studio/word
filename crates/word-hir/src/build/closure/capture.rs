use word_ast::{CallableKind, Ownership, Span};

use super::{Builder, Frame};
use crate::visit::Node;
use crate::{
    typeck, Capture, CaptureMode, HirCallTarget, HirExpr, HirExprKind, HirStmtKind, HirTy,
    HirVarRef, PlaceId,
};

impl Frame {
    pub(super) fn inherit(&mut self, mut capture: Capture, drops: &word_ast::DropInfo) {
        if capture.source.root >= self.first_local {
            return;
        }
        if capture.mode == CaptureMode::Move {
            if drops.is_move_only(&capture.ty) {
                self.kind = CallableKind::FnOnce;
            } else {
                capture.mode = CaptureMode::Copy;
            }
        }
        self.forward(capture);
    }

    fn forward(&mut self, mut capture: Capture) {
        if capture.source.root >= self.first_local {
            return;
        }
        if capture.mode == CaptureMode::Unique {
            self.kind = self.kind.max(CallableKind::FnMut);
        }
        if self.moved {
            capture.mode = CaptureMode::Move;
        }
        self.captures.push(capture);
    }

    pub(super) fn normalize(&mut self) {
        self.captures.sort_by(|a, b| a.source.cmp(&b.source));
        let mut out: Vec<Capture> = Vec::new();
        let position = |s: Span| (s.file_id, s.line, s.col);
        for capture in self.captures.drain(..) {
            if let Some(owner) = out.last_mut().filter(|prior| {
                prior.source.root == capture.source.root
                    && capture.source.fields.starts_with(&prior.source.fields)
            }) {
                owner.mode = owner.mode.max(capture.mode);
                if position(capture.first_use) < position(owner.first_use) {
                    owner.first_use = capture.first_use;
                }
            } else {
                out.push(capture);
            }
        }
        self.captures = out;
    }
}

impl Builder<'_, '_> {
    fn capture_place(
        &mut self,
        root: HirVarRef,
        fields: &[String],
        first_use: Span,
        usage: Ownership,
    ) {
        let HirVarRef::Local(id) = root else { return };
        let state = self.planning.as_mut().unwrap();
        if state.local(id).is_some() {
            return;
        }
        let frame = state.frames.last_mut().unwrap();
        if id >= frame.first_local {
            return;
        }
        let local = self.locals.get(id);
        let mut ty = local.ty.clone();
        let mut source = PlaceId {
            root: id,
            fields: Vec::new(),
        };
        for field in fields {
            let HirTy::Struct(def, _) = &ty else { break };
            let Some(index) = self
                .env
                .struct_of(*def)
                .and_then(|decl| decl.fields.iter().position(|(n, _)| n == field))
            else {
                break;
            };
            let Some(next) = self.env.field_ty(&ty, field) else {
                break;
            };
            source.fields.push(index);
            ty = next;
        }
        if typeck::is_unknown(&ty) {
            self.infer_error(
                first_use,
                format!("annotate captured binding `{}`", local.name),
            );
            return;
        }
        let ty = ty.to_ast_in(&self.env.defs, self.crate_name);
        let move_only = state.drops.is_move_only(&ty);
        let mode = match usage {
            Ownership::Inout => CaptureMode::Unique,
            Ownership::Own if move_only => {
                frame.kind = CallableKind::FnOnce;
                CaptureMode::Move
            }
            _ if move_only => CaptureMode::Shared,
            _ => CaptureMode::Copy,
        };
        frame.forward(Capture {
            name: local.name.clone(),
            fields: fields[..source.fields.len()].to_vec(),
            source,
            mode,
            ty,
            origin: local.span,
            first_use,
        });
    }

    pub(super) fn capture_expr(&mut self, e: &HirExpr, usage: Ownership) -> bool {
        let mut base = e;
        let mut fields = Vec::new();
        while let HirExprKind::FieldAccess(inner, name) = &base.kind {
            fields.push(name.clone());
            base = inner;
        }
        let HirExprKind::Var { res, .. } = &base.kind else {
            return false;
        };
        fields.reverse();
        self.capture_place(*res, &fields, base.span, usage);
        true
    }

    fn capture_call<'a>(
        &mut self,
        target: &HirCallTarget,
        mut args: impl Iterator<Item = &'a HirExpr>,
    ) {
        let state = self.planning.as_mut().unwrap();
        let frame = state.frames.last_mut().unwrap();
        match target {
            HirCallTarget::Direct(def, _) => {
                let Some(decl) = self.env.sigs.get(def) else {
                    return;
                };
                if let Some(visible) = decl
                    .decl
                    .and_then(|f| (state.callee_effects)(self.crate_name, f))
                {
                    frame.effects.extend(visible);
                } else {
                    frame.effects.extend(decl.effects.iter().cloned());
                    if let Some(f) = decl.decl {
                        let summaries = state.summaries.get_or_init(|| {
                            crate::SummaryStore::compute(
                                self.env.program,
                                &self.env.defs,
                                &self.env.consts,
                            )
                        });
                        if let Some(summary) = summaries.get_for_callee(&f.crate_name, &f.name) {
                            frame
                                .effects
                                .extend(summary.transitive_effects.iter().cloned());
                        }
                    }
                }
                for (arg, p) in args.zip(decl.source_params) {
                    if matches!(p.ownership, Ownership::Inout | Ownership::Own) {
                        self.capture_expr(arg, p.ownership);
                    }
                }
            }
            HirCallTarget::Iface {
                iface, method_name, ..
            } => {
                let Some(method) = self
                    .env
                    .ifaces
                    .get(iface)
                    .and_then(|decl| decl.methods.iter().find(|m| m.name == *method_name))
                else {
                    return;
                };
                frame.effects.extend(method.effects.iter().cloned());
                for (arg, p) in args.zip(&method.params) {
                    if matches!(p.ownership, Ownership::Inout | Ownership::Own) {
                        self.capture_expr(arg, p.ownership);
                    }
                }
            }
            HirCallTarget::Intrinsic(_, name, _) => {
                crate::summary::collect_intrinsic_effects(name, &mut frame.effects);
                if word_ast::writes_output_slice(name) {
                    if let Some(arg) = args.last() {
                        self.capture_expr(arg, Ownership::Inout);
                    }
                } else if matches!(
                    name.as_str(),
                    "slice.set"
                        | "slice.store_u8"
                        | "slice.store_i64"
                        | "slice.from_array"
                        | "mem.place"
                ) {
                    if let Some(arg) = args.next() {
                        self.capture_expr(arg, Ownership::Inout);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn capture_node(&mut self, node: Node<'_>) -> bool {
        match node {
            Node::Stmt(s) => match &s.kind {
                HirStmtKind::Assign { target: root, .. }
                | HirStmtKind::ElemStore { root, .. }
                | HirStmtKind::Transition { root, .. } => {
                    self.capture_place(*root, &[], s.span, Ownership::Inout)
                }
                HirStmtKind::PlaceAssign { target, .. } => {
                    self.capture_expr(target.place_base(), Ownership::Inout);
                }
                HirStmtKind::FieldAssign { root, fields, .. } => {
                    self.capture_place(*root, fields, s.span, Ownership::Inout)
                }
                HirStmtKind::Consume { root, .. } => {
                    self.capture_place(*root, &[], s.span, Ownership::Own)
                }
                HirStmtKind::Let {
                    ownership: mode @ (Ownership::Own | Ownership::Inout),
                    value,
                    ..
                } => {
                    if !self.capture_expr(value, *mode) && *mode == Ownership::Inout {
                        self.capture_expr(value.place_base(), *mode);
                    }
                }
                HirStmtKind::Match { scrutinee, arms }
                | HirStmtKind::LetMatch {
                    scrutinee, arms, ..
                } if arms.iter().any(|a| a.inout) => {
                    self.capture_expr(scrutinee.place_base(), Ownership::Inout);
                }
                _ => {}
            },
            Node::Expr(e) => match &e.kind {
                HirExprKind::Match { scrutinee, arms } if arms.iter().any(|a| a.inout) => {
                    self.capture_expr(scrutinee.place_base(), Ownership::Inout);
                }
                HirExprKind::Closure { .. } => return false,
                HirExprKind::FieldAccess(..) | HirExprKind::Var { .. } => {
                    return !self.capture_expr(e, Ownership::View)
                }
                HirExprKind::Call { target, args } => self.capture_call(target, args.iter()),
                HirExprKind::MethodCall {
                    receiver,
                    target,
                    args,
                    ..
                } => self.capture_call(target, std::iter::once(receiver.as_ref()).chain(args)),
                _ => {}
            },
        }
        true
    }
}
