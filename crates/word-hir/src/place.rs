use crate::{
    DefId, HirCallTarget, HirExpr, HirExprKind, HirProgram, HirTy, HirVarRef, IntrinsicKind,
    LocalId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LoopVersion {
    Entry,
    Head,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Projection {
    Field(String),
    Length,
    Model(DefId),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Place {
    pub root: LocalId,
    pub projections: Vec<Projection>,
    pub version: LoopVersion,
}

impl Place {
    pub fn head(root: LocalId) -> Self {
        Self {
            root,
            projections: Vec::new(),
            version: LoopVersion::Head,
        }
    }

    pub fn entry(root: LocalId) -> Self {
        Self {
            version: LoopVersion::Entry,
            ..Self::head(root)
        }
    }

    #[must_use]
    pub fn project(mut self, projection: Projection) -> Self {
        self.projections.push(projection);
        self
    }
}

impl HirProgram {
    pub fn integer_place(&self, expr: &HirExpr, version: LoopVersion) -> Option<Place> {
        if !crate::typeck::is_integer(&expr.ty) {
            return None;
        }
        let mut projections = Vec::new();
        let mut current = expr;
        loop {
            match &current.kind {
                HirExprKind::Var {
                    res: HirVarRef::Local(root),
                    ..
                } => {
                    projections.reverse();
                    return Some(Place {
                        root: *root,
                        projections,
                        version,
                    });
                }
                HirExprKind::FieldAccess(base, field) => {
                    projections.push(match base.ty {
                        HirTy::Struct(id, _) => {
                            let decl = self.struct_by_def(id)?;
                            if !decl.fields.iter().any(|(name, _)| name == field) {
                                return None;
                            }
                            Projection::Field(field.clone())
                        }
                        HirTy::Slice(_) | HirTy::Array(..) if field == "len" => Projection::Length,
                        _ => return None,
                    });
                    current = base;
                }
                HirExprKind::Call {
                    target: HirCallTarget::Intrinsic(IntrinsicKind::SliceLen, _, _),
                    args,
                } => {
                    let [base] = args.as_slice() else {
                        return None;
                    };
                    if !matches!(base.ty, HirTy::Slice(_)) {
                        return None;
                    }
                    projections.push(Projection::Length);
                    current = base;
                }
                HirExprKind::MethodCall {
                    target: HirCallTarget::Intrinsic(IntrinsicKind::SliceLen, _, _),
                    receiver,
                    args,
                    ..
                } if args.is_empty() && matches!(receiver.ty, HirTy::Slice(_)) => {
                    projections.push(Projection::Length);
                    current = receiver;
                }
                _ => return None,
            }
        }
    }
}
