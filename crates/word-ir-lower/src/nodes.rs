use std::ops::Deref;
use word_ast::{self as ast, BinOp, Ownership, Span, Type, UnOp};
use word_hir::{DefId, HirExpr, HirExprId, HirFn, HirMatchArm, HirStmt, HirStmtId, HirStruct};
use word_own::HirPath;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Origin {
    Declaration(DefId),
    Expression(DefId, HirExprId),
    Statement(DefId, HirStmtId),
}

pub(crate) struct Expr<'a> {
    raw: &'a ast::Expr,
    pub hir: &'a HirExpr,
    pub owner: DefId,
    pub id: HirExprId,
    pub kind: ExprKind<'a>,
}

impl<'a> Deref for Expr<'a> {
    type Target = ast::Expr;
    fn deref(&self) -> &Self::Target {
        self.raw
    }
}

pub(crate) struct Stmt<'a> {
    pub span: Span,
    pub hir: &'a HirStmt,
    pub id: HirStmtId,
    pub path: HirPath,
    pub kind: StmtKind<'a>,
}

pub(crate) struct MatchArm<'a> {
    pub inout: bool,
    pub path: HirPath,
    pub pattern: Option<Expr<'a>>,
    pub binding: Option<String>,
    pub body: Vec<Stmt<'a>>,
}

pub(crate) enum ExprKind<'a> {
    Int(i64),
    U64(u64),
    Float(u64),
    Bool(bool),
    Str(String),
    Unit,
    Var(String),
    BinOp(BinOp, Box<Expr<'a>>, Box<Expr<'a>>),
    UnOp(UnOp, Box<Expr<'a>>),
    Cast(Box<Expr<'a>>, Type),
    Call {
        callee: String,
        args: Vec<Expr<'a>>,
        type_args: Vec<Type>,
    },
    ArrayLit(Vec<Expr<'a>>),
    ArrayRepeat(Box<Expr<'a>>, usize),
    ArrayRepeatConst(Box<Expr<'a>>, String),
    Index(Box<Expr<'a>>, Box<Expr<'a>>),
    StructLit {
        name: String,
        fields: Vec<(String, Expr<'a>)>,
        type_args: Vec<Type>,
    },
    FieldAccess(Box<Expr<'a>>, String),
    EnumVariant {
        enum_name: String,
        variant: String,
        payload: Option<Box<Expr<'a>>>,
        type_args: Vec<Type>,
    },
    NewResource {
        name: String,
        state: String,
    },
    Proof,
    Quantifier,
    Closure,
    Try,
    Unsupported,
}

pub(crate) enum StmtKind<'a> {
    GhostLet,
    Let {
        name: String,
        ownership: Ownership,
        ty: Type,
        value: Expr<'a>,
    },
    LetMatch {
        name: String,
        ownership: Ownership,
        ty: Type,
        scrutinee: Expr<'a>,
        arms: Vec<MatchArm<'a>>,
    },
    Assign {
        name: String,
        value: Expr<'a>,
    },
    PlaceAssign {
        target: Expr<'a>,
        value: Expr<'a>,
    },
    FieldAssign {
        target: String,
        fields: Vec<String>,
        value: Expr<'a>,
    },
    IndexAssign {
        array: String,
        fields: Vec<String>,
        index: Expr<'a>,
        value: Expr<'a>,
    },
    If {
        cond: Expr<'a>,
        then_body: Vec<Stmt<'a>>,
        else_body: Vec<Stmt<'a>>,
    },
    Match {
        scrutinee: Expr<'a>,
        arms: Vec<MatchArm<'a>>,
    },
    While {
        test_prefix: Vec<Stmt<'a>>,
        cond: Expr<'a>,
        body: Vec<Stmt<'a>>,
    },
    Break,
    Continue,
    Return(Expr<'a>),
    Expr(Expr<'a>),
    Transition {
        var: String,
        new_state: String,
    },
    Consume {
        var: String,
    },
}

pub(crate) struct Nodes<E, S> {
    owner: DefId,
    exprs: std::iter::Enumerate<E>,
    stmts: std::iter::Enumerate<S>,
}

fn invalid() -> String {
    "lower: E_HIR_MIRROR: inconsistent typed node order".to_string()
}

impl<'a, E, S> Nodes<E, S>
where
    E: Iterator<Item = (&'a ast::Expr, &'a HirExpr)>,
    S: Iterator<Item = (&'a ast::Stmt, &'a HirStmt)>,
{
    pub fn new(owner: DefId, exprs: E, stmts: S) -> Self {
        Self {
            owner,
            exprs: exprs.enumerate(),
            stmts: stmts.enumerate(),
        }
    }

    fn finish<T>(mut self, value: T) -> Result<T, String> {
        if self.exprs.next().is_some() || self.stmts.next().is_some() {
            return Err(invalid());
        }
        Ok(value)
    }

    pub fn function(mut self, f: &HirFn) -> Result<Vec<Stmt<'a>>, String> {
        for _ in f
            .params
            .iter()
            .filter_map(|p| p.refinement.as_ref())
            .chain(&f.requires)
            .chain(&f.ensures)
            .chain(&f.decreases)
            .chain(&f.ret_refinement)
        {
            self.expr()?;
        }
        self.body(&f.body)
    }

    pub fn body(mut self, stmts: &[HirStmt]) -> Result<Vec<Stmt<'a>>, String> {
        let body = self.block(stmts, &HirPath::default())?;
        self.finish(body)
    }

    pub fn defaults(mut self, decl: &HirStruct) -> Result<Vec<Option<Expr<'a>>>, String> {
        for _ in decl.field_ranges.iter().flatten() {
            self.expr()?;
        }
        let values = decl
            .defaults
            .iter()
            .map(|v| v.as_ref().map(|_| self.expr()).transpose())
            .collect::<Result<_, _>>()?;
        self.finish(values)
    }

    fn args(&mut self, args: &[HirExpr]) -> Result<Vec<Expr<'a>>, String> {
        args.iter().map(|_| self.expr()).collect()
    }

    fn boxed(&mut self) -> Result<Box<Expr<'a>>, String> {
        self.expr().map(Box::new)
    }

    fn expr(&mut self) -> Result<Expr<'a>, String> {
        use ast::ExprKind as A;
        use word_hir::HirExprKind as H;
        use ExprKind::*;
        let (ordinal, (raw, hir)) = self.exprs.next().ok_or_else(invalid)?;
        let kind = match &hir.kind {
            H::Int(n) => Int(*n),
            H::Float(n) => Float(*n),
            H::Bool(b) => Bool(*b),
            H::Str(s) => Str(s.clone()),
            H::Unit => Unit,
            H::Var { name, .. } => Var(name.clone()),
            H::BinOp(op, ..) => BinOp(*op, self.boxed()?, self.boxed()?),
            H::UnOp(op, ..) => UnOp(*op, self.boxed()?),
            H::Cast(..) => {
                let A::Cast(_, t) = &raw.kind else {
                    return Err(invalid());
                };
                Cast(self.boxed()?, t.clone())
            }
            H::Call { args, .. } => {
                let A::Call {
                    callee, type_args, ..
                } = &raw.kind
                else {
                    return Err(invalid());
                };
                Call {
                    callee: callee.clone(),
                    args: self.args(args)?,
                    type_args: type_args.clone(),
                }
            }
            H::ArrayLit(es) => ArrayLit(self.args(es)?),
            H::ArrayRepeat(_, n) => ArrayRepeat(self.boxed()?, *n),
            H::ArrayRepeatConst { const_name, .. } => {
                ArrayRepeatConst(self.boxed()?, const_name.clone())
            }
            H::ElemLoad { .. } => Index(self.boxed()?, self.boxed()?),
            H::FieldAccess(_, name) => FieldAccess(self.boxed()?, name.clone()),
            H::StructLit { name, fields, .. } => {
                let A::StructLit { type_args, .. } = &raw.kind else {
                    return Err(invalid());
                };
                StructLit {
                    name: name.clone(),
                    fields: fields
                        .iter()
                        .map(|(k, _)| Ok((k.clone(), self.expr()?)))
                        .collect::<Result<_, String>>()?,
                    type_args: type_args.clone(),
                }
            }
            H::EnumVariant {
                enum_name,
                variant,
                payload,
                ..
            } => {
                let A::EnumVariant { type_args, .. } = &raw.kind else {
                    return Err(invalid());
                };
                EnumVariant {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    payload: payload.as_ref().map(|_| self.boxed()).transpose()?,
                    type_args: type_args.clone(),
                }
            }
            H::NewResource { name, state, .. } => NewResource {
                name: name.clone(),
                state: state.clone(),
            },
            H::SpecInt(n) if hir.ty == word_hir::HirTy::U64 && n.0 > i128::from(i64::MAX) => {
                U64(u64::try_from(n.0).map_err(|_| "lower: literal out of range for u64")?)
            }
            H::SpecInt(_) | H::RefSubject(_) => Proof,
            H::Quantifier { .. } => {
                self.expr()?;
                self.expr()?;
                self.expr()?;
                Quantifier
            }
            H::Closure { body, .. } => {
                match body {
                    word_hir::hir::HirClosureBody::Expr(_) => {
                        self.expr()?;
                    }
                    word_hir::hir::HirClosureBody::Block(b) => {
                        self.block(b, &HirPath::default())?;
                    }
                }
                Closure
            }
            H::Try(_) => {
                self.expr()?;
                Try
            }
            H::MethodCall { args, .. } => {
                self.expr()?;
                self.args(args)?;
                Unsupported
            }
            H::If {
                then_body,
                else_body,
                ..
            } => {
                self.expr()?;
                self.block(then_body, &HirPath::default())?;
                self.block(else_body, &HirPath::default())?;
                Unsupported
            }
            H::Match { arms, .. } => {
                self.expr()?;
                self.arms(arms, &HirPath::default())?;
                Unsupported
            }
            H::Opaque => return Err(invalid()),
        };
        Ok(Expr {
            raw,
            hir,
            kind,
            owner: self.owner,
            id: HirExprId(ordinal),
        })
    }

    fn arms(
        &mut self,
        arms: &[HirMatchArm],
        parent: &HirPath,
    ) -> Result<Vec<MatchArm<'a>>, String> {
        arms.iter()
            .enumerate()
            .map(|(i, a)| {
                let path = parent.child(i);
                Ok(MatchArm {
                    inout: a.inout,
                    pattern: a.pattern.as_ref().map(|_| self.expr()).transpose()?,
                    binding: a.binding.as_ref().map(|(name, _, _)| name.clone()),
                    body: self.block(&a.body, &path)?,
                    path,
                })
            })
            .collect()
    }

    fn block(&mut self, body: &[HirStmt], parent: &HirPath) -> Result<Vec<Stmt<'a>>, String> {
        body.iter()
            .enumerate()
            .map(|(i, _)| self.stmt(parent.child(i)))
            .collect()
    }

    fn stmt(&mut self, path: HirPath) -> Result<Stmt<'a>, String> {
        use ast::StmtKind as A;
        use word_hir::HirStmtKind as H;
        use StmtKind::*;
        let (ordinal, (raw, hir)) = self.stmts.next().ok_or_else(invalid)?;
        let kind = match &hir.kind {
            H::GhostLet { .. } => {
                self.expr()?;
                GhostLet
            }
            H::Let {
                name,
                ownership,
                refinement,
                ..
            } => {
                let A::Let { ty, .. } = &raw.kind else {
                    return Err(invalid());
                };
                if refinement.is_some() {
                    self.expr()?;
                }
                Let {
                    name: name.clone(),
                    ownership: *ownership,
                    ty: ty.clone(),
                    value: self.expr()?,
                }
            }
            H::LetMatch {
                name,
                ownership,
                refinement,
                arms,
                ..
            } => {
                let A::LetMatch { ty, .. } = &raw.kind else {
                    return Err(invalid());
                };
                if refinement.is_some() {
                    self.expr()?;
                }
                LetMatch {
                    name: name.clone(),
                    ownership: *ownership,
                    ty: ty.clone(),
                    scrutinee: self.expr()?,
                    arms: self.arms(arms, &path)?,
                }
            }
            H::Assign { name, .. } => Assign {
                name: name.clone(),
                value: self.expr()?,
            },
            H::FieldAssign { target, fields, .. } => FieldAssign {
                target: target.clone(),
                fields: fields.clone(),
                value: self.expr()?,
            },
            H::PlaceAssign { .. } => PlaceAssign {
                target: self.expr()?,
                value: self.expr()?,
            },
            H::ElemStore {
                container, fields, ..
            } => IndexAssign {
                array: container.clone(),
                fields: fields.clone(),
                index: self.expr()?,
                value: self.expr()?,
            },
            H::If {
                then_body,
                else_body,
                ..
            } => If {
                cond: self.expr()?,
                then_body: self.block(then_body, &path.child(0))?,
                else_body: self.block(else_body, &path.child(1))?,
            },
            H::Match { arms, .. } => Match {
                scrutinee: self.expr()?,
                arms: self.arms(arms, &path)?,
            },
            H::While {
                test_prefix,
                invariants,
                decreases,
                body,
                ..
            } => {
                let test_prefix = self.block(test_prefix, &path.child(0))?;
                let cond = self.expr()?;
                for _ in invariants.iter().chain(decreases) {
                    self.expr()?;
                }
                While {
                    test_prefix,
                    cond,
                    body: self.block(body, &path.child(1))?,
                }
            }
            H::Return(_) => Return(self.expr()?),
            H::Expr(_) => Expr(self.expr()?),
            H::Break => Break,
            H::Continue => Continue,
            H::Transition { var, new_state, .. } => Transition {
                var: var.clone(),
                new_state: new_state.clone(),
            },
            H::Consume { var, .. } => Consume { var: var.clone() },
        };
        Ok(Stmt {
            span: hir.span,
            hir,
            id: HirStmtId(ordinal),
            path,
            kind,
        })
    }
}

pub(crate) fn flatten_field_access<'a, 's>(mut expr: &'s Expr<'a>) -> (&'s Expr<'a>, Vec<String>) {
    let mut fields = Vec::new();
    while let ExprKind::FieldAccess(inner, name) = &expr.kind {
        fields.push(name.clone());
        expr = inner;
    }
    fields.reverse();
    (expr, fields)
}
