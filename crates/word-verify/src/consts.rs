use crate::state::{ConstEvalMark, ConstVal};
use crate::{Owner, UnitCx, MAX_SLICE_LEN};
use std::collections::BTreeMap;
use std::ops::{Add, Div, Mul, Sub};
use word_ast::ast::*;
use word_hir::{canonical_key, DefKind};

struct ConstEval<'s, 'a> {
    cx: UnitCx<'s, 'a>,
    const_env: BTreeMap<String, ConstVal>,
    const_types: BTreeMap<String, Type>,
    const_arrays: BTreeMap<String, Vec<ConstVal>>,
}

impl<'a> ConstEval<'_, 'a> {
    /// Evaluates all top-level `const` declarations in DAG order with cycle detection,
    /// checked i64 arithmetic, checked shift bounds, and checked div-by-0.
    fn evaluate(&mut self) {
        let mut decl_map: BTreeMap<String, &'a ConstDecl> = BTreeMap::new();
        for c in &self.cx.program.consts {
            decl_map.insert(canonical_key(&c.crate_name, &c.name), c);
            decl_map.entry(c.name.clone()).or_insert(c);
        }

        let mut marks: BTreeMap<String, ConstEvalMark> = BTreeMap::new();
        let mut deps_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for c in &self.cx.program.consts {
            let mut deps = Vec::new();
            let mut stack: Vec<&Expr> = vec![&c.value];
            while let Some(cur) = stack.pop() {
                match &cur.kind {
                    ExprKind::Var(n) => {
                        if let Some(dep) = decl_map.get(&self.cx.const_slot(&c.crate_name, n)) {
                            deps.push(canonical_key(&dep.crate_name, &dep.name));
                        }
                    }
                    ExprKind::UnOp(_, x)
                    | ExprKind::Cast(x, _)
                    | ExprKind::FieldAccess(x, _)
                    | ExprKind::Try(x)
                    | ExprKind::ArrayRepeat(x, _)
                    | ExprKind::ArrayRepeatConst(x, _) => stack.push(x),
                    ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                        stack.push(r);
                        stack.push(l);
                    }
                    ExprKind::ArrayLit(xs) => stack.extend(xs.iter()),
                    ExprKind::StructLit { fields, .. } => {
                        stack.extend(fields.iter().map(|(_, v)| v))
                    }
                    ExprKind::EnumVariant {
                        payload: Some(p), ..
                    } => stack.push(p),
                    ExprKind::Call { args, .. } => stack.extend(args.iter()),
                    _ => {}
                }
            }
            deps_map.insert(canonical_key(&c.crate_name, &c.name), deps);
        }
        let mut topo_state: BTreeMap<String, u8> = BTreeMap::new();
        let mut order: Vec<String> = Vec::with_capacity(self.cx.program.consts.len());
        for c in &self.cx.program.consts {
            let root = canonical_key(&c.crate_name, &c.name);
            if topo_state.contains_key(&root) {
                continue;
            }
            topo_state.insert(root.clone(), 1);
            let mut stack: Vec<(String, usize)> = vec![(root, 0)];
            while let Some((cur, idx)) = stack.last_mut() {
                let next_dep = deps_map.get(cur).and_then(|ds| ds.get(*idx)).cloned();
                if let Some(dep) = next_dep {
                    *idx += 1;
                    if !topo_state.contains_key(&dep) {
                        topo_state.insert(dep.clone(), 1);
                        stack.push((dep, 0));
                    }
                } else {
                    let done = cur.clone();
                    stack.pop();
                    topo_state.insert(done.clone(), 2);
                    order.push(done);
                }
            }
        }
        for cname in order {
            if let Some(&c) = decl_map.get(&cname) {
                let _ = self.eval_const_decl(c, &decl_map, &mut marks);
            }
        }
        for c in &self.cx.program.consts {
            let _ = self.eval_const_decl(c, &decl_map, &mut marks);
        }
    }

    pub(crate) fn eval_const_decl(
        &mut self,
        c: &'a ConstDecl,
        decl_map: &BTreeMap<String, &'a ConstDecl>,
        marks: &mut BTreeMap<String, ConstEvalMark>,
    ) -> Option<ConstVal> {
        let key = canonical_key(&c.crate_name, &c.name);
        if let Some(&v) = self.const_env.get(&key) {
            return Some(v);
        }
        match marks.get(&key) {
            Some(ConstEvalMark::Visiting) => {
                self.cx.emit_diag(
                    "E_CONST_CYCLE",
                    Owner {
                        function: &format!("const {}", c.name),
                        crate_hint: &c.crate_name,
                    },
                    &c.span,
                    format!(
                        "cyclic constant dependency detected while evaluating `{}`",
                        c.name
                    ),
                    Some(format!("const {} must form an acyclic DAG", c.name)),
                    format!("break the circular reference involving `const {}`", c.name),
                );
                return None;
            }
            Some(ConstEvalMark::Done) => return None,
            None => {}
        }

        marks.insert(key.clone(), ConstEvalMark::Visiting);
        if let (Type::Array(elem, n), ExprKind::ArrayLit(items)) = (&c.ty, &c.value.kind) {
            let mut values = Vec::with_capacity(items.len());
            for item in items {
                if let Some(v) = self.eval_const_expr(item, c, decl_map, marks) {
                    let fits = match v {
                        ConstVal::Int(x) => elem
                            .int_bounds()
                            .is_some_and(|(lo, hi)| (lo..=hi).contains(&x)),
                        ConstVal::Bool(_) => **elem == Type::Bool,
                        ConstVal::Float(_) => elem.is_float(),
                    };
                    if fits {
                        values.push(v);
                    }
                }
            }
            if values.len() != *n
                || items.len() != *n
                || !(elem.is_integer() || elem.is_float() || **elem == Type::Bool)
            {
                self.cx.emit_diag(
                    "E_TYPE_MISMATCH",
                    Owner {
                        function: &format!("const {}", c.name),
                        crate_hint: &c.crate_name,
                    },
                    &c.span,
                    format!(
                        "array initializer for `{}` must have {n} elements of type `{}`",
                        c.name,
                        elem.display()
                    ),
                    None,
                    "check the array length and element range".into(),
                );
            } else {
                self.const_types.insert(key.clone(), c.ty.clone());
                self.const_arrays.insert(key.clone(), values);
            }
            marks.insert(key, ConstEvalMark::Done);
            return None;
        }
        let val = self.eval_const_expr(&c.value, c, decl_map, marks);
        marks.insert(key.clone(), ConstEvalMark::Done);

        if let Some(v) = val {
            match (&c.ty, v) {
                (Type::Bool, ConstVal::Bool(_)) => {
                    self.define_const(c, v, Type::Bool);
                    Some(v)
                }
                (ty, ConstVal::Float(bits))
                    if ty.is_float()
                        && self
                            .const_float_ty(&c.value)
                            .is_none_or(|src| src.can_widen_to(ty)) =>
                {
                    let v = ConstVal::Float(round_float(ty, f64::from_bits(bits)));
                    self.define_const(c, v, ty.clone());
                    Some(v)
                }
                (ty, ConstVal::Int(n)) if ty.is_integer() => {
                    let (lo, hi) = ty
                        .int_bounds()
                        .unwrap_or((i64::MIN as i128, i64::MAX as i128));
                    if (lo..=hi).contains(&n) {
                        self.define_const(c, v, ty.clone());
                        Some(v)
                    } else {
                        let name = ty.display();
                        self.cx.emit_diag(
                            "E_CONST_OVERFLOW",
                            Owner {
                                function: &format!("const {}", c.name),
                                crate_hint: &c.crate_name,
                            },
                            &c.span,
                            format!(
                                "const `{}: {}` value {} is outside valid {} range [{}, {}]",
                                c.name, name, n, name, lo, hi
                            ),
                            Some(format!("{} <= {} <= {}", lo, c.name, hi)),
                            format!("change `{}` value to fit in {}..={}", c.name, lo, hi),
                        );
                        None
                    }
                }
                (Type::Enum(ename), ConstVal::Int(n)) => {
                    let valid = self
                        .cx
                        .enum_discs
                        .get(ename)
                        .map(|ds| ds.iter().any(|d| *d as i128 == n))
                        .unwrap_or(false);
                    if valid {
                        self.define_const(c, v, c.ty.clone());
                        Some(v)
                    } else {
                        self.cx.emit_diag(
                            "E_TYPE_MISMATCH",
                            Owner {
                                function: &format!("const {}", c.name),
                                crate_hint: &c.crate_name,
                            },
                            &c.span,
                            format!(
                                "const `{}` value {} is not a valid discriminant of enum `{}`",
                                c.name, n, ename
                            ),
                            None,
                            format!("use a valid variant of enum `{}`", ename),
                        );
                        None
                    }
                }
                _ => {
                    self.cx.emit_diag(
                        "E_TYPE_MISMATCH",
                        Owner {
                            function: &format!("const {}", c.name),
                            crate_hint: &c.crate_name,
                        },
                        &c.span,
                        format!(
                            "const `{}` initializer does not match declared type `{}`",
                            c.name,
                            c.ty.display()
                        ),
                        None,
                        format!("change initializer or declared type of `const {}`", c.name),
                    );
                    None
                }
            }
        } else {
            None
        }
    }

    pub(crate) fn eval_const_expr(
        &mut self,
        expr: &Expr,
        owner: &'a ConstDecl,
        decl_map: &BTreeMap<String, &'a ConstDecl>,
        marks: &mut BTreeMap<String, ConstEvalMark>,
    ) -> Option<ConstVal> {
        let ctx_fn = format!("const {}", owner.name);
        match &expr.kind {
            ExprKind::SpecInt(BoundLit(n)) if *n > i64::MAX as i128 && *n <= u64::MAX as i128 => {
                Some(ConstVal::Int(*n))
            }
            ExprKind::Int(n) => Some(ConstVal::Int(*n as i128)),
            ExprKind::Float(bits) => Some(ConstVal::Float(*bits)),
            ExprKind::Cast(inner, to) => {
                let v = self.eval_const_expr(inner, owner, decl_map, marks)?;
                if to.is_float() {
                    let x = match v {
                        ConstVal::Int(n) if *to == Type::F32 => f64::from(n as f32),
                        ConstVal::Int(n) => n as f64,
                        ConstVal::Float(bits) => f64::from_bits(bits),
                        ConstVal::Bool(_) => {
                            self.cx.emit_diag(
                                "E_TYPE_MISMATCH",
                                Owner {
                                    function: &ctx_fn,
                                    crate_hint: &owner.crate_name,
                                },
                                &expr.span,
                                format!(
                                    "`{}` cannot cast a bool to a float in `const {}`",
                                    expr.to_source(),
                                    owner.name
                                ),
                                None,
                                "cast only integers or floats to a float type".to_string(),
                            );
                            return None;
                        }
                    };
                    return Some(ConstVal::Float(round_float(to, x)));
                }
                let n = match v {
                    ConstVal::Int(n) => n,
                    ConstVal::Bool(b) => i128::from(b),
                    ConstVal::Float(bits) => {
                        let value = f64::from_bits(bits);
                        let Some(n) = crate::numeric::checked_float_integer(value, to) else {
                            self.cx.invalid_float_cast(
                                Owner {
                                    function: &ctx_fn,
                                    crate_hint: &owner.crate_name,
                                },
                                expr,
                                value,
                                to,
                            );
                            return None;
                        };
                        n
                    }
                };
                match to.int_bounds() {
                    Some((lo, hi)) if (lo..=hi).contains(&n) => Some(ConstVal::Int(n)),
                    _ => {
                        self.cx.emit_diag(
                            "E_CAST_RANGE",
                            Owner {
                                function: &ctx_fn,
                                crate_hint: &owner.crate_name,
                            },
                            &expr.span,
                            format!(
                                "`{}` is not a value-preserving cast in `const {}`",
                                expr.to_source(),
                                owner.name
                            ),
                            None,
                            "cast only values that fit the target integer type".to_string(),
                        );
                        None
                    }
                }
            }
            ExprKind::Bool(b) => Some(ConstVal::Bool(*b)),
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                ..
            } => {
                if let Some(vdecl) = self.cx.enums.get(enum_name).and_then(|m| m.get(variant)) {
                    if payload.is_some() || vdecl.payload.is_some() {
                        self.cx.emit_diag(
                            "E_CONST_INVALID",
                            Owner { function: &ctx_fn, crate_hint: &owner.crate_name },
                            &expr.span,
                            format!(
                                "payload enum variant `{}::{}` cannot be used as an integer `const` value",
                                enum_name, variant
                            ),
                            None,
                            "use unit enum variants or integer/bool expressions in `const` declarations".to_string(),
                        );
                        return None;
                    }
                    Some(ConstVal::Int(vdecl.discriminant as i128))
                } else {
                    self.cx.emit_diag(
                        "E_UNKNOWN_VARIANT",
                        Owner {
                            function: &ctx_fn,
                            crate_hint: &owner.crate_name,
                        },
                        &expr.span,
                        format!(
                            "unknown enum variant `{}::{}` in const `{}`",
                            enum_name, variant, owner.name
                        ),
                        None,
                        format!("use a declared variant of enum `{}`", enum_name),
                    );
                    None
                }
            }
            ExprKind::Var(name) => {
                let slot = self.cx.const_slot(&owner.crate_name, name);
                if let Some(&v) = self.const_env.get(&slot) {
                    return Some(v);
                }
                if matches!(self.const_types.get(&slot), Some(Type::Array(..))) {
                    self.cx.emit_diag(
                        "E_TYPE_MISMATCH",
                        Owner {
                            function: &ctx_fn,
                            crate_hint: &owner.crate_name,
                        },
                        &expr.span,
                        format!("array `{name}` cannot be used as a scalar constant"),
                        None,
                        "use a scalar constant".into(),
                    );
                    return None;
                }
                if let Some(&dep_decl) = decl_map.get(&slot) {
                    self.eval_const_decl(dep_decl, decl_map, marks)
                } else {
                    self.cx.emit_diag(
                        "E_UNRESOLVED_CONST",
                        Owner {
                            function: &ctx_fn,
                            crate_hint: &owner.crate_name,
                        },
                        &expr.span,
                        format!(
                            "unresolved constant `{}` referenced in `const {}`",
                            name, owner.name
                        ),
                        None,
                        format!("define `const {}: i64 = ...` or import it via `use`", name),
                    );
                    None
                }
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let v = self.eval_const_expr(inner, owner, decl_map, marks)?;
                match v {
                    ConstVal::Float(bits) => {
                        Some(ConstVal::Float((-f64::from_bits(bits)).to_bits()))
                    }
                    ConstVal::Int(n) => {
                        match n.checked_neg().filter(|r| const_fits(*r, &owner.ty)) {
                            Some(res) => Some(ConstVal::Int(res)),
                            None => {
                                self.cx.emit_diag(
                                "E_CONST_OVERFLOW",
                                Owner { function: &ctx_fn, crate_hint: &owner.crate_name },
                                &expr.span,
                                format!("64-bit signed integer overflow negating `{}` in `const {}`", expr.to_source(), owner.name),
                                Some("INT64_MIN <= expr <= INT64_MAX".to_string()),
                                "keep constant negation within signed 64-bit bounds".to_string(),
                            );
                                None
                            }
                        }
                    }
                    ConstVal::Bool(_) => {
                        self.cx.emit_diag(
                            "E_TYPE_MISMATCH",
                            Owner {
                                function: &ctx_fn,
                                crate_hint: &owner.crate_name,
                            },
                            &expr.span,
                            format!("cannot apply unary `-` to bool in `const {}`", owner.name),
                            None,
                            "use `!` to negate boolean constants".to_string(),
                        );
                        None
                    }
                }
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                let v = self.eval_const_expr(inner, owner, decl_map, marks)?;
                match v {
                    ConstVal::Bool(b) => Some(ConstVal::Bool(!b)),
                    ConstVal::Int(_) | ConstVal::Float(_) => {
                        self.cx.emit_diag(
                            "E_TYPE_MISMATCH",
                            Owner {
                                function: &ctx_fn,
                                crate_hint: &owner.crate_name,
                            },
                            &expr.span,
                            format!("cannot apply `!` to a number in `const {}`", owner.name),
                            None,
                            "apply `!` only to boolean expressions".to_string(),
                        );
                        None
                    }
                }
            }
            ExprKind::BinOp(_, _, _) => {
                let mut cur = expr;
                let mut chain: Vec<(&BinOp, &Expr, &Expr)> = Vec::new();
                while let ExprKind::BinOp(op, l, r) = &cur.kind {
                    chain.push((op, cur, r));
                    cur = l;
                }
                let mut lv = self.eval_const_expr(cur, owner, decl_map, marks)?;
                let mut float = self.const_float_ty(cur);
                for (op, node, r) in chain.into_iter().rev() {
                    let rv = self.eval_const_expr(r, owner, decl_map, marks)?;
                    let right = self.const_float_ty(r);
                    let mixed = matches!((&float, &right), (Some(x), Some(y)) if x != y);
                    float = float.or(right);
                    lv = self.eval_const_binop_vals(
                        op,
                        node,
                        lv,
                        rv,
                        float.as_ref().filter(|_| !mixed),
                        mixed,
                        owner,
                    )?;
                }
                Some(lv)
            }
            _ => {
                self.cx.emit_diag(
                    "E_CONST_INVALID",
                    Owner { function: &ctx_fn, crate_hint: &owner.crate_name },
                    &expr.span,
                    format!("non-constant expression `{}` in `const {}`", expr.to_source(), owner.name),
                    None,
                    "const initializers may only use literals, enum variants, other consts, and checked operators".to_string(),
                );
                None
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_const_binop_vals(
        &mut self,
        op: &BinOp,
        expr: &Expr,
        lv: ConstVal,
        rv: ConstVal,
        float: Option<&Type>,
        mixed: bool,
        owner: &'a ConstDecl,
    ) -> Option<ConstVal> {
        let ctx_fn = format!("const {}", owner.name);
        match (lv, rv) {
            (ConstVal::Float(a), ConstVal::Float(b)) => {
                let (a, b) = (f64::from_bits(a), f64::from_bits(b));
                let res = if float == Some(&Type::F32) {
                    fold_float(op, a as f32, b as f32).map(f64::from)
                } else {
                    fold_float(op, a, b)
                };
                match res.filter(|_| !mixed) {
                    Some(x) => Some(ConstVal::Float(x.to_bits())),
                    None => {
                        self.cx.emit_diag(
                            "E_TYPE_MISMATCH",
                            Owner {
                                function: &ctx_fn,
                                crate_hint: &owner.crate_name,
                            },
                            &expr.span,
                            format!(
                                "operator `{}` is not valid for these float operands in `const {}`",
                                op.sym(),
                                owner.name
                            ),
                            None,
                            "use `+ - * /` on floats of one type, with `as` to convert".to_string(),
                        );
                        None
                    }
                }
            }
            (ConstVal::Int(a), ConstVal::Int(b)) => {
                match op {
                    BinOp::Add => match a.checked_add(b).filter(|r| const_fits(*r, &owner.ty)) {
                        Some(res) => Some(ConstVal::Int(res)),
                        None => {
                            self.cx.emit_diag(
                                "E_CONST_OVERFLOW",
                                Owner {
                                    function: &ctx_fn,
                                    crate_hint: &owner.crate_name,
                                },
                                &expr.span,
                                format!(
                                    "64-bit signed integer overflow in `const {}`: {} + {}",
                                    owner.name, a, b
                                ),
                                Some("INT64_MIN <= a + b <= INT64_MAX".to_string()),
                                "reduce constant operands to fit within signed 64-bit range"
                                    .to_string(),
                            );
                            None
                        }
                    },
                    BinOp::Sub => match a.checked_sub(b).filter(|r| const_fits(*r, &owner.ty)) {
                        Some(res) => Some(ConstVal::Int(res)),
                        None => {
                            self.cx.emit_diag(
                                "E_CONST_OVERFLOW",
                                Owner {
                                    function: &ctx_fn,
                                    crate_hint: &owner.crate_name,
                                },
                                &expr.span,
                                format!(
                                    "64-bit signed integer overflow in `const {}`: {} - {}",
                                    owner.name, a, b
                                ),
                                Some("INT64_MIN <= a - b <= INT64_MAX".to_string()),
                                "reduce constant operands to fit within signed 64-bit range"
                                    .to_string(),
                            );
                            None
                        }
                    },
                    BinOp::Mul => match a.checked_mul(b).filter(|r| const_fits(*r, &owner.ty)) {
                        Some(res) => Some(ConstVal::Int(res)),
                        None => {
                            self.cx.emit_diag(
                                "E_CONST_OVERFLOW",
                                Owner {
                                    function: &ctx_fn,
                                    crate_hint: &owner.crate_name,
                                },
                                &expr.span,
                                format!(
                                    "64-bit signed integer overflow in `const {}`: {} * {}",
                                    owner.name, a, b
                                ),
                                Some("INT64_MIN <= a * b <= INT64_MAX".to_string()),
                                "reduce constant factors to fit within signed 64-bit range"
                                    .to_string(),
                            );
                            None
                        }
                    },
                    BinOp::Div => {
                        if b == 0 {
                            self.cx.emit_diag(
                                "E_DIV_BY_ZERO",
                                Owner {
                                    function: &ctx_fn,
                                    crate_hint: &owner.crate_name,
                                },
                                &expr.span,
                                format!("division by zero in `const {}`", owner.name),
                                Some("divisor != 0".to_string()),
                                "use a non-zero constant divisor".to_string(),
                            );
                            None
                        } else {
                            match a.checked_div(b).filter(|r| const_fits(*r, &owner.ty)) {
                                Some(res) => Some(ConstVal::Int(res)),
                                None => {
                                    self.cx.emit_diag(
                                            "E_CONST_OVERFLOW",
                                            Owner { function: &ctx_fn, crate_hint: &owner.crate_name },
                                            &expr.span,
                                            format!("signed division overflow (INT64_MIN / -1) in `const {}`", owner.name),
                                            Some("!(a == INT64_MIN && b == -1)".to_string()),
                                            "avoid dividing INT64_MIN by -1".to_string(),
                                        );
                                    None
                                }
                            }
                        }
                    }
                    BinOp::Mod => {
                        if b == 0 {
                            self.cx.emit_diag(
                                "E_DIV_BY_ZERO",
                                Owner {
                                    function: &ctx_fn,
                                    crate_hint: &owner.crate_name,
                                },
                                &expr.span,
                                format!("modulo by zero in `const {}`", owner.name),
                                Some("divisor != 0".to_string()),
                                "use a non-zero constant divisor".to_string(),
                            );
                            None
                        } else {
                            match a.checked_rem(b).filter(|r| const_fits(*r, &owner.ty)) {
                                Some(res) => Some(ConstVal::Int(res)),
                                None => {
                                    self.cx.emit_diag(
                                        "E_CONST_OVERFLOW",
                                        Owner {
                                            function: &ctx_fn,
                                            crate_hint: &owner.crate_name,
                                        },
                                        &expr.span,
                                        format!(
                                            "signed modulo overflow (INT64_MIN % -1) in `const {}`",
                                            owner.name
                                        ),
                                        Some("!(a == INT64_MIN && b == -1)".to_string()),
                                        "avoid computing INT64_MIN % -1".to_string(),
                                    );
                                    None
                                }
                            }
                        }
                    }
                    BinOp::BitAnd => Some(ConstVal::Int(a & b)),
                    BinOp::BitOr => Some(ConstVal::Int(a | b)),
                    BinOp::BitXor => Some(ConstVal::Int(a ^ b)),
                    BinOp::Shl | BinOp::Shr => {
                        let ExprKind::BinOp(_, lhs, _) = &expr.kind else {
                            return None;
                        };
                        let shifted = const_shift(*op, lhs, a, b, &owner.ty, |name| {
                            let slot = self.cx.const_slot(&owner.crate_name, name);
                            self.const_types.get(&slot).cloned()
                        });
                        match shifted {
                            Ok(value) => Some(ConstVal::Int(value)),
                            Err(width) => {
                                self.cx.emit_diag(
                                    "E_SHIFT_OVERFLOW",
                                    Owner {
                                        function: &ctx_fn,
                                        crate_hint: &owner.crate_name,
                                    },
                                    &expr.span,
                                    format!(
                                        "shift amount {b} out of bounds [0, {width}) in `const {}`",
                                        owner.name
                                    ),
                                    Some(format!("0 <= shift && shift < {width}")),
                                    format!("ensure constant shift amount is in 0..{width}"),
                                );
                                None
                            }
                        }
                    }
                    BinOp::Eq => Some(ConstVal::Bool(a == b)),
                    BinOp::Ne => Some(ConstVal::Bool(a != b)),
                    BinOp::Lt => Some(ConstVal::Bool(a < b)),
                    BinOp::Le => Some(ConstVal::Bool(a <= b)),
                    BinOp::Gt => Some(ConstVal::Bool(a > b)),
                    BinOp::Ge => Some(ConstVal::Bool(a >= b)),
                    BinOp::And | BinOp::Or => {
                        self.cx.emit_diag(
                            "E_TYPE_MISMATCH",
                            Owner {
                                function: &ctx_fn,
                                crate_hint: &owner.crate_name,
                            },
                            &expr.span,
                            format!(
                                "logical operator `{}` requires bool operands in `const {}`",
                                op.sym(),
                                owner.name
                            ),
                            None,
                            "use bitwise `&`/`|` for integers or boolean comparisons".to_string(),
                        );
                        None
                    }
                }
            }
            (ConstVal::Bool(a), ConstVal::Bool(b)) => match op {
                BinOp::And => Some(ConstVal::Bool(a && b)),
                BinOp::Or => Some(ConstVal::Bool(a || b)),
                BinOp::Eq => Some(ConstVal::Bool(a == b)),
                BinOp::Ne => Some(ConstVal::Bool(a != b)),
                _ => {
                    self.cx.emit_diag(
                        "E_TYPE_MISMATCH",
                        Owner {
                            function: &ctx_fn,
                            crate_hint: &owner.crate_name,
                        },
                        &expr.span,
                        format!(
                            "operator `{}` not valid for bool operands in `const {}`",
                            op.sym(),
                            owner.name
                        ),
                        None,
                        "use `&&`, `||`, `==`, or `!=` on booleans".to_string(),
                    );
                    None
                }
            },
            _ => {
                self.cx.emit_diag(
                    "E_TYPE_MISMATCH",
                    Owner {
                        function: &ctx_fn,
                        crate_hint: &owner.crate_name,
                    },
                    &expr.span,
                    format!(
                        "mismatched operand types for `{}` in `const {}`",
                        op.sym(),
                        owner.name
                    ),
                    None,
                    "ensure both operands of constant expression have compatible types".to_string(),
                );
                None
            }
        }
    }

    fn const_float_ty(&self, mut e: &Expr) -> Option<Type> {
        while let ExprKind::BinOp(_, l, r) = &e.kind {
            if let Some(ty) = self.const_float_ty(r) {
                return Some(ty);
            }
            e = l;
        }
        match &e.kind {
            ExprKind::Var(name) => self.const_types.get(name).filter(|t| t.is_float()).cloned(),
            ExprKind::Cast(_, to) => Some(to.clone()).filter(Type::is_float),
            ExprKind::UnOp(UnOp::Neg, x) => self.const_float_ty(x),
            _ => None,
        }
    }

    fn define_const(&mut self, c: &ConstDecl, v: ConstVal, ty: Type) {
        let key = canonical_key(&c.crate_name, &c.name);
        let shadowed = key != c.name
            && self
                .cx
                .program
                .consts
                .iter()
                .any(|o| o.crate_name.is_empty() && o.name == c.name);
        if key != c.name && !shadowed {
            self.const_env.insert(c.name.clone(), v);
            self.const_types.insert(c.name.clone(), ty.clone());
        }
        self.const_env.insert(key.clone(), v);
        self.const_types.insert(key, ty);
    }
}

impl crate::Frozen<'_> {
    pub(super) fn prepare_constants(&mut self) -> Vec<crate::Diagnostic> {
        let mut eval = ConstEval {
            cx: UnitCx::new(self),
            const_env: BTreeMap::new(),
            const_types: BTreeMap::new(),
            const_arrays: BTreeMap::new(),
        };
        eval.evaluate();
        let ConstEval {
            cx,
            const_env,
            const_types,
            const_arrays,
        } = eval;
        let mut diagnostics = cx.diagnostics;
        self.const_env = const_env;
        self.const_types = const_types;
        self.const_arrays = const_arrays;
        let mut structs = std::mem::take(&mut self.structs);
        let mut cx = UnitCx::new(self);
        cx.check_const_agreement();
        for (key, fields) in &mut structs {
            let owner = key.rsplit_once("::").map_or("", |(name, _)| name);
            for (_, ty, _) in fields {
                *ty = cx.resolve_type(ty, "<struct>", owner, &Span::new(0, 0));
            }
        }
        diagnostics.extend(cx.diagnostics);
        self.structs = structs;
        diagnostics
    }
}

impl<'a> UnitCx<'_, 'a> {
    /// Resolves `Type::NamedArray` using `self.const_env`, rejecting unresolved or negative lengths cleanly.
    pub(crate) fn resolve_type(
        &mut self,
        ty: &Type,
        fn_name: &str,
        crate_hint: &str,
        span: &Span,
    ) -> Type {
        match ty {
            Type::Array(elem, n) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                Type::Array(Box::new(re), *n)
            }
            Type::Slice(elem) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                Type::Slice(Box::new(re))
            }
            Type::Generic { name, args } => {
                let resolved_args = args
                    .iter()
                    .map(|a| self.resolve_type(a, fn_name, crate_hint, span))
                    .collect();
                Type::Generic {
                    name: name.clone(),
                    args: resolved_args,
                }
            }
            Type::NamedArray(elem, const_name) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                let found = self.const_value(crate_hint, const_name);
                if let Some(ConstVal::Int(n)) = found {
                    if self.view.program.consts.get_i128(crate_hint, const_name) != Some(n) {
                        let owner = Owner {
                            function: fn_name,
                            crate_hint,
                        };
                        self.report_hir_disagreement(
                            owner,
                            span,
                            format!("array length `{}`", const_name),
                        );
                        return Type::NamedArray(Box::new(re), const_name.clone());
                    }
                }
                match found {
                    Some(ConstVal::Int(n)) if (0..=MAX_SLICE_LEN).contains(&n) => {
                        Type::Array(Box::new(re), n as usize)
                    }
                    Some(ConstVal::Int(n)) => {
                        self.emit_diag(
                            "E_UNRESOLVED_CONST",
                            Owner {
                                function: fn_name,
                                crate_hint,
                            },
                            span,
                            format!(
                                "array length const `{}` = {} must be in [0, {}]",
                                const_name, n, MAX_SLICE_LEN
                            ),
                            Some(format!("0 <= {} <= {}", const_name, MAX_SLICE_LEN)),
                            format!(
                                "set `const {}` to a non-negative length <= {}",
                                const_name, MAX_SLICE_LEN
                            ),
                        );
                        Type::NamedArray(Box::new(re), const_name.clone())
                    }
                    _ => {
                        self.emit_diag(
                            "E_UNRESOLVED_CONST",
                            Owner {
                                function: fn_name,
                                crate_hint,
                            },
                            span,
                            format!(
                                "unresolved array length constant `{}` in type `[ {}; {} ]`",
                                const_name,
                                re.display(),
                                const_name
                            ),
                            None,
                            format!(
                                "define `const {}: i64 = <N>` before using it as an array length",
                                const_name
                            ),
                        );
                        Type::NamedArray(Box::new(re), const_name.clone())
                    }
                }
            }
            other => other.clone(),
        }
    }

    pub(crate) fn const_slot(&self, crate_name: &str, name: &str) -> String {
        let defs = &self.view.program.defs;
        defs.lookup(DefKind::Const, crate_name, name).map_or_else(
            || name.to_string(),
            |id| canonical_key(&defs.get(id).crate_name, &defs.get(id).name),
        )
    }

    pub(crate) fn const_value(&self, crate_name: &str, name: &str) -> Option<ConstVal> {
        self.const_env
            .get(&self.const_slot(crate_name, name))
            .copied()
    }
}

fn fold_float<T>(op: &BinOp, a: T, b: T) -> Option<T>
where
    T: Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    match op {
        BinOp::Add => Some(a + b),
        BinOp::Sub => Some(a - b),
        BinOp::Mul => Some(a * b),
        BinOp::Div => Some(a / b),
        _ => None,
    }
}

fn round_float(ty: &Type, x: f64) -> u64 {
    if *ty == Type::F32 {
        f64::from(x as f32).to_bits()
    } else {
        x.to_bits()
    }
}

fn const_fits(v: i128, ty: &Type) -> bool {
    let hi = ty
        .int_bounds()
        .map_or(i64::MAX as i128, |(_, hi)| hi.max(i64::MAX as i128));
    v >= i64::MIN as i128 && v <= hi
}
