use std::collections::BTreeMap;
use word_ast::ast::*;
use crate::state::{ConstEvalMark, ConstVal};
use crate::{Verifier, MAX_SLICE_LEN};

impl<'a> Verifier<'a> {
    /// Evaluates all top-level `const` declarations in DAG order with cycle detection,
    /// checked i64 arithmetic, checked shift bounds, and checked div-by-0.
    pub(crate) fn ensure_consts_evaluated(&mut self) {
        if self.consts_evaluated {
            return;
        }
        self.consts_evaluated = true;

        let mut decl_map: BTreeMap<String, &'a ConstDecl> = BTreeMap::new();
        for c in &self.program.consts {
            decl_map.insert(c.name.clone(), c);
            if !c.crate_name.is_empty() {
                decl_map.insert(format!("{}::{}", c.crate_name, c.name), c);
            }
        }

        let mut marks: BTreeMap<String, ConstEvalMark> = BTreeMap::new();
        for c in &self.program.consts {
            let _ = self.eval_const_decl(c, &decl_map, &mut marks);
        }

        // Resolve NamedArray field types inside structs now that const_env is populated.
        let struct_keys: Vec<String> = self.structs.keys().cloned().collect();
        for skey in struct_keys {
            if let Some(fields) = self.structs.get(&skey).cloned() {
                let mut resolved_fields = Vec::with_capacity(fields.len());
                for (fname, fty, def) in fields {
                    let rty = self.resolve_type(&fty, "<struct>", "", &Span::new(0, 0));
                    resolved_fields.push((fname, rty, def));
                }
                self.structs.insert(skey, resolved_fields);
            }
        }
    }

    pub(crate) fn eval_const_decl(
        &mut self,
        c: &'a ConstDecl,
        decl_map: &BTreeMap<String, &'a ConstDecl>,
        marks: &mut BTreeMap<String, ConstEvalMark>,
    ) -> Option<ConstVal> {
        let key = c.name.clone();
        if let Some(&v) = self.const_env.get(&key) {
            return Some(v);
        }
        match marks.get(&key) {
            Some(ConstEvalMark::Visiting) => {
                self.emit_diag(
                    "E_CONST_CYCLE",
                    &format!("const {}", c.name),
                    &c.crate_name,
                    &c.span,
                    format!("cyclic constant dependency detected while evaluating `{}`", c.name),
                    Some(format!("const {} must form an acyclic DAG", c.name)),
                    None,
                    format!("break the circular reference involving `const {}`", c.name),
                );
                return None;
            }
            Some(ConstEvalMark::Done) => return None,
            None => {}
        }

        marks.insert(key.clone(), ConstEvalMark::Visiting);
        let val = self.eval_const_expr(&c.value, c, decl_map, marks);
        marks.insert(key.clone(), ConstEvalMark::Done);

        if let Some(v) = val {
            match (&c.ty, v) {
                (Type::I64, ConstVal::Int(_)) | (Type::Bool, ConstVal::Bool(_)) => {
                    self.const_env.insert(c.name.clone(), v);
                    self.const_types.insert(c.name.clone(), c.ty.clone());
                    if !c.crate_name.is_empty() {
                        let qual = format!("{}::{}", c.crate_name, c.name);
                        self.const_env.insert(qual.clone(), v);
                        self.const_types.insert(qual, c.ty.clone());
                    }
                    Some(v)
                }
                (Type::U8, ConstVal::Int(n)) => {
                    if (0..=255).contains(&n) {
                        self.const_env.insert(c.name.clone(), v);
                        self.const_types.insert(c.name.clone(), Type::U8);
                        if !c.crate_name.is_empty() {
                            let qual = format!("{}::{}", c.crate_name, c.name);
                            self.const_env.insert(qual.clone(), v);
                            self.const_types.insert(qual, Type::U8);
                        }
                        Some(v)
                    } else {
                        self.emit_diag(
                            "E_CONST_OVERFLOW",
                            &format!("const {}", c.name),
                            &c.crate_name,
                            &c.span,
                            format!("const `{}: u8` value {} is outside valid u8 range [0, 255]", c.name, n),
                            Some(format!("0 <= {} <= 255", c.name)),
                            None,
                            format!("change `{}` value to fit in 0..=255 or use `i64`", c.name),
                        );
                        None
                    }
                }
                (Type::Enum(ename), ConstVal::Int(n)) => {
                    let valid = self
                        .enum_discs
                        .get(ename)
                        .map(|ds| ds.contains(&n))
                        .unwrap_or(false);
                    if valid {
                        self.const_env.insert(c.name.clone(), v);
                        self.const_types.insert(c.name.clone(), c.ty.clone());
                        Some(v)
                    } else {
                        self.emit_diag(
                            "E_TYPE_MISMATCH",
                            &format!("const {}", c.name),
                            &c.crate_name,
                            &c.span,
                            format!("const `{}` value {} is not a valid discriminant of enum `{}`", c.name, n, ename),
                            None,
                            None,
                            format!("use a valid variant of enum `{}`", ename),
                        );
                        None
                    }
                }
                _ => {
                    self.emit_diag(
                        "E_TYPE_MISMATCH",
                        &format!("const {}", c.name),
                        &c.crate_name,
                        &c.span,
                        format!("const `{}` initializer does not match declared type `{}`", c.name, c.ty.display()),
                        None,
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
            ExprKind::Int(n) => Some(ConstVal::Int(*n)),
            ExprKind::Bool(b) => Some(ConstVal::Bool(*b)),
            ExprKind::EnumVariant { enum_name, variant, payload } => {
                if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)) {
                    if payload.is_some() || vdecl.payload.is_some() {
                        self.emit_diag(
                            "E_CONST_INVALID",
                            &ctx_fn,
                            &owner.crate_name,
                            &expr.span,
                            format!(
                                "payload enum variant `{}::{}` cannot be used as an integer `const` value",
                                enum_name, variant
                            ),
                            None,
                            None,
                            "use unit enum variants or integer/bool expressions in `const` declarations".to_string(),
                        );
                        return None;
                    }
                    Some(ConstVal::Int(vdecl.discriminant))
                } else {
                    self.emit_diag(
                        "E_UNKNOWN_VARIANT",
                        &ctx_fn,
                        &owner.crate_name,
                        &expr.span,
                        format!("unknown enum variant `{}::{}` in const `{}`", enum_name, variant, owner.name),
                        None,
                        None,
                        format!("use a declared variant of enum `{}`", enum_name),
                    );
                    None
                }
            }
            ExprKind::Var(name) => {
                if let Some(&v) = self.const_env.get(name) {
                    return Some(v);
                }
                if let Some(&dep_decl) = decl_map.get(name) {
                    self.eval_const_decl(dep_decl, decl_map, marks)
                } else {
                    self.emit_diag(
                        "E_UNRESOLVED_CONST",
                        &ctx_fn,
                        &owner.crate_name,
                        &expr.span,
                        format!("unresolved constant `{}` referenced in `const {}`", name, owner.name),
                        None,
                        None,
                        format!("define `const {}: i64 = ...` or import it via `use`", name),
                    );
                    None
                }
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let v = self.eval_const_expr(inner, owner, decl_map, marks)?;
                match v {
                    ConstVal::Int(n) => match n.checked_neg() {
                        Some(res) => Some(ConstVal::Int(res)),
                        None => {
                            self.emit_diag(
                                "E_CONST_OVERFLOW",
                                &ctx_fn,
                                &owner.crate_name,
                                &expr.span,
                                format!("64-bit signed integer overflow negating `{}` in `const {}`", expr.to_source(), owner.name),
                                Some("INT64_MIN <= expr <= INT64_MAX".to_string()),
                                None,
                                "keep constant negation within signed 64-bit bounds".to_string(),
                            );
                            None
                        }
                    },
                    ConstVal::Bool(_) => {
                        self.emit_diag(
                            "E_TYPE_MISMATCH",
                            &ctx_fn,
                            &owner.crate_name,
                            &expr.span,
                            format!("cannot apply unary `-` to bool in `const {}`", owner.name),
                            None,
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
                    ConstVal::Int(_) => {
                        self.emit_diag(
                            "E_TYPE_MISMATCH",
                            &ctx_fn,
                            &owner.crate_name,
                            &expr.span,
                            format!("cannot apply `!` to integer in `const {}`", owner.name),
                            None,
                            None,
                            "apply `!` only to boolean expressions".to_string(),
                        );
                        None
                    }
                }
            }
            ExprKind::BinOp(op, l, r) => {
                let lv = self.eval_const_expr(l, owner, decl_map, marks)?;
                let rv = self.eval_const_expr(r, owner, decl_map, marks)?;
                match (lv, rv) {
                    (ConstVal::Int(a), ConstVal::Int(b)) => match op {
                        BinOp::Add => match a.checked_add(b) {
                            Some(res) => Some(ConstVal::Int(res)),
                            None => {
                                self.emit_diag(
                                    "E_CONST_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("64-bit signed integer overflow in `const {}`: {} + {}", owner.name, a, b),
                                    Some("INT64_MIN <= a + b <= INT64_MAX".to_string()),
                                    None,
                                    "reduce constant operands to fit within signed 64-bit range".to_string(),
                                );
                                None
                            }
                        },
                        BinOp::Sub => match a.checked_sub(b) {
                            Some(res) => Some(ConstVal::Int(res)),
                            None => {
                                self.emit_diag(
                                    "E_CONST_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("64-bit signed integer overflow in `const {}`: {} - {}", owner.name, a, b),
                                    Some("INT64_MIN <= a - b <= INT64_MAX".to_string()),
                                    None,
                                    "reduce constant operands to fit within signed 64-bit range".to_string(),
                                );
                                None
                            }
                        },
                        BinOp::Mul => match a.checked_mul(b) {
                            Some(res) => Some(ConstVal::Int(res)),
                            None => {
                                self.emit_diag(
                                    "E_CONST_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("64-bit signed integer overflow in `const {}`: {} * {}", owner.name, a, b),
                                    Some("INT64_MIN <= a * b <= INT64_MAX".to_string()),
                                    None,
                                    "reduce constant factors to fit within signed 64-bit range".to_string(),
                                );
                                None
                            }
                        },
                        BinOp::Div => {
                            if b == 0 {
                                self.emit_diag(
                                    "E_DIV_BY_ZERO",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("division by zero in `const {}`", owner.name),
                                    Some("divisor != 0".to_string()),
                                    None,
                                    "use a non-zero constant divisor".to_string(),
                                );
                                None
                            } else {
                                match a.checked_div(b) {
                                    Some(res) => Some(ConstVal::Int(res)),
                                    None => {
                                        self.emit_diag(
                                            "E_CONST_OVERFLOW",
                                            &ctx_fn,
                                            &owner.crate_name,
                                            &expr.span,
                                            format!("signed division overflow (INT64_MIN / -1) in `const {}`", owner.name),
                                            Some("!(a == INT64_MIN && b == -1)".to_string()),
                                            None,
                                            "avoid dividing INT64_MIN by -1".to_string(),
                                        );
                                        None
                                    }
                                }
                            }
                        }
                        BinOp::Mod => {
                            if b == 0 {
                                self.emit_diag(
                                    "E_DIV_BY_ZERO",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("modulo by zero in `const {}`", owner.name),
                                    Some("divisor != 0".to_string()),
                                    None,
                                    "use a non-zero constant divisor".to_string(),
                                );
                                None
                            } else {
                                match a.checked_rem(b) {
                                    Some(res) => Some(ConstVal::Int(res)),
                                    None => {
                                        self.emit_diag(
                                            "E_CONST_OVERFLOW",
                                            &ctx_fn,
                                            &owner.crate_name,
                                            &expr.span,
                                            format!("signed modulo overflow (INT64_MIN % -1) in `const {}`", owner.name),
                                            Some("!(a == INT64_MIN && b == -1)".to_string()),
                                            None,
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
                        BinOp::Shl => {
                            if !(0..64).contains(&b) {
                                self.emit_diag(
                                    "E_SHIFT_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("shift amount {} out of bounds [0, 64) in `const {}`", b, owner.name),
                                    Some("0 <= shift && shift < 64".to_string()),
                                    None,
                                    "ensure constant shift amount is in 0..64".to_string(),
                                );
                                None
                            } else {
                                Some(ConstVal::Int(a.wrapping_shl(b as u32)))
                            }
                        }
                        BinOp::Shr => {
                            if !(0..64).contains(&b) {
                                self.emit_diag(
                                    "E_SHIFT_OVERFLOW",
                                    &ctx_fn,
                                    &owner.crate_name,
                                    &expr.span,
                                    format!("shift amount {} out of bounds [0, 64) in `const {}`", b, owner.name),
                                    Some("0 <= shift && shift < 64".to_string()),
                                    None,
                                    "ensure constant shift amount is in 0..64".to_string(),
                                );
                                None
                            } else {
                                Some(ConstVal::Int(a.wrapping_shr(b as u32)))
                            }
                        }
                        BinOp::Eq => Some(ConstVal::Bool(a == b)),
                        BinOp::Ne => Some(ConstVal::Bool(a != b)),
                        BinOp::Lt => Some(ConstVal::Bool(a < b)),
                        BinOp::Le => Some(ConstVal::Bool(a <= b)),
                        BinOp::Gt => Some(ConstVal::Bool(a > b)),
                        BinOp::Ge => Some(ConstVal::Bool(a >= b)),
                        BinOp::And | BinOp::Or => {
                            self.emit_diag(
                                "E_TYPE_MISMATCH",
                                &ctx_fn,
                                &owner.crate_name,
                                &expr.span,
                                format!("logical operator `{}` requires bool operands in `const {}`", op.sym(), owner.name),
                                None,
                                None,
                                "use bitwise `&`/`|` for integers or boolean comparisons".to_string(),
                            );
                            None
                        }
                    },
                    (ConstVal::Bool(a), ConstVal::Bool(b)) => match op {
                        BinOp::And => Some(ConstVal::Bool(a && b)),
                        BinOp::Or => Some(ConstVal::Bool(a || b)),
                        BinOp::Eq => Some(ConstVal::Bool(a == b)),
                        BinOp::Ne => Some(ConstVal::Bool(a != b)),
                        _ => {
                            self.emit_diag(
                                "E_TYPE_MISMATCH",
                                &ctx_fn,
                                &owner.crate_name,
                                &expr.span,
                                format!("operator `{}` not valid for bool operands in `const {}`", op.sym(), owner.name),
                                None,
                                None,
                                "use `&&`, `||`, `==`, or `!=` on booleans".to_string(),
                            );
                            None
                        }
                    },
                    _ => {
                        self.emit_diag(
                            "E_TYPE_MISMATCH",
                            &ctx_fn,
                            &owner.crate_name,
                            &expr.span,
                            format!("mismatched operand types for `{}` in `const {}`", op.sym(), owner.name),
                            None,
                            None,
                            "ensure both operands of constant expression have compatible types".to_string(),
                        );
                        None
                    }
                }
            }
            _ => {
                self.emit_diag(
                    "E_CONST_INVALID",
                    &ctx_fn,
                    &owner.crate_name,
                    &expr.span,
                    format!("non-constant expression `{}` in `const {}`", expr.to_source(), owner.name),
                    None,
                    None,
                    "const initializers may only use literals, enum variants, other consts, and checked operators".to_string(),
                );
                None
            }
        }
    }

    /// Resolves `Type::NamedArray` using `self.const_env`, rejecting unresolved or negative lengths cleanly.
    pub(crate) fn resolve_type(&mut self, ty: &Type, fn_name: &str, crate_hint: &str, span: &Span) -> Type {
        match ty {
            Type::Array(elem, n) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                Type::Array(Box::new(re), *n)
            }
            Type::Slice(elem) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                Type::Slice(Box::new(re))
            }
            Type::NamedArray(elem, const_name) => {
                let re = self.resolve_type(elem, fn_name, crate_hint, span);
                match self.const_env.get(const_name) {
                    Some(ConstVal::Int(n)) if *n >= 0 && (*n as i128) <= MAX_SLICE_LEN => {
                        Type::Array(Box::new(re), *n as usize)
                    }
                    Some(ConstVal::Int(n)) => {
                        self.emit_diag(
                            "E_UNRESOLVED_CONST",
                            fn_name,
                            crate_hint,
                            span,
                            format!("array length const `{}` = {} must be in [0, {}]", const_name, n, MAX_SLICE_LEN),
                            Some(format!("0 <= {} <= {}", const_name, MAX_SLICE_LEN)),
                            None,
                            format!("set `const {}` to a non-negative length <= {}", const_name, MAX_SLICE_LEN),
                        );
                        Type::NamedArray(Box::new(re), const_name.clone())
                    }
                    _ => {
                        self.emit_diag(
                            "E_UNRESOLVED_CONST",
                            fn_name,
                            crate_hint,
                            span,
                            format!("unresolved array length constant `{}` in type `[ {}; {} ]`", const_name, re.display(), const_name),
                            None,
                            None,
                            format!("define `const {}: i64 = <N>` before using it as an array length", const_name),
                        );
                        Type::NamedArray(Box::new(re), const_name.clone())
                    }
                }
            }
            other => other.clone(),
        }
    }
}
