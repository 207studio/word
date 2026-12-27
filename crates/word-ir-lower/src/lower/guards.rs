use super::*;
use word_hir::RuntimeCheck;
use IrBinOp::*;

impl BodyTypes<'_> {
    pub(crate) fn index_length_path(&self, call: &Expr) -> Option<Vec<String>> {
        let guard =
            word_ast::index_guard::resolve(self.callee(call)?, |_, name| self.struct_decl(name))?;
        Some(guard.fields)
    }
}

impl ModuleLowerCtx {
    pub(crate) fn runtime_sites(
        &self,
        owner: DefId,
    ) -> impl Iterator<Item = &word_hir::RuntimeSite> {
        self.runtime_checks
            .range((owner, word_hir::HirExprId(0), RuntimeCheck::Arithmetic)..)
            .map(|(site, _)| site)
            .take_while(move |site| site.0 == owner)
    }

    pub(super) fn check_coverage(&self, owner: DefId) -> Result<(), String> {
        if let Some(site) = self
            .runtime_sites(owner)
            .find(|site| !self.emitted_checks.contains(site))
        {
            return Err(format!("lower: missing runtime check for {site:?}"));
        }
        Ok(())
    }
}

pub(crate) struct Guard(Option<String>);

impl Guard {
    fn new(file: Option<&str>, expr: &Expr, kind: RuntimeCheck) -> Self {
        Self(file.map(|path| {
            let name = match kind {
                RuntimeCheck::Arithmetic => match expr.kind {
                    ExprKind::BinOp(BinOp::Div | BinOp::Mod, ..) => "arithmetic (division)",
                    ExprKind::BinOp(BinOp::Shl | BinOp::Shr, ..) => "arithmetic (shift)",
                    _ => "arithmetic overflow",
                },
                RuntimeCheck::Index | RuntimeCheck::VecIndex => "index bounds",
                RuntimeCheck::SliceRange => "slice range",
                RuntimeCheck::Narrow { .. } => "integer narrowing",
            };
            format!("{path}:{}: runtime check failed: {name}\n", expr.span.line)
        }))
    }
}

impl FnLowerCtx<'_> {
    pub(crate) fn checked_site(&mut self, expr: &Expr, kind: RuntimeCheck) -> Option<Guard> {
        let site = (expr.owner, expr.id, kind);
        let file = self.mod_ctx.runtime_checks.get(&site)?;
        self.mod_ctx.emitted_checks.insert(site);
        Some(Guard::new(file.as_deref(), expr, kind))
    }

    pub(crate) fn guard_model_index(
        &mut self,
        expr: &Expr,
        decl: &FnDecl,
        args: &[ValueId],
    ) -> Result<(), String> {
        let Some(guard) = self.checked_site(expr, RuntimeCheck::VecIndex) else {
            return Ok(());
        };
        let [base, index, ..] = args else {
            return Err("lower: missing index guard operands".into());
        };
        let path = self
            .types
            .index_length_path(expr)
            .ok_or("lower: unsupported index guard declaration")?;
        let (offset, ty) = self
            .mod_ctx
            .layouts
            .resolve_field_chain(&decl.params[0].ty, &path)?;
        if ty != Type::I64
            || self.val_type(*base) != IrType::Ptr
            || self.val_type(*index) != IrType::I64
        {
            return Err("lower: invalid index guard operand type".into());
        }
        let len = self.emit_load(*base, offset, MemWidth::I64, IrType::I64);
        self.guard_index_value(&guard, *index, len);
        Ok(())
    }

    fn guard(&mut self, guard: &Guard, cond: ValueId) {
        let pass = self.new_block();
        let trap = self.new_block();
        self.terminate(Terminator::Branch {
            cond,
            then_bb: pass,
            then_args: Vec::new(),
            else_bb: trap,
            else_args: Vec::new(),
        });
        self.switch_to(trap);
        if let Some(message) = &guard.0 {
            let fd = self.emit_const_int(2, IrType::I64);
            let ptr = self.emit_str_ptr(message);
            let len = self.emit_const_int(message.len() as i64, IrType::I64);
            self.emit_intrinsic(
                IntrinsicKind::IoWrite,
                vec![fd, ptr, len],
                Some(IrType::I64),
                None,
            );
        }
        self.emit_intrinsic(IntrinsicKind::Trap, Vec::new(), None, None);
        self.terminate(Terminator::Unreachable);
        self.switch_to(pass);
    }

    fn compare(&mut self, op: IrBinOp, a: ValueId, b: ValueId) -> ValueId {
        self.emit_binop(op, a, b, IrType::Bool)
    }

    fn guard_range(&mut self, guard: &Guard, value: ValueId, min: ValueId, max: ValueId) {
        let low = self.compare(Le, min, value);
        let high = self.compare(Le, value, max);
        let valid = self.compare(BitAnd, low, high);
        self.guard(guard, valid);
    }

    pub(crate) fn guard_index(&mut self, expr: &Expr, index: ValueId, length: ValueId) {
        if let Some(guard) = self.checked_site(expr, RuntimeCheck::Index) {
            self.guard_index_value(&guard, index, length);
        }
    }

    pub(crate) fn guard_index_value(&mut self, guard: &Guard, index: ValueId, length: ValueId) {
        let zero = self.emit_const_int(0, IrType::I64);
        let low = self.compare(Le, zero, index);
        let high = self.compare(Lt, index, length);
        let valid = self.compare(BitAnd, low, high);
        self.guard(guard, valid);
    }

    pub(crate) fn guard_narrowing(&mut self, expr: &Expr, value: ValueId) -> Result<(), String> {
        let checks = &self.mod_ctx.runtime_checks;
        if checks.is_empty() {
            return Ok(());
        }
        let site = |min, max| (expr.owner, expr.id, RuntimeCheck::Narrow { min, max });
        let mut valid_range: Option<(i64, u64, Option<&str>)> = None;
        for (&key, file) in checks.range(site(i64::MIN, 0)..=site(i64::MAX, u64::MAX)) {
            let RuntimeCheck::Narrow { min, max } = key.2 else {
                continue;
            };
            self.mod_ctx.emitted_checks.insert(key);
            valid_range = Some(match valid_range {
                Some((lo, hi, file)) => (min.max(lo), max.min(hi), file),
                None => (min, max, file.as_deref()),
            });
        }
        let Some((min, max, file)) = valid_range else {
            return Ok(());
        };
        let guard = Guard::new(file, expr, RuntimeCheck::Narrow { min, max });
        let ty = self.val_type(value);
        integer_range(ty)?;
        if ty.is_unsigned64() {
            let limit = self.emit_const_int(max as i64, ty);
            let valid = self.compare(Le, value, limit);
            self.guard(&guard, valid);
        } else {
            let signed = if ty == IrType::I64 {
                value
            } else {
                self.emit_cast(value, IrType::I64)
            };
            let lo = self.emit_const_int(min, IrType::I64);
            let hi = self.emit_const_int(max.min(i64::MAX as u64) as i64, IrType::I64);
            self.guard_range(&guard, signed, lo, hi);
        }
        Ok(())
    }

    pub(crate) fn guard_array_index(&mut self, expr: &Expr, index: ValueId, length: usize) {
        if let Some(guard) = self.checked_site(expr, RuntimeCheck::Index) {
            let zero = self.emit_const_int(0, IrType::I64);
            let max = self.emit_const_int(length as i64 - 1, IrType::I64);
            self.guard_range(&guard, index, zero, max);
        }
    }

    pub(crate) fn guard_subslice(&mut self, expr: &Expr, lo: ValueId, hi: ValueId, len: ValueId) {
        if let Some(guard) = self.checked_site(expr, RuntimeCheck::SliceRange) {
            let zero = self.emit_const_int(0, IrType::I64);
            self.guard_range(&guard, lo, zero, hi);
            let valid = self.compare(Le, hi, len);
            self.guard(&guard, valid);
        }
    }

    pub(crate) fn guard_array_slice(
        &mut self,
        expr: &Expr,
        off: ValueId,
        count: ValueId,
        len: usize,
    ) {
        if let Some(guard) = self.checked_site(expr, RuntimeCheck::SliceRange) {
            let zero = self.emit_const_int(0, IrType::I64);
            let len = self.emit_const_int(len as i64, IrType::I64);
            self.guard_range(&guard, off, zero, len);
            let available = self.emit_binop(Sub, len, off, IrType::I64);
            self.guard_range(&guard, count, zero, available);
        }
    }

    pub(crate) fn guard_negation(
        &mut self,
        expr: &Expr,
        x: ValueId,
        ty: IrType,
    ) -> Result<(), String> {
        if let Some(guard) = self.checked_site(expr, RuntimeCheck::Arithmetic) {
            let (min, _) = integer_range(ty)?;
            let limit = self.emit_const_int(min, ty);
            let valid = self.compare(if min == 0 { Eq } else { Ne }, x, limit);
            self.guard(&guard, valid);
        }
        Ok(())
    }

    pub(crate) fn checked_op(
        &mut self,
        guard: &Guard,
        op: IrBinOp,
        a: ValueId,
        b: ValueId,
        ty: IrType,
    ) -> Result<ValueId, String> {
        let (min, max) = integer_range(ty)?;
        if matches!(op, Div | Mod) {
            let zero = self.emit_const_int(0, ty);
            let mut valid = self.compare(Ne, b, zero);
            if min < 0 {
                let lo = self.emit_const_int(min, ty);
                let minus_one = self.emit_const_int(-1, ty);
                let not_min = self.compare(Ne, a, lo);
                let not_neg_one = self.compare(Ne, b, minus_one);
                let fits = self.compare(BitOr, not_min, not_neg_one);
                valid = self.compare(BitAnd, valid, fits);
            }
            self.guard(guard, valid);
            return Ok(self.emit_binop(op, a, b, ty));
        }
        let wrapping = match op {
            Add => WrappingAdd,
            Sub => WrappingSub,
            Mul => WrappingMul,
            _ => return Err(format!("lower: unsupported checked operation {op:?}")),
        };
        if ty.bits() < 64 {
            let x = self.emit_cast(a, IrType::I64);
            let y = self.emit_cast(b, IrType::I64);
            let result = self.emit_binop(wrapping, x, y, IrType::I64);
            let lo = self.emit_const_int(min, IrType::I64);
            let hi = self.emit_const_int(max, IrType::I64);
            self.guard_range(guard, result, lo, hi);
            return Ok(self.emit_cast(result, ty));
        }
        let result = self.emit_binop(wrapping, a, b, ty);
        let valid = if op == Mul {
            self.product_fits(a, b, ty)
        } else if ty.is_unsigned64() {
            if op == Add {
                self.compare(Ge, result, a)
            } else {
                self.compare(Ge, a, b)
            }
        } else {
            let x = self.emit_binop(BitXor, a, result, ty);
            let y = self.emit_binop(BitXor, b, if op == Add { result } else { a }, ty);
            let signs = self.emit_binop(BitAnd, x, y, ty);
            let zero = self.emit_const_int(0, ty);
            self.compare(Ge, signs, zero)
        };
        self.guard(guard, valid);
        Ok(result)
    }

    fn magnitude(&mut self, value: ValueId) -> (ValueId, ValueId) {
        let shift = self.emit_const_int(63, IrType::I64);
        let sign = self.emit_binop(Shr, value, shift, IrType::I64);
        let flipped = self.emit_binop(BitXor, value, sign, IrType::I64);
        let abs = self.emit_binop(WrappingSub, flipped, sign, IrType::I64);
        (self.emit_cast(abs, IrType::U64), sign)
    }

    fn product_fits(&mut self, a: ValueId, b: ValueId, ty: IrType) -> ValueId {
        let (x, y, limit) = if ty.is_unsigned64() {
            (a, b, self.emit_const_int(-1, ty))
        } else {
            let (x, sx) = self.magnitude(a);
            let (y, sy) = self.magnitude(b);
            let signs = self.emit_binop(BitXor, sx, sy, IrType::I64);
            let max = self.emit_const_int(i64::MAX, IrType::I64);
            let limit = self.emit_binop(WrappingSub, max, signs, IrType::I64);
            (x, y, self.emit_cast(limit, IrType::U64))
        };
        let unsigned = self.val_type(limit);
        let one = self.emit_const_int(1, unsigned);
        let divisor = self.emit_binop(Max, one, y, unsigned);
        let bound = self.emit_binop(Div, limit, divisor, unsigned);
        self.compare(Le, x, bound)
    }
}

fn integer_range(ty: IrType) -> Result<(i64, i64), String> {
    crate::lower_stmt::ast_int_type(ty)
        .and_then(|t| t.int_bounds())
        .map(|(lo, hi)| (lo as i64, hi as i64))
        .ok_or_else(|| format!("lower: expected checked integer, got {ty:?}"))
}
