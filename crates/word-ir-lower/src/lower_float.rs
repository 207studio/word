use crate::hir_types::BodyTypes;
use crate::lower::{FnLowerCtx, Helper, ModuleLowerCtx};
use crate::nodes::Expr;
use word_ast::ast::Type;
use word_ir::ir::{
    FuncId, Inst, IntrinsicKind,
    IrBinOp::{self, *},
    IrFunc, IrParam, IrRetTy, IrType, MemWidth, Terminator, ValueId,
};

const U64_DIGITS: i32 = 20;
const TEXT_CAPACITY: i32 = 32;
const LIMB_BASE: i64 = 1_000_000_000;
const SCALE_LIMBS: i32 = 88;

impl FnLowerCtx<'_> {
    fn decimal_call(&mut self, helper: Helper, args: Vec<ValueId>) -> ValueId {
        let callee = self.mod_ctx.helper_id(helper);
        let dst = self.alloc_val(IrType::I64);
        self.emit(Inst::Call {
            dst: Some(dst),
            dst_len: None,
            callee,
            args,
            sret: None,
        });
        dst
    }

    pub(crate) fn unsigned_text(&mut self, value: ValueId) -> (ValueId, ValueId) {
        let slot = self.alloc_slot(U64_DIGITS, 8);
        let out = self.emit_slot_addr(slot);
        let value = if self.val_type(value) == IrType::Usize {
            self.emit_cast(value, IrType::U64)
        } else {
            value
        };
        let start = self.decimal_call(Helper::Unsigned, vec![out, value]);
        let ptr = self.offset_ptr_scaled(out, start, 1);
        let end = self.emit_const_int(i64::from(U64_DIGITS), IrType::I64);
        let len = self.emit_binop(Sub, end, start, IrType::I64);
        (ptr, len)
    }

    fn float_text(&mut self, value: ValueId) -> (ValueId, ValueId) {
        let single = self.val_type(value) == IrType::F32;
        let raw = self.alloc_slot(8, 8);
        let raw = self.emit_slot_addr(raw);
        let bits = if single {
            self.emit_store(raw, 0, value, MemWidth::F32);
            let bits = self.emit_load(raw, 0, MemWidth::U32, IrType::U32);
            self.emit_cast(bits, IrType::I64)
        } else {
            self.emit_store(raw, 0, value, MemWidth::F64);
            self.emit_load(raw, 0, MemWidth::I64, IrType::I64)
        };
        let text = self.alloc_slot(TEXT_CAPACITY + 1, 8);
        let ptr = self.emit_slot_addr(text);
        let single = self.emit_const_int(i64::from(single), IrType::I64);
        let len = self.decimal_call(Helper::Decimal, vec![ptr, bits, single]);
        (ptr, len)
    }

    pub(crate) fn print_float(&mut self, value: ValueId, newline: bool) -> ValueId {
        let (ptr, mut len) = self.float_text(value);
        if newline {
            let end = self.offset_ptr_scaled(ptr, len, 1);
            let lf = self.emit_const_int(i64::from(b'\n'), IrType::U8);
            self.emit_store(end, 0, lf, MemWidth::U8);
            let one = self.emit_const_int(1, IrType::I64);
            len = self.emit_binop(Add, len, one, IrType::I64);
        }
        self.emit_intrinsic(
            IntrinsicKind::IoWriteFloat,
            vec![ptr, len],
            Some(IrType::I64),
            None,
        )
        .0
        .unwrap()
    }

    pub(crate) fn lower_float_byte(
        &mut self,
        value: &Expr,
        index: &Expr,
    ) -> Result<ValueId, String> {
        let value = self.lower_scalar_expr(value)?;
        if !self.val_type(value).is_float() {
            return Err("lower: E_TYPE_MISMATCH: fmt.float_byte expects f32 or f64".into());
        }
        let index = self.lower_scalar_expr(index)?;
        if self.val_type(index) != IrType::I64 {
            return Err("lower: E_TYPE_MISMATCH: fmt.float_byte index must be i64".into());
        }
        let (ptr, len) = self.float_text(value);
        let zero = self.emit_const_int(0, IrType::I64);
        let nonnegative = self.emit_binop(Ge, index, zero, IrType::Bool);
        let in_bounds = self.emit_binop(Lt, index, len, IrType::Bool);
        let cond = self.emit_binop(BitAnd, nonnegative, in_bounds, IrType::Bool);
        let absent = self.emit_const_int(-1, IrType::I64);
        let read = self.new_block();
        let (done, result) = self.new_block_with_params(&[IrType::I64]);
        self.terminate(Terminator::Branch {
            cond,
            then_bb: read,
            then_args: vec![],
            else_bb: done,
            else_args: vec![absent],
        });
        self.switch_to(read);
        let addr = self.offset_ptr_scaled(ptr, index, 1);
        let byte = self.emit_load(addr, 0, MemWidth::U8, IrType::U8);
        let byte = self.emit_cast(byte, IrType::I64);
        self.terminate(Terminator::Jump {
            target: done,
            args: vec![byte],
        });
        self.switch_to(done);
        Ok(result[0])
    }
}

pub(crate) fn lower_decimal<'a>(
    id: FuncId,
    helper: Helper,
    types: &'a BodyTypes<'a>,
    module: &'a mut ModuleLowerCtx,
) -> Result<IrFunc, String> {
    let mut ctx = FnLowerCtx::new(module, types, Type::I64, IrRetTy::Scalar(IrType::I64));
    let mut decimal = Decimal(&mut ctx);
    let (name, result) = match helper {
        Helper::Unsigned => ("u64$text", decimal.unsigned()),
        Helper::Decimal => ("float$text", decimal.text()),
        Helper::Scale => ("float$scale", decimal.scale()),
        Helper::Thread(_) => unreachable!(),
    };
    ctx.emit_return(Some(result), None);
    ctx.finish(id, name.into(), false, String::new(), false)
}

struct Decimal<'a, 'p>(&'a mut FnLowerCtx<'p>);

enum Operand {
    Int(i64),
    Value(ValueId),
}

impl From<i64> for Operand {
    fn from(n: i64) -> Self {
        Self::Int(n)
    }
}

impl From<ValueId> for Operand {
    fn from(v: ValueId) -> Self {
        Self::Value(v)
    }
}

impl Decimal<'_, '_> {
    fn param(&mut self, name: &str, ty: IrType) -> ValueId {
        let val = self.0.alloc_val(ty);
        self.0.params.push(IrParam::Scalar {
            name: name.into(),
            val,
            ty,
        });
        val
    }

    fn value(&mut self, x: impl Into<Operand>) -> ValueId {
        match x.into() {
            Operand::Int(n) => self.0.emit_const_int(n, IrType::I64),
            Operand::Value(v) => v,
        }
    }

    fn op(&mut self, op: IrBinOp, a: impl Into<Operand>, b: impl Into<Operand>) -> ValueId {
        let a = self.value(a);
        let b = self.value(b);
        let ty = if matches!(op, Eq | Ne | Lt | Le | Gt | Ge) {
            IrType::Bool
        } else {
            IrType::I64
        };
        self.0.emit_binop(op, a, b, ty)
    }

    fn choose(
        &mut self,
        test: ValueId,
        yes: impl Into<Operand>,
        no: impl Into<Operand>,
    ) -> ValueId {
        let no = self.value(no);
        let diff = self.op(Sub, yes, no);
        let offset = self.op(Mul, test, diff);
        self.op(Add, no, offset)
    }

    fn when(&mut self, cond: ValueId, body: impl FnOnce(&mut Self)) {
        let yes = self.0.new_block();
        let done = self.0.new_block();
        self.0.terminate(Terminator::Branch {
            cond,
            then_bb: yes,
            then_args: vec![],
            else_bb: done,
            else_args: vec![],
        });
        self.0.switch_to(yes);
        body(self);
        self.0.terminate(Terminator::Jump {
            target: done,
            args: vec![],
        });
        self.0.switch_to(done);
    }

    fn repeat<const N: usize>(
        &mut self,
        initial: [ValueId; N],
        condition: impl FnOnce(&mut Self, [ValueId; N]) -> ValueId,
        step: impl FnOnce(&mut Self, [ValueId; N]) -> [ValueId; N],
    ) -> [ValueId; N] {
        let (head, state) = self.0.new_block_with_params(&[IrType::I64; N]);
        let state = std::array::from_fn(|i| state[i]);
        self.0.terminate(Terminator::Jump {
            target: head,
            args: initial.to_vec(),
        });
        self.0.switch_to(head);
        let cond = condition(self, state);
        let body = self.0.new_block();
        let exit = self.0.new_block();
        self.0.terminate(Terminator::Branch {
            cond,
            then_bb: body,
            then_args: vec![],
            else_bb: exit,
            else_args: vec![],
        });
        self.0.switch_to(body);
        let next = step(self, state);
        self.0.terminate(Terminator::Jump {
            target: head,
            args: next.to_vec(),
        });
        self.0.switch_to(exit);
        state
    }

    fn scale(&mut self) -> ValueId {
        let input = self.param("boundary", IrType::I64);
        let power = self.param("power", IrType::I64);
        let skip = self.param("skip", IrType::I64);
        let limbs = self.0.alloc_slot(SCALE_LIMBS * 8, 8);
        let limbs = self.0.emit_slot_addr(limbs);
        let low = self.op(Mod, input, LIMB_BASE);
        let high = self.op(Div, input, LIMB_BASE);
        self.0.emit_store(limbs, 0, low, MemWidth::I64);
        self.0.emit_store(limbs, 8, high, MemWidth::I64);
        let zero = self.value(0);
        let one = self.value(1);
        let two = self.value(2);
        let reciprocal = self.op(Lt, power, 0);
        let neg = self.op(Sub, 0, power);
        let count = self.op(Max, power, neg);
        let radix = self.choose(reciprocal, 5, 2);
        let chunk = self.choose(reciprocal, 12, 29);
        let multiplier = self.choose(reciprocal, 5_i64.pow(12), 1 << 29);
        let [_, len] = self.repeat(
            [count, two],
            |d, [left, _]| d.op(Gt, left, 0),
            |d, [left, len]| {
                let full = d.op(Ge, left, chunk);
                let take = d.choose(full, chunk, 1);
                let factor = d.choose(full, multiplier, radix);
                let [_, carry] = d.repeat(
                    [zero, zero],
                    |d, [i, _]| d.op(Lt, i, len),
                    |d, [i, carry]| {
                        let at = d.0.offset_ptr_scaled(limbs, i, 8);
                        let digit = d.0.emit_load(at, 0, MemWidth::I64, IrType::I64);
                        let product = d.op(Mul, digit, factor);
                        let sum = d.op(Add, product, carry);
                        let digit = d.op(Mod, sum, LIMB_BASE);
                        d.0.emit_store(at, 0, digit, MemWidth::I64);
                        [d.op(Add, i, 1), d.op(Div, sum, LIMB_BASE)]
                    },
                );
                let at = d.0.offset_ptr_scaled(limbs, len, 8);
                d.0.emit_store(at, 0, carry, MemWidth::I64);
                let grew = d.op(Ne, carry, 0);
                [d.op(Sub, left, take), d.op(Add, len, grew)]
            },
        );
        let whole = self.op(Div, skip, 9);
        let partial = self.op(Mod, skip, 9);
        let [_, divisor] = self.repeat(
            [partial, one],
            |d, [n, _]| d.op(Gt, n, 0),
            |d, [n, scale]| [d.op(Sub, n, 1), d.op(Mul, scale, 10)],
        );
        let [_, sticky] = self.repeat(
            [zero, zero],
            |d, [i, _]| d.op(Lt, i, whole),
            |d, [i, sticky]| {
                let at = d.0.offset_ptr_scaled(limbs, i, 8);
                let digit = d.0.emit_load(at, 0, MemWidth::I64, IrType::I64);
                [d.op(Add, i, 1), d.op(BitOr, sticky, digit)]
            },
        );
        let [_, quotient, remainder] = self.repeat(
            [len, zero, zero],
            |d, [i, _, _]| d.op(Gt, i, whole),
            |d, [i, q, r]| {
                let i = d.op(Sub, i, 1);
                let at = d.0.offset_ptr_scaled(limbs, i, 8);
                let digit = d.0.emit_load(at, 0, MemWidth::I64, IrType::I64);
                let prefix = d.op(Mul, r, LIMB_BASE);
                let n = d.op(Add, prefix, digit);
                let high = d.op(Mul, q, LIMB_BASE);
                let low = d.op(Div, n, divisor);
                [i, d.op(Add, high, low), d.op(Mod, n, divisor)]
            },
        );
        let lost = self.op(BitOr, sticky, remainder);
        let inexact = self.op(Ne, lost, 0);
        let doubled = self.op(Mul, quotient, 2);
        self.op(Add, doubled, inexact)
    }

    fn shortest(&mut self, m: ValueId, e: ValueId, asymmetric: ValueId) -> (ValueId, ValueId) {
        let product = self.op(Mul, e, 78913);
        let biased = self.op(Add, product, 1 << 27);
        let log = self.op(Div, biased, 1 << 18);
        let decimal_power = self.op(Sub, log, 513);
        let power = self.op(Sub, e, 2);
        let shift = self.op(Min, power, 0);
        let skip = self.op(Sub, decimal_power, shift);
        let skip = self.op(Add, skip, 1);
        let center = self.op(Mul, m, 40);
        let gap = self.choose(asymmetric, 10, 20);
        let lower = self.op(Sub, center, gap);
        let upper = self.op(Add, center, 20);
        let twice = self.op(Mul, center, 2);
        let [lower, center, upper] =
            [lower, twice, upper].map(|n| self.0.decimal_call(Helper::Scale, vec![n, power, skip]));
        let odd = self.op(BitAnd, m, 1);
        let lower = self.op(Add, lower, odd);
        let lower = self.op(Add, lower, 1);
        let lower = self.op(Div, lower, 2);
        let upper = self.op(Sub, upper, odd);
        let upper = self.op(Div, upper, 2);
        let one = self.value(1);
        let [lo, hi, scale, exp] = self.repeat(
            [lower, upper, one, decimal_power],
            |d, [lo, hi, _, _]| {
                let ceil = d.op(Add, lo, 9);
                let lo = d.op(Div, ceil, 10);
                let hi = d.op(Div, hi, 10);
                d.op(Le, lo, hi)
            },
            |d, [lo, hi, scale, exp]| {
                let ceil = d.op(Add, lo, 9);
                [
                    d.op(Div, ceil, 10),
                    d.op(Div, hi, 10),
                    d.op(Mul, scale, 10),
                    d.op(Add, exp, 1),
                ]
            },
        );
        let half = self.op(Mul, scale, 2);
        let unit = self.op(Mul, scale, 4);
        let q = self.op(Div, center, unit);
        let r = self.op(Mod, center, unit);
        let parity = self.op(BitAnd, q, 1);
        let biased = self.op(Add, r, parity);
        let up = self.op(Gt, biased, half);
        let rounded = self.op(Add, q, up);
        let bounded = self.op(Min, rounded, hi);
        (self.op(Max, bounded, lo), exp)
    }

    fn put(&mut self, out: ValueId, index: ValueId, byte: impl Into<Operand>) {
        let byte = self.value(byte);
        let addr = self.0.offset_ptr_scaled(out, index, 1);
        self.0.emit_store(addr, 0, byte, MemWidth::U8);
    }

    fn literal(&mut self, out: ValueId, sign: ValueId, bytes: &[u8]) {
        let addr = self.0.offset_ptr_scaled(out, sign, 1);
        for (i, &byte) in bytes.iter().enumerate() {
            let v = self.value(i64::from(byte));
            self.0.emit_store(addr, i as i32, v, MemWidth::U8);
        }
        let len = self.op(Add, sign, bytes.len() as i64);
        self.0.emit_return(Some(len), None);
    }

    fn unsigned(&mut self) -> ValueId {
        let out = self.param("out", IrType::Ptr);
        let value = self.param("value", IrType::U64);
        let end = self.value(i64::from(U64_DIGITS));
        let ten = self.0.emit_const_int(10, IrType::U64);
        let (body, state) = self.0.new_block_with_params(&[IrType::U64, IrType::I64]);
        self.0.terminate(Terminator::Jump {
            target: body,
            args: vec![value, end],
        });
        self.0.switch_to(body);
        let quotient = self.0.emit_binop(Div, state[0], ten, IrType::U64);
        let digit = self.0.emit_binop(Mod, state[0], ten, IrType::U64);
        let digit = self.0.emit_cast(digit, IrType::I64);
        let byte = self.op(Add, digit, i64::from(b'0'));
        let start = self.op(Sub, state[1], 1);
        self.put(out, start, byte);
        let zero = self.0.emit_const_int(0, IrType::U64);
        let more = self.op(Ne, quotient, zero);
        let done = self.0.new_block();
        self.0.terminate(Terminator::Branch {
            cond: more,
            then_bb: body,
            then_args: vec![quotient, start],
            else_bb: done,
            else_args: vec![],
        });
        self.0.switch_to(done);
        start
    }

    fn text(&mut self) -> ValueId {
        let out = self.param("out", IrType::Ptr);
        let bits = self.param("bits", IrType::I64);
        let single = self.param("single", IrType::I64);
        let sign_shift = self.choose(single, 31, 63);
        let sign_bit = self.op(Shr, bits, sign_shift);
        let sign = self.op(BitAnd, sign_bit, 1);
        let zero = self.value(0);
        self.put(out, zero, i64::from(b'-'));
        let mantissa_bits = self.choose(single, 23, 52);
        let hidden = self.op(Shl, 1, mantissa_bits);
        let mask = self.op(Sub, hidden, 1);
        let fraction = self.op(BitAnd, bits, mask);
        let exponent_mask = self.choose(single, 255, 2047);
        let top = self.op(Shr, bits, mantissa_bits);
        let exponent = self.op(BitAnd, top, exponent_mask);
        let special = self.op(Eq, exponent, exponent_mask);
        self.when(special, |d| {
            let nan = d.op(Ne, fraction, 0);
            d.when(nan, |d| d.literal(out, zero, b"NaN"));
            d.literal(out, sign, b"inf");
        });
        let normal = self.op(Ne, exponent, 0);
        let leading = self.op(Mul, normal, hidden);
        let m = self.op(Add, leading, fraction);
        let is_zero = self.op(Eq, m, 0);
        self.when(is_zero, |d| d.literal(out, sign, b"0.0"));
        let bias = self.choose(single, 150, 1075);
        let e = self.op(Max, exponent, 1);
        let e = self.op(Sub, e, bias);
        let exact_power = self.op(Eq, fraction, 0);
        let wider = self.op(Gt, exponent, 1);
        let asymmetric = self.op(BitAnd, exact_power, wider);
        let (coefficient, power) = self.shortest(m, e, asymmetric);
        self.write_digits(out, sign, coefficient, power)
    }

    fn write_digits(
        &mut self,
        out: ValueId,
        sign: ValueId,
        coefficient: ValueId,
        power: ValueId,
    ) -> ValueId {
        let digits = self.0.alloc_slot(TEXT_CAPACITY, 8);
        let digits = self.0.emit_slot_addr(digits);
        let zero = self.value(0);
        let [_, count] = self.repeat(
            [coefficient, zero],
            |d, [n, _]| d.op(Gt, n, 0),
            |d, [n, i]| {
                let digit = d.op(Mod, n, 10);
                d.put(digits, i, digit);
                [d.op(Div, n, 10), d.op(Add, i, 1)]
            },
        );
        let last = self.op(Sub, count, 1);
        let exp = self.op(Add, last, power);
        let small = self.op(Lt, exp, -4);
        let large = self.op(Ge, exp, 16);
        let scientific = self.op(BitOr, small, large);
        let before = self.op(Add, exp, 1);
        let point = self.choose(scientific, 1, before);
        let first = self.op(Sub, point, 1);
        let first = self.op(Min, first, 0);
        let places = self.op(Add, point, 1);
        let places = self.op(Max, places, count);
        let end = self.choose(scientific, count, places);
        let [_, len] = self.repeat(
            [first, sign],
            |d, [i, _]| d.op(Lt, i, end),
            |d, [i, at]| {
                let dot = d.op(Eq, i, point);
                d.put(out, at, i64::from(b'.'));
                let at = d.op(Add, at, dot);
                let offset = d.op(Sub, last, i);
                let clamped = d.op(Max, offset, 0);
                let clamped = d.op(Min, clamped, last);
                let ptr = d.0.offset_ptr_scaled(digits, clamped, 1);
                let digit = d.0.emit_load(ptr, 0, MemWidth::U8, IrType::U8);
                let present = d.op(Eq, offset, clamped);
                let digit = d.op(Mul, digit, present);
                let byte = d.op(Add, digit, i64::from(b'0'));
                d.put(out, at, byte);
                [d.op(Add, i, 1), d.op(Add, at, 1)]
            },
        );
        let fixed = self.op(Eq, scientific, 0);
        self.when(fixed, |d| d.0.emit_return(Some(len), None));
        self.put(out, len, i64::from(b'e'));
        let mut at = self.op(Add, len, 1);
        self.put(out, at, i64::from(b'-'));
        at = self.op(Add, at, small);
        let neg = self.op(Sub, 0, exp);
        let magnitude = self.op(Max, neg, exp);
        for divisor in [100, 10, 1] {
            let prefix = self.op(Div, magnitude, divisor);
            let digit = self.op(Mod, prefix, 10);
            let byte = self.op(Add, digit, i64::from(b'0'));
            self.put(out, at, byte);
            let written = self.op(Ne, prefix, 0);
            at = self.op(Add, at, written);
        }
        at
    }
}
