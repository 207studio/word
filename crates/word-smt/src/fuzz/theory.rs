use super::{push_json_string, Rng};
use std::fmt::Write;

struct Case {
    family: &'static str,
    logic: &'static str,
    vars: &'static [&'static str],
    width: Option<usize>,
    word: String,
    assertion: String,
}

impl Case {
    fn json_line(&self, id: u64) -> String {
        let mut script = format!("(set-logic {})\n", self.logic);
        let sort = self
            .width
            .map_or_else(|| "Int".into(), |w| format!("(_ BitVec {w})"));
        for var in self.vars {
            let _ = writeln!(script, "(declare-const v.{var} {sort})");
        }
        let _ = writeln!(script, "(assert {})\n(check-sat)", self.assertion);
        let mut line = format!(
            r#"{{"id":{id},"family":"{}","kind":"implication","vars":["{}"],"word":"#,
            self.family,
            self.vars.join("\",\"")
        );
        push_json_string(&mut line, &self.word);
        line.push_str(",\"smtlib2\":");
        push_json_string(&mut line, &script);
        line.push('}');
        line
    }
}

fn square(rng: &mut Rng, strict: bool) -> Case {
    let lo = rng.range_i128(1, 10000);
    let hi = rng.range_i128(1, 10000);
    let cmp = if strict { ">" } else { ">=" };
    Case {
        family: "square",
        logic: "QF_NIA",
        vars: &["x"],
        width: None,
        word: format!(
            "fn f(x: i64) -> i64 req x >= -{lo} && x <= {hi} ens ret {cmp} 0 {{ ret x * x }}"
        ),
        assertion: format!("(and (>= v.x (- {lo})) (<= v.x {hi}) (not ({cmp} (* v.x v.x) 0)))"),
    }
}

fn product(rng: &mut Rng, strict: bool) -> Case {
    let max = rng.range_i128(2, 1000);
    let factor = rng.range_i128(2, 1000);
    let cmp = if strict { "<" } else { "<=" };
    Case {
        family: "product",
        logic: "QF_NIA",
        vars: &["a", "b", "c"],
        width: None,
        word: format!(
            "fn f(a: i64, b: i64, c: i64) -> i64 \
            req a >= 0 && a <= b && b <= {max} && c >= 1 && c <= {factor} \
            ens ret {cmp} b * c {{ ret a * c }}"
        ),
        assertion: format!(
            "(and (>= v.a 0) (<= v.a v.b) (<= v.b {max}) \
            (>= v.c 1) (<= v.c {factor}) (not ({cmp} (* v.a v.c) (* v.b v.c))))"
        ),
    }
}

fn quadratic(rng: &mut Rng, broken: bool) -> Case {
    let limit = rng.range_i128(100, 1000000);
    let step = rng.range_i128(1, 32);
    let linear = 2 * step;
    let constant = step * (step - 1);
    let error = i128::from(broken);
    Case {
        family: "quadratic",
        logic: "QF_NIA",
        vars: &["i"],
        width: None,
        word: format!(
            "fn f(i: i64) -> i64 req 0 <= i && i <= {limit} \
             ens ret == (i + {step}) * (i + {step} - 1) + {error} \
             {{ ret i * (i - 1) + {linear} * i + {constant} }}"
        ),
        assertion: format!(
            "(and (<= 0 v.i {limit}) (not (= (+ (* v.i (- v.i 1)) (* {linear} v.i) {constant}) \
             (+ (* (+ v.i {step}) (- (+ v.i {step}) 1)) {error}))))"
        ),
    }
}

fn index_2d(rng: &mut Rng, tighten: bool) -> Case {
    let w = rng.range_i128(2, 1000);
    let h = rng.range_i128(2, 1000);
    let margin = i32::from(tighten);
    Case {
        family: "index_2d",
        logic: "QF_NIA",
        vars: &["h", "w", "x", "y"],
        width: None,
        word: format!("fn f(h: i64, w: i64, x: i64, y: i64) -> i64 \
            req w >= 1 && w <= {w} && h >= 1 && h <= {h} \
            req x >= 0 && x < w && y >= 0 && y < h \
            ens ret >= 0 && ret < w * h - {margin} {{ ret y * w + x }}"),
        assertion: format!("(and (<= 1 v.w {w}) (<= 1 v.h {h}) \
            (<= 0 v.x) (< v.x v.w) (<= 0 v.y) (< v.y v.h) \
            (not (and (>= (+ (* v.y v.w) v.x) 0) (< (+ (* v.y v.w) v.x) (- (* v.w v.h) {margin})))))"),
    }
}

fn array(rng: &mut Rng, same: bool, expect_old: bool) -> Case {
    let n = rng.range_i128(2, 16);
    let k = rng.range_i128(0, n - 1);
    let old = rng.range_i128(0, 1000);
    let new = old + rng.range_i128(1, 1000);
    let expected = if expect_old { old } else { new };
    let (family, cmp, op) = if same {
        ("store_same", "==", "=")
    } else {
        ("store_diff", "!=", "distinct")
    };
    Case {
        family,
        logic: "QF_ALIA",
        vars: &["i"],
        width: None,
        word: format!("fn f(i: i64) -> i64 req i >= 0 && i < {n} && i {cmp} {k} ens ret == {expected} \
            {{ let a: [i64; {n}] = [{old}; {n}]; a[{k}] = {new}; ret a[i] }}"),
        assertion: format!("(and (>= v.i 0) (< v.i {n}) ({op} v.i {k}) \
            (not (= (select (store ((as const (Array Int Int)) {old}) {k} {new}) v.i) {expected})))"),
    }
}

fn bits(value: u64, width: usize) -> String {
    format!("#x{value:0digits$x}", digits = width / 4)
}

fn xor(rng: &mut Rng, other: bool) -> Case {
    let width = *rng.pick(&[8, 16, 32, 64]);
    let key = rng.range_i128(1, 255);
    let literal = bits(key as u64, width);
    if *rng.pick(&[false, true]) {
        let expected = if other { "a" } else { "b" };
        return Case {
            family: "xor_cancel",
            logic: "QF_BV",
            vars: &["a", "b"],
            width: Some(width),
            word: format!(
                "fn f(a: u{width}, b: u{width}) -> u{width} req a <= {key} ens ret == {expected} \
                {{ ret (a ^ b) ^ a }}"
            ),
            assertion: format!(
                "(and (bvule v.a {literal}) (not (= (bvxor (bvxor v.a v.b) v.a) v.{expected})))"
            ),
        };
    }
    let expected = if other { "b" } else { "a" };
    Case {
        family: "xor_cancel",
        logic: "QF_BV",
        vars: &["a", "b"],
        width: Some(width),
        word: format!("fn f(a: u{width}, b: u{width}) -> u{width} ens ret == {expected} \
            {{ ret ((a ^ {key}) ^ b) ^ (b ^ {key}) }}"),
        assertion: format!("(not (= (bvxor (bvxor (bvxor v.a {literal}) v.b) (bvxor v.b {literal})) v.{expected}))"),
    }
}

fn right_shift(rng: &mut Rng, slot: usize, broken: bool) -> Case {
    let width = [8, 16, 32, 64][slot / 4];
    let high = 1i128 << (width - 1);
    let low = rng.range_i128(1, high - 3) | 1;
    let amount = rng.count(1, width - 1);
    let (prefix, op, input, wrong) = if slot % 4 < 2 {
        ("i", "bvashr", low - high, low + high)
    } else {
        ("u", "bvlshr", low + high, low)
    };
    let expected = (if broken { wrong } else { input }) >> amount;
    let max = i128::from(i64::MAX);
    let literal = if input > max {
        format!("{max} + {}", input - max)
    } else {
        input.to_string()
    };
    let encode = |value: i128| bits(value.rem_euclid(2 * high) as u64, width);
    Case {
        family: "shift_bound",
        logic: "QF_BV",
        vars: &["x"],
        width: Some(width),
        word: format!(
            "fn f(x: {prefix}{width}) -> {prefix}{width} req x == {literal} ens ret == {expected} \
            {{ ret x >> {amount} }}"
        ),
        assertion: format!(
            "(and (= v.x {}) (not (= ({op} v.x {}) {})))",
            encode(input),
            bits(amount as u64, width),
            encode(expected)
        ),
    }
}

fn high_bits(rng: &mut Rng, signed: bool, broken: bool) -> Case {
    let bias = rng.range_i128(1, 8000000);
    let (ty, op, max, cast) = if signed {
        ("i64", "bvashr", i64::MAX as u64, "")
    } else {
        ("u64", "bvlshr", u64::MAX, " as i64")
    };
    let bound = i128::from(max >> 40) - bias - i128::from(broken);
    Case {
        family: "high_bits",
        logic: "QF_BV",
        vars: &["h"],
        width: Some(64),
        word: format!(
            "fn f(h: {ty}) -> i64 ens ret <= {bound} {{ ret ((h >> 40){cast}) - {bias} }}"
        ),
        assertion: format!(
            "(not (bvsle (bvsub ({op} v.h {}) {}) {}))",
            bits(40, 64),
            bits(bias as u64, 64),
            bits(bound as u64, 64)
        ),
    }
}

fn bit_bound(rng: &mut Rng, shift: bool, strict: bool) -> Case {
    let width = *rng.pick(&[16, 32, 64]);
    let (cmp, relation) = if strict || !shift {
        ("<", "bvult")
    } else {
        ("<=", "bvule")
    };
    let (family, op, bv, operand, max, bound) = if shift {
        let amount = rng.range_i128(1, 7) as u64;
        let max = rng.range_i128(1, 255) as u64;
        if *rng.pick(&[true, false]) {
            ("shift_bound", "<<", "bvshl", amount, max, max << amount)
        } else {
            ("shift_bound", ">>", "bvlshr", amount, max << amount, max)
        }
    } else {
        let mask = *rng.pick(&[255, 255, 127, 63, 31, 15]);
        let max = rng.range_i128(256, 65535) as u64;
        (
            "low_mask",
            "&",
            "bvand",
            mask,
            max,
            mask + u64::from(!strict),
        )
    };
    Case {
        family,
        logic: "QF_BV",
        vars: &["x"],
        width: Some(width),
        word: format!(
            "fn f(x: u{width}) -> u{width} req x <= {max} ens ret {cmp} {bound} \
            {{ ret x {op} {operand} }}"
        ),
        assertion: format!(
            "(and (bvule v.x {}) (not ({relation} ({bv} v.x {}) {})))",
            bits(max, width),
            bits(operand, width),
            bits(bound, width)
        ),
    }
}

fn quantified(rng: &mut Rng, universal: bool, broken: bool) -> Case {
    let lo = rng.range_i128(0, 5);
    let hi = lo + rng.range_i128(1, 6);
    let max = hi - i128::from(broken);
    let (family, predicate, formula) = if universal {
        let bound = hi + max;
        (
            "bounded_forall",
            format!("forall i in {lo}..={hi} => i + x <= {bound}"),
            format!("(forall ((i Int)) (=> (and (<= {lo} i) (<= i {hi})) (<= (+ i v.x) {bound})))"),
        )
    } else {
        let end = max + 1;
        (
            "bounded_exists",
            format!("exists i in {lo}..{end} => i == x"),
            format!("(exists ((i Int)) (and (and (<= {lo} i) (< i {end})) (= i v.x)))"),
        )
    };
    Case {
        family,
        logic: "LIA",
        vars: &["x"],
        width: None,
        word: format!("fn f(x: i64) -> i64 req x >= {lo} && x <= {hi} ens {predicate} {{ ret x }}"),
        assertion: format!("(and (<= {lo} v.x {hi}) (not {formula}))"),
    }
}

fn quantified_frame(rng: &mut Rng, broken: bool) -> Case {
    let len = rng.range_i128(2, 7);
    let at = rng.range_i128(0, len - 1);
    let skip = if broken { (at + 1) % len } else { at };
    Case {
        family: "quantified_frame",
        logic: "ALIA",
        vars: &["x"],
        width: None,
        word: format!(
            "fn f(inout a: [i64; {len}], x: i64) req x >= 1 && x <= 5 \
            req forall i in 0..{len} => a[i] == 0 \
            ens forall j in 0..{len} => j == {skip} || a[j] == 0 {{ a[{at}] = x; }}"
        ),
        assertion: format!(
            "(and (<= 1 v.x 5) (not (forall ((j Int)) (=> (and (<= 0 j) (< j {len})) \
             (or (= j {skip}) (= (select (store ((as const (Array Int Int)) 0) {at} v.x) j) 0))))))"
        ),
    }
}

pub fn json_line(seed: u64, id: u64, index: u64) -> String {
    let mut rng = super::query_rng(seed, index);
    let round = index / 13;
    let alternate = round % 2 == 1;
    let shift_slot = (round % 20) as usize;
    let case = match index % 13 {
        0 => square(&mut rng, alternate),
        1 => array(&mut rng, true, alternate),
        2 => xor(&mut rng, !alternate),
        3 if shift_slot < 16 => right_shift(&mut rng, shift_slot, !alternate),
        3 => bit_bound(&mut rng, true, !alternate),
        4 => array(&mut rng, false, alternate),
        5 => bit_bound(&mut rng, false, alternate),
        6 => index_2d(&mut rng, alternate),
        7 => product(&mut rng, !alternate),
        8 => quantified(&mut rng, true, alternate),
        9 => quantified(&mut rng, false, !alternate),
        10 => quantified_frame(&mut rng, alternate),
        11 => quadratic(&mut rng, !alternate),
        _ => high_bits(&mut rng, round % 4 < 2, alternate),
    };
    case.json_line(id)
}
