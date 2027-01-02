use crate::Verifier;
use word_hash::ProofCache;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn verify_src(src: &str) -> Vec<crate::Diagnostic> {
    let tokens = tokenize(src).expect("tokenize");
    let prog = Parser::new(tokens)
        .parse_program()
        .unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let mono = word_mono::elaborate_program(&prog)
        .unwrap_or_else(|e| panic!("mono/surface failed: {e}\n{src}"));
    let dir = std::env::temp_dir().join(format!("word_m2_verify_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(&mono)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn assert_ok(src: &str) {
    let diags = verify_src(src);
    assert!(
        diags.is_empty(),
        "expected proof OK, got:\n{:#?}\nsource:\n{}",
        diags,
        src
    );
}

fn assert_rejects(src: &str, code: &str) {
    let diags = verify_src(src);
    assert!(
        diags.iter().any(|d| d.code == code),
        "expected {}, got:\n{:#?}\nsource:\n{}",
        code,
        diags,
        src
    );
}

const KEY_INTERFACES: &str = "
    iface Hash { fn hash(view self) -> i64 ens key_determined(self, ret) eff { mem }; }
    iface Eq { fn eq(view self, view rhs:Self) -> bool ens ret == same_key(self, rhs) eff { mem }; }
";

#[test]
fn key_laws_payload_enum() {
    let src = format!(
        "{KEY_INTERFACES}{}",
        r#"
        enum Key { Empty, Number(i64) }
        impl Hash for Key {
            fn hash(view self) -> i64 {
                match self {
                    Key::Empty => { ret 0; }
                    Key::Number(x) => { ret x; }
                }
            }
        }
        impl Eq for Key {
            fn eq(view self, view rhs: Key) -> bool {
                match self {
                    Key::Empty => { ret rhs == Key::Empty; }
                    Key::Number(x) => {
                        match rhs {
                            Key::Empty => { ret false; }
                            Key::Number(y) => { ret x == y; }
                        }
                    }
                }
            }
        }
    "#
    );
    assert_ok(&src);
    assert_rejects(&src.replace("x == y", "true"), "E_POSTCOND_FAIL");
}

#[test]
fn payload_keys_require_every_field_and_matching_tags() {
    for (decl, ty, left, right, hash, equal, partial, swapped) in [
        (
            "",
            "i64, i64",
            "x, y",
            "a, b",
            "x ^ y",
            "x == a && y == b",
            "x == a",
            "x == b && y == a",
        ),
        (
            "struct Pt { x:i64, y:i64 }",
            "Pt",
            "p",
            "q",
            "p.x ^ p.y",
            "p.x == q.x && p.y == q.y",
            "p.x == q.x",
            "p.x == q.y && p.y == q.x",
        ),
    ] {
        let src = format!(
            "{KEY_INTERFACES}
            {decl}
            enum Key {{ Empty, At({ty}) }}
            impl Hash for Key {{
                fn hash(view self) -> i64 {{
                    match self {{
                        .Empty => {{ ret 0; }}
                        .At({left}) => {{ ret {hash}; }}
                    }}
                }}
            }}
            impl Eq for Key {{
                fn eq(view self, view rhs: Key) -> bool {{
                    match self {{
                        .Empty => {{ ret rhs == Key::Empty; }}
                        .At({left}) => {{ match rhs {{
                            .At({right}) => {{ ret {equal}; }}
                            _ => {{ ret false; }}
                        }} }}
                    }}
                }}
            }}"
        );
        assert_ok(&src);
        for bad in [partial, swapped, "true"] {
            assert_rejects(&src.replace(equal, bad), "E_POSTCOND_FAIL");
        }
        assert_rejects(&src.replace("ret false", "ret true"), "E_POSTCOND_FAIL");
        assert_rejects(&src.replace("rhs == Key::Empty", "true"), "E_POSTCOND_FAIL");
    }
}

#[test]
fn payload_keys_compare_sequence_contents() {
    let src = format!(
        "{KEY_INTERFACES}{}",
        r#"
        opaque struct Bag { data:Slice<i64>, capacity:i64 }
        model items:Seq<i64> = seq_view(data)
        impl Eq for Bag {
            fn eq(view self, view rhs: Bag) -> bool eff { mem } {
                let n = self.data.len;
                if n != rhs.data.len { ret false; }
                let i:i64 = 0;
                while i < n
                    inv forall j in 0..i => seq_get(self.items,j) == seq_get(rhs.items,j)
                {
                    if self.data[i] != rhs.data[i] { ret false; }
                    i = i + 1;
                }
                ret true;
            }
        }
        enum Tag { None, Name(Bag) }
        impl Hash for Tag {
            fn hash(view self) -> i64 eff { mem } {
                match self {
                    .None => { ret 0; }
                    .Name(s) => { ret s.data.len; }
                }
            }
        }
        impl Eq for Tag {
            fn eq(view self, view rhs: Tag) -> bool eff { mem } {
                match self {
                    .None => { ret rhs == Tag::None; }
                    .Name(s) => { match rhs {
                        .Name(t) => { ret s.eq(t); }
                        _ => { ret false; }
                    } }
                }
            }
        }
    "#
    );
    for source in [src.clone(), src.replace("model items", "model key items")] {
        assert_ok(&source);
        assert_rejects(
            &source.replace("s.eq(t)", "s.data.len == t.data.len"),
            "E_POSTCOND_FAIL",
        );
        assert_rejects(
            &source.replace("ret s.data.len", "ret s.capacity"),
            "E_IFACE_LISKOV_ENS",
        );
    }
}

#[test]
fn key_laws_scalar_projection() {
    let src = format!(
        "{KEY_INTERFACES}{}",
        r#"
        struct Key { id:i64, extra:i64 }
        model key identity:i64 = id
        impl Hash for Key {
            fn hash(view self) -> i64 {
                let h:i64 = self.id;
                for i in 0..8 { h = wrapping_mul(h ^ i, 31); }
                ret h;
            }
        }
        impl Eq for Key {
            fn eq(view self, view rhs: Key) -> bool { ret self.id == rhs.id; }
        }
        fn use_key(view a:Key, view b:Key) req a.id == b.id {
            ghost let m:Map<Key,i64> = map_put(map_empty(), a, 9);
            assert(map_get(m, b) == 9);
        }
    "#
    );
    assert_ok(&src);
    assert_rejects(
        &src.replace("h ^ i", "h ^ self.extra"),
        "E_IFACE_LISKOV_ENS",
    );
    assert_rejects(&src.replace("rhs.id", "rhs.extra"), "E_POSTCOND_FAIL");
}

#[test]
fn key_laws_sequence_field() {
    let src = format!(
        "{KEY_INTERFACES}{}",
        r#"
        opaque struct Bag { data:Slice<i64>, capacity:i64 }
        model items:Seq<i64> = seq_view(data)
        struct Key { values:Bag, tag:i64 }
        impl Hash for Key {
            fn hash(view self) -> i64 eff { mem } {
                let h:i64 = self.tag;
                for i in 0..self.values.data.len {
                    h = wrapping_mul(h ^ self.values.data[i], 31);
                }
                ret h;
            }
        }
        impl Eq for Key {
            fn eq(view self, view rhs: Key) -> bool eff { mem } {
                if self.tag != rhs.tag { ret false; }
                let n = self.values.data.len;
                if n != rhs.values.data.len { ret false; }
                let i:i64 = 0;
                while i < n
                    inv forall j in 0..i => seq_get(self.values.items,j) == seq_get(rhs.values.items,j)
                {
                    if self.values.data[i] != rhs.values.data[i] { ret false; }
                    i = i + 1;
                }
                ret true;
            }
        }
    "#
    );
    assert_ok(&src);
    assert_rejects(
        &src.replace("h ^ self.values.data[i]", "h ^ self.values.capacity"),
        "E_IFACE_LISKOV_ENS",
    );
    assert_rejects(
        &src.replace("self.tag != rhs.tag", "false"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn m2a_implies_and_iff_in_contracts_and_match_no_conflict() {
    assert_ok(
        r#"
        fn safe_div(flag: bool, x: i64, y: i64) -> i64
            req flag => y > 0
            ens (!flag) => ret == 0
        {
            if flag {
                ret x / y;
            }
            ret 0;
        }

        fn is_zero(x: i64) -> bool
            ens ret <=> (x == 0)
        {
            ret x == 0;
        }

        fn classify(x: i64) -> i64
            ens (x == 0) => ret == 10
        {
            let v: i64 = match x {
                0 => 10,
                _ => 20,
            };
            ret v;
        }
        "#,
    );
}

#[test]
fn m2a_expression_oriented_if_and_match_preserve_smt_path_conditions() {
    assert_ok(
        r#"
        fn abs_div(x: i64) -> i64
            req x > -1000000
            ens ret >= 0
        {
            let y: i64 = if x > 0 {
                100 / x
            } else if x < 0 {
                100 / (-x)
            } else {
                0
            };
            ret y;
        }

        fn nested_exprs(a: bool, b: i64) -> i64
            ens ret >= 1
        {
            ret (if a { 1 } else { 2 }) + (match b { 0 => 0, _ => 3 });
        }
        "#,
    );

    assert_rejects(
        r#"
        fn bad_div(x: i64) -> i64 {
            let y: i64 = if x >= 0 { 100 / x } else { 0 };
            ret y;
        }
        "#,
        "E_DIV_BY_ZERO",
    );
}

#[test]
fn m2a_contextual_variants_and_try_operator() {
    assert_ok(
        r#"
        enum Option<T> {
            None,
            Some(T),
        }

        enum Result<T, E> {
            Ok(T),
            Err(E),
        }

        fn checked_div(a: i64, b: i64) -> Result<i64, i64>
            req a >= 0 && a <= 1000
            ens (b <= 0) => ret == .Err(1)
        {
            if b <= 0 {
                ret .Err(1);
            }
            ret .Ok(a / b);
        }

        fn chain_result(x: i64, y: i64) -> Result<i64, i64> {
            let a = checked_div(100, x)?;
            if a < 0 || a > 1000 { ret .Err(2); }
            let b = checked_div(a, y)?;
            if b > 1000 { ret .Err(3); }
            ret .Ok(b + 1);
        }

        fn add_opts(a: Option<i64>, b: Option<i64>) -> Option<i64> {
            let x = a?;
            let y = b?;
            if x < -1000 || x > 1000 || y < -1000 || y > 1000 { ret .None; }
            ret .Some(x + y);
        }

        fn unwrap_or(o: Option<i64>, fallback: i64) -> i64 {
            ret match o {
                .Some(v) => v,
                .None => fallback,
            };
        }
        "#,
    );
}

#[test]
fn m2a_try_early_return_enforces_opaque_invariant() {
    assert_ok(
        r#"
        enum Result<T, E> {
            Ok(T),
            Err(E),
        }

        opaque struct Counter {
            n: i64,
        }
        model val: i64 = n
        inv val >= 0

        fn fail_if_zero(x: i64) -> Result<i64, i64> {
            if x == 0 { ret .Err(1); }
            ret .Ok(x);
        }

        fn update_ok(inout c: Counter, x: i64) -> Result<i64, i64>
            req c.val < 1000
        {
            c.n = c.n + 1;
            let v = fail_if_zero(x)?;
            ret .Ok(v);
        }
        "#,
    );

    assert_rejects(
        r#"
        enum Result<T, E> {
            Ok(T),
            Err(E),
        }

        opaque struct Counter {
            n: i64,
        }
        inv n >= 0

        fn fail_if_zero(x: i64) -> Result<i64, i64> {
            if x == 0 { ret .Err(1); }
            ret .Ok(x);
        }

        fn update_bad(inout c: Counter, x: i64) -> Result<i64, i64> {
            c.n = -1;
            let v = fail_if_zero(x)?;
            c.n = 0;
            ret .Ok(v);
        }
        "#,
        "E_TYPE_INV",
    );
}

#[test]
fn m2a_impl_methods_generics_self_and_ufcs() {
    assert_ok(
        r#"
        opaque struct Counter {
            n: i64,
        }
        model val: i64 = n
        inv val >= 0

        impl Counter {
            pub fn new() -> Self
                ens ret.val == 0
            {
                ret Self { n: 0 };
            }

            pub fn inc(inout self)
                req self.val < 100
                ens self.val == old(self.val) + 1
            {
                self.n = self.n + 1;
            }

            pub fn get(view self) -> i64
                ens ret == self.val
            {
                ret self.n;
            }
        }

        struct Pair<T> {
            first: T,
            second: T,
        }

        impl<T> Pair<T> {
            pub fn make(a: T, b: T) -> Self
                ens ret.first == a && ret.second == b
            {
                ret Self { first: a, second: b };
            }

            pub fn left(view self) -> T
                ens ret == self.first
            {
                ret self.first;
            }
        }

        fn double(x: i64) -> i64
            req x >= 0 && x <= 1000
            ens ret == x * 2
        {
            ret x * 2;
        }

        fn use_all(view s: Slice<u8>) -> i64
            ens ret >= 2
        {
            let c = Counter::new();
            c.inc();
            let p = Pair::<i64>::make(c.get(), 5);
            let left = p.left();
            let d = left.double();
            let slen = s.len();
            let empty = s.is_empty();
            ret if empty { d } else { d + slen };
        }
        "#,
    );
}

fn verify_modular_src(src: &str) -> Vec<crate::Diagnostic> {
    let tokens = tokenize(src).expect("tokenize");
    let mut prog = Parser::new(tokens)
        .parse_program()
        .unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    word_surface::resolve_surface(&mut prog)
        .unwrap_or_else(|e| panic!("surface failed: {e}\n{src}"));
    let dir = std::env::temp_dir().join(format!("word_m2b_mod_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    let (_, mod_rep) = Verifier::new(&prog).verify_modular_generics(&mut cache, false);
    if !mod_rep.diagnostics.is_empty() {
        return mod_rep.diagnostics;
    }
    Verifier::new(&prog)
        .verify_program(&mut cache, false)
        .diagnostics
}

#[test]
fn m2b_iface_liskov_contracts_accept_valid_and_reject_violations() {
    assert_ok(
        r#"
        pub iface Ord {
            fn cmp(view self, view other: Self) -> i64
                ens ret >= -1 && ret <= 1;
        }

        impl Ord for i64 {
            fn cmp(view self, view rhs: i64) -> i64
                ens ret >= -1 && ret <= 1
            {
                if self < rhs { ret -1; }
                if self > rhs { ret 1; }
                ret 0;
            }
        }

        fn cmp_pair(a: i64, b: i64) -> i64
            ens ret >= 0 && ret <= 2
        {
            ret a.cmp(b) + 1;
        }
        "#,
    );

    assert_rejects(
        r#"
        pub iface PosEval {
            fn eval(view self, x: i64) -> i64
                req x >= 0
                ens ret >= 0;
        }

        impl PosEval for i64 {
            fn eval(view self, x: i64) -> i64
                req x >= 10
                ens ret >= 0
            {
                ret x;
            }
        }
        "#,
        "E_IFACE_LISKOV_REQ",
    );

    assert_rejects(
        r#"
        pub iface Ord {
            fn cmp(view self, view other: Self) -> i64
                ens ret >= -1 && ret <= 1;
        }

        impl Ord for i64 {
            fn cmp(view self, view other: i64) -> i64
                ens ret >= -2 && ret <= 2
            {
                if self < other { ret -2; }
                ret 0;
            }
        }
        "#,
        "E_IFACE_LISKOV_ENS",
    );

    assert_rejects(
        r#"
        pub iface Pure {
            fn score(view self) -> i64;
        }

        impl Pure for i64 {
            fn score(view self) -> i64
                eff { io }
            {
                io.println(self);
                ret self;
            }
        }
        "#,
        "E_IFACE_EFFECT_VIOLATION",
    );

    assert_rejects(
        r#"
        pub iface PairOps {
            fn first(view self) -> i64;
            fn second(view self) -> i64;
        }

        impl PairOps for i64 {
            fn first(view self) -> i64 { ret self; }
        }
        "#,
        "E_IFACE_MISSING_METHOD",
    );
}

#[test]
fn m2b_modular_generic_verification_proves_once_without_instantiation() {
    let ok_diags = verify_modular_src(
        r#"
        pub iface Ord {
            fn cmp(view self, view other: Self) -> i64
                ens ret >= -1 && ret <= 1;
        }

        pub fn clamped_cmp<T: Ord>(view a: T, view b: T) -> i64
            ens ret >= 0 && ret <= 2
        {
            ret a.cmp(b) + 1;
        }

        pub fn use_copy<T: Copy>(x: T) -> i64 {
            let a = x;
            let b = x;
            ret 1;
        }
        "#,
    );
    assert!(
        ok_diags.is_empty(),
        "expected modular proof OK, got:\n{:#?}",
        ok_diags
    );

    let bad_post = verify_modular_src(
        r#"
        pub iface Ord {
            fn cmp(view self, view other: Self) -> i64
                ens ret >= -1 && ret <= 1;
        }

        pub fn broken_cmp<T: Ord>(view a: T, view b: T) -> i64
            ens ret >= 0 && ret <= 2
        {
            ret a.cmp(b) + 2;
        }
        "#,
    );
    assert!(
        bad_post.iter().any(|d| d.code == "E_POSTCOND_FAIL"),
        "expected modular E_POSTCOND_FAIL, got:\n{:#?}",
        bad_post
    );

    let bad_move = verify_modular_src(
        r#"
        pub fn double_move<T>(own x: T) -> i64 {
            let a = x;
            let b = x;
            ret 0;
        }
        "#,
    );
    assert!(
        bad_move.iter().any(|d| d.code == "E_USE_AFTER_MOVE"),
        "expected default generic move-only E_USE_AFTER_MOVE, got:\n{:#?}",
        bad_move
    );
}

#[test]
fn m2b_generic_iface_dispatch_monomorphizes_and_checks_bounds() {
    assert_ok(
        r#"
        pub iface Ord {
            fn cmp(view self, view other: Self) -> i64
                ens ret >= -1 && ret <= 1;
        }

        struct Score {
            v: i64,
        }

        impl Ord for i64 {
            fn cmp(view self, view other: i64) -> i64
                ens ret >= -1 && ret <= 1
            {
                if self < other { ret -1; }
                if self > other { ret 1; }
                ret 0;
            }
        }

        impl Ord for Score {
            fn cmp(view self, view other: Score) -> i64
                ens ret >= -1 && ret <= 1
            {
                if self.v < other.v { ret -1; }
                if self.v > other.v { ret 1; }
                ret 0;
            }
        }

        pub fn pick_min<T: Ord>(own a: T, own b: T) -> T {
            if a.cmp(b) <= 0 {
                ret a;
            }
            ret b;
        }

        fn main() -> i64 {
            let x = pick_min(10, 3);
            let s = pick_min(Score { v: 7 }, Score { v: 2 });
            if x >= 0 && x <= 100 && s.v >= 0 && s.v <= 100 {
                ret x + s.v;
            }
            ret 0;
        }
        "#,
    );

    let missing_bound_src = r#"
        pub iface Ord {
            fn cmp(view self, view other: Self) -> i64;
        }
        struct Unordered { x: i64 }
        pub fn pick_min<T: Ord>(own a: T, own b: T) -> T {
            if a.cmp(b) <= 0 { ret a; }
            ret b;
        }
        fn main() -> i64 {
            let u = pick_min(Unordered { x: 1 }, Unordered { x: 2 });
            ret u.x;
        }
    "#;
    let prog = Parser::new(tokenize(missing_bound_src).unwrap())
        .parse_program()
        .unwrap();
    let err = word_mono::monomorphize_program(&prog).unwrap_err();
    assert!(
        err.contains("E_IFACE_NOT_IMPLEMENTED"),
        "expected E_IFACE_NOT_IMPLEMENTED, got: {err}"
    );
}

#[test]
fn m2b_audit_bool_pattern_rejects_non_bool_scrutinee() {
    assert_rejects(
        r#"
        fn exploit(x: i64) -> i64 {
            let y: i64 = match x {
                true => { ret 1 / 0; },
                false => 0,
            };
            ret y;
        }
        "#,
        "E_TYPE_MISMATCH",
    );

    assert_rejects(
        r#"
        fn exploit_stmt(x: i64) -> i64 {
            match x {
                true => { ret 1; },
                false => { ret 0; },
            }
            ret 0;
        }
        "#,
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn m2b_audit_liskov_inout_old_undecidable_refinements_and_generic_impl() {
    assert_ok(
        r#"
        pub struct Counter { v: i64 }
        pub iface Stepper {
            fn step(inout self)
                req self.v >= 0 && self.v < 100
                ens self.v == old(self.v) + 1;
        }
        impl Stepper for Counter {
            fn step(inout self)
                req self.v >= 0 && self.v < 100
                ens self.v == old(self.v) + 1
            {
                self.v = self.v + 1;
            }
        }
        "#,
    );

    assert_rejects(
        r#"
        pub struct Counter { v: i64 }
        pub iface Stepper {
            fn step(inout self)
                req self.v >= 0 && self.v < 100
                ens self.v == old(self.v) + 1;
        }
        impl Stepper for Counter {
            fn step(inout self)
                req self.v >= 0 && self.v < 100
                ens self.v == old(self.v)
            {
                self.v = self.v;
            }
        }
        "#,
        "E_IFACE_LISKOV_ENS",
    );

    let oracle = r#"
        fn opaque_oracle(x: i64) -> i64 { ret x; }
        pub iface Oracle {
            fn check(view self, x: i64) -> i64
                ens opaque_oracle(ret) == 0;
        }
        impl Oracle for i64 {
            fn check(view self, x: i64) -> i64
                ens ret == 1
            {
                ret 1;
            }
        }
        "#;
    assert_rejects(oracle, "E_IFACE_LISKOV_ENS");
    assert_rejects(
        &oracle.replace("-> i64 { ret x; }", "-> i64 req x >= 0 { ret x; }"),
        "E_IFACE_LISKOV_ENS",
    );
    assert_rejects(
        &oracle.replace("-> i64 { ret x; }", "-> i64 req x >= 10 { ret x; }"),
        "E_CONTRACT_UNDECIDABLE",
    );

    assert_rejects(
        r#"
        pub iface Refined {
            fn eval(view self, x: i64 { v >= 0 }) -> i64 { v >= 0 };
        }
        impl Refined for i64 {
            fn eval(view self, x: i64 { v >= 10 }) -> i64 { v >= 0 }
            {
                ret x;
            }
        }
        "#,
        "E_IFACE_LISKOV_REQ",
    );

    assert_rejects(
        r#"
        pub iface RefinedRet {
            fn eval(view self, x: i64) -> i64 { v >= 10 };
        }
        impl RefinedRet for i64 {
            fn eval(view self, x: i64) -> i64 { v >= 0 }
            {
                ret 0;
            }
        }
        "#,
        "E_IFACE_LISKOV_ENS",
    );

    let generic_impl_diags = verify_modular_src(
        r#"
        pub struct Boxed<T> { val: T }
        pub iface Positive {
            fn score(view self) -> i64
                ens ret >= 1;
        }
        impl<T> Positive for Boxed<T> {
            fn score(view self) -> i64
                ens ret >= 0
            {
                ret 0;
            }
        }
        "#,
    );
    assert!(
        generic_impl_diags
            .iter()
            .any(|d| d.code == "E_IFACE_LISKOV_ENS"),
        "expected E_IFACE_LISKOV_ENS on generic impl, got:\n{:#?}",
        generic_impl_diags
    );
}

#[test]
fn m2b_audit_iface_forgery_and_type_param_ownership() {
    let parse_err =
        Parser::new(tokenize("fn forge() -> i64 { ret __iface::Ord::cmp(1, 2); }").unwrap())
            .parse_program();
    assert!(
        parse_err.is_err(),
        "user code must not parse __iface identifiers"
    );

    let call_double_move = verify_modular_src(
        r#"
        pub iface Sink {
            fn drain(own self) -> i64;
        }
        pub fn bad_call_move<T: Sink>(own x: T) -> i64 {
            let a = x.drain();
            let b = x.drain();
            ret a + b;
        }
        "#,
    );
    assert!(
        call_double_move
            .iter()
            .any(|d| d.code == "E_USE_AFTER_MOVE"),
        "expected E_USE_AFTER_MOVE on generic arg move, got:\n{:#?}",
        call_double_move
    );

    let slice_partial_move = verify_modular_src(
        r#"
        pub fn bad_index_move<T>(view s: Slice<T>) -> T
            req s.len > 0
        {
            let a = s[0];
            ret a;
        }
        "#,
    );
    assert!(
        slice_partial_move
            .iter()
            .any(|d| d.code == "E_PARTIAL_MOVE"),
        "expected E_PARTIAL_MOVE on moving non-Copy T out of Slice<T>, got:\n{:#?}",
        slice_partial_move
    );

    let array_double_move = verify_modular_src(
        r#"
        pub fn bad_arr_move<T>(own a: [T; 2]) -> i64 {
            let x = a;
            let y = a;
            ret 0;
        }
        "#,
    );
    assert!(
        array_double_move
            .iter()
            .any(|d| d.code == "E_USE_AFTER_MOVE"),
        "expected E_USE_AFTER_MOVE on moving [T; 2] twice, got:\n{:#?}",
        array_double_move
    );
}

#[test]
fn m2b_audit_model_cycle_opaque_contracts_and_empty_unit_unsat() {
    assert_rejects(
        r#"
        opaque struct Cyclic { x: i64 }
        model a: i64 = b
        model b: i64 = a
        fn ok(view c: Cyclic) -> i64 { ret 0; }
        "#,
        "E_CONTRACT_UNDECIDABLE",
    );

    assert_rejects(
        r#"
        fn empty_unsat(x: i64)
            req x > 0 && x < 0
        {
        }
        "#,
        "E_REQ_UNSAT",
    );

    let cross_crate_while = r#"
        pub opaque struct dep__Secret { hidden: i64 }
        model pub_val: i64 = hidden
        inv pub_val >= 0

        fn use_opaque(view s: dep__Secret) -> i64 {
            let i: i64 = 0;
            while i < 1
                inv s.hidden >= 0
                dec 1 - i
            {
                i = i + 1;
            }
            ret i;
        }
    "#;
    let mut app = Parser::new(tokenize(cross_crate_while).unwrap())
        .parse_program()
        .unwrap();
    for s in &mut app.structs {
        s.crate_name = "dep".to_string();
    }
    for f in &mut app.functions {
        f.crate_name = "app".to_string();
    }
    let mut cache = ProofCache::load(
        &std::env::temp_dir()
            .join("word_m2b_while_op")
            .to_string_lossy(),
    );
    let rep = Verifier::new(&app).verify_program(&mut cache, false);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E_OPAQUE_FIELD_IN_CONTRACT"),
        "expected E_OPAQUE_FIELD_IN_CONTRACT in while inv, got:\n{:#?}",
        rep.diagnostics
    );
}

#[test]
fn m2b_audit_mono_iface_args_target_specialization_and_impl_bounds() {
    let bad_iface_arg = r#"
        pub iface Conv<U> {
            fn convert(view self) -> U;
        }
        struct BoxA { x: i64 }
        impl Conv<i64> for BoxA {
            fn convert(view self) -> i64 { ret self.x; }
        }
        fn want_u8<T: Conv<u8>>(view t: T) -> u8 { ret t.convert(); }
        fn main() -> i64 {
            let a = BoxA { x: 1 };
            let b: u8 = want_u8(a);
            ret 0;
        }
    "#;
    let p1 = Parser::new(tokenize(bad_iface_arg).unwrap())
        .parse_program()
        .unwrap();
    let e1 = word_mono::monomorphize_program(&p1).unwrap_err();
    assert!(
        e1.contains("E_IFACE_NOT_IMPLEMENTED"),
        "expected E_IFACE_NOT_IMPLEMENTED, got: {e1}"
    );

    let bad_target_spec = r#"
        pub iface Get {
            fn get(view self) -> i64;
        }
        struct Pair<T> { v: T }
        impl Get for Pair<i64> {
            fn get(view self) -> i64 { ret self.v; }
        }
        fn read_g<T: Get>(view x: T) -> i64 { ret x.get(); }
        fn main() -> i64 {
            let p = Pair<u8> { v: 1 };
            ret read_g(p);
        }
    "#;
    let p2 = Parser::new(tokenize(bad_target_spec).unwrap())
        .parse_program()
        .unwrap();
    let e2 = word_mono::monomorphize_program(&p2).unwrap_err();
    assert!(
        e2.contains("E_IFACE_NOT_IMPLEMENTED"),
        "expected E_IFACE_NOT_IMPLEMENTED, got: {e2}"
    );

    let bad_cond_bound = r#"
        pub iface Ord {
            fn cmp(view self, view o: Self) -> i64;
        }
        pub iface Tag {
            fn tag(view self) -> i64;
        }
        struct Wrap<T> { inner: T }
        struct NoOrd { x: i64 }
        impl<T: Ord> Tag for Wrap<T> {
            fn tag(view self) -> i64 { ret 1; }
        }
        fn use_tag<T: Tag>(view x: T) -> i64 { ret x.tag(); }
        fn main() -> i64 {
            let w = Wrap<NoOrd> { inner: NoOrd { x: 1 } };
            ret use_tag(w);
        }
    "#;
    let p3 = Parser::new(tokenize(bad_cond_bound).unwrap())
        .parse_program()
        .unwrap();
    let e3 = word_mono::monomorphize_program(&p3).unwrap_err();
    assert!(
        e3.contains("E_IFACE_NOT_IMPLEMENTED"),
        "expected E_IFACE_NOT_IMPLEMENTED, got: {e3}"
    );
}

#[test]
fn m2b_reaudit_duplicate_fns_mangling_liskov_copy_eval_order_and_bool_match() {
    assert_rejects(
        r#"
        fn dup() -> i64 { ret 1; }
        fn dup() -> i64 { ret 2; }
        "#,
        "E_DUPLICATE_FN",
    );

    let bad_mangle_ident =
        Parser::new(tokenize("fn i64__i_G__m_g(view s: i64) -> i64 { ret 2; }").unwrap())
            .parse_program();
    assert!(
        bad_mangle_ident.is_err(),
        "user fn must not use __i_/__m_ markers"
    );

    assert_rejects(
        r#"
        struct S { x: i64 }
        pub iface Tag<U> {
            fn tag(view self) -> i64 ens ret > 0;
        }
        impl Tag<i64> for S {
            fn tag(view self) -> i64 ens ret == 1 { ret 1; }
        }
        impl Tag<bool> for S {
            fn tag(view self) -> i64 { ret -999; }
        }
        "#,
        "E_IFACE_LISKOV_ENS",
    );

    assert_ok(
        r#"
        struct S { x: i64 }
        pub iface Tag<U> {
            fn tag(view self) -> i64 ens ret > 0;
        }
        impl Tag<i64> for S {
            fn tag(view self) -> i64 ens ret == 1 { ret 1; }
        }
        impl Tag<bool> for S {
            fn tag(view self) -> i64 ens ret == 2 { ret 2; }
        }
        fn run_both<A: Tag<i64>, B: Tag<bool>>(view a: A, view b: B) -> i64
            ens ret >= 2
        {
            ret a.tag() + b.tag();
        }
        fn main() -> i64 {
            let s = S { x: 0 };
            ret run_both(s, s);
        }
        "#,
    );

    assert_rejects(
        r#"
        struct Boxed { x: i64 }
        pub iface Preserve {
            fn touch(view self, inout b: Boxed) -> i64
                ens b.x == old(b.x);
        }
        impl Preserve for i64 {
            fn touch(view self, inout b: Boxed) -> i64 {
                b.x = 0;
                ret 0;
            }
        }
        "#,
        "E_IFACE_LISKOV_ENS",
    );

    assert_rejects(
        r#"
        pub iface Wide {
            fn check(view self, x: i64) -> i64;
        }
        impl Wide for i64 {
            fn check(view self, x: u8) -> f64
                req x >= 0 && x <= 255
            {
                ret 0.0;
            }
        }
        "#,
        "E_IFACE_SIG_MISMATCH",
    );

    let non_copy_generic = r#"
        struct Owned<T> { val: T }
        drop Owned<T>(x) {}
        fn require_copy<U: Copy>(view x: U) -> i64 { ret 0; }
        fn main() -> i64 {
            let o = Owned<i64> { val: 1 };
            ret require_copy(o);
        }
    "#;
    let p_nc = Parser::new(tokenize(non_copy_generic).unwrap())
        .parse_program()
        .unwrap();
    let e_nc = word_mono::monomorphize_program(&p_nc).unwrap_err();
    assert!(
        e_nc.contains("E_IFACE_NOT_IMPLEMENTED"),
        "Owned<i64> must fail Copy bound: {e_nc}"
    );

    let repeat_diags = verify_modular_src(
        r#"
        pub fn dup<T>(own x: T) -> i64 {
            let a: [T; 2] = [x; 2];
            ret 0;
        }
        "#,
    );
    assert!(
        repeat_diags.iter().any(|d| d.code == "E_USE_AFTER_MOVE"),
        "expected E_USE_AFTER_MOVE for [x; 2] on non-Copy T, got:\n{:#?}",
        repeat_diags
    );

    let slice_get_diags = verify_modular_src(
        r#"
        pub fn steal<T>(view s: Slice<T>) -> i64
            req s.len > 0
        {
            let a = slice.get(s, 0);
            ret 0;
        }
        "#,
    );
    assert!(
        slice_get_diags.iter().any(|d| d.code == "E_PARTIAL_MOVE"),
        "expected E_PARTIAL_MOVE for slice.get on non-Copy T, got:\n{:#?}",
        slice_get_diags
    );

    assert_rejects(
        r#"
        fn id(v: i64) -> i64 ens ret == v { ret v; }
        opaque struct Loop { x: i64 }
        model m: i64 = id(m)
        fn boom(view l: Loop) -> i64 req l.m == 0 { ret 0; }
        "#,
        "E_CONTRACT_UNDECIDABLE",
    );

    assert_ok(
        r#"
        pub iface Ord {
            fn cmp(view self, view o: Self) -> i64 ens ret >= -1 && ret <= 1;
        }
        impl Ord for i64 {
            fn cmp(view self, view o: i64) -> i64 ens ret >= -1 && ret <= 1 {
                if self < o { ret -1; }
                if self > o { ret 1; }
                ret 0;
            }
        }
        fn f<T: Copy + Ord>(a: T, b: T) -> i64 ens ret >= -1 && ret <= 1 {
            let c = a;
            ret c.cmp(b);
        }
        fn main() -> i64 { ret f(1, 2); }
        "#,
    );

    assert_ok(
        r#"
        struct C { v: i64 }
        fn bump(inout c: C) -> i64
            req c.v >= 0 && c.v < 100
            ens c.v == old(c.v) + 1 && ret == c.v
        {
            c.v = c.v + 1;
            ret c.v;
        }
        fn ltr() -> i64
            ens ret == 2
        {
            let c = C { v: 0 };
            let r = bump(c) + (if true { c.v } else { 0 });
            ret r;
        }
        fn bool_match(b: bool) -> i64
            ens ret >= 1 && ret <= 2
        {
            let y: i64 = match b {
                true => 1,
                false => 2,
            };
            ret y;
        }
        "#,
    );

    let unknown_bound = verify_modular_src(
        r#"
        pub fn bad_bound<T: Nope>(view x: T) -> i64 { ret 0; }
        "#,
    );
    assert!(
        unknown_bound.iter().any(|d| d.code == "E_IFACE_UNKNOWN"),
        "expected E_IFACE_UNKNOWN, got:\n{:#?}",
        unknown_bound
    );

    assert_ok(
        r#"
        struct C { v: i64 }
        struct D { c: C }
        impl C {
            fn add(inout self, n: i64) -> i64
                req self.v >= 0 && self.v < 100 && n >= 0 && n < 100
                ens self.v == old(self.v) + n && ret == self.v
            {
                self.v = self.v + n;
                ret self.v;
            }
        }
        fn set(inout x: i64, n: i64) -> i64
            ens x == n && ret == 0
        {
            x = n;
            ret 0;
        }
        fn bump(inout x: i64) -> i64
            req x >= 0 && x < 100
            ens x == old(x) + 1 && ret == x
        {
            x = x + 1;
            ret x;
        }
        fn sub(a: i64, b: i64) -> i64
            req a >= 0 && a < 100 && b >= 0 && b < 100
            ens ret == a - b
        {
            ret a - b;
        }
        fn inout_place_preserved() -> i64
            ens ret == 12
        {
            let c = C { v: 1 };
            let r = set(c.v, if true { 5 } else { 0 });
            let d = D { c: C { v: 2 } };
            let r2 = d.c.add(if true { 5 } else { 0 });
            ret c.v + d.c.v;
        }
        fn ltr_bare_var() -> i64
            ens ret == 1
        {
            let x: i64 = 0;
            ret x + (if true { bump(x) } else { 0 });
        }
        fn ltr_call_scalar_var() -> i64
            ens ret == -1
        {
            let y: i64 = 0;
            ret sub(y, if true { bump(y) } else { 0 });
        }
        "#,
    );

    assert_rejects(
        r#"
        struct B<A> { v: A }
        pub iface C { fn c(view self) -> i64 ens ret >= 0; }
        impl<A> C for B<A> { fn c(view self) -> i64 ens ret == 1 { ret 1; } }
        impl C for B<bool> { fn c(view self) -> i64 ens ret == 2 { ret 2; } }
        "#,
        "E_IFACE_DUPLICATE_IMPL",
    );

    let struct_bound_err =
        Parser::new(tokenize("struct Bad<T: Ord> { v: T }").unwrap()).parse_program();
    assert!(
        struct_bound_err.is_err(),
        "struct type bounds must fail at parse time"
    );

    assert_ok(
        r#"
        struct A_B { x: i64 }
        struct A { x: i64 }
        struct B_C { x: i64 }
        struct C { x: i64 }
        struct P<X, Y> { x: X, y: Y }
        pub iface I { fn f(view self) -> i64 ens ret >= 0; }
        impl I for P<A_B, C> { fn f(view self) -> i64 ens ret == 1 { ret 1; } }
        impl I for P<A, B_C> { fn f(view self) -> i64 ens ret == 2 { ret 2; } }
        "#,
    );

    let generic_mut_liskov = verify_modular_src(
        r#"
        struct Box<T> { count: i64, val: T }
        pub iface Mut<T> {
            fn mutate(view self, inout b: Box<T>) -> i64
                req b.count == 5
                ens b.count == 5;
        }
        struct S { x: i64 }
        impl<T> Mut<T> for S {
            fn mutate(view self, inout b: Box<T>) -> i64
                req b.count == 5
            {
                b.count = 0;
                ret 0;
            }
        }
        "#,
    );
    assert!(
        generic_mut_liskov
            .iter()
            .any(|d| d.code == "E_IFACE_LISKOV_ENS"),
        "generic impl<T> inout Box<T> must havoc fields: {:#?}",
        generic_mut_liskov
    );

    let dup_generic_impl = verify_modular_src(
        r#"
        struct Box<T> { val: T }
        pub iface Show { fn show(view self) -> i64 ens ret > 0; }
        impl<T> Show for Box<T> {
            fn show(view self) -> i64 ens ret > 0 { ret 1; }
            fn show(view self) -> i64 { ret -999; }
        }
        fn main() -> i64 { let b = Box<i64> { val: 1 }; ret b.show(); }
        "#,
    );
    assert!(
        dup_generic_impl.iter().any(|d| d.code == "E_DUPLICATE_FN"),
        "duplicate method in generic impl<T> must emit E_DUPLICATE_FN pre-mono: {:#?}",
        dup_generic_impl
    );

    let colliding_tp_own = verify_modular_src(
        r#"
        pub iface Consumer<T> { fn eat(view self, item: T) -> i64; }
        pub fn dup<T: Copy, U: Consumer<U>>(view c: U, view s: Slice<U>) -> i64
            req s.len >= 1
        {
            let a = c.eat(s[0]);
            let b = c.eat(s[0]);
            ret a + b;
        }
        "#,
    );
    assert!(
        colliding_tp_own.iter().any(|d| d.code == "E_PARTIAL_MOVE"),
        "iface type param name T must not inherit caller Copy bound: {:#?}",
        colliding_tp_own
    );

    assert_ok(
        r#"
        struct Box<T> { val: T }
        impl Box<i64> { fn tag(view self) -> i64 ens ret == 1 { ret 1; } }
        impl Box<bool> { fn tag(view self) -> i64 ens ret == 2 { ret 2; } }
        fn main() -> i64 ens ret == 3 {
            let a = Box<i64> { val: 42 };
            let b = Box<bool> { val: true };
            ret a.tag() + b.tag();
        }
        "#,
    );

    let bad_extern = Parser::new(tokenize("extern \"C\" fn Foo__i_Bar__m_baz() -> i64;").unwrap())
        .parse_program();
    assert!(
        bad_extern.is_err(),
        "extern C fn must not use reserved mangling markers"
    );

    let bad_a_marker =
        Parser::new(tokenize("struct Box__a_3ti64 { x: i64 }").unwrap()).parse_program();
    assert!(
        bad_a_marker.is_err(),
        "struct must not use __a_ reserved marker"
    );

    assert_ok(
        r#"
        struct S { v: i64 }
        impl S {
            fn bump(inout x: i64, y: i64) -> i64
                req x >= 0 && x < 100 && y >= 0 && y < 100
                ens x == old(x) + y && ret == x
            {
                x = x + y;
                ret x;
            }
        }
        fn bump(x: i64, y: i64) -> i64
            req x >= 0 && x < 100 && y >= 0 && y < 100
            ens ret == x + y
        {
            ret x + y;
        }
        struct A { x: i64 }
        struct B { x: i64 }
        impl A {
            fn inc(view self, y: i64, z: i64) -> i64
                req y >= 0 && y < 100 && z >= 0 && z < 100
                ens ret == y + z
            {
                ret y + z;
            }
        }
        fn inc(view b: B, inout y: i64, z: i64) -> i64
            req y >= 0 && y < 100 && z >= 0 && z < 100
            ens y == old(y) + z && ret == y
        {
            y = y + z;
            ret y;
        }
        fn test_place_collision_cases() -> i64
            ens ret == 30
        {
            let x: i64 = 10;
            let r1 = S::bump(x, if true { 5 } else { 0 });
            let b = B { x: 0 };
            let y: i64 = 10;
            let r2 = b.inc(y, if true { 5 } else { 0 });
            ret x + y;
        }
        fn test_hygienic_temps() -> i64
            ens ret == 40
        {
            let eval_0: i64 = 40;
            let x: i64 = 1;
            let y = x + (if true { 1 } else { 0 });
            ret eval_0;
        }
        "#,
    );

    let reserved =
        tokenize("fn f() -> i64 { let __eval_0: i64 = 40; ret __eval_0; }").expect("tokenize");
    let err = Parser::new(reserved)
        .parse_program()
        .expect_err("reserved name");
    assert!(err.to_string().contains("E_RESERVED_IDENT"), "{err}");

    let nested_generic_liskov = verify_modular_src(
        r#"
        struct Inner<T> { count: i64, val: T }
        struct Outer<T> { inner: Inner<T> }
        pub iface Mut<T> {
            fn mutate(view self, inout o: Outer<T>) -> i64
                req o.inner.count == 5
                ens o.inner.count == 5;
        }
        struct S { x: i64 }
        impl<T> Mut<T> for S {
            fn mutate(view self, inout o: Outer<T>) -> i64
                req o.inner.count == 5
            {
                o.inner.count = 0;
                ret 0;
            }
        }
        "#,
    );
    assert!(
        nested_generic_liskov
            .iter()
            .any(|d| d.code == "E_IFACE_LISKOV_ENS"),
        "nested generic Outer<T>.inner.count must be havoced in Liskov: {:#?}",
        nested_generic_liskov
    );

    let producer_ret_own = verify_modular_src(
        r#"
        pub iface Producer<T> { fn make(view self) -> T; }
        pub fn dupe<T: Copy, U: Producer<U>>(view p: U) -> i64 {
            let x = p.make();
            let a = x;
            let b = x;
            ret 0;
        }
        "#,
    );
    assert!(
        producer_ret_own
            .iter()
            .any(|d| d.code == "E_USE_AFTER_MOVE"),
        "Producer<U>::make() return type must substitute T->U: {:#?}",
        producer_ret_own
    );

    let ambig_src = r#"
        struct S { x: i64 }
        pub iface G<T> { fn g(view self, a: T) -> i64 ens ret >= 0; }
        impl G<i64> for S { fn g(view self, a: i64) -> i64 ens ret == 1 { ret 1; } }
        impl G<i32> for S { fn g(view self, a: i32) -> i64 ens ret == 2 { ret 2; } }
        fn main() -> i64 { let s = S { x: 1 }; ret s.g(3); }
    "#;
    let mut p_ambig = Parser::new(tokenize(ambig_src).unwrap())
        .parse_program_raw()
        .unwrap();
    let ambig_err = word_surface::resolve_surface(&mut p_ambig).unwrap_err();
    assert!(
        ambig_err.contains("ambiguous method"),
        "expected ambiguous method error, got: {ambig_err}"
    );

    assert_rejects(
        r#"
        const N: i64 = 4;
        pub iface Tag { fn tag(view self) -> i64 ens ret >= 0; }
        impl Tag for [i64; 4] { fn tag(view self) -> i64 ens ret == 1 { ret 1; } }
        impl Tag for [i64; N] { fn tag(view self) -> i64 ens ret == 2 { ret 2; } }
        "#,
        "E_IFACE_DUPLICATE_IMPL",
    );
}

#[test]
fn test_m2b_gate_v4_regressions() {
    assert_rejects(
        r#"
        struct D0 { x: i64 }
        struct D1 { d: D0 }
        struct D2 { d: D1 }
        struct D3 { d: D2 }
        struct D4 { d: D3 }
        struct D5 { d: D4 }
        struct D6 { d: D5 }
        struct D7 { d: D6 }
        struct D8 { d: D7 }
        struct D9 { d: D8 }
        struct D10 { d: D9 }
        struct D11 { d: D10 }
        struct D12 { d: D11 }
        struct D13 { d: D12 }
        struct D14 { d: D13 }
        struct D15 { d: D14 }
        struct D16 { d: D15 }
        struct D17 { d: D16 }
        fn clobber(inout b: D17) -> i64 { b.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.x = 0; ret 0; }
        fn use_it(inout b: D17) -> i64
            req b.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.x == 5
            ens ret == 5
        {
            let _ = clobber(b);
            ret b.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.x;
        }
        "#,
        "E_POSTCOND_FAIL",
    );

    assert_rejects(
        r#"
        struct D0 { x: i64 }
        struct D1 { d: D0 }
        struct D2 { d: D1 }
        struct D3 { d: D2 }
        struct D4 { d: D3 }
        struct D5 { d: D4 }
        struct D6 { d: D5 }
        struct D7 { d: D6 }
        struct D8 { d: D7 }
        struct D9 { d: D8 }
        struct D10 { d: D9 }
        struct D11 { d: D10 }
        struct D12 { d: D11 }
        struct D13 { d: D12 }
        struct D14 { d: D13 }
        struct D15 { d: D14 }
        struct D16 { d: D15 }
        struct D17 { d: D16 }
        struct S { q: i64 }
        pub iface M {
            fn m(view self, inout b: D17) -> i64
                req b.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.x == 5
                ens b.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.x == 5;
        }
        impl M for S {
            fn m(view self, inout b: D17) -> i64
                req b.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.x == 5
            {
                b.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.d.x = 0;
                ret 0;
            }
        }
        "#,
        "E_IFACE_LISKOV_ENS",
    );

    let loop_iface_mut = verify_modular_src(
        r#"
        pub iface Mut { fn mutate(view self, inout x: i64) -> i64; }
        pub fn bad_loop<U: Mut>(view u: U) -> i64 ens ret == 5 {
            let x: i64 = 5;
            let i: i64 = 0;
            while i < 1
                inv i >= 0 && i <= 1
                dec 1 - i
            {
                let _ = u.mutate(x);
                i = i + 1;
            }
            ret x;
        }
        "#,
    );
    assert!(
        loop_iface_mut.iter().any(|d| d.code == "E_POSTCOND_FAIL"),
        "while loop must havoc __iface:: inout args: {:#?}",
        loop_iface_mut
    );

    let concrete_generic_havoc = verify_modular_src(
        r#"
        struct Inner<T> { count: i64, val: T }
        struct Concrete { inner: Inner<i64> }
        pub iface MutC {
            fn mutate(view self, inout c: Concrete) -> i64 req c.inner.count == 5;
        }
        pub fn bad<U: MutC>(view u: U, inout c: Concrete) -> i64
            req c.inner.count == 5
            ens c.inner.count == 5
        {
            let _ = u.mutate(c);
            ret 0;
        }
        "#,
    );
    assert!(
        concrete_generic_havoc
            .iter()
            .any(|d| d.code == "E_POSTCOND_FAIL"),
        "Concrete.inner<i64>.count must be havoced across call: {:#?}",
        concrete_generic_havoc
    );

    let generic_inv_break = verify_modular_src(
        r#"
        pub opaque struct PosBox<T> { count: i64, val: T }
        inv count >= 0
        struct Concrete { inner: PosBox<i64> }
        pub fn break_inv<U>(view u: U, inout c: Concrete) -> i64 {
            c.inner.count = -1;
            ret 0;
        }
        "#,
    );
    assert!(
        generic_inv_break.iter().any(|d| d.code == "E_TYPE_INV"),
        "mutating PosBox<i64>.count inside Concrete must trigger E_TYPE_INV: {:#?}",
        generic_inv_break
    );

    let steal_field = verify_modular_src(
        r#"
        struct Wrap<T> { val: T }
        pub iface Maker<T> { fn make(view self) -> Wrap<T>; }
        pub fn steal<U: Maker<U>>(view m: U) -> i64 {
            let w = m.make();
            let a = w.val;
            let b = w.val;
            ret 0;
        }
        "#,
    );
    assert!(
        steal_field.iter().any(|d| d.code == "E_USE_AFTER_MOVE"),
        "second move from Wrap<U>.val must fail: {:#?}",
        steal_field
    );

    let dupe_opt = verify_modular_src(
        r#"
        enum Opt<T> { Some(T), None }
        pub iface OptMaker<T> { fn get(view self) -> Opt<T>; }
        pub fn dupe_opt<U: OptMaker<U>>(view m: U) -> i64 {
            let o = m.get();
            match o {
                Opt::Some(x) => {
                    let a = x;
                    let b = x;
                    ret 0;
                }
                _ => { ret 0; }
            }
        }
        "#,
    );
    assert!(
        dupe_opt.iter().any(|d| d.code == "E_USE_AFTER_MOVE"),
        "Opt<U> match payload use-after-move must fail: {:#?}",
        dupe_opt
    );

    assert_ok(
        r#"
        struct P { x: i64 }
        fn take(a: P, b: i64) -> i64 ens a.x == old(a.x) && ret == a.x { ret a.x; }
        fn take_view(view a: P, b: i64) -> i64 ens ret == a.x { ret a.x; }
        fn bump(inout x: i64) -> i64
            req x >= 0 && x < 100
            ens x == old(x) + 1 && ret == x
        { x = x + 1; ret x; }
        fn first<T: Copy>(a: T, b: i64) -> T ens ret == a { ret a; }
        fn check_order() -> i64 ens ret == 2 {
            let p = P { x: 1 };
            let r1 = take(p, if true { p.x = 9; 0 } else { 0 });
            let q = P { x: 1 };
            let r1v = take_view(q, if true { q.x = 9; 0 } else { 0 });
            let y: i64 = 0;
            let r2 = first<i64>(y, if true { bump(y) } else { 0 });
            ret r1 + r1v + r2;
        }
        "#,
    );

    assert_ok(
        r#"
        enum Opt { Some(i64), None }
        struct S { x: i64 }
        impl S { fn get(view self) -> i64 ens ret == self.x { ret self.x; } }
        impl i32 { fn tag(view self) -> i64 ens ret == 32 { ret 32; } }
        impl i64 { fn tag(view self) -> i64 ens ret == 64 { ret 64; } }
        struct Wrap<T> { v: T }
        struct Bx<T> { v: T }
        impl Bx<i64> {
            fn mk(x: i64) -> Bx<i64> ens ret.v == x { ret Bx<i64> { v: x }; }
        }
        impl<T> Bx<Wrap<T>> {
            fn wtag(view self) -> i64 ens ret == 7 { ret 7; }
        }
        struct Pr<A, B> { a: A, b: B }
        impl<T> Pr<i64, T> {
            fn conv<U>(view self, u: U) -> U ens ret == u { ret u; }
        }
        struct RevPr<A, B> { a: A, b: B }
        impl<X, Y> RevPr<Y, X> {
            fn rconv<Z>(view self, z: Z) -> Z ens ret == z { ret z; }
        }
        fn early_ret_ctx(cond: bool) -> Opt {
            let x: i64 = if cond { ret .None; } else { 42 };
            ret .Some(x);
        }
        fn infer_cases(c: bool, x: i32) -> i64
            req x >= 0 && x < 100
            ens ret == 32 + 2 + 2 + 7 + 3 + 5 + 4
        {
            let a = (1 + x).tag();
            let s1 = if c { let t = S { x: 2 }; t } else { S { x: 2 } };
            let s2 = if c { ret 55; } else { S { x: 2 } };
            let bw = Bx<Wrap<i64>> { v: Wrap<i64> { v: 0 } };
            let bx = Bx::<i64>::mk(3);
            let pr = Pr<i64, i32> { a: 1, b: 2 };
            let cv = pr.conv::<i64>(5);
            let rp = RevPr<i32, i64> { a: 1, b: 2 };
            let rv = rp.rconv::<i64>(4);
            ret a + s1.get() + s2.get() + bw.wtag() + bx.v + cv + rv;
        }
        "#,
    );

    let bad_g =
        Parser::new(tokenize("struct Box__g_3ti64 { x: i64 }").unwrap()).parse_program_raw();
    assert!(bad_g.is_err(), "reserved __g_ identifier must be rejected");
}

#[test]
fn test_m2b_gate_v5_regressions() {
    let swap_q = verify_modular_src(
        r#"
        struct Bx<T> { v: T, n: i64 }
        struct C { q: Bx<i64> }
        pub fn swap_q<U>(view u: U, inout c: C, d: C) -> i64
            req c.q.n == 1 && d.q.n == 2
            ens c.q.n == 1
        {
            c.q = d.q;
            ret 0;
        }
        "#,
    );
    assert!(
        swap_q.iter().any(|d| d.code == "E_POSTCOND_FAIL"),
        "FieldAssign on generic struct field must refresh subfields: {:#?}",
        swap_q
    );

    let inv_wrap = verify_modular_src(
        r#"
        struct Bx<T> { val: i64, tag: T }
        struct Raw { b: Bx<i64> }
        pub opaque struct PosWrap { b: Bx<i64> }
        inv b.val >= 0
        pub fn break_wrap_inv<U>(w: PosWrap, r: Raw, view _u: U) -> i64
            req r.b.val == -1
        {
            w.b = r.b;
            ret 0;
        }
        "#,
    );
    assert!(
        inv_wrap.iter().any(|d| d.code == "E_TYPE_INV"),
        "assigning invalid generic field into opaque struct must trigger E_TYPE_INV: {:#?}",
        inv_wrap
    );

    let rebind_div = verify_modular_src(
        r#"
        struct Bx<T> { v: T, n: i64 }
        pub iface MkB { fn mk(view self) -> Bx<i64>; }
        pub fn dv<U: MkB>(view u: U) -> i64 {
            let b = u.mk();
            if b.n != 3 { ret 0; } else {}
            b = u.mk();
            ret 10 / b.n;
        }
        "#,
    );
    assert_eq!(
        rebind_div.iter().map(|d| d.code).collect::<Vec<_>>(),
        vec!["E_DIV_BY_ZERO"],
        "reassigning generic struct local must havoc subfields: {:#?}",
        rebind_div
    );

    let poly_rec = verify_modular_src(
        r#"
        struct Node<T> { v: T, a: Deep<T> }
        struct Deep<T> { x: Node<Node<T>> }
        struct C { n: Node<i64> }
        pub fn g<U>(view u: U, c: C) -> i64 { ret 0; }
        "#,
    );
    assert!(
        poly_rec.iter().any(|d| d.code == "E_RECURSIVE_TYPE"),
        "polymorphic recursive struct must return E_RECURSIVE_TYPE cleanly: {:#?}",
        poly_rec
    );

    let ok_field_assign = verify_modular_src(
        r#"
        struct Bx<T> { v: T, n: i64 }
        struct C { q: Bx<i64> }
        pub fn ok<U>(view u: U, inout c: C) -> i64 ens c.q.n == 5 {
            c.q.n = 5;
            ret 0;
        }
        "#,
    );
    assert!(
        ok_field_assign.is_empty(),
        "valid generic nested FieldAssign must verify cleanly: {:#?}",
        ok_field_assign
    );

    let ok_generic_match = verify_modular_src(
        r#"
        enum Opt<T> { Some(T), None }
        pub iface G { fn get(view self) -> Opt<i64>; }
        pub fn g<U: G>(view u: U) -> i64 {
            match u.get() {
                Opt::Some(x) => { ret x; }
                _ => { ret 0; }
            }
        }
        "#,
    );
    assert!(
        ok_generic_match.is_empty(),
        "valid match on iface-returned Opt<i64> must verify cleanly: {:#?}",
        ok_generic_match
    );

    let arr_dup = verify_modular_src(
        r#"
        enum Opt<T> { Some(T), None }
        pub iface ArrMaker<T> { fn get(view self) -> [Opt<T>; 2]; }
        pub fn dup_noncopy<U: ArrMaker<U>>(view m: U) -> i64 {
            let arr = m.get();
            match arr[0] {
                Opt::Some(a) => {
                    match arr[0] {
                        Opt::Some(b) => { ret 0; }
                        _ => { ret 0; }
                    }
                }
                _ => { ret 0; }
            }
        }
        "#,
    );
    assert!(
        arr_dup.iter().any(|d| d.code == "E_PARTIAL_MOVE"),
        "matching non-Copy indexed Opt<U> must fail with E_PARTIAL_MOVE: {:#?}",
        arr_dup
    );

    let bad_view = verify_modular_src(
        r#"
        pub iface Mut { fn bump(self) -> i64; }
        pub fn bad_view<T: Copy + Mut>(view x: T) -> i64 { ret x.bump(); }
        "#,
    );
    assert!(
        bad_view.iter().any(|d| d.code == "E_VIEW_MUTATE"),
        "non-view iface method on view T: Copy must fail with E_VIEW_MUTATE: {:#?}",
        bad_view
    );

    let bad_alias = verify_modular_src(
        r#"
        pub iface Mut2 { fn touch(self, view other: Self) -> i64; }
        pub fn bad_alias<T: Copy + Mut2>(x: T) -> i64 { ret x.touch(x); }
        "#,
    );
    assert!(
        bad_alias.iter().any(|d| d.code == "E_ALIAS_CONFLICT"),
        "mutable aliasing on T: Copy + Mut2 must fail with E_ALIAS_CONFLICT: {:#?}",
        bad_alias
    );

    let bad_havoc = verify_modular_src(
        r#"
        pub iface Mut { fn bump(self) -> i64; }
        pub fn bad_havoc<T: Copy + Mut>(x: T, y: T) -> T
            req x == y
            ens ret == y
        {
            let _ = x.bump();
            ret x;
        }
        "#,
    );
    assert!(
        bad_havoc.iter().any(|d| d.code == "E_POSTCOND_FAIL"),
        "non-view iface method on T: Copy must havoc x: {:#?}",
        bad_havoc
    );

    assert_ok(
        r#"
        struct P { x: i64, s: Slice<u8> }
        fn pv(view p: P, k: i64) -> i64 ens ret == p.x { ret p.x; }
        fn slice_view_order() -> i64 ens ret == 1 {
            let p = P { x: 1, s: "ab" };
            ret pv(p, if true { p.x = 9; 0 } else { 0 });
        }
        "#,
    );

    let run_mut_src = r#"
        opaque struct Counter { n: i64 }
        inv n >= 0 && n < 100
        iface Bump {
            fn bump(self, delta: i64) -> i64
                req delta >= 0 && delta < 10
                ens ret >= 0;
        }
        impl Bump for Counter {
            fn bump(self, delta: i64) -> i64
                req delta >= 0 && delta < 10
                ens ret >= 0
            {
                if self.n < 90 {
                    self.n = self.n + delta;
                }
                ret self.n;
            }
        }
        fn run<T: Bump>(c: T, flag: bool) -> i64 {
            ret c.bump(if flag { 1 } else { 2 });
        }
        fn main_check() -> i64 {
            let c = Counter { n: 10 };
            ret run<Counter>(c, true);
        }
    "#;
    assert_ok(run_mut_src);
    let parsed_run = Parser::new(tokenize(run_mut_src).unwrap())
        .parse_program()
        .unwrap();
    let run_fn = parsed_run
        .functions
        .iter()
        .find(|f| f.name == "run")
        .unwrap();
    let has_eval_hoist = run_fn.body.iter().any(|s| {
        matches!(&s.kind, word_ast::ast::StmtKind::Let { name, .. } if name.starts_with("__eval_"))
    });
    assert!(
        !has_eval_hoist,
        "non-Copy / iface TypeParam arg `c` must not be hoisted by ControlDesugar: {:#?}",
        run_fn.body
    );

    assert_ok(
        r#"
        struct Wrap<T> { v: T }
        struct Pr<A, B> { a: A, b: B }
        impl<A, B> Pr<B, Wrap<A>> {
            fn mk(x: B, y: A) -> i64 ens ret == 5 { ret 5; }
        }
        struct Inner<T> { x: T }
        struct Outer<A> { inner: A }
        impl<T> Outer<Inner<T>> {
            fn zero() -> i64 ens ret == 0 { ret 0; }
        }
        fn check_assoc() -> i64 ens ret == 5 {
            let y: i32 = 3;
            let q = Pr::<i64, Wrap<i32>>::mk(1, y);
            let z = Outer::<Inner<i64>>::zero();
            ret q + z;
        }
        "#,
    );

    assert!(
        Parser::new(tokenize("fn foo__g_3ti64() -> i64 { ret 0; }").unwrap())
            .parse_program_raw()
            .is_err(),
        "fn name with __g_ must be rejected"
    );
    assert!(
        Parser::new(tokenize("fn f() -> i64 { let x__g_1: i64 = 0; ret x__g_1; }").unwrap())
            .parse_program_raw()
            .is_err(),
        "let name with __g_ must be rejected"
    );

    let ambig_bound = r#"
        pub iface A { fn m(view self) -> i64 ens ret == 1; }
        pub iface B { fn m(view self) -> i64 ens ret == 2; }
        pub fn g<U: A + B>(view u: U) -> i64 { ret u.m(); }
    "#;
    let mut p_ab = Parser::new(tokenize(ambig_bound).unwrap())
        .parse_program_raw()
        .unwrap();
    let ab_err = word_surface::resolve_surface(&mut p_ab).unwrap_err();
    assert!(
        ab_err.contains("ambiguous method"),
        "expected ambiguous bound method error, got: {ab_err}"
    );
}

#[test]
fn test_m2b_gate_v6_regressions() {
    assert_rejects(
        r#"
        fn bad() -> i64 eff { mem } {
            let a: [Slice<u8>; 2] = ["abc", "def"];
            let s = a[0];
            if s.len > 0 { s[0] = 65; } else {}
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_rejects(
        r#"
        fn bad(view a: [Slice<u8>; 1]) -> i64 eff { mem } {
            let s = a[0];
            if s.len > 0 { s[0] = 65; } else {}
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_rejects(
        r#"
        fn bad() -> Slice<i64> eff { mem } {
            let a: [i64; 2] = [1, 2];
            let s = slice.from_array(a, 0, 2);
            let b: [Slice<i64>; 1] = [s];
            ret b[0];
        }
        "#,
        "E_STACK_ESCAPE",
    );

    assert_rejects(
        r#"
        fn bad() -> [Slice<i64>; 1] eff { mem } {
            let a: [i64; 2] = [1, 2];
            let s = slice.from_array(a, 0, 2);
            ret [s];
        }
        "#,
        "E_STACK_ESCAPE",
    );

    let assert_mod_rejects = |src: &str, code: &str| {
        let diags = verify_modular_src(src);
        assert!(
            diags.iter().any(|d| d.code == code),
            "expected modular {}, got:\n{:#?}\nsource:\n{}",
            code,
            diags,
            src
        );
    };
    let assert_mod_ok = |src: &str| {
        let diags = verify_modular_src(src);
        assert!(
            diags.is_empty(),
            "expected modular OK, got:\n{:#?}\nsource:\n{}",
            diags,
            src
        );
    };

    assert_mod_rejects(
        r#"
        enum Opt<T> { None, Some(T) }
        struct Q { w: Opt<Slice<i64>> }
        fn bad<T>(view q: Q, x: T) -> i64 eff { mem } {
            let o = q.w;
            match o {
                Opt::Some(s) => {
                    if s.len > 0 { s[0] = 1; } else {}
                }
                Opt::None => {}
            }
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_mod_rejects(
        r#"
        enum Opt<T> { None, Some(T) }
        struct Q { w: Opt<Slice<i64>> }
        fn bad<T>(view q: Q, x: T) -> i64 eff { mem } {
            let r = q;
            match r.w {
                Opt::Some(s) => {
                    if s.len > 0 { s[0] = 1; } else {}
                }
                Opt::None => {}
            }
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_mod_rejects(
        r#"
        enum Opt<T> { None, Some(T) }
        struct Q { w: Opt<Slice<i64>> }
        iface MutOpt {
            fn take(view self, o: Opt<Slice<i64>>) -> i64 eff { mem };
        }
        fn bad<U: MutOpt>(view u: U, view q: Q) -> i64 eff { mem } {
            let o = q.w;
            ret u.take(o);
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_mod_rejects(
        r#"
        enum Opt<T> { None, Some(T) }
        iface MkOpt {
            fn sl(view self, view s: Slice<i64>) -> Opt<Slice<i64>> eff { mem };
        }
        fn bad<U: MkOpt>(view u: U, view s: Slice<i64>) -> i64 eff { mem } {
            match u.sl(s) {
                Opt::Some(t) => {
                    if t.len > 0 { t[0] = 1; } else {}
                }
                Opt::None => {}
            }
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_mod_rejects(
        r#"
        struct Q { s: Slice<i64> }
        iface IdQ {
            fn id(view self, view q: Q) -> Q eff { mem };
        }
        fn bad<U: IdQ>(view u: U, view q: Q) -> i64 eff { mem } {
            let p = u.id(q);
            let s = p.s;
            if s.len > 0 { s[0] = 1; } else {}
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_rejects(
        r#"
        opaque struct Pos<T> { n: T }
        inv n > 0
        struct Pos__i64 { n: i64 }
        iface G { fn get(view self) -> Pos<i64>; }
        impl G for i64 {
            fn get(view self) -> Pos__i64 { ret Pos__i64 { n: 0 }; }
        }
        "#,
        "E_IFACE_SIG_MISMATCH",
    );

    assert_ok(
        r#"
        struct Wrap<T> { v: T }
        iface W {
            fn s(view self, view x: Slice<u8>) -> Wrap<Slice<u8>>;
            fn a(view self) -> Wrap<[i64; 3]>;
        }
        impl W for i64 {
            fn s(view self, view x: Slice<u8>) -> Wrap<Slice<u8>> { ret Wrap { v: x }; }
            fn a(view self) -> Wrap<[i64; 3]> { ret Wrap { v: [1, 2, 3] }; }
        }
        fn main() -> i64 {
            let k: i64 = 1;
            let w = k.a();
            ret w.v[0];
        }
        "#,
    );

    assert_mod_ok(
        r#"
        struct Bx<T> { n: T }
        iface Mk { fn mk(view self) -> Bx<i64>; }
        fn f<T: Mk>(view x: T) -> i64 {
            ret x.mk().n;
        }
        "#,
    );

    assert_rejects(
        r#"
        resource Tok[Live, Dead]
        enum Opt<T> { None, Some(T) }
        fn leak(own o: Opt<Tok@Live>) -> i64 {
            match o {
                Opt::Some => { ret 1; }
                Opt::None => { ret 0; }
            }
        }
        "#,
        "E_RESOURCE_LEAK",
    );

    assert_mod_rejects(
        r#"
        resource Tok[Live, Dead]
        enum Opt<T> { None, Some(T) }
        iface MkTok { fn mk(view self) -> Opt<Tok@Live>; }
        fn leak<U: MkTok>(view u: U) -> i64 {
            match u.mk() {
                Opt::Some => { ret 1; }
                Opt::None => { ret 0; }
            }
        }
        "#,
        "E_RESOURCE_LEAK",
    );

    assert_rejects(
        r#"
        struct Boxed { x: i64 }
        iface Keep {
            fn keep(inout self) -> i64 ens self == old(self);
        }
        impl Keep for Boxed {
            fn keep(inout self) -> i64 {
                self.x = self.x + 1;
                ret 0;
            }
        }
        "#,
        "E_IFACE_LISKOV_ENS",
    );

    assert_mod_rejects(
        r#"
        struct Wrap<T> { x: T }
        struct Bad<U> { w: Wrap<Bad<Wrap<U>>> }
        fn main() -> i64 { ret 0; }
        "#,
        "E_RECURSIVE_TYPE",
    );

    assert_ok(
        r#"
        struct Pair<A, B> { a: A, b: B }
        struct Finite { p: Pair<Pair<i64, i64>, i64> }
        fn main() -> i64 { ret 0; }
        "#,
    );

    assert_mod_rejects(
        r#"
        opaque struct Pos<T> { n: T }
        inv n > 0
        extern "C" fn bad_ffi(p: Pos<i64>) -> i64;
        fn main() -> i64 { ret 0; }
        "#,
        "E_TYPE_INV",
    );

    assert_rejects(
        r#"
        struct S { a: i64 }
        fn take_mut<T>(x: T) -> i64 { ret 0; }
        fn caller(view s: S) -> i64 {
            ret take_mut::<S>(s);
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_rejects(
        r#"
        struct NonCopy { id: i64 }
        drop NonCopy(self) eff { mem } { }
        fn bad(own a: NonCopy, own b: NonCopy) -> i64 eff { mem } {
            let arr: [NonCopy; 2] = [a, b];
            let s = slice.from_array(arr, 0, 2);
            let x = slice.get(s, 0);
            ret x.id;
        }
        "#,
        "E_PARTIAL_MOVE",
    );

    for bad_ident_src in [
        "fn f(x__g_1: i64) -> i64 { ret x__g_1; }",
        "enum E { A(i64) } fn f(e: E) -> i64 { match e { E::A(x__g_1) => { ret x__g_1; } } }",
        "type T__g_1 = i64",
        "resource R__g_1[Open]",
    ] {
        assert!(
            Parser::new(tokenize(bad_ident_src).unwrap())
                .parse_program_raw()
                .is_err(),
            "reserved __g_ must be rejected in: {bad_ident_src}"
        );
    }

    let copy_order_src = r#"
        iface A {
            fn add(view self, n: i64) -> i64;
            fn set(self) -> i64;
        }
        fn run<T: Copy + A>(p: T) -> i64 {
            ret p.add(if true { p.set() } else { 3 });
        }
    "#;
    let parsed_copy = Parser::new(tokenize(copy_order_src).unwrap())
        .parse_program()
        .unwrap();
    let run_fn = parsed_copy
        .functions
        .iter()
        .find(|f| f.name == "run")
        .unwrap();
    let has_eval_hoist = run_fn.body.iter().any(|s| {
        matches!(&s.kind, word_ast::ast::StmtKind::Let { name, .. } if name.starts_with("__eval_"))
    });
    assert!(
        has_eval_hoist,
        "Copy + view self TypeParam arg `p` must be hoisted by ControlDesugar: {:#?}",
        run_fn.body
    );
}

#[test]
fn test_gate_v7_verify_taint_and_scalar_index_regressions() {
    let assert_rejected_with = |src: &str, want: &str| {
        let diags = verify_src(src);
        assert!(
            diags.iter().any(|d| d.code == want),
            "expected {want}, got: {:#?}",
            diags
        );
    };
    assert_rejected_with(
        r#"
        fn bad() -> i64 eff { mem } {
            let a: [Slice<u8>; 1] = ["abc"];
            let d = slice.from_array(a, 0, 1);
            let s = slice.get(d, 0);
            s[0] = 65;
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_rejected_with(
        r#"
        fn bad() -> i64 eff { mem } {
            let b: [u8; 4] = [0; 4];
            let s0 = slice.from_array(b, 0, 4);
            let a: [Slice<u8>; 1] = [s0];
            let d = slice.from_array(a, 0, 1);
            d[0] = "abc";
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_rejected_with(
        r#"
        fn bad(d: Slice<Slice<i64>>) -> i64 eff { mem } req d.len >= 1 {
            let local: [i64; 2] = [7, 8];
            let s = slice.from_array(local, 0, 2);
            slice.set(d, 0, s);
            ret 0;
        }
        "#,
        "E_STACK_ESCAPE",
    );

    assert_rejected_with(
        r#"
        fn poison(inout a: [Slice<u8>; 1]) -> i64 {
            a[0] = "abc";
            ret 0;
        }
        fn bad() -> i64 eff { mem } {
            let b: [u8; 4] = [0; 4];
            let s0 = slice.from_array(b, 0, 4);
            let a: [Slice<u8>; 1] = [s0];
            let _ = poison(a);
            let s = a[0];
            if s.len > 0 { s[0] = 65; }
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_rejected_with(
        r#"
        struct Q { s: Slice<u8> }
        fn mk() -> Q {
            let a: [Q; 1] = [Q { s: "abc" }];
            ret a[0];
        }
        fn bad() -> i64 eff { mem } {
            let s = mk().s;
            if s.len > 0 { s[0] = 65; }
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    let scalar_stack_ok = verify_src(
        r#"
        fn ok() -> i64 {
            let a: [i64; 3] = [10, 20, 30];
            let s = slice.from_array(a, 0, 3);
            ret s[0];
        }
        "#,
    );
    assert!(
        scalar_stack_ok.is_empty(),
        "returning scalar element of stack-backed slice must NOT trigger E_STACK_ESCAPE: {:#?}",
        scalar_stack_ok
    );
}

#[test]
fn test_gate_v8_verify_alias_uaf_ens_and_binop_regressions() {
    let assert_rejected_with = |src: &str, want: &str| {
        let diags = verify_src(src);
        assert!(
            diags.iter().any(|d| d.code == want),
            "expected {want}, got: {:#?}",
            diags
        );
    };
    assert_rejected_with(
        r#"
        fn bad() -> i64 eff { mem } {
            let b: [u8; 4] = [0; 4];
            let a: [Slice<u8>; 1] = [slice.from_array(b, 0, 4)];
            let s = slice.from_array(a, 0, 1);
            s[0] = "ro";
            let t = a[0];
            if t.len > 0 { t[0] = 65; }
            ret 0;
        }
        "#,
        "E_VIEW_MUTATE",
    );

    assert_rejected_with(
        r#"
        fn bad() -> i64 eff { mem } {
            let b: [u8; 4] = [0; 4];
            let a: [Slice<u8>; 1] = [slice.from_array(b, 0, 4)];
            let d = slice.from_array(a, 0, 1);
            let p = mem.alloc(16);
            let s0 = slice.from_buf(p, 0, 16);
            s0[0] = 7;
            a[0] = s0;
            mem.free(p, 16);
            let s = d[0];
            if s.len > 0 { ret s[0] as i64; }
            ret 0;
        }
        "#,
        "E_USE_AFTER_FREE",
    );

    assert_rejected_with(
        r#"
        fn f(v: i64) -> i64 ens ret == v { ret 0; }
        "#,
        "E_POSTCOND_FAIL",
    );

    let d1_ok = verify_src(
        r#"
        fn ok(n: i64) -> i64 req n >= 0 && n <= 10 ens ret >= 0 {
            let acc: i64 = 0;
            for i in 0..=n inv acc >= 0 && acc <= i * 2 {
                if i == 5 { break; }
                acc = acc + 2;
            }
            ret acc;
        }
        "#,
    );
    assert!(
        d1_ok.is_empty(),
        "inclusive loop with inv + break inside if must verify: {:#?}",
        d1_ok
    );

    let mut sum = String::from("fn big() -> i64 { ret 1");
    for _ in 0..80 {
        sum.push_str(" + 1");
    }
    sum.push_str("; }");
    let big_ok = verify_src(&sum);
    assert!(
        big_ok.is_empty(),
        "80-term left-associative sum must verify without stack overflow: {:#?}",
        big_ok
    );
}

#[test]
fn m2a_try_prefix_checks_the_return_before_body_updates() {
    assert_rejects(
        "enum Option<T> { Some(T), None }
        fn check(a: Option<bool>) -> Option<i64> eff { diverge }
            ens ret != Option::None
        {
            while a? { ret .Some(1) }
            ret .Some(0)
        }",
        "E_POSTCOND_FAIL",
    );
    assert_ok(
        "enum Option<T> { Some(T), None }
        fn check(a: Option<bool>) -> Option<i64> {
            let i: i64{0..=3} = 0
            while a? && i < 3 inv i >= 0 && i <= 3 dec 3 - i { i = i + 1 }
            ret .Some(i)
        }",
    );
}

#[test]
fn m2a_try_checks_inout_old_and_live_handles_on_failure() {
    assert_rejects(
        "enum Option<T> { Some(T), None }
        struct M { len: i64 }
        fn f(inout m: M, a: Option<i64>) -> Option<bool>
            req m.len == 0
            ens m.len == old(m.len)
        {
            m.len = 1
            let n = a?
            m.len = 0
            ret .Some(n > 0)
        }",
        "E_POSTCOND_FAIL",
    );
    assert_rejects(
        "enum Option<T> { Some(T), None }
        resource Handle [Open]
        fn f(own h: Handle@Open, a: Option<i64>) -> Option<bool> {
            let n = a?
            consume h
            ret .Some(n > 0)
        }",
        "E_RESOURCE_LEAK",
    );
}

#[test]
fn m2a_try_payload_preserves_slice_provenance() {
    assert_rejects(
        "enum Option<T> { Some(T), None }
        fn f(view a: Option<Slice<u8>>) -> Option<i64> eff { mem } {
            let s = a?
            if s.len > 0 { s[0] = 1 }
            ret .Some(1)
        }",
        "E_VIEW_MUTATE",
    );
    assert_rejects(
        "enum Result<T,E> { Ok(T), Err(E) }
        fn f() -> Result<bool,Slice<i64>> {
            let a = [1,2]
            let r: Result<i64,Slice<i64>> = .Err(slice.from_array(a, 0, 2))
            let v = r?
            ret .Ok(v > 0)
        }",
        "E_STACK_ESCAPE",
    );
}

#[test]
fn m2a_try_transfers_owned_buffer_but_invalidates_outside_aliases() {
    let common = "struct Buf { ptr: i64 }
        drop Buf(self) eff { mem, raw_mem } { mem.free(self.ptr, 8) }
        enum Option<T> { Some(T), None }
        fn discard(own item: Option<Buf>) -> Option<i64> eff { mem, raw_mem } {
            item?
            ret .Some(1)
        }
        fn main() -> i64 eff { mem, raw_mem } {
            let p = mem.alloc(8)
            let alias = slice.from_buf(p, 0, 8)
            let item: Option<Buf> = .Some(Buf { ptr: p })
            let returned = discard(item)";
    assert_ok(&format!("{common}\nret 0 }}"));
    assert_rejects(&format!("{common}\nret alias[0] }}"), "E_USE_AFTER_FREE");
}

#[test]
fn m2a_cleanup_checks_borrows_after_the_last_drop() {
    let decls = "struct Raw { ptr: i64 }
        struct Buf { ptr: i64 }
        drop Buf(self) eff { mem, raw_mem } { mem.free(self.ptr, 8) }
        enum Result<T,E> { Ok(T), Err(E) }";
    let setup = "let p = mem.alloc(8)
        let alias = slice.from_buf(p, 0, 8)
        let raw = Raw { ptr: p }
        let guard = Buf { ptr: raw.ptr }";
    assert_rejects(
        &format!(
            "{decls}
        fn f() -> Slice<u8> eff {{ mem, raw_mem }} ens ret.len == 8 {{
            {setup}
            ret alias
        }}"
        ),
        "E_USE_AFTER_FREE",
    );
    assert_rejects(
        &format!(
            "{decls}
        fn f() -> Result<bool,Slice<u8>> eff {{ mem, raw_mem }} {{
            {setup}
            let item: Result<i64,Slice<u8>> = .Err(alias)
            let v = item?
            ret .Ok(v > 0)
        }}"
        ),
        "E_USE_AFTER_FREE",
    );
    assert_rejects(
        &format!(
            "{decls}
        fn f(inout out: Slice<u8>) eff {{ mem, raw_mem }} ens out.len == 8 {{
            {setup}
            out = alias
            ret
        }}"
        ),
        "E_USE_AFTER_FREE",
    );
    assert_ok(&format!(
        "{decls}
        fn f() -> Slice<u8> eff {{ mem, raw_mem }} ens ret.len == 8 {{
            {setup}
            let q = mem.alloc(8)
            ret slice.from_buf(q, 0, 8)
        }}"
    ));
    let conditional = format!(
        "{decls}
        fn f(c: bool) -> Result<i64,Slice<u8>> eff {{ mem, raw_mem }} {{
            {setup}
            let pick: Result<Slice<u8>,i64> = .Ok(alias)
            let t: Slice<u8> = match pick {{
                .Ok(s) => {{ if c {{ s }} else {{ ret .Ok(1) }} }},
                .Err(e) => {{ ret .Ok(e) }},
            }}
            let v: Result<bool,Slice<u8>> = .Err(t)
            v?
            ret .Ok(0)
        }}"
    );
    let errors = verify_src(&conditional);
    assert!(
        errors.iter().any(|d| d.code == "E_USE_AFTER_FREE"
            && d.line == conditional.lines().position(|s| s.trim() == "v?").unwrap() + 1),
        "{errors:?}"
    );
    assert_ok(&conditional.replace("ptr: raw.ptr", "ptr: mem.alloc(8)"));
}

#[test]
fn float_if_expression_requires_ordered_arms() {
    for ty in ["f32", "f64"] {
        let src=format!("fn f(c:bool,a:{ty})->{ty} req 0.0<=a && a<=10.0 ens -1.0<=ret && ret<=11.0 {{let b=if c {{a+1.0}} else {{a-1.0}};ret b;}}");
        assert_ok(&src);
        assert_ok(&src.replace("ret b;", "assert(-1.0<=b && b<=11.0);ret b;"));
        assert_rejects(&src.replace("11.0", "10.0"), "E_PROOF_UNKNOWN");
        assert_rejects(&src.replace("a-1.0", "a/a"), "E_PROOF_UNKNOWN");
    }
}

#[test]
fn projected_array_scalar_reads_check_the_entire_path() {
    let prelude="struct Cell { value:i64 } struct Row { extra:[i64;3], cells:[Cell;2] } struct Rows { row:Row } fn at(view rows:Rows)->view Row {ret rows.row;}";
    assert_ok(&format!(
        "{prelude} fn f(view rows:Rows)->i64 {{ret at(rows).extra[2];}}"
    ));
    assert_ok(&format!(
        "{prelude} fn f(view rows:Rows)->i64 {{ret at(rows).cells[1].value;}}"
    ));
    assert_rejects(
        &format!("{prelude} fn f(view rows:Rows)->[i64;3] {{ret at(rows).extra;}}"),
        "E_STACK_ESCAPE",
    );
    assert_rejects(
        &format!("{prelude} fn f(view rows:Rows)->i64 {{ret at(rows).extra[3];}}"),
        "E_BOUNDS_UNPROVEN",
    );
    assert_rejects(
        &format!(
            "{prelude} fn change(inout x:i64) {{x=0;}}
            fn f(view rows:Rows) {{change(at(rows).extra[2]);}}"
        ),
        "E_STACK_ESCAPE",
    );
}

#[test]
fn sequence_extents_prove_only_valid_positions() {
    use crate::state::VerifyState;
    use word_smt::{Formula, LinExpr};

    let mut st = VerifyState::new();
    let mut len = LinExpr::var("initial");
    st.path_conds
        .push(Formula::eq(len.clone(), LinExpr::constant(0)));
    for n in 1..=300 {
        let start = st.path_conds.len();
        let id = st.fresh("xs.length");
        let next = LinExpr::var(&id);
        st.sequences
            .insert(id.clone(), (format!("contents{n}"), next.clone()));
        let increment = len.checked_add(&LinExpr::constant(1)).unwrap();
        st.path_conds.push(Formula::eq(next.clone(), increment));
        st.pin_sequence_extents(start);
        len = st.sequences[&id].1.clone();
        assert_eq!(len.as_const(), Some(n));
        let valid = |i| {
            Formula::And(vec![
                Formula::ge(LinExpr::constant(i), LinExpr::constant(0)),
                Formula::lt(LinExpr::constant(i), next.clone()),
            ])
        };
        assert!(st.proved_by_join_bounds(&valid(n - 1)));
        assert!(!st.proved_by_join_bounds(&valid(n)));
        assert!(!st.proved_by_join_bounds(&valid(-1)));
    }
    let start = st.path_conds.len();
    let n = LinExpr::var("unknown");
    st.sequences
        .insert("unknown".into(), ("new".into(), n.clone()));
    st.path_conds.push(Formula::Or(vec![
        Formula::eq(n.clone(), len),
        Formula::eq(n.clone(), LinExpr::constant(0)),
    ]));
    st.pin_sequence_extents(start);
    assert!(!st.proved_by_join_bounds(&Formula::gt(n, LinExpr::constant(0))));
}
