from dataclasses import dataclass


WIDTHS = ("i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64")
WRITE = "E_RANGE_WRITE"
PRE = "E_PRECOND_FAIL"
POST = "E_POSTCOND_FAIL"


@dataclass(frozen=True)
class Case:
    name: str
    source: str
    error: str | None = None


def contracts():
    for ty in WIDTHS:
        for suffix, sep, cmp, last in (("open", "..", "<", 9), ("closed", "..=", "<=", 10)):
            name = f"keep_{ty}_{suffix}"
            refined = f"{ty}{{0{sep}10}}"
            yield name, (
                f"pub fn {name}(x: {refined}) -> {refined} {{ let i: {refined} = x; ret i }}"
            ), (
                f"pub fn {name}(x: {ty}) -> {ty} req 0 <= x && x {cmp} 10 ens 0 <= ret && ret {cmp} 10 "
                f"{{ let i: {ty}{{0 <= v && v {cmp} 10}} = x; ret i }}"
            ), last
    yield "read", (
        "pub fn read(view xs: Slice<i64>, i: i64{0..xs.len}) -> i64 { ret xs[i] }"
    ), (
        "pub fn read(view xs: Slice<i64>, i: i64) -> i64 req 0 <= i && i < xs.len { ret xs[i] }"
    ), None
    yield "replace", (
        "pub fn replace(inout dst: i32{0..=42}, x: i32{0..=42}) -> i32{0..=42} { dst = x; ret dst }"
    ), (
        "pub fn replace(inout dst: i32, x: i32) -> i32 req 0 <= dst && dst <= 42 && 0 <= x && x <= 42 "
        "ens 0 <= dst && dst <= 42 && 0 <= ret && ret <= 42 { dst = x; ret dst }"
    ), None


def ranges():
    for name, refined, _, last in contracts():
        if last is None:
            yield Case(name, refined)
        else:
            call = f" fn edge() {{ let y = {name}(%d); }}"
            yield Case(name, refined + call % last)
            yield Case(name + "_past", refined + call % (last + 1), PRE)

    yield Case("min", "fn f() -> i64{-9223372036854775808..=-9223372036854775808} { ret -9223372036854775808 }")
    yield Case("max", "fn f(x: u64{0..=18446744073709551615}) -> u64{0..=18446744073709551615} { ret x }")
    yield Case("max_singleton", "fn f(x: u64{18446744073709551615..=18446744073709551615}) -> u64 "
               "{ ret x }")
    yield Case("max_excluded", "fn f(x: u64{0..=18446744073709551615}) -> u64{0..18446744073709551615} "
               "{ ret x }", POST)
    yield Case("singleton", "fn f() -> u8{0..=0} { ret 0 }")
    yield Case("empty", "fn f(x: i64{0..0}) {}", "E_PARSE")
    yield Case("inverted", "fn f(x: i64{2..=1}) {}", "E_PARSE")
    yield Case("negative_unsigned", "fn f(x: u64{-1..=1}) {}", "E_PARSE")
    yield Case("below_min", "fn f(x: i64{-9223372036854775809..0}) {}", "E_PARSE")
    yield Case("above_max", "fn f(x: u64{0..=18446744073709551616}) {}", "E_PARSE")
    yield Case("above_byte", "fn f(x: u8{0..256}) {}", "E_PARSE")
    yield Case("wide_runtime", "fn f() -> u64{18446744073709551615..=18446744073709551615} "
               "{ ret 18446744073709551615 }")
    yield Case("wide_runtime_signed", "fn f() -> i64 { ret 9223372036854775808 }", "E_PARSE")
    yield Case("wide_runtime_past", "fn f() -> u64 { ret 18446744073709551616 }", "E_PARSE")
    yield Case("float", "fn f(x: f64{0..1}) {}", "E_PARSE")
    yield Case("missing_upper", "fn f(x: i64{0..}) {}", "E_PARSE")
    yield Case("effect", "fn limit() -> i64 { ret 3 } fn f(x: i64{0..limit()}) {}", "E_PARSE")
    yield Case("array_element", "fn f(a: [i64{0..10}; 2]) {}", "E_PARSE")
    yield Case("forward", "fn f(x: i64{0..n}, n: i64) {}", "E_RANGE_BOUND")
    yield Case("self", "fn f(x: i64{0..x}) {}", "E_RANGE_BOUND")
    yield Case("unsat", "fn f(n: i64, i: i64{0..n}) req n <= 0 {}", "E_REQ_UNSAT")
    yield Case("bound_fits", "fn f(n: i64{1..=255}) { let i: u8{0..n} = 0 }")
    yield Case("bound_unproven", "fn f(n: i64) { let i: u8{0..n} = 0 }", "E_RANGE_BOUND")
    yield Case("constant", "const N: i64 = 10; fn f(x: i64{0..N}) -> i64{0..10} { ret x }")
    yield Case("wide_constant_alias", "const MAX: u64 = 9223372036854775807 * 2 + 1; "
               "type Full = u64{0..=MAX}; fn f(x: u64) -> Full { ret x }")
    model = ("opaque struct Bag { n: i64 } model size: i64 = n inv size >= 0 "
             "fn pick(view b: Bag, i: i64{0..b.size}) -> i64{0..b.size} { ret i } "
             "fn test() -> i64{0..4} { let bag = Bag { n: 4 }; ret pick(bag, %d) }")
    yield Case("model", model % 3)
    yield Case("model_past", model.replace("-> i64{0..4}", "-> i64") % 4, PRE)
    yield Case("v", "fn f(v: i64, i: i64{0..v}) -> i64{0..v} { let j: i64{0..v} = i; ret j }")
    dep = "fn index(v: i64, i: i64{0..v}) -> i64{0..v} { ret i } "
    yield Case("dependent_call", dep + "fn f() -> i64{0..3} { ret index(3, 2) }")
    yield Case("dependent_past", dep + "fn f() -> i64 { ret index(3, 3) }", PRE)
    yield Case("dependent_negative", dep + "fn f() -> i64 { ret index(-1, 0) }", PRE)
    yield Case("slice_past", "fn index(view xs: Slice<i64>, i: i64{0..xs.len}) -> i64 { ret xs[i] } "
               "fn f(view xs: Slice<i64>) -> i64 { ret index(xs, xs.len) }", PRE)
    yield Case("return_early", "fn f(b: bool) -> i64{0..10} { if b { ret 10 } ret 1 }", POST)
    yield Case("cast", "fn f(x: i64{0..=255}) -> u8 { ret x as u8 }")
    yield Case("cast_overflow", "fn f(x: i64{0..=256}) -> u8 { ret x as u8 }", "E_CAST_RANGE")
    yield Case("narrow", "fn f(x: i64{0..256}) -> u8 { ret x }")
    yield Case("narrow_overflow", "fn f(x: i64{0..=256}) -> u8 { ret x }", "E_INT_OVERFLOW")
    iface = "pub iface Eval { fn eval(view self, x: i64{0..10}) -> i64{0..10}; } "
    impl = "impl Eval for i64 { fn eval(view self, x: i64{0..10}) -> i64{0..10} { ret x } }"
    yield Case("iface", iface + impl)
    yield Case("iface_input", iface + impl.replace("0..10", "0..9", 1), "E_IFACE_LISKOV_REQ")
    yield Case("iface_output", iface + impl.replace("-> i64{0..10}", "-> i64{0..11}"), "E_IFACE_LISKOV_ENS")
    yield Case("ffi_plain", 'extern "C" fn entry(x: i64) -> i64 { ret x }')
    yield Case("ffi_range", 'extern "C" fn entry(x: i64{0..10}) -> i64 { ret x }', "E_FFI_CONTRACT")
    yield Case("ffi_req", 'extern "C" fn entry(x: i64) -> i64 req x >= 0 { ret x }', "E_FFI_CONTRACT")


def writebacks():
    yield Case("free", "fn f() -> i64 { let i: i64{v >= 0} = 1; i = -1; ret i }")
    yield Case("direct", "fn f() -> i64 { let i: i64{0..10} = 1; i = -1; ret i }", WRITE)
    yield Case("direct_ok", "fn f() -> i64 { let i: i64{0..10} = 1; i = 9; ret i }")
    yield Case("init", "fn f() { let i: i64{0..10} = 10; }", WRITE)
    yield Case("match", "fn f(k: i64) { let i: i64{0..10} = match k { 0 => 1, _ => 10, }; }", WRITE)
    yield Case("match_ok", "fn f(k: i64) { let i: i64{0..10} = match k { 0 => 1, _ => 9, }; }")
    yield Case("match_write", "fn f(k: i64) { let i: i64{0..10} = match k { 0 => 1, _ => 9 }; i = 10 }", WRITE)
    yield Case("match_shadow", "fn f(b: bool) { let i: i64{0..5} = 1; "
               "let i: i64 = match b { true => 2, false => 3 }; i = 9 }")
    alias = "type Digit = i64{0..10}; fn f() { let i: Digit{2..=12} = 3; i = %d; }"
    yield Case("alias", alias % 9)
    yield Case("alias_inherited", alias % 10, WRITE)
    yield Case("alias_inline", alias % 1, WRITE)
    mixed = "type Natural = i64{v >= 0}; fn f() { let v = 5; let i: Natural{0..v} = 1; i = %d; }"
    yield Case("alias_shadow", mixed % 4)
    yield Case("alias_shadow_past", mixed % 5, WRITE)
    yield Case("free_once", "type Small = i64{0..10}; fn f() { let i: Small{v > 1} = 2; i = 0 }")
    branch = "fn f(b: bool) -> i64{0..10} { let i: i64{0..10} = 1; if b { i = %d } else { i = 0 } ret i }"
    yield Case("join", branch % 9)
    yield Case("branch", branch.replace("-> i64{0..10}", "-> i64") % 10, WRITE)
    loop = ("fn f() -> i64{0..10} { let i: i64{0..10} = 0; let k = 0; "
            "while k < N inv 0 <= k && k <= N dec N - k { i = k; k = k + 1 } ret i }")
    yield Case("loop", loop.replace("N", "10"))
    yield Case("loop_past", loop.replace("N", "11"), WRITE)
    yield Case("loop_step", "fn f() { let i: i64{0..2} = 0; let k = 0; "
               "while k < 3 inv 0 <= k && k <= 3 dec 3 - k { i = i + 1; k = k + 1 } }", WRITE)
    yield Case("inout_body", "fn set(inout i: i64{0..10}) { i = 10 }", WRITE)
    caller = " fn f() -> i64 { let i: i64{0..10} = 1; set(i); ret i }"
    yield Case("inout_no_summary", "fn set(inout x: i64) { x = 0 }" + caller, WRITE)
    yield Case("inout_outside", "fn set(inout x: i64) ens x == 10 { x = 10 }" + caller, WRITE)
    yield Case("inout_ens", "fn set(inout x: i64) ens x == 9 { x = 9 }" + caller)
    yield Case("inout_preserve", "fn set(inout x: i64{0..10}) { x = 9 }" + caller)
    yield Case("inout_wider", "fn set(inout x: i64{0..11}) { x = 0 }" + caller, WRITE)
    yield Case("snapshot_grow", "fn f() { let n = 3; let i: i64{0..n} = 1; n = 5; i = 4 }", WRITE)
    yield Case("snapshot_shrink", "fn f() { let n = 3; let i: i64{0..n} = 1; n = 1; i = 2 }")
    yield Case("snapshot_param", "fn f(inout n: i64, inout i: i64{0..n}) req n == 3 { n = 5; i = 4 }", WRITE)
    yield Case("snapshot_result", "fn f(inout n: i64) -> i64{0..n} req n == 3 { n = 1; ret 2 }")
    yield Case("snapshot_result_past", "fn f(inout n: i64) -> i64{0..n} req n == 3 { n = 4; ret 3 }", POST)
    yield Case("initializer", "fn change(inout n: i64) -> i64 ens n == 5 && ret == 1 { n = 5; ret 1 } "
               "fn f() { let n = 3; let i: i64{0..n} = change(n) }", WRITE)
    prefix = "fn f(view xs: Slice<i64>) -> i64 req xs.len > 0 { let cur = xs; let i: i64{0..cur.len} = 0; "
    yield Case("slice", prefix + "ret cur[i] }")
    yield Case("slice_shrink", prefix + "cur = slice.sub(cur, 0, 0); ret cur[i] }", "E_SLICE_BOUNDS")


def writeback_ir():
    for label in ("ranges-ir", "explicit-ir", "plain-ir"):
        ty = "i64{0..=10}" if label == "ranges-ir" else "i64"
        contract = result = ""
        if label == "explicit-ir":
            result = "ens 0 <= ret && ret <= 10"
            contract = "req 0 <= dst && dst <= 10 ens 0 <= dst && dst <= 10 && 0 <= ret && ret <= 10"
        yield label, f"""pub fn bounded(inout dst: {ty}, b: bool) -> {ty} {contract} {{
    let n: {ty} = match b {{ true => 3, false => 5 }};
    while n < 10 inv 0 <= n && n <= 10 dec 10 - n {{ n = n + 1 }}
    if b {{ dst = n }} else {{ dst = 0 }}
    ret dst
}}
pub fn dispatch(b: bool) -> {ty} {result} {{
    let n: {ty} = 0
    let out = bounded(n, b)
    ret out
}}"""
