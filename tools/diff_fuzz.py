#!/usr/bin/env python3
"""
WORD v2.1 Phase 2A:
  1. Differential Fuzzer: linux-x64 (Static PIE ELF64) == wasm32 (WebAssembly 1.0 via Node.js)
  2. Adversarial Mutation Soundness Harness: 100% rejection by `wordc verify`

Pure Python 3 stdlib, deterministic --seed, parallel execution via ThreadPoolExecutor.
"""

import argparse
import concurrent.futures
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, List, Optional, Tuple

WORDC = "/home/antigravity/word/target/release/wordc"
REPRO_PATH = "/tmp/fuzz_repro.word"


# ============================================================================
# Part 1: Randomized Valid WORD v2.1 Program Generator
# ============================================================================

def gen_arith_bitwise_fn(rng: random.Random, fid: int) -> Tuple[str, str]:
    """Checked arithmetic, bitwise with proven [0, 64), min/max/sat_sub/wrapping_*."""
    fname = f"fn_arith_{fid}"
    a0 = rng.randint(-5000, 5000)
    b0 = rng.randint(-5000, 5000)
    c0 = rng.randint(1, 500)
    d0 = rng.randint(1, 200)
    sh1 = rng.randint(0, 15)
    sh2 = rng.randint(0, 31)
    sh3 = rng.randint(0, 63)
    w1 = rng.choice([
        rng.randint(-100000, 100000),
        9223372036854775800,
        -9223372036854775800,
        2147483647,
        -2147483648,
    ])
    w2 = rng.choice([
        rng.randint(-100000, 100000),
        1000000000000,
        -1000000000000,
        rng.randint(1, 9999),
    ])
    mask = rng.randint(1, 65535)
    k_mul = rng.randint(-100, 100)

    # Choose random checked arithmetic sequence
    op1 = rng.choice(["+", "-", "*"])
    op2 = rng.choice(["+", "-"])
    div_op = rng.choice(["/", "%"])
    bit_op1 = rng.choice(["&", "|", "^"])
    bit_op2 = rng.choice(["&", "|", "^"])

    code = f"""
fn {fname}(x: i64, y: i64) -> i64
    req x >= -10000 && x <= 10000
    req y >= -10000 && y <= 10000
{{
    let a: i64 = x {op1} {k_mul};
    let b: i64 = y {op2} {b0};
    let neg_a: i64 = -a;
    let d: i64 = {c0};
    let q: i64 = (a + b) {div_op} d;
    let r: i64 = (neg_a - b) % {d0};

    // Bitwise with proven [0, 64) shift amounts
    let sh_dyn: i64 = min(max(x, 0), 63);
    let b1: i64 = ((a {bit_op1} {mask}) << {sh1}) ^ ((b {bit_op2} {mask}) >> {sh2});
    let b2: i64 = (q << (sh_dyn & 7)) ^ (r >> {sh3});

    // Intrinsics: min, max, sat_sub, wrapping_add/sub/mul
    let m1: i64 = min(a, b);
    let m2: i64 = max(q, r);
    let ss: i64 = sat_sub(max(a, 0), max(b, 0));
    let wa: i64 = wrapping_add({w1}, {w2});
    let ws: i64 = wrapping_sub(wa, wrapping_mul(b1, {rng.randint(-999, 999)}));
    let wm: i64 = wrapping_mul(ws, wrapping_add(b2, m1));
    ret wrapping_add(wrapping_add(wm, m2), ss);
}}
"""
    call = f"{fname}({a0}, {b0})"
    return code, call


def gen_control_flow_fn(rng: random.Random, fid: int) -> Tuple[str, str]:
    """Short-circuit &&/||, nested if/else, while loops, for lo..hi and lo..=hi."""
    fname = f"fn_ctrl_{fid}"
    n_while = rng.randint(3, 18)
    lo1 = rng.randint(-5, 5)
    hi1 = lo1 + rng.randint(1, 14)
    lo2 = rng.randint(0, 6)
    hi2 = lo2 + rng.randint(0, 10)
    seed_val = rng.randint(-50, 50)
    thresh = rng.randint(1, 12)
    div_init = rng.choice([0, rng.randint(1, 9)])

    code = f"""
fn {fname}(seed: i64, divv: i64) -> i64
    req seed >= -100 && seed <= 100
    req divv >= 0 && divv <= 20
{{
    let acc = seed;
    // Short-circuit && guarding division by zero
    if divv != 0 && (1000 / divv) > {thresh} {{
        acc = wrapping_add(acc, 1000 / divv);
    }} else {{
        acc = wrapping_sub(acc, 17);
    }}
    // Short-circuit || guarding division by zero
    if divv == 0 || (500 % divv) < 3 {{
        acc = wrapping_add(acc, 31);
    }} else {{
        if acc > 0 {{
            acc = wrapping_mul(acc, 3);
        }} else {{
            acc = wrapping_add(acc, -11);
        }}
    }}

    // While loop with break
    let i: i64 = 0;
    while i < {n_while}
        inv i >= 0 && i <= {n_while}
        dec {n_while} - i
    {{
        i = i + 1;
        if (i % 3) == 0 {{
            acc = wrapping_add(acc, i * 7);
        }} else {{
            if i == {max(2, n_while - 2)} {{
                acc = wrapping_sub(acc, i);
                break;
            }}
            acc = wrapping_add(acc, i);
        }}
    }}

    // Exclusive for loop lo..hi
    for j in {lo1}..{hi1} {{
        if j >= 0 && (j & 1) == 0 {{
            acc = wrapping_add(acc, j * 5);
        }} else {{
            acc = wrapping_sub(acc, j);
        }}
    }}

    // Inclusive for loop lo..=hi
    for k in {lo2}..={hi2} {{
        acc = wrapping_add(acc, wrapping_mul(k, {rng.randint(2, 13)}));
    }}
    ret acc;
}}
"""
    call = f"{fname}({seed_val}, {div_init})"
    return code, call


def gen_const_array_slice_fn(rng: random.Random, fid: int) -> Tuple[str, str]:
    """const declarations, [u8; N], [val; N] repeats, Slice<u8> & Slice<i64> ops."""
    cname_n = f"CN_{fid}"
    cname_b = f"CB_{fid}"
    fname = f"fn_slice_{fid}"
    n_u8 = rng.randint(6, 16)
    n_i64 = rng.randint(4, 10)
    rep_u8 = rng.randint(0, 255)
    rep_i64 = rng.randint(-500, 500)
    sub_lo = rng.randint(1, n_u8 // 2)
    sub_hi = rng.randint(sub_lo + 1, n_u8)
    isub_lo = rng.randint(0, n_i64 // 2)
    isub_hi = rng.randint(isub_lo + 1, n_i64)
    lit_vals = ", ".join(str(rng.randint(-200, 200)) for _ in range(n_i64))
    sample_str = "".join(rng.choice("ABCDEFGH01234567wordXYZ") for _ in range(rng.randint(3, 10)))

    decls = f"""
const {cname_n}: i64 = {n_u8};
const {cname_b}: u8 = {rep_u8};

fn {fname}_sum_ro(view s: Slice<u8>) -> i64
    req s.len >= 0 && s.len <= 1024
{{
    let acc: i64 = 0;
    let i: i64 = 0;
    while i < s.len
        inv i >= 0 && i <= s.len
        dec s.len - i
    {{
        let b: i64 = slice.load_u8(s, i);
        acc = wrapping_add(wrapping_mul(acc, 31), b);
        i = i + 1;
    }}
    ret acc;
}}

fn {fname}() -> i64
    eff {{ mem }}
{{
    let uarr: [u8; {n_u8}] = [{cname_b}; {n_u8}];
    let us: Slice<u8> = slice.from_array(uarr, 0, {cname_n});
    for i in 0..{n_u8} {{
        let v: i64 = (i * 13 + {rng.randint(1, 50)}) & 255;
        slice.store_u8(us, i, v);
    }}
    let usub: Slice<u8> = slice.sub(us, {sub_lo}, {sub_hi});
    let uacc: i64 = 0;
    for i in 0..{sub_hi - sub_lo} {{
        uacc = wrapping_add(uacc, slice.load_u8(usub, i));
    }}

    let iarr: [i64; {n_i64}] = [{lit_vals}];
    let irep: [i64; {n_i64}] = [{rep_i64}; {n_i64}];
    let is1: Slice<i64> = slice.from_array(iarr, 0, {n_i64});
    let is2: Slice<i64> = slice.from_array(irep, 0, {n_i64});
    for i in 0..{n_i64} {{
        let cur: i64 = slice.load_i64(is1, i);
        let rval: i64 = slice.load_i64(is2, i);
        slice.store_i64(is2, i, wrapping_add(cur, rval));
    }}
    let isub: Slice<i64> = slice.sub(is2, {isub_lo}, {isub_hi});
    let iacc: i64 = 0;
    for i in 0..{isub_hi - isub_lo} {{
        iacc = wrapping_add(iacc, slice.load_i64(isub, i));
    }}

    let ro: Slice<u8> = slice.from_str("{sample_str}");
    let ro_sum = {fname}_sum_ro(ro);
    ret wrapping_add(wrapping_add(uacc, iacc), ro_sum);
}}
"""
    call = f"{fname}()"
    return decls, call


def gen_struct_nested_swap_fn(rng: random.Random, fid: int) -> Tuple[str, str]:
    """Nested structs with defaults, a.b.c = v, p = swap(p) self-assignment."""
    s_in = f"Inner_{fid}"
    s_mid = f"Mid_{fid}"
    s_out = f"Outer_{fid}"
    s_pair = f"Pair_{fid}"
    fname = f"fn_struct_{fid}"
    d1 = rng.randint(-100, 100)
    d2 = rng.randint(-100, 100)
    d3 = rng.randint(-100, 100)
    v1 = rng.randint(-500, 500)
    v2 = rng.randint(-500, 500)
    v3 = rng.randint(-500, 500)
    new_x = rng.randint(-300, 300)
    swaps = rng.randint(1, 5)

    code = f"""
struct {s_in} {{
    x: i64 = {d1},
    y: i64 = {d2}
}}

struct {s_mid} {{
    inner: {s_in},
    tag: i64 = {d3}
}}

struct {s_out} {{
    mid: {s_mid},
    acc: i64 = 7
}}

struct {s_pair} {{
    lo: i64,
    hi: i64
}}

fn {fname}_swap(p: {s_pair}) -> {s_pair} {{
    ret {s_pair} {{ lo: p.hi, hi: wrapping_add(p.lo, 3) }};
}}

fn {fname}() -> i64 {{
    let inn = {s_in} {{ x: {v1} }};
    let o = {s_out} {{ mid: {s_mid} {{ inner: inn }} }};
    // Deep nested field mutation a.b.c = v
    o.mid.inner.x = wrapping_add(o.mid.inner.x, {new_x});
    o.mid.inner.y = wrapping_sub(o.mid.inner.y, o.mid.tag);
    o.acc = wrapping_add(o.acc, o.mid.inner.x);

    // Self-assignment p = swap(p)
    let p = {s_pair} {{ lo: {v2}, hi: {v3} }};
    for i in 0..{swaps} {{
        p = {fname}_swap(p);
    }}
    ret wrapping_add(wrapping_add(o.acc, o.mid.inner.y), wrapping_sub(p.lo, p.hi));
}}
"""
    call = f"{fname}()"
    return code, call


def gen_enum_payload_match_fn(rng: random.Random, fid: int) -> Tuple[str, str]:
    """Explicit discriminant enums + Payload Tagged Unions + match + LetMatch + shadowing `let e = match e`."""
    e_unit = f"Op_{fid}"
    e_pay = f"Msg_{fid}"
    fname = f"fn_enum_{fid}"
    d_a = rng.randint(1, 50)
    d_b = d_a + rng.randint(1, 50)
    d_c = d_b + rng.randint(1, 50)
    p_a = rng.randint(10, 99)
    p_b = p_a + rng.randint(10, 99)
    p_c = p_b + rng.randint(10, 99)
    k1 = rng.randint(0, 2)
    k2 = rng.randint(0, 2)
    s_lit = "".join(rng.choice("abcdefXYZ0123") for _ in range(rng.randint(2, 9)))

    code = f"""
enum {e_unit} {{
    Add = {d_a},
    Sub = {d_b},
    Xor = {d_c}
}}

enum {e_pay} {{
    Num(i64) = {p_a},
    Bytes(Slice<u8>) = {p_b},
    Empty = {p_c}
}}

fn {fname}_apply_op(op: {e_unit}, a: i64, b: i64) -> i64 {{
    let res: i64 = match op {{
        {e_unit}::Add => wrapping_add(a, b),
        {e_unit}::Sub => wrapping_sub(a, b),
        {e_unit}::Xor => a ^ b
    }};
    ret res;
}}

fn {fname}_make_msg(k: i64) -> {e_pay} {{
    if k == 0 {{
        ret {e_pay}::Num({rng.randint(-500, 500)});
    }}
    if k == 1 {{
        ret {e_pay}::Bytes(slice.from_str("{s_lit}"));
    }}
    ret {e_pay}::Empty;
}}

fn {fname}_eval_msg(view m: {e_pay}) -> i64 {{
    let score: i64 = match m {{
        {e_pay}::Num(v) => wrapping_mul(v, 3),
        {e_pay}::Bytes(s) => s.len * 17,
        {e_pay}::Empty => 13
    }};
    ret score;
}}

fn {fname}() -> i64 {{
    let e = {fname}_make_msg({k1});
    // Shadowing `let e = match e`
    let e: i64 = match e {{
        {e_pay}::Num(v) => wrapping_add(v, 11),
        {e_pay}::Bytes(s) => s.len + 7,
        {e_pay}::Empty => 29
    }};
    let m2 = {fname}_make_msg({k2});
    let s2 = {fname}_eval_msg(m2);
    let r1 = {fname}_apply_op({e_unit}::Add, e, s2);
    let r2 = {fname}_apply_op({e_unit}::Sub, r1, {d_b});
    let r3 = {fname}_apply_op({e_unit}::Xor, r2, {d_c});
    ret r3;
}}
"""
    call = f"{fname}()"
    return code, call


def gen_recursion_infer_fn(rng: random.Random, fid: int) -> Tuple[str, str]:
    """Multi-function recursion & untyped let inference."""
    f_rec = f"fn_rec_{fid}"
    f_help = f"fn_help_{fid}"
    n_val = rng.randint(2, 11)
    k_step = rng.randint(2, 7)
    base_val = rng.randint(1, 25)

    code = f"""
fn {f_help}(a: i64, b: i64) -> i64 {{
    let t1 = wrapping_add(a, b);
    let t2 = wrapping_mul(t1, {k_step});
    ret t2 ^ (a & 255);
}}

fn {f_rec}(n: i64) -> i64
    req n >= 0 && n <= 12
{{
    if n == 0 {{
        ret {base_val};
    }}
    if n == 1 {{
        ret {base_val + 3};
    }}
    let p1 = {f_rec}(n - 1);
    let p2 = {f_rec}(n - 2);
    let combined = {f_help}(p1, p2);
    ret combined;
}}
"""
    call = f"{f_rec}({n_val})"
    return code, call


FEATURE_GENERATORS = [
    ("arith_bitwise", gen_arith_bitwise_fn),
    ("control_flow", gen_control_flow_fn),
    ("const_array_slice", gen_const_array_slice_fn),
    ("struct_nested_swap", gen_struct_nested_swap_fn),
    ("enum_payload_match", gen_enum_payload_match_fn),
    ("recursion_infer", gen_recursion_infer_fn),
]


def generate_valid_program(case_id: int, seed: int) -> str:
    """Generate a diverse, non-trivial valid WORD v2.1 program for differential fuzzing."""
    rng = random.Random(seed * 1000003 + case_id)
    # Pick 2 to 5 distinct feature modules per program; rotate guaranteed coverage
    primary_idx = case_id % len(FEATURE_GENERATORS)
    k = rng.randint(2, 5)
    others = [i for i in range(len(FEATURE_GENERATORS)) if i != primary_idx]
    chosen = [primary_idx] + rng.sample(others, k - 1)
    rng.shuffle(chosen)

    decls: List[str] = []
    calls: List[str] = []
    for idx, feat_i in enumerate(chosen):
        _, gen_fn = FEATURE_GENERATORS[feat_i]
        code, call = gen_fn(rng, idx)
        decls.append(code.strip())
        calls.append(call)

    # Combine results in main()
    fold_lines = ["    let acc: i64 = 0;"]
    for idx, call in enumerate(calls):
        mix_op = rng.choice(["wrapping_add", "wrapping_sub", "wrapping_mul"])
        fold_lines.append(f"    let r_{idx} = {call};")
        if mix_op == "wrapping_mul":
            fold_lines.append(f"    acc = wrapping_add(wrapping_mul(acc, 31), r_{idx});")
        else:
            fold_lines.append(f"    acc = {mix_op}(acc, r_{idx});")

    # Half of cases fold all 64 bits into low 8 bits (maximizing bit-level sensitivity);
    # Half return raw `acc` directly (testing negative / full-range i64 return truncation).
    if case_id % 2 == 0:
        fold_lines.append(
            "    let h: i64 = acc ^ (acc >> 8) ^ (acc >> 16) ^ (acc >> 24) ^ "
            "(acc >> 32) ^ (acc >> 40) ^ (acc >> 48) ^ (acc >> 56);"
        )
        fold_lines.append("    ret h & 255;")
    else:
        fold_lines.append("    ret acc;")

    header = f"// Differential fuzz case #{case_id} (seed={seed})\n"
    main_fn = "fn main() -> i64\n    eff { mem }\n{\n" + "\n".join(fold_lines) + "\n}\n"
    return header + "\n\n".join(decls) + "\n\n" + main_fn


# ============================================================================
# Part 2: Adversarial Mutation Soundness Generator (MUST be rejected 100%)
# ============================================================================

def mut_i64_add_overflow(rng: random.Random) -> Tuple[str, str]:
    big = 9223372036854775807 - rng.randint(0, 100)
    k = rng.randint(101, 500)
    src = f"""
fn main() -> i64 {{
    let x: i64 = {big};
    ret x + {k};
}}
"""
    return "i64_add_overflow", src


def mut_i64_sub_overflow(rng: random.Random) -> Tuple[str, str]:
    lo = -9223372036854775807 + rng.randint(0, 50)
    k = rng.randint(60, 500)
    src = f"""
fn main() -> i64 {{
    let x: i64 = {lo};
    ret x - {k};
}}
"""
    return "i64_sub_overflow", src


def mut_i64_mul_overflow(rng: random.Random) -> Tuple[str, str]:
    a = rng.randint(10000000000, 90000000000)
    b = rng.randint(10000000000, 90000000000)
    src = f"""
fn bad_mul(x: i64, y: i64) -> i64
    req x >= 0 && x <= {a}
    req y >= 0 && y <= {b}
{{
    ret x * y;
}}
fn main() -> i64 {{
    ret bad_mul(1, 1);
}}
"""
    return "i64_mul_overflow", src


def mut_i64_neg_min_overflow(rng: random.Random) -> Tuple[str, str]:
    src = f"""
fn bad_neg(x: i64) -> i64 {{
    ret -x;
}}
fn main() -> i64 {{
    ret bad_neg({rng.randint(1, 10)});
}}
"""
    return "i64_neg_min_overflow", src


def mut_div_by_zero(rng: random.Random) -> Tuple[str, str]:
    op = rng.choice(["/", "%"])
    hi = rng.randint(1, 20)
    src = f"""
fn bad_div(a: i64, d: i64) -> i64
    req a >= 0 && a <= 1000
    req d >= 0 && d <= {hi}
{{
    ret a {op} d;
}}
fn main() -> i64 {{
    ret bad_div(10, 1);
}}
"""
    return "div_by_zero", src


def mut_shift_negative(rng: random.Random) -> Tuple[str, str]:
    op = rng.choice(["<<", ">>"])
    neg = -rng.randint(1, 10)
    src = f"""
fn bad_sh(x: i64, s: i64) -> i64
    req s >= {neg} && s <= 10
{{
    ret x {op} s;
}}
fn main() -> i64 {{
    ret bad_sh(42, 1);
}}
"""
    return "shift_negative", src


def mut_shift_ge_64(rng: random.Random) -> Tuple[str, str]:
    op = rng.choice(["<<", ">>"])
    hi = rng.randint(64, 128)
    src = f"""
fn bad_sh64(x: i64, s: i64) -> i64
    req s >= 0 && s <= {hi}
{{
    ret x {op} s;
}}
fn main() -> i64 {{
    ret bad_sh64(42, 1);
}}
"""
    return "shift_ge_64", src


def mut_u8_narrowing_hi(rng: random.Random) -> Tuple[str, str]:
    val = rng.randint(256, 1000)
    src = f"""
fn main() -> i64 {{
    let b: u8 = {val};
    ret b;
}}
"""
    return "u8_narrowing_hi", src


def mut_u8_narrowing_neg(rng: random.Random) -> Tuple[str, str]:
    val = -rng.randint(1, 100)
    src = f"""
fn main() -> i64 {{
    let b: u8 = {val};
    ret b;
}}
"""
    return "u8_narrowing_neg", src


def mut_array_oob(rng: random.Random) -> Tuple[str, str]:
    n = rng.randint(3, 12)
    bad_idx = rng.choice([n, n + rng.randint(1, 5), -1])
    elem_ty = rng.choice(["i64", "u8"])
    src = f"""
fn main() -> i64 {{
    let arr: [{elem_ty}; {n}] = [0; {n}];
    ret arr[{bad_idx}];
}}
"""
    return "array_oob", src


def mut_slice_oob(rng: random.Random) -> Tuple[str, str]:
    n = rng.randint(4, 12)
    bad_idx = rng.choice([n, n + 1, -1])
    kind = rng.choice(["load_u8", "load_i64", "store_u8"])
    if kind == "load_u8":
        body = f"""
    let arr: [u8; {n}] = [0; {n}];
    let s: Slice<u8> = slice.from_array(arr, 0, {n});
    ret slice.load_u8(s, {bad_idx});
"""
    elif kind == "load_i64":
        body = f"""
    let arr: [i64; {n}] = [0; {n}];
    let s: Slice<i64> = slice.from_array(arr, 0, {n});
    ret slice.load_i64(s, {bad_idx});
"""
    else:
        body = f"""
    let arr: [u8; {n}] = [0; {n}];
    let s: Slice<u8> = slice.from_array(arr, 0, {n});
    slice.store_u8(s, {bad_idx}, 1);
    ret 0;
"""
    return f"slice_oob_{kind}", f"fn main() -> i64 {{{body}}}\n"


def mut_slice_sub_inverted(rng: random.Random) -> Tuple[str, str]:
    n = rng.randint(6, 16)
    lo = rng.randint(1, n // 2)
    hi = rng.randint(lo + 1, n)
    src = f"""
fn main() -> i64 {{
    let arr: [u8; {n}] = [0; {n}];
    let s: Slice<u8> = slice.from_array(arr, 0, {n});
    let bad: Slice<u8> = slice.sub(s, {hi}, {lo});
    ret bad.len;
}}
"""
    return "slice_sub_inverted", src


def mut_view_slice_mutate(rng: random.Random) -> Tuple[str, str]:
    v = rng.randint(1, 200)
    src = f"""
fn bad_mut(view s: Slice<u8>) -> i64
    req s.len >= 2
{{
    slice.store_u8(s, 0, {v});
    ret 0;
}}
fn main() -> i64 {{
    let arr: [u8; 4] = [0; 4];
    let s: Slice<u8> = slice.from_array(arr, 0, 4);
    ret bad_mut(s);
}}
"""
    return "view_slice_mutate", src


def mut_rodata_slice_mutate(rng: random.Random) -> Tuple[str, str]:
    v = rng.randint(65, 90)
    via_sub = rng.choice([True, False])
    if via_sub:
        src = f"""
fn main() -> i64 {{
    let s: Slice<u8> = slice.from_str("IMMUTABLE");
    let sub: Slice<u8> = slice.sub(s, 0, 4);
    slice.store_u8(sub, 0, {v});
    ret 0;
}}
"""
    else:
        src = f"""
fn main() -> i64 {{
    let s: Slice<u8> = slice.from_str("IMMUTABLE");
    slice.store_u8(s, 0, {v});
    ret 0;
}}
"""
    return "rodata_slice_mutate", src


def mut_payload_enum_launder(rng: random.Random) -> Tuple[str, str]:
    v = rng.randint(1, 127)
    src = f"""
enum Ev {{
    Buf(Slice<u8>) = 1,
    None = 2
}}
fn launder(e: Ev) -> i64 {{
    match e {{
        Ev::Buf(s) => {{
            if s.len > 0 {{
                slice.store_u8(s, 0, {v});
            }}
        }},
        Ev::None => {{}}
    }}
    ret 0;
}}
fn main() -> i64 {{
    let e = Ev::Buf(slice.from_str("SECRET"));
    ret launder(e);
}}
"""
    return "payload_enum_launder", src


def mut_struct_param_launder(rng: random.Random) -> Tuple[str, str]:
    v = rng.randint(1, 100)
    variant = rng.choice(["alias", "view_struct"])
    if variant == "alias":
        src = f"""
struct Boxed {{ val: i64 }}
fn clash(a: Boxed, b: Boxed) -> i64 {{
    a.val = {v};
    b.val = {v + 1};
    ret a.val;
}}
fn main() -> i64 {{
    let x = Boxed {{ val: 1 }};
    ret clash(x, x);
}}
"""
    else:
        src = f"""
struct Boxed {{ val: i64 }}
fn bad_view(view b: Boxed) -> i64 {{
    b.val = {v};
    ret b.val;
}}
fn main() -> i64 {{
    let x = Boxed {{ val: 1 }};
    ret bad_view(x);
}}
"""
    return f"struct_param_launder_{variant}", src


def mut_uaf_if(rng: random.Random) -> Tuple[str, str]:
    sz = rng.randint(16, 64)
    src = f"""
fn bad_uaf_if(cond: i64) -> i64
    eff {{ mem }}
{{
    let b = mem.alloc({sz});
    if cond == 1 {{
        mem.free(b);
    }}
    ret mem.load_u8(b, 0);
}}
fn main() -> i64
    eff {{ mem }}
{{
    ret bad_uaf_if(1);
}}
"""
    return "uaf_if", src


def mut_uaf_match(rng: random.Random) -> Tuple[str, str]:
    sz = rng.randint(16, 64)
    src = f"""
enum Act {{ Free = 1, Keep = 2 }}
fn bad_uaf_match(a: Act) -> i64
    eff {{ mem }}
{{
    let b = mem.alloc({sz});
    match a {{
        Act::Free => {{ mem.free(b); }},
        Act::Keep => {{}}
    }}
    ret mem.load_u8(b, 0);
}}
fn main() -> i64
    eff {{ mem }}
{{
    ret bad_uaf_match(Act::Free);
}}
"""
    return "uaf_match", src


def mut_uaf_while(rng: random.Random) -> Tuple[str, str]:
    sz = rng.randint(16, 64)
    n = rng.randint(2, 6)
    src = f"""
fn main() -> i64
    eff {{ mem }}
{{
    let b = mem.alloc({sz});
    let i: i64 = 0;
    while i < {n}
        inv i >= 0 && i <= {n}
        dec {n} - i
    {{
        mem.free(b);
        i = i + 1;
    }}
    ret 0;
}}
"""
    return "uaf_while", src


def mut_uaf_derived_slice(rng: random.Random) -> Tuple[str, str]:
    sz = rng.randint(16, 64)
    via_sub = rng.choice([True, False])
    if via_sub:
        src = f"""
fn main() -> i64
    eff {{ mem }}
{{
    let b = mem.alloc({sz});
    let s: Slice<u8> = slice.from_buf(b, 0, {sz});
    let sub: Slice<u8> = slice.sub(s, 0, 8);
    mem.free(b);
    ret slice.load_u8(sub, 0);
}}
"""
    else:
        src = f"""
fn main() -> i64
    eff {{ mem }}
{{
    let b = mem.alloc({sz});
    let s: Slice<u8> = slice.from_buf(b, 0, {sz});
    mem.free(b);
    ret slice.load_u8(s, 0);
}}
"""
    return "uaf_derived_slice", src


def mut_linear_leak_shadow(rng: random.Random) -> Tuple[str, str]:
    src = f"""
resource Token [Init, Done]
fn main() -> i64 {{
    let own t: Token@Init = new Token@Init;
    let own t: Token@Init = new Token@Init;
    consume t;
    ret {rng.randint(0, 10)};
}}
"""
    return "linear_leak_shadow", src


def mut_linear_leak_assign(rng: random.Random) -> Tuple[str, str]:
    src = f"""
resource Token [Init, Done]
fn main() -> i64 {{
    let own t: Token@Init = new Token@Init;
    t = new Token@Init;
    consume t;
    ret {rng.randint(0, 10)};
}}
"""
    return "linear_leak_assign", src


def mut_linear_double_consume(rng: random.Random) -> Tuple[str, str]:
    src = f"""
resource Token [Init, Done]
fn main() -> i64 {{
    let own t: Token@Init = new Token@Init;
    consume t;
    consume t;
    ret {rng.randint(0, 10)};
}}
"""
    return "linear_double_consume", src


def mut_non_exhaustive_match(rng: random.Random) -> Tuple[str, str]:
    payload = rng.choice([True, False])
    if payload:
        src = """
enum Msg { A(i64) = 1, B(i64) = 2, C = 3 }
fn f(m: Msg) -> i64 {
    let r: i64 = match m {
        Msg::A(x) => x,
        Msg::B(y) => y
    };
    ret r;
}
fn main() -> i64 { ret f(Msg::C); }
"""
    else:
        src = """
enum Color { Red = 1, Green = 2, Blue = 3 }
fn f(c: Color) -> i64 {
    let r: i64 = 0;
    match c {
        Color::Red => { r = 1; },
        Color::Green => { r = 2; }
    }
    ret r;
}
fn main() -> i64 { ret f(Color::Blue); }
"""
    return "non_exhaustive_match", src


def mut_missing_effect(rng: random.Random) -> Tuple[str, str]:
    kind = rng.choice(["io", "mem", "os"])
    if kind == "io":
        src = """
fn main() -> i64 {
    io.println(42);
    ret 0;
}
"""
    elif kind == "mem":
        src = """
fn main() -> i64 {
    let b = mem.alloc(16);
    mem.free(b);
    ret 0;
}
"""
    else:
        src = """
fn main() -> i64 {
    let rc: i64 = os.exec_sh("exit 0");
    ret rc;
}
"""
    return f"missing_effect_{kind}", src


MUTATION_GENERATORS: List[Callable[[random.Random], Tuple[str, str]]] = [
    mut_i64_add_overflow,
    mut_i64_sub_overflow,
    mut_i64_mul_overflow,
    mut_i64_neg_min_overflow,
    mut_div_by_zero,
    mut_shift_negative,
    mut_shift_ge_64,
    mut_u8_narrowing_hi,
    mut_u8_narrowing_neg,
    mut_array_oob,
    mut_slice_oob,
    mut_slice_sub_inverted,
    mut_view_slice_mutate,
    mut_rodata_slice_mutate,
    mut_payload_enum_launder,
    mut_struct_param_launder,
    mut_uaf_if,
    mut_uaf_match,
    mut_uaf_while,
    mut_uaf_derived_slice,
    mut_linear_leak_shadow,
    mut_linear_leak_assign,
    mut_linear_double_consume,
    mut_non_exhaustive_match,
    mut_missing_effect,
]


def generate_adversarial_program(mut_id: int, seed: int) -> Tuple[str, str]:
    rng = random.Random(seed * 2000003 + mut_id)
    gen = MUTATION_GENERATORS[mut_id % len(MUTATION_GENERATORS)]
    kind, src = gen(rng)
    return kind, f"// Adversarial mutation #{mut_id}: {kind} (seed={seed})\n" + src.lstrip()


# ============================================================================
# Part 3: Parallel Execution Harness
# ============================================================================

@dataclass
class DiffResult:
    case_id: int
    ok: bool
    stage: str
    detail: str
    src: str


@dataclass
class MutResult:
    mut_id: int
    kind: str
    rejected: bool
    parse_error: bool
    detail: str
    src: str


def run_diff_case(case_id: int, seed: int, wordc: str) -> DiffResult:
    src = generate_valid_program(case_id, seed)
    with tempfile.TemporaryDirectory(prefix=f"wdf_{case_id}_") as td:
        src_path = os.path.join(td, "prog.word")
        x64_path = os.path.join(td, "prog_x64")
        wasm_path = os.path.join(td, "prog.wasm")
        with open(src_path, "w", encoding="utf-8") as f:
            f.write(src)

        # 1. Verify (--no-cache)
        v = subprocess.run(
            [wordc, "verify", src_path, "--no-cache"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=30,
        )
        if v.returncode != 0:
            return DiffResult(
                case_id, False, "verify",
                f"verify failed (rc={v.returncode}): {v.stdout.strip()} {v.stderr.strip()}",
                src,
            )

        # 2. Build linux-x64 (--release --no-cache)
        bx = subprocess.run(
            [wordc, "build", src_path, "-o", x64_path, "--target=linux-x64", "--release", "--no-cache"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=30,
        )
        if bx.returncode != 0:
            return DiffResult(
                case_id, False, "build_x64",
                f"x64 build failed (rc={bx.returncode}): {bx.stdout.strip()} {bx.stderr.strip()}",
                src,
            )

        # 3. Build wasm32 (--release --no-cache)
        bw = subprocess.run(
            [wordc, "build", src_path, "-o", wasm_path, "--target=wasm32", "--release", "--no-cache"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=30,
        )
        if bw.returncode != 0:
            return DiffResult(
                case_id, False, "build_wasm",
                f"wasm32 build failed (rc={bw.returncode}): {bw.stdout.strip()} {bw.stderr.strip()}",
                src,
            )

        # 4. Run linux-x64 binary
        rx = subprocess.run(
            [x64_path],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=10,
        )
        if rx.returncode < 0:
            return DiffResult(
                case_id, False, "run_x64",
                f"x64 crashed with signal {-rx.returncode}",
                src,
            )
        x64_exit = rx.returncode

        # 5. Run wasm32 binary via node
        node_script = (
            "const fs = require('fs');"
            f"const buf = fs.readFileSync({wasm_path!r});"
            "WebAssembly.instantiate(buf).then(r => console.log(r.instance.exports.main().toString()));"
        )
        rw = subprocess.run(
            ["node", "-e", node_script],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=15,
        )
        if rw.returncode != 0:
            return DiffResult(
                case_id, False, "run_wasm",
                f"wasm32 execution failed (rc={rw.returncode}): {rw.stderr.strip()}",
                src,
            )
        try:
            wasm_ret = int(rw.stdout.strip())
        except ValueError:
            return DiffResult(
                case_id, False, "parse_wasm",
                f"unexpected wasm output: {rw.stdout!r}",
                src,
            )

        wasm_exit = wasm_ret & 0xFF
        if x64_exit != wasm_exit:
            return DiffResult(
                case_id, False, "parity_mismatch",
                f"MISMATCH! x64_exit={x64_exit} != (wasm_ret={wasm_ret} & 0xff == {wasm_exit})",
                src,
            )
        return DiffResult(case_id, True, "ok", f"exit={x64_exit}", src)


def run_mutation_case(mut_id: int, seed: int, wordc: str) -> MutResult:
    kind, src = generate_adversarial_program(mut_id, seed)
    with tempfile.TemporaryDirectory(prefix=f"wmut_{mut_id}_") as td:
        src_path = os.path.join(td, "mut.word")
        with open(src_path, "w", encoding="utf-8") as f:
            f.write(src)
        v = subprocess.run(
            [wordc, "verify", src_path, "--no-cache"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=30,
        )
        combined = (v.stdout + "\n" + v.stderr).strip()
        is_parse_err = ("parse error" in combined.lower()) or ("unexpected token" in combined.lower())
        if v.returncode == 0:
            return MutResult(mut_id, kind, False, False, "SOUNDNESS ESCAPE: verify returned 0!", src)
        return MutResult(mut_id, kind, True, is_parse_err, combined.splitlines()[0] if combined else "rejected", src)


def main() -> int:
    parser = argparse.ArgumentParser(description="WORD v2.1 Differential Fuzzer & Soundness Harness")
    parser.add_argument("--cases", type=int, default=300, help="Number of differential fuzz cases (default: 300)")
    parser.add_argument("--mutations", type=int, default=120, help="Number of adversarial mutations (default: 120)")
    parser.add_argument("--seed", type=int, default=2026, help="Deterministic RNG seed (default: 2026)")
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 4, 8), help="Parallel worker threads")
    parser.add_argument("--wordc", type=str, default=WORDC, help="Path to wordc binary")
    args = parser.parse_args()

    if not os.path.isfile(args.wordc):
        print(f"ERROR: wordc binary not found at {args.wordc}", file=sys.stderr)
        return 2
    if shutil.which("node") is None:
        print("ERROR: `node` not found in PATH", file=sys.stderr)
        return 2

    t0 = time.monotonic()
    print(f"[diff_fuzz] Starting: cases={args.cases}, mutations={args.mutations}, seed={args.seed}, jobs={args.jobs}")

    # Phase 1: Differential Fuzzing
    diff_passed = 0
    diff_failed: List[DiffResult] = []
    t_diff_start = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(run_diff_case, i, args.seed, args.wordc) for i in range(args.cases)]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            if res.ok:
                diff_passed += 1
            else:
                diff_failed.append(res)
    diff_failed.sort(key=lambda r: r.case_id)
    t_diff = time.monotonic() - t_diff_start
    print(f"[diff_fuzz] Differential (linux-x64 == wasm32): {diff_passed}/{args.cases} passed in {t_diff:.2f}s")

    # Phase 2: Adversarial Soundness Mutations
    mut_rejected = 0
    mut_escaped: List[MutResult] = []
    mut_parse_errs: List[MutResult] = []
    t_mut_start = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(run_mutation_case, i, args.seed, args.wordc) for i in range(args.mutations)]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            if res.rejected:
                mut_rejected += 1
                if res.parse_error:
                    mut_parse_errs.append(res)
            else:
                mut_escaped.append(res)
    mut_escaped.sort(key=lambda r: r.mut_id)
    mut_parse_errs.sort(key=lambda r: r.mut_id)
    t_mut = time.monotonic() - t_mut_start
    print(
        f"[diff_fuzz] Adversarial Soundness: {mut_rejected}/{args.mutations} rejected "
        f"(parse_errors={len(mut_parse_errs)}) in {t_mut:.2f}s"
    )

    total_elapsed = time.monotonic() - t0
    print(f"[diff_fuzz] Total elapsed: {total_elapsed:.2f}s")

    if diff_failed:
        first = diff_failed[0]
        Path(REPRO_PATH).write_text(first.src, encoding="utf-8")
        print(f"\n[FAIL] {len(diff_failed)} differential failures! First failure saved to {REPRO_PATH}:")
        for r in diff_failed[:10]:
            print(f"  - case #{r.case_id} [{r.stage}]: {r.detail}")
        return 1

    if mut_escaped:
        first = mut_escaped[0]
        Path(REPRO_PATH).write_text(first.src, encoding="utf-8")
        print(f"\n[FAIL] {len(mut_escaped)} adversarial soundness escapes! First escape saved to {REPRO_PATH}:")
        for r in mut_escaped[:10]:
            print(f"  - mut #{r.mut_id} [{r.kind}]: {r.detail}")
        return 1

    if mut_parse_errs:
        print(f"\n[WARN] {len(mut_parse_errs)} mutations failed with parse errors instead of verifier errors:")
        for r in mut_parse_errs[:10]:
            print(f"  - mut #{r.mut_id} [{r.kind}]: {r.detail}")
        return 1

    print("[diff_fuzz] ALL CHECKS PASSED (100% x64==wasm32 parity & 100% adversarial rejection)!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
