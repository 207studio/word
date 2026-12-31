#!/usr/bin/env python3
"""
WORD multi-oracle differential fuzzer and adversarial soundness harness.

Oracles: `wordc run --interp`, macOS arm64 native, Linux arm64 / x64 (direct on a
matching host, otherwise docker) and wasm32 (node). Every oracle is probed at
start; an unavailable oracle is reported and never counted.

Every compiled oracle is built twice, as `<oracle>/fast` (default `wordc build`)
and `<oracle>/release` (`wordc build --release`, the optimizer pipeline), and all
outcomes must equal the interpreter reference. The release oracle is on by
default, `--no-release` turns it off, and a run that requests it but compares no
release artifact fails.

Pure Python 3 stdlib, deterministic --seed, one RNG per case.
"""

import argparse
import concurrent.futures
import io
import json
import math
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
I64_MAX = 9223372036854775807
I64_MIN = -9223372036854775808


# ============================================================================
# Part 1: Randomized Valid WORD Program Generator
# ============================================================================

INT_BITS = {
    "i8": 8, "i16": 16, "i32": 32, "i64": 64,
    "u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64,
}
INT_TYPES = list(INT_BITS)
FLOAT_TYPES = ["f32", "f64"]
INTERESTING = [
    0, 1, -1, 2, 7, 127, 128, -128, -129, 255, 256, 32767, 32768, -32768,
    65535, 65536, 16777217, 2147483647, 2147483648, -2147483648, 4294967295,
    4294967296, 9007199254740993, I64_MAX, I64_MIN, I64_MAX - 1, I64_MIN + 1,
]
FLOAT_LITS = [
    "0.0", "-0.0", "1.0", "-1.5", "0.1", "3.0", "0.5", "2.5", "100.25",
    "16777217.0", "4294967296.0", "9223372036854775807.0", "1.0e10",
    "1.0e38", "-1.0e300", "1.0e-40",
]


def is_signed(t: str) -> bool:
    return t[0] == "i"


def bounds(t: str) -> Tuple[int, int]:
    b = INT_BITS[t]
    if is_signed(t):
        return -(1 << (b - 1)), (1 << (b - 1)) - 1
    return 0, (1 << b) - 1


def cast_expr(rng: random.Random, e: str, src: str, dst: str) -> str:
    slo, shi = bounds(src)
    dlo, dhi = bounds(dst)
    if dlo <= slo and shi <= dhi:
        return f"({e} as {dst})"
    if not is_signed(dst) and dhi <= shi and dhi <= I64_MAX and rng.random() < 0.5:
        return f"(({e} & {dhi}) as {dst})"
    inner = e
    if slo < dlo:
        inner = f"max({inner}, {dlo})"
    if shi > dhi:
        inner = f"min({inner}, {min(dhi, I64_MAX)})"
    return f"({inner} as {dst})"


def float_cast_helper(src: str, dst: str) -> str:
    lo, hi = bounds(dst)
    return (f"fn cast_{src}_{dst}(v: {src}) -> {dst} {{\n"
            f"    if v >= {lo}.0 && v < {hi + 1}.0 {{ ret v as {dst}; }}\n"
            "    ret 0;\n}")


class Body:
    def __init__(self, rng: random.Random):
        self.rng = rng
        self.lines: List[str] = []
        self.n = 0

    def name(self, prefix: str = "v") -> str:
        self.n += 1
        return f"{prefix}{self.n}"

    def add(self, line: str) -> None:
        self.lines.append("    " + line)

    def mix(self, expr: str) -> None:
        self.add(f"h = wrapping_add(wrapping_mul(h, 1000003), {expr});")

    def mix_int(self, e: str, t: str) -> None:
        if t in ("u64", "usize"):
            self.mix(f"(min({e} >> 32, 4294967295) as i64)")
            self.mix(f"(min({e} & 4294967295, 4294967295) as i64)")
        elif t == "i64":
            self.mix(e)
        else:
            self.mix(f"({e} as i64)")

    def mix_float(self, e: str, t: str) -> None:
        self.mix(f"cast_{t}_i64({e})")
        self.mix(f"cast_{t}_i64({e} * 1048576.0)")
        self.mix(f"cast_{t}_i64(1.0 / {e})")
        self.mix_bool(f"{e} != {e}")

    def mix_bool(self, cond: str) -> None:
        a, b = self.rng.randint(1, 99), self.rng.randint(100, 199)
        self.add(f"if {cond} {{ h = wrapping_add(wrapping_mul(h, 31), {a}); }} "
                 f"else {{ h = wrapping_add(wrapping_mul(h, 31), {b}); }}")

    def render(self, sig: str) -> str:
        return (f"{sig}\n{{\n    let h: i64 = 17;\n" + "\n".join(self.lines)
                + "\n    ret h;\n}")


def int_lit(rng: random.Random, t: str) -> str:
    lo, hi = bounds(t)
    hi = min(hi, I64_MAX)
    pool = [v for v in INTERESTING if lo <= v <= hi]
    if rng.random() < 0.6:
        return str(rng.choice(pool))
    return str(rng.randint(max(lo, -100000), min(hi, 100000)))


def seed_var(b: Body, t: str, source: str) -> str:
    v = b.name()
    b.add(f"let {v}: {t} = {cast_expr(b.rng, source, 'i64', t)};")
    return v


def int_op(b: Body, t: str, pool: Dict[str, List[str]]) -> None:
    rng = b.rng
    lo, hi = bounds(t)
    a = rng.choice(pool[t])
    c = rng.choice(pool[t])
    bits = INT_BITS[t]
    v = b.name()
    kind = rng.choice([
        "wrap", "wrap", "checked", "checked", "div", "bit", "shift", "shift",
        "minmax", "neg", "cast", "cast", "cmp", "branch",
    ])

    def narrow(e: str) -> str:
        return f"((({e}) & 255) as u8)" if t == "u8" else e

    if kind == "wrap":
        op = rng.choice(["add", "sub", "mul"])
        rhs = c if rng.random() < 0.7 else int_lit(rng, t)
        e = narrow(f"wrapping_{op}({a}, {rhs})")
    elif kind == "checked":
        op = rng.choice(["+", "-", "*"])
        k = math.isqrt(hi) if op == "*" else min(hi // 2, I64_MAX)
        if is_signed(t):
            e = f"min(max({a}, -{k}), {k}) {op} min(max({c}, -{k}), {k})"
        elif op == "-":
            e = f"sat_sub({a}, {c})"
        else:
            e = f"min({a}, {k}) {op} min({c}, {k})"
    elif kind == "div":
        op = rng.choice(["/", "%"])
        k = min(hi, rng.choice([3, 10, 127, I64_MAX]))
        shape = rng.choice(["pos", "neg", "minus_one"]) if is_signed(t) else "pos"
        if shape == "pos":
            e = f"{a} {op} min(max({c}, 1), {k})"
        elif shape == "neg":
            e = f"{a} {op} max(min({c}, -2), {lo})"
        else:
            e = f"max({a}, {lo + 1}) {op} -1"
    elif kind == "bit":
        op = rng.choice(["&", "|", "^"])
        rhs = c if rng.random() < 0.7 else int_lit(rng, t)
        e = narrow(f"{a} {op} {rhs}")
    elif kind == "shift":
        op = rng.choice(["<<", ">>"])
        amount = str(rng.randrange(bits)) if rng.random() < 0.5 else f"({c} & {bits - 1})"
        e = narrow(f"{a} {op} {amount}")
    elif kind == "minmax":
        which = rng.choice(["min", "max", "sat_sub"])
        rhs = f"max({c}, 0)" if which == "sat_sub" and is_signed(t) else c
        e = f"{which}({a}, {rhs})"
    elif kind == "neg":
        e = f"-max({a}, {lo + 1})" if is_signed(t) else narrow(f"wrapping_sub(0, {a})")
    elif kind == "cast":
        src = rng.choice(list(pool))
        e = cast_expr(rng, rng.choice(pool[src]), src, t)
    elif kind == "cmp":
        op1 = rng.choice(["<", "<=", ">", ">=", "==", "!="])
        op2 = rng.choice(["<", "<=", ">", ">=", "==", "!="])
        join = rng.choice(["&&", "||"])
        flag = b.name("b")
        b.add(f"let {flag}: bool = {a} {op1} {c} {join} !({c} {op2} {int_lit(rng, t)});")
        b.mix_bool(flag)
        return
    else:
        e = None
    if e is None:
        op = rng.choice(["<", ">", "=="])
        b.add(f"let {v}: {t} = {a};")
        b.add(f"if {a} {op} {c} {{ {v} = {c}; }} else if {c} > {int_lit(rng, t)} "
              f"{{ {v} = {narrow(f'wrapping_add({a}, {c})')}; }}")
    else:
        b.add(f"let {v}: {t} = {e};")
    pool[t].append(v)
    b.mix_int(v, t)


def feat_ints(rng: random.Random, p: str) -> str:
    b = Body(rng)
    types = rng.sample(INT_TYPES, 3)
    pool: Dict[str, List[str]] = {}
    for t in types:
        pool[t] = [seed_var(b, t, "s"), seed_var(b, t, "t")]
        lit = b.name()
        b.add(f"let {lit}: {t} = {int_lit(rng, t)};")
        pool[t].append(lit)
    for _ in range(rng.randint(8, 13)):
        int_op(b, rng.choice(types), pool)
    return b.render(f"fn {p}(s: i64, t: i64, log: i64) -> i64")


def feat_floats(rng: random.Random, p: str) -> str:
    b = Body(rng)
    t = rng.choice(FLOAT_TYPES)
    other = "f64" if t == "f32" else "f32"
    pool: List[str] = []
    ints: Dict[str, str] = {}
    for src in ("s", "t"):
        it = rng.choice(INT_TYPES)
        iv = seed_var(b, it, src)
        ints[iv] = it
        v = b.name("f")
        b.add(f"let {v}: {t} = {iv} as {t};")
        pool.append(v)
    for _ in range(2):
        v = b.name("f")
        b.add(f"let {v}: {t} = {rng.choice(FLOAT_LITS)};")
        pool.append(v)
    for _ in range(rng.randint(6, 10)):
        a, c = rng.choice(pool), rng.choice(pool)
        kind = rng.choice(["arith", "arith", "arith", "neg", "cmp", "toint", "round"])
        v = b.name("f")
        if kind == "arith":
            b.add(f"let {v}: {t} = {a} {rng.choice(['+', '-', '*', '/'])} {c};")
        elif kind == "neg":
            b.add(f"let {v}: {t} = -{a};")
        elif kind == "cmp":
            b.mix_bool(f"{a} {rng.choice(['<', '<=', '>', '>=', '==', '!='])} {c}")
            continue
        elif kind == "toint":
            it = rng.choice(INT_TYPES)
            iv = b.name()
            b.add(f"let {iv}: {it} = cast_{t}_{it}({a});")
            b.mix_int(iv, it)
            b.add(f"let {v}: {t} = {iv} as {t};")
        else:
            w = b.name("w")
            b.add(f"let {w}: {other} = {a} as {other};")
            b.add(f"let {v}: {t} = {w} as {t};")
        pool.append(v)
        b.mix_float(v, t)
    return b.render(f"fn {p}(s: i64, t: i64, log: i64) -> i64")


def wrap_add_expr(t: str, a: str, c: str) -> str:
    e = f"wrapping_add({a}, {c})"
    return f"((({e}) & 255) as u8)" if t == "u8" else e


def feat_struct_generic(rng: random.Random, p: str) -> str:
    t = rng.choice(INT_TYPES)
    u = rng.choice(INT_TYPES)
    P = p.upper()
    decls = f"""
struct {P}Pair<A, B> {{
    a: A,
    b: B
}}

struct {P}Acc {{
    n: i64,
    w: {t}
}}

fn {p}_pick<T>(first: bool, x: T, y: T) -> T {{
    if first {{
        ret x;
    }}
    ret y;
}}

fn {p}_first<A, B>(view pr: {P}Pair<A, B>) -> view A {{
    ret pr.a;
}}

fn {p}_upd(inout acc: {P}Acc, d: {t}) {{
    acc.w = {wrap_add_expr(t, 'acc.w', 'd')};
    acc.n = wrapping_add(wrapping_mul(acc.n, {rng.randint(3, 999)}), acc.w as i64);
}}

fn {p}_read(view acc: {P}Acc) -> i64 {{
    ret acc.n ^ {rng.randint(1, 100000)};
}}
"""
    if t in ("u64", "usize"):
        decls = decls.replace("acc.w as i64", "min(acc.w >> 32, 4294967295) as i64")
    b = Body(rng)
    x = seed_var(b, t, "s")
    y = seed_var(b, t, "t")
    z = seed_var(b, u, "s")
    b.add(f"let acc = {P}Acc {{ n: t, w: {x} }};")
    b.add(f"{p}_upd(acc, {y});")
    b.add(f"let pr: {P}Pair<{P}Acc, {u}> = {P}Pair {{ a: acc, b: {z} }};")
    b.add(f"{p}_upd(pr.a, {x});")
    b.mix(f"{p}_read({p}_first(pr))")
    b.mix(f"{p}_first(pr).n")
    b.add(f"let c: {t} = {p}_pick(s < t, {x}, {y});")
    b.mix_int("c", t)
    b.add(f"let d: {u} = {p}_pick::<{u}>(s > {rng.randint(-50, 50)}, pr.b, {int_lit(rng, u)});")
    b.mix_int("d", u)
    b.add(f"let q: {P}Pair<{t}, f64> = {P}Pair {{ a: c, b: t as f64 }};")
    b.add(f"let e: {t} = q.a;")
    b.mix_int("e", t)
    b.mix("cast_f64_i64(q.b)")
    return decls.strip() + "\n\n" + b.render(f"fn {p}(s: i64, t: i64, log: i64) -> i64")


def feat_enum_match(rng: random.Random, p: str) -> str:
    t = rng.choice(["i8", "i16", "i32", "u8", "u16", "u32"])
    P = p.upper()
    k = rng.randint(1, 1000)
    decls = f"""
struct {P}Pt {{
    x: i64,
    y: {t}
}}

enum {P}Ev {{
    Num(i64) = 1,
    Small({t}) = 2,
    Fl(f64) = 3,
    Rec({P}Pt) = 4,
    Nil = 5
}}

enum {P}Opt<T> {{
    Some(T),
    None
}}

fn {p}_make(sel: i64, v: i64) -> {P}Ev {{
    let which: i64 = sel & 7;
    if which == 0 {{
        ret {P}Ev::Num(v);
    }}
    if which == 1 {{
        ret {P}Ev::Small({cast_expr(rng, 'v', 'i64', t)});
    }}
    if which == 2 {{
        ret {P}Ev::Fl(v as f64);
    }}
    if which < 6 {{
        ret {P}Ev::Rec({P}Pt {{ x: v, y: {cast_expr(rng, 'v', 'i64', t)} }});
    }}
    ret {P}Ev::Nil;
}}

fn {p}_eval(e: {P}Ev) -> i64 {{
    match e {{
        {P}Ev::Num(n) => {{ ret wrapping_add(n, {k}); }}
        {P}Ev::Small(m) => {{ ret (m as i64) ^ {k}; }}
        {P}Ev::Fl(f) => {{ ret cast_f64_i64(f * 0.5); }}
        {P}Ev::Rec(r) => {{ ret wrapping_mul(r.x, {k}) ^ (r.y as i64); }}
        {P}Ev::Nil => {{ ret -{k}; }}
    }}
}}

fn {p}_or<T>(o: {P}Opt<T>, d: T) -> T {{
    match o {{
        {P}Opt::Some(v) => {{ ret v; }}
        {P}Opt::None => {{ ret d; }}
    }}
}}
"""
    b = Body(rng)
    for i in range(rng.randint(3, 6)):
        sel = rng.choice([f"wrapping_add(s, {i})", f"(t ^ {rng.randint(0, 7)})", str(i)])
        arg = rng.choice(["s", "t", "h", str(rng.choice(INTERESTING))])
        b.add(f"let e{i}: {P}Ev = {p}_make({sel}, {arg});")
        b.mix(f"{p}_eval(e{i})")
    b.add(f"let e: {P}Ev = {p}_make(t, s);")
    b.add("let m: i64 = match e {")
    b.add(f"    {P}Ev::Num(n) => n,")
    b.add(f"    {P}Ev::Small(q) => q as i64,")
    b.add(f"    {P}Ev::Fl(f) => cast_f64_i64(f),")
    b.add(f"    {P}Ev::Rec(r) => r.x,")
    b.add(f"    {P}Ev::Nil => {k}")
    b.add("};")
    b.mix("m")
    x = seed_var(b, t, "s")
    b.add(f"let o: {P}Opt<{t}> = {P}Opt::Some({x});")
    b.add(f"let n: {P}Opt<{t}> = {P}Opt::None;")
    b.add(f"let d: {t} = {int_lit(rng, t)};")
    b.add(f"let r1: {t} = {p}_or(o, d);")
    b.add(f"let r2: {t} = {p}_or(n, d);")
    b.mix_int("r1", t)
    b.mix_int("r2", t)
    b.add(f"let lit: i64 = match t & 3 {{ 0 => {rng.randint(0, 99)}, 1 => {rng.randint(100, 199)}, _ => s }};")
    b.mix("lit")
    return decls.strip() + "\n\n" + b.render(f"fn {p}(s: i64, t: i64, log: i64) -> i64")


def feat_slices(rng: random.Random, p: str) -> str:
    t = rng.choice(INT_TYPES)
    n = rng.choice([4, 8])
    decls = f"""
fn {p}_bump(inout x: {t}, d: {t}) {{
    x = {wrap_add_expr(t, 'x', 'd')};
}}

fn {p}_fold(view xs: Slice<{t}>) -> i64 {{
    let h: i64 = 5;
    for i in 0..xs.len {{
        let e: {t} = xs[i];
MIX
    }}
    ret h;
}}
"""
    inner = Body(rng)
    inner.mix_int("e", t)
    decls = decls.replace("MIX", "\n".join("    " + line for line in inner.lines))
    b = Body(rng)
    x = seed_var(b, t, "s")
    y = seed_var(b, t, "t")
    elems = [rng.choice([x, y, int_lit(rng, t)]) for _ in range(n)]
    b.add(f"let arr: [{t}; {n}] = [{', '.join(elems)}];")
    b.add(f"let i: usize = (s & {n - 1}) as usize;")
    b.add(f"let j: usize = (t & {n - 1}) as usize;")
    b.add(f"arr[i] = {wrap_add_expr(t, 'arr[j]', x)};")
    b.add(f"{p}_bump(arr[j], {y});")
    b.add(f"let tmp: {t} = arr[i];")
    b.add("arr[i] = arr[j];")
    b.add("arr[j] = tmp;")
    off = rng.randrange(0, n - 1)
    ln = rng.randint(2, n - off)
    b.add(f"let s1: Slice<{t}> = slice.from_array(arr, {off}, {ln});")
    lo = rng.randrange(0, ln)
    hi = rng.randint(lo + 1, ln)
    b.add(f"let s2: Slice<{t}> = slice.sub(s1, {lo}, {hi});")
    b.add(f"let all: Slice<{t}> = slice.from_array(arr, 0, {n});")
    b.mix(f"{p}_fold(all)")
    b.mix(f"{p}_fold(s1)")
    b.mix(f"{p}_fold(s2)")
    b.add(f"let first: {t} = s2[0];")
    b.mix_int("first", t)
    b.mix("(s2.len as i64)")
    return decls.strip() + "\n\n" + b.render(f"fn {p}(s: i64, t: i64, log: i64) -> i64")


def feat_loops(rng: random.Random, p: str) -> str:
    t = rng.choice(INT_TYPES)
    n = rng.randint(2, 40)
    depth = rng.randint(2, 10)
    decls = f"""
fn {p}_rec(n: i64, x: i64) -> i64
    req n >= 0 && n <= {depth}
    dec n
{{
    if n == 0 {{
        ret x;
    }}
    let r = {p}_rec(n - 1, wrapping_add(wrapping_mul(x, {rng.randint(3, 99)}), n));
    ret r ^ (x >> {rng.randint(1, 63)});
}}
"""
    b = Body(rng)
    x = seed_var(b, t, "s")
    y = seed_var(b, t, "t")
    b.add(f"let acc: {t} = {x};")
    b.add("let i: i64 = 0;")
    b.add(f"while i < {n}")
    b.add(f"    inv i >= 0 && i <= {n}")
    b.add(f"    dec {n} - i")
    b.add("{")
    op = rng.choice(["add", "sub", "mul"])
    e = f"wrapping_{op}(acc, {y})"
    b.add(f"    acc = {f'((({e}) & 255) as u8)' if t == 'u8' else e};")
    b.add(f"    if (i & {rng.choice([1, 3, 7])}) == 0 {{ acc = {'((acc ^ ' + x + ') & 255) as u8' if t == 'u8' else 'acc ^ ' + x}; }}")
    b.add("    i = i + 1;")
    b.add("}")
    b.mix_int("acc", t)
    outer = rng.randint(1, 6)
    dots = rng.choice(["..", "..="])
    b.add(f"for a in 0{dots}{outer} {{")
    b.add(f"    for c in a..{outer + rng.randint(0, 3)} {{")
    b.add("        h = wrapping_add(wrapping_mul(h, 33), wrapping_add(a, wrapping_mul(c, t)));")
    b.add("    }")
    b.add("}")
    b.mix(f"{p}_rec({depth}, s)")
    return decls.strip() + "\n\n" + b.render(f"fn {p}(s: i64, t: i64, log: i64) -> i64")


def feat_drop(rng: random.Random, p: str) -> str:
    P = p.upper()

    def make(tag) -> str:
        return f"{P}Tr {{ log: wrapping_add(log, 0), tag: {tag} }}"

    def tag() -> str:
        return str(rng.randint(1, 1000))

    decls = f"""
struct {P}Tr {{
    log: i64,
    tag: i64
}}

drop {P}Tr(self) eff {{ raw_mem }} {{
    mem.store_i64(self.log, 0, wrapping_add(wrapping_mul(mem.load_i64(self.log, 0), 131), self.tag));
}}

struct {P}Two {{
    x: {P}Tr,
    y: {P}Tr
}}

enum {P}Holder {{
    Full({P}Tr),
    Empty
}}

fn {p}_absorb(own v: {P}Tr) eff {{ raw_mem }} {{
}}

fn {p}_give(log: i64, k: i64) -> {P}Tr eff {{ raw_mem }} {{
    let spare = {make(tag())};
    ret {make('k')};
}}

fn {p}_early(log: i64, k: i64) -> i64 eff {{ raw_mem }} {{
    let a = {make(tag())};
    if (k & 1) == 0 {{
        let b = {make(tag())};
        ret 1;
    }}
    let c = {make(tag())};
    ret 2;
}}
"""
    b = Body(rng)
    count = 0
    for _ in range(rng.randint(3, 7)):
        count += 1
        kind = rng.choice(["plain", "block", "absorb", "give", "two", "enum", "loop", "early", "assign"])
        v = f"d{count}"
        if kind == "plain":
            b.add(f"let {v} = {make(tag())};")
        elif kind == "block":
            b.add(f"if s > {rng.randint(-100, 100)} {{")
            b.add(f"    let {v} = {make(tag())};")
            b.add(f"    let {v}b = {make(tag())};")
            b.add("}")
        elif kind == "absorb":
            b.add(f"let {v} = {make(tag())};")
            b.add(f"let {v}b = {make(tag())};")
            b.add(f"{p}_absorb({v});")
        elif kind == "give":
            b.add(f"let {v}: {P}Tr = {p}_give(log, {tag()});")
        elif kind == "two":
            b.add("if true {")
            b.add(f"    let {v} = {P}Two {{ x: {make(tag())}, y: {make(tag())} }};")
            b.add("}")
        elif kind == "enum":
            b.add("if true {")
            b.add(f"    let {v}: {P}Holder = {P}Holder::Full({make(tag())});")
            b.add("}")
        elif kind == "loop":
            b.add(f"for i{count} in 0..{rng.randint(1, 5)} {{")
            b.add(f"    let {v} = {make(f'i{count}')};")
            b.add("}")
        elif kind == "early":
            b.mix(f"{p}_early(log, wrapping_add(t, {count}))")
        else:
            b.add(f"let {v} = {make(tag())};")
            b.add(f"{v} = {make(tag())};")
        b.mix("mem.load_i64(log, 0)")
    scope = b.render(f"fn {p}_scope(s: i64, t: i64, log: i64) -> i64\n    eff {{ raw_mem }}")
    outer = f"""
fn {p}(s: i64, t: i64, log: i64) -> i64
    eff {{ raw_mem }}
{{
    let h: i64 = {p}_scope(s, t, log);
    ret wrapping_add(wrapping_mul(h, 1000003), mem.load_i64(log, 0));
}}
"""
    return decls.strip() + "\n\n" + scope + "\n\n" + outer.strip()


FEATURE_GENERATORS = [
    ("ints", feat_ints),
    ("floats", feat_floats),
    ("struct_generic", feat_struct_generic),
    ("enum_match", feat_enum_match),
    ("slices", feat_slices),
    ("loops", feat_loops),
    ("drop", feat_drop),
]


@dataclass
class Program:
    case_id: int
    body: str

    def io_source(self) -> str:
        return (self.body + "\n\nfn main() -> i64\n    eff { io, mem, raw_mem }\n{\n"
                "    let r: i64 = compute();\n    io.print_i64(r);\n    ret r & 255;\n}\n")

    def wasm_source(self) -> str:
        return (self.body + "\n\nfn main() -> i64\n    eff { mem, raw_mem }\n{\n"
                "    ret compute();\n}\n")


def generate_valid_program(case_id: int, seed: int) -> Program:
    rng = random.Random(seed * 1000003 + case_id)
    primary = case_id % len(FEATURE_GENERATORS)
    others = [i for i in range(len(FEATURE_GENERATORS)) if i != primary]
    chosen = [primary] + rng.sample(others, rng.randint(1, 3))
    chosen.append(rng.randrange(len(FEATURE_GENERATORS)))
    rng.shuffle(chosen)

    decls: List[str] = []
    calls: List[str] = []
    for slot, index in enumerate(chosen):
        name, gen = FEATURE_GENERATORS[index]
        code = gen(rng, f"g{slot}{name[0]}")
        decls.append(code.strip())
        s = rng.choice(INTERESTING + [rng.randint(I64_MIN, I64_MAX)] * 6)
        t = rng.choice(INTERESTING + [rng.randint(-1000, 1000)] * 6)
        chain = "h" if rng.random() < 0.3 else str(s)
        calls.append(f"g{slot}{name[0]}({chain}, {t}, log)")

    casts = set(re.findall(r"cast_(f32|f64)_(\w+)\(", "\n".join(decls)))
    decls.extend(float_cast_helper(src, dst) for src, dst in sorted(casts))

    lines = [
        "fn compute() -> i64",
        "    eff { mem, raw_mem }",
        "{",
        "    let log = mem.alloc(8);",
        "    mem.store_i64(log, 0, 1);",
        "    let h: i64 = 17;",
    ]
    for i, call in enumerate(calls):
        lines.append(f"    let r{i}: i64 = {call};")
        lines.append(f"    h = wrapping_add(wrapping_mul(h, 1000003), r{i});")
    lines += [
        "    h = wrapping_add(wrapping_mul(h, 1000003), mem.load_i64(log, 0));",
        "    mem.free(log, 8);",
        "    ret h;",
        "}",
    ]
    header = f"// Differential fuzz case #{case_id} (seed={seed})\n"
    return Program(case_id, header + "\n\n".join(decls) + "\n\n" + "\n".join(lines))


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
fn clash(inout a: Boxed, inout b: Boxed) -> i64 {{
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
# Part 3: Oracles
# ============================================================================

DOCKER_PLATFORMS = {"linux-arm64": ("linux/arm64", ("aarch64", "arm64")),
                    "linux-x64": ("linux/amd64", ("x86_64", "amd64"))}
ORACLE_NAMES = ["interp", "macos-arm64", "linux-arm64", "linux-x64", "wasm32"]
INT_LINE = re.compile(r"-?\d+")
NODE_RUNNER = """
const fs = require("fs");
(async () => {
  for (const file of process.argv.slice(1)) {
    let out;
    try {
      const m = await WebAssembly.instantiate(fs.readFileSync(file));
      out = "ok " + m.instance.exports.main().toString();
    } catch (e) {
      out = "err " + String(e).replace(/\\s+/g, " ");
    }
    process.stdout.write(file + "\\t" + out + "\\n");
  }
})();
"""


@dataclass
class Outcome:
    ok: bool
    value: Optional[int] = None
    error: str = ""
    built: bool = True


def variants(oracle: str, release: bool) -> List[str]:
    if oracle == "interp":
        return [oracle]
    return [f"{oracle}/fast"] + ([f"{oracle}/release"] if release else [])


def sh(cmd: List[str], cwd: Optional[str] = None, timeout: int = 60,
       env: Optional[dict] = None, data: Optional[bytes] = None) -> Tuple[Optional[int], str, str]:
    try:
        r = subprocess.run(cmd, cwd=cwd, env=env, input=data, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, "", f"timeout after {timeout}s"
    except OSError as e:
        return None, "", str(e)
    return r.returncode, r.stdout.decode("utf-8", "replace"), r.stderr.decode("utf-8", "replace")


def brief(*texts: str) -> str:
    return " ".join(" ".join(t.split()) for t in texts if t).strip()[:400]


def io_outcome(rc: Optional[int], out: str, err: str) -> Outcome:
    values = [line for line in out.splitlines() if INT_LINE.fullmatch(line)]
    if rc is None or len(values) != 1:
        return Outcome(False, error=f"rc={rc} {brief(out, err)}")
    value = int(values[0])
    if rc != value & 255:
        return Outcome(False, value, f"exit code {rc} != value & 255 = {value & 255}")
    return Outcome(True, value)


def docker_env() -> dict:
    env = dict(os.environ)
    sock = Path.home() / ".colima" / "default" / "docker.sock"
    if "DOCKER_HOST" not in env and sock.exists():
        env["DOCKER_HOST"] = f"unix://{sock}"
    return env


class Runner:
    def __init__(self, wordc: str, jobs: int):
        self.wordc = wordc
        self.jobs = jobs

    def parallel(self, fn: Callable, items: list) -> list:
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as ex:
            return list(ex.map(fn, items))

    def verify(self, prog: Program, work: str) -> Tuple[bool, str]:
        path = os.path.join(work, f"c{prog.case_id}.word")
        Path(path).write_text(prog.io_source(), encoding="utf-8")
        rc, out, err = sh([self.wordc, "verify", path, "--no-cache"], cwd=work, timeout=90)
        return rc == 0, "" if rc == 0 else f"rc={rc} {brief(out, err)}"

    def build(self, variant: str, prog: Program, work: str) -> Tuple[Optional[str], str]:
        oracle, _, profile = variant.partition("/")
        stem = f"c{prog.case_id}_{oracle}" + (f"_{profile}" if profile else "")
        src = os.path.join(work, stem + ".word")
        text = prog.wasm_source() if oracle == "wasm32" else prog.io_source()
        Path(src).write_text(text, encoding="utf-8")
        if oracle == "interp":
            return src, ""
        out_path = os.path.join(work, stem + ".bin")
        flags = ["--release"] if profile == "release" else []
        rc, out, err = sh([self.wordc, "build", src, f"--target={oracle}", "-o", out_path, "--no-cache", *flags],
                          cwd=work, timeout=90)
        if rc != 0 or not os.path.isfile(out_path):
            return None, f"build failed rc={rc} {brief(out, err)}"
        if oracle == "macos-arm64" and is_macho_object(out_path):
            obj = os.path.join(work, stem + ".o")
            os.replace(out_path, obj)
            rc, out, err = sh(["cc", obj, "-o", out_path], cwd=work, timeout=90)
            if rc != 0:
                return None, f"link failed rc={rc} {brief(out, err)}"
        return out_path, ""

    def run(self, variant: str, mode: str, progs: List[Program], work: str) -> Dict[int, Outcome]:
        oracle = variant.partition("/")[0]
        built = self.parallel(lambda p: (p.case_id, self.build(variant, p, work)), progs)
        results: Dict[int, Outcome] = {}
        ready: List[Tuple[int, str]] = []
        for case_id, (path, error) in built:
            if path is None:
                results[case_id] = Outcome(False, error=error, built=False)
            else:
                ready.append((case_id, path))
        if not ready:
            return results
        if oracle == "interp":
            def one(item):
                rc, out, err = sh([self.wordc, "run", "--interp", item[1], "--no-cache"], cwd=work, timeout=60)
                return item[0], io_outcome(rc, out, err)
            results.update(self.parallel(one, ready))
        elif oracle == "wasm32":
            results.update(self.run_wasm(ready))
        elif mode == "docker":
            results.update(self.run_docker(oracle, ready))
        else:
            def one(item):
                return item[0], io_outcome(*sh([item[1]], cwd=work, timeout=30))
            results.update(self.parallel(one, ready))
        return results

    def run_wasm(self, ready: List[Tuple[int, str]]) -> Dict[int, Outcome]:
        results: Dict[int, Outcome] = {}
        for start in range(0, len(ready), 50):
            chunk = ready[start:start + 50]
            rc, out, err = sh(["node", "-e", NODE_RUNNER, "--"] + [p for _, p in chunk], timeout=120)
            lines = dict(line.split("\t", 1) for line in out.splitlines() if "\t" in line)
            for case_id, path in chunk:
                line = lines.get(path, "")
                if line.startswith("ok "):
                    results[case_id] = Outcome(True, int(line[3:]))
                else:
                    results[case_id] = Outcome(False, error=brief(line or f"node rc={rc}", err))
        return results

    def run_docker(self, oracle: str, ready: List[Tuple[int, str]]) -> Dict[int, Outcome]:
        results: Dict[int, Outcome] = {}
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode="w", format=tarfile.USTAR_FORMAT) as archive:
            for case_id, path in ready:
                info = tarfile.TarInfo(f"c{case_id}")
                info.size = os.path.getsize(path)
                info.mode = 0o755
                with open(path, "rb") as binary:
                    archive.addfile(info, binary)
        script = ("tar -xf - || exit 1\nfor f in c*; do\n"
                  "  out=$(timeout 20 ./$f 2>/dev/null); rc=$?\n"
                  '  echo "$f $rc $out"\ndone\n')
        rc, out, err = sh(["docker", "run", "--rm", "-i", "--network=none", "--platform",
                           DOCKER_PLATFORMS[oracle][0], "-w", "/tmp", "busybox",
                           "sh", "-c", script], timeout=120 + 2 * len(ready), env=docker_env(),
                          data=data.getvalue())
        lines = {}
        for line in out.splitlines():
            parts = line.split(" ", 2)
            if len(parts) >= 2 and parts[1].isdigit():
                lines[parts[0]] = (int(parts[1]), parts[2] if len(parts) == 3 else "")
        for case_id, _ in ready:
            got = lines.get(f"c{case_id}")
            if got is None:
                results[case_id] = Outcome(False, error=f"docker rc={rc} {brief(err)}")
            else:
                results[case_id] = io_outcome(got[0], got[1], "")
        return results

    def probe(self, oracle: str, work: str) -> Tuple[Optional[str], str]:
        machine = platform.machine().lower()
        system = platform.system()
        if oracle == "interp":
            mode = "cli"
        elif oracle == "wasm32":
            if shutil.which("node") is None:
                return None, "`node` not found in PATH"
            mode = "node"
        elif oracle == "macos-arm64":
            if system != "Darwin" or machine != "arm64":
                return None, "host is not macOS arm64"
            mode = "direct"
        elif system == "Linux" and machine in DOCKER_PLATFORMS[oracle][1]:
            mode = "direct"
        else:
            if shutil.which("docker") is None:
                return None, f"host cannot run {oracle} and `docker` not found"
            mode = "docker"
        magic = -1234567890123
        prog = Program(0, f"fn compute() -> i64\n    eff {{ mem, raw_mem }}\n{{\n    ret {magic};\n}}")
        probe_dir = os.path.join(work, f"probe-{oracle}")
        os.makedirs(probe_dir, exist_ok=True)
        got = self.run(oracle, mode, [prog], probe_dir)[0]
        if got.ok and got.value == magic:
            return mode, ""
        return None, f"probe failed: {got.error or f'value {got.value} != {magic}'}"


def is_macho_object(path: str) -> bool:
    with open(path, "rb") as f:
        head = f.read(16)
    return head[:4] == b"\xcf\xfa\xed\xfe" and head[12:16] == b"\x01\x00\x00\x00"


def disagreeing(outcomes: Dict[str, Outcome]) -> List[str]:
    good = [o.value for o in outcomes.values() if o.ok]
    if not good:
        return list(outcomes)
    if "interp" in outcomes and outcomes["interp"].ok:
        reference = outcomes["interp"].value
    else:
        reference = max(good, key=good.count)
    return [name for name, o in outcomes.items() if not o.ok or o.value != reference]


# ============================================================================
# Part 4: Minimiser
# ============================================================================

PINNED = ("mem.alloc", "mem.free", "mem.store_i64(log, 0, 1)")
DECLARED = re.compile(r"^\s*let (?:own |view )?(\w+)")


def removable_sets(lines: List[str]) -> List[Tuple[int, ...]]:
    sets = []
    opened: List[int] = []
    for i, line in enumerate(lines):
        balance = line.count("{") - line.count("}")
        if balance > 0:
            start = i
            while start > 0 and lines[start - 1].strip().startswith(("fn ", "while ", "req ", "dec ", "inv ", "eff ")):
                start -= 1
            opened.append(start)
        elif balance < 0 and opened:
            sets.append(tuple(range(opened.pop(), i + 1)))
        elif balance == 0 and line.rstrip().endswith(";") and not any(p in line for p in PINNED):
            sets.append((i,))
            declared = DECLARED.match(line)
            if not declared:
                continue
            names = {declared.group(1)}
            group = [i]
            for j in range(i + 1, len(lines)):
                later = lines[j]
                if later.startswith("}"):
                    break
                if not names & set(re.findall(r"\w+", later)):
                    continue
                if later.count("{") != later.count("}") or not later.rstrip().endswith((";", "}")):
                    break
                group.append(j)
                other = DECLARED.match(later)
                if other:
                    names.add(other.group(1))
            if len(group) > 1:
                sets.append(tuple(group))
    return sorted(sets, key=lambda g: (-len(g), g[0]))


def minimise(runner: Runner, modes: Dict[str, str], prog: Program, oracles: List[str],
             crashed: bool, work: str, budget: int) -> Program:
    current = prog
    attempts = 0
    changed = True
    while changed and attempts < budget:
        changed = False
        index = 0
        while attempts < budget:
            lines = current.body.split("\n")
            candidates = removable_sets(lines)
            if index >= len(candidates):
                break
            gone = set(candidates[index])
            body = "\n".join(line for i, line in enumerate(lines) if i not in gone)
            candidate = Program(current.case_id, re.sub(r"\n{3,}", "\n\n", body))
            step = os.path.join(work, f"min{attempts}")
            os.makedirs(step, exist_ok=True)
            attempts += 1
            keep = False
            if runner.verify(candidate, step)[0]:
                outcomes = [runner.run(o, modes[o], [candidate], step)[candidate.case_id] for o in oracles]
                failures = any(not o.ok for o in outcomes)
                differs = len({o.value for o in outcomes if o.ok}) > 1
                keep = failures if crashed else (differs and not failures)
            shutil.rmtree(step, ignore_errors=True)
            if keep:
                current = candidate
                changed = True
            else:
                index += 1
    return current


# ============================================================================
# Part 5: Harness
# ============================================================================

def resolve_wordc(flag: Optional[str]) -> Optional[str]:
    explicit = flag or os.environ.get("WORDC")
    if explicit:
        return str(Path(explicit).resolve()) if os.path.isfile(explicit) else None
    for profile in ("release", "debug"):
        candidate = REPO_ROOT / "target" / profile / "wordc"
        if candidate.is_file():
            return str(candidate)
    return None


@dataclass
class MutResult:
    mut_id: int
    kind: str
    rejected: bool
    parse_error: bool
    detail: str
    src: str


def run_mutation_case(mut_id: int, seed: int, wordc: str) -> MutResult:
    kind, src = generate_adversarial_program(mut_id, seed)
    with tempfile.TemporaryDirectory(prefix=f"wmut_{mut_id}_") as td:
        src_path = os.path.join(td, "mut.word")
        Path(src_path).write_text(src, encoding="utf-8")
        rc, out, err = sh([wordc, "verify", src_path, "--no-cache"], cwd=td, timeout=30)
    combined = (out + "\n" + err).strip()
    lowered = combined.lower()
    is_parse_err = "parse error" in lowered or "unexpected token" in lowered or "e_parse" in lowered
    first = combined.splitlines()[0] if combined else "rejected"
    if rc == 0:
        return MutResult(mut_id, kind, False, False, "SOUNDNESS ESCAPE: verify returned 0!", src)
    if rc is None or rc < 0 or rc == 101 or "panicked at" in combined:
        return MutResult(mut_id, kind, False, False, f"verifier crashed or hung (rc={rc}): {first}", src)
    return MutResult(mut_id, kind, True, is_parse_err, first, src)


def save(directory: str, name: str, text: str) -> str:
    os.makedirs(directory, exist_ok=True)
    path = os.path.join(directory, name)
    Path(path).write_text(text, encoding="utf-8")
    return path


def main() -> int:
    parser = argparse.ArgumentParser(description="WORD multi-oracle differential fuzzer and soundness harness")
    parser.add_argument("--cases", type=int, default=300, help="differential fuzz cases (default: 300)")
    parser.add_argument("--mutations", type=int, default=120, help="adversarial mutations (default: 120)")
    parser.add_argument("--seed", type=int, default=2026, help="deterministic RNG seed (default: 2026)")
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 4, 8), help="parallel worker threads")
    parser.add_argument("--wordc", help="path to wordc (else $WORDC, target/release, target/debug)")
    parser.add_argument("--oracles", default=",".join(ORACLE_NAMES), help="comma-separated oracle subset")
    parser.add_argument("--require-oracle", default="", help="comma-separated oracles that must be available and execute")
    parser.add_argument("--release", action=argparse.BooleanOptionalAction,
                        help="also compare `wordc build --release` artifacts (default: on except for --oracles interp)")
    parser.add_argument("--json", help="write a machine-readable summary to this path")
    parser.add_argument("--repro-dir", default=tempfile.gettempdir(), help="where failing programs are saved")
    parser.add_argument("--min-acceptance", type=float, default=0.9,
                        help="fail when fewer generated programs pass `verify` (default: 0.9)")
    parser.add_argument("--minimise-budget", type=int, default=600, help="max minimisation candidates")
    args = parser.parse_args()

    wordc = resolve_wordc(args.wordc)
    if wordc is None:
        print("ERROR: wordc binary not found (use --wordc, $WORDC or `cargo build --release`)", file=sys.stderr)
        return 2
    wanted = [o for o in args.oracles.split(",") if o]
    interp_only = wanted == ["interp"]
    if args.release is None:
        args.release = not interp_only
    unknown = [o for o in wanted if o not in ORACLE_NAMES]
    if unknown:
        print(f"ERROR: unknown oracle(s): {', '.join(unknown)}", file=sys.stderr)
        return 2

    required = [o for o in args.require_oracle.split(",") if o]
    unknown_req = [o for o in required if o not in ORACLE_NAMES]
    if unknown_req:
        print(f"ERROR: unknown required oracle(s): {', '.join(unknown_req)}", file=sys.stderr)
        return 2

    t0 = time.monotonic()
    runner = Runner(wordc, max(1, args.jobs))
    summary = {
        "seed": args.seed, "wordc": wordc, "generated": 0, "accepted": 0, "skipped": 0,
        "acceptance_rate": None, "skipped_cases": [], "oracles": {}, "mismatches": [],
        "mutations": {"total": 0, "rejected": 0, "escaped": 0, "parse_errors": 0},
        "release_oracle": "on" if args.release else "off", "fast_compared": 0, "release_compared": 0,
        "status": "error",
    }

    def finish(code: int) -> int:
        summary["status"] = {0: "pass", 1: "fail"}.get(code, "error")
        summary["elapsed_seconds"] = round(time.monotonic() - t0, 2)
        if args.json:
            Path(args.json).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"[diff_fuzz] {summary['status'].upper()} in {summary['elapsed_seconds']}s "
              f"release_oracle: {summary['release_oracle']} fast_compared={summary['fast_compared']} "
              f"release_compared={summary['release_compared']} mismatched_cases={len(summary['mismatches'])}")
        return code

    print(f"[diff_fuzz] wordc={wordc} seed={args.seed} cases={args.cases} mutations={args.mutations} "
          f"release_oracle: {summary['release_oracle']}")
    failed = False
    with tempfile.TemporaryDirectory(prefix="wfuzz_") as work:
        modes: Dict[str, str] = {}
        if args.cases > 0:
            for name in ORACLE_NAMES:
                if name not in wanted:
                    continue
                mode, reason = runner.probe(name, work)
                summary["oracles"][name] = {"available": mode is not None, "mode": mode,
                                            "reason": reason, "executed": 0, "mismatches": 0,
                                            "release_executed": 0, "release_mismatches": 0}
                if mode is not None:
                    modes[name] = mode
                print(f"[diff_fuzz] oracle {name}: " + (f"available ({mode})" if mode else f"UNAVAILABLE: {reason}"))
            if len(modes) < 2 and not (interp_only and "interp" in modes):
                print("ERROR: differential testing needs at least two available oracles", file=sys.stderr)
                return finish(2)
            missing_req = [o for o in required if o not in modes]
            if missing_req:
                print(f"[FAIL] required oracle(s) unavailable: {', '.join(missing_req)}", file=sys.stderr)
                return finish(1)

            progs = [generate_valid_program(i, args.seed) for i in range(args.cases)]
            checked = runner.parallel(lambda p: (p, runner.verify(p, work)), progs)
            accepted = [p for p, (ok, _) in checked if ok]
            for p, (ok, why) in checked:
                if not ok:
                    summary["skipped_cases"].append({"case": p.case_id, "reason": why})
                    save(args.repro_dir, f"wordc_fuzz_skipped_{args.seed}_{p.case_id}.word", p.io_source())
            rate = len(accepted) / len(progs)
            summary.update(generated=len(progs), accepted=len(accepted),
                           skipped=len(progs) - len(accepted), acceptance_rate=round(rate, 4))
            print(f"[diff_fuzz] generated={len(progs)} accepted={len(accepted)} "
                  f"skipped={len(progs) - len(accepted)} acceptance={rate:.1%}")
            for item in summary["skipped_cases"][:5]:
                print(f"  - skipped case #{item['case']}: {item['reason'][:240]}")
            if not accepted:
                print("ERROR: no generated program was accepted", file=sys.stderr)
                return finish(2)
            if rate < args.min_acceptance:
                print(f"[FAIL] acceptance rate {rate:.1%} is below {args.min_acceptance:.1%}")
                failed = True

            targets = {v: mode for name, mode in modes.items() for v in variants(name, args.release)}
            results: Dict[str, Dict[int, Outcome]] = {}
            for variant, mode in targets.items():
                results[variant] = runner.run(variant, mode, accepted, work)
                name, _, profile = variant.partition("/")
                ran = sum(o.built for o in results[variant].values())
                summary["oracles"][name]["release_executed" if profile == "release" else "executed"] = ran
                if profile:
                    summary[f"{profile}_compared"] += ran

            bad: List[Tuple[Program, List[str], Dict[str, Outcome]]] = []
            for p in accepted:
                outcomes = {variant: results[variant][p.case_id] for variant in targets}
                wrong = disagreeing(outcomes)
                if wrong:
                    bad.append((p, wrong, outcomes))
                    for variant in wrong:
                        name, _, profile = variant.partition("/")
                        summary["oracles"][name]["release_mismatches" if profile == "release" else "mismatches"] += 1
            for name in modes:
                info = summary["oracles"][name]
                line = f"[diff_fuzz] oracle {name}: executed={info['executed']} mismatches={info['mismatches']}"
                if args.release and name != "interp":
                    line += (f" release_executed={info['release_executed']} "
                             f"release_mismatches={info['release_mismatches']}")
                print(line)

            for index, (p, wrong, outcomes) in enumerate(bad):
                detail = {n: (o.value if o.ok else o.error) for n, o in outcomes.items()}
                record = {"case": p.case_id, "oracles": wrong, "observed": detail}
                record["repro"] = save(args.repro_dir, f"wordc_fuzz_repro_{args.seed}_{p.case_id}.word",
                                       p.io_source())
                print(f"\n[FAIL] case #{p.case_id}: disagreeing {wrong}: {detail}")
                if index < 3:
                    involved = list(wrong)
                    involved += [n for n in targets if n not in wrong][:1]
                    if len(involved) < 2:
                        involved = list(targets)
                    step = os.path.join(work, f"minimise{index}")
                    os.makedirs(step, exist_ok=True)
                    crashed = any(not outcomes[n].ok for n in involved)
                    small = minimise(runner, targets, p, involved, crashed, step, args.minimise_budget)
                    record["minimised"] = save(
                        args.repro_dir, f"wordc_fuzz_repro_{args.seed}_{p.case_id}_min.word", small.io_source())
                    if any(n.partition("/")[0] == "wasm32" for n in wrong):
                        record["minimised_wasm"] = save(
                            args.repro_dir, f"wordc_fuzz_repro_{args.seed}_{p.case_id}_min_wasm.word",
                            small.wasm_source())
                    print(f"  minimised repro: {record['minimised']}")
                print(f"  full repro: {record['repro']}")
                summary["mismatches"].append(record)
                failed = True

    muts = runner.parallel(lambda i: run_mutation_case(i, args.seed, wordc), list(range(args.mutations)))
    escaped = [m for m in muts if not m.rejected]
    parse_errs = [m for m in muts if m.rejected and m.parse_error]
    summary["mutations"] = {
        "total": len(muts), "rejected": len(muts) - len(escaped), "escaped": len(escaped),
        "parse_errors": len(parse_errs),
        "failures": [{"mutation": m.mut_id, "kind": m.kind, "detail": m.detail} for m in escaped + parse_errs],
    }
    print(f"[diff_fuzz] adversarial soundness: {len(muts) - len(escaped)}/{len(muts)} rejected "
          f"(parse_errors={len(parse_errs)})")
    for m in (escaped + parse_errs)[:10]:
        path = save(args.repro_dir, f"wordc_fuzz_mutation_{args.seed}_{m.mut_id}.word", m.src)
        print(f"[FAIL] mutation #{m.mut_id} [{m.kind}]: {m.detail}\n  repro: {path}")
        failed = True

    if args.release and not summary["release_compared"]:
        print("[FAIL] release oracle requested but zero release artifacts were compared "
              "(--no-release opts out)")
        failed = True
    for req in required:
        st = summary["oracles"].get(req, {})
        if args.cases > 0 and st.get("executed", 0) == 0:
            print(f"[FAIL] required oracle {req} executed 0 fast cases")
            failed = True
        if args.release and req != "interp" and args.cases > 0 and st.get("release_executed", 0) == 0:
            print(f"[FAIL] required oracle {req} executed 0 release cases")
            failed = True

    return finish(1 if failed else 0)


if __name__ == "__main__":
    sys.exit(main())
