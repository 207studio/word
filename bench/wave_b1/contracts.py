import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


@dataclass(frozen=True)
class Case:
    name: str
    template: str
    right: str
    wrong: str
    group: str = "core"

    def source(self, valid):
        return self.template.strip().replace("NAME", self.name).replace(
            "GOAL", self.right if valid else self.wrong)


def cases():
    yield Case("ghost_congruence", """
ghost fn tri(n: i64) -> i64 { ret n * (n + 1) / 2; }
fn NAME(x: i64, y: i64) req x == y {
    assert(tri(x) == tri(x));
    assert(GOAL);
}
""", "tri(x) == tri(y)", "tri(x) != tri(y)")

    yield Case("ghost_tri", """
ghost fn tri(k: i64) -> i64 { ret (k * (k + 1)) / 2; }
fn NAME() {
    assert(GOAL);
}
""", "tri(6) == 21", "tri(6) == 20")

    yield Case("ghost_predicate", """
struct Interval { start: i64, end: i64 }
ghost fn forward(x: Interval) -> bool { ret x.start < x.end; }
fn NAME(x: Interval) req forward(x) {
    assert(GOAL);
}
""", "x.start < x.end", "x.start >= x.end")

    for name, prefix in [("ordinary_inv", ""), ("opaque_inv", "opaque ")]:
        yield Case(name, prefix + """struct Window { first: i64, last: i64 }
inv first <= last
fn NAME(view w: Window) {
    assert(GOAL);
}
""", "w.first <= w.last", "w.first > w.last")

    yield Case("ghost_field", """
struct Ticket { number: i64, ghost stamp: i64 = 0 }
impl Ticket {
    fn mark(inout self) ens self.stamp == old(self.number) {
        ghost self.stamp = self.number;
    }
}
fn NAME() {
    let t = Ticket { number: 13 };
    t.mark();
    assert(GOAL);
}
""", "t.stamp == 13", "t.stamp == 0")

    yield Case("embedded_array", """
struct Ring { data: [i64; 11] }
fn NAME(view r: Ring, i: i64) req i >= 0 {
    let value = r.data[i % r.data.len];
    assert(GOAL);
}
""", "value == r.data[i % 11]", "value != r.data[i % 11]")

    yield Case("seq_struct", """
struct Cell { value: i64, row: i64 }
fn NAME(x: Cell) {
    ghost let s: Seq<Cell> = seq_push(seq_empty(), x);
    assert(GOAL);
}
""", "seq_get(s, 0) == x", "seq_get(s, 0) != x")

    yield Case("ghost_map", """
fn NAME(k: i64, j: i64) req k != j {
    ghost let m: Map<i64, i64> = map_put(map_empty(), k, 5);
    ghost m = map_put(m, j, 12);
    ghost m = map_del(m, j);
    assert(GOAL);
}
""", "map_get(m, k) == 5", "map_get(m, k) == 12")

    for name, extra in [("symbolic", ""), ("fixed", "assert(forall p in 0..8 => a[p] == p);")]:
        for kind, setup in [
            ("normalized", "req forall j in 0..n => a[j] == j\n{"),
            ("array", """{
    let i = 0;
    while i < n
        inv 0 <= i && i <= n
        inv forall j in 0..i => a[j] == j
        dec n - i
    {
        a[i] = i;
        i += 1;
    }"""),
        ]:
            yield Case(f"{kind}_{name}", """
fn NAME(inout a: [i64; 8], n: i64)
    req n == 8
SETUP
    EXTRA
    assert(GOAL);
}
""".replace("SETUP", setup).replace("EXTRA", extra),
                       "forall q in 0..n => a[q] == q", "forall q in 0..n => a[q] == 0")

    yield from loops()

    yield Case("quantified_first", """
fn NAME(view a: [i64; 8], n: i64)
    req forall j in 0..n => a[j] == j
    req n == 8
{
    assert(forall j in 0..8 => a[j] == j);
    assert(GOAL);
}
""", "a[7] == 7", "a[7] == 6")

    yield Case("branch_permutation", """
fn NAME(inout a: [i64; 65], c: i64) {
    ghost let before: Seq<i64> = seq_view(a);
    if c < 0 { let x = a[1]; a[1] = a[3]; a[3] = x; }
    else if c > 0 { let y = a[2]; a[2] = a[4]; a[4] = y; }
    else { let z = a[0]; a[0] = a[64]; a[64] = z; }
    assert(GOAL);
}
""", "perm(a, before)", "!perm(a, before)")

    for name, size, count in [("four_swaps", 8, 4), ("repeated_permutation", 256, 24)]:
        swaps = "\n".join(f"    let t{k} = a[{k}]; a[{k}] = a[i]; a[i] = t{k};" for k in range(count))
        yield Case(name, """
fn NAME(inout a: [i64; SIZE], i: i64{0..SIZE}) {
    ghost let before: Seq<i64> = seq_view(a);
SWAPS
    assert(GOAL);
}
""".replace("SIZE", str(size)).replace("SWAPS", swaps), "perm(a, before)", "!perm(a, before)")

    yield Case("masked_ring", """
struct Ring { data: [i64; 16], head: i64, size: i64 }
inv head >= 0 && size >= 0 && size <= 16
fn front(view r: Ring) -> i64
    req r.size > 0
    ens ret == r.data[r.head & 15]
{ ret r.data[r.head % r.data.len]; }
fn NAME(view r: Ring) req r.size > 0 {
    let got = front(r);
    assert(GOAL);
}
""", "got == r.data[r.head % 16]", "got != r.data[r.head % 16]")

    yield Case("ghost_loop", """
fn NAME() {
    ghost let log: Seq<i64> = seq_empty();
    for i in 0..10
        inv seq_len(log) == i
        inv forall j in 0..i => seq_get(log, j) == j
    {
        ghost log = seq_push(log, i);
    }
    assert(GOAL);
}
""", "seq_get(log, 9) == 9", "seq_get(log, 9) == 8")

    yield Case("ghost_map_snapshot", """
struct Sample { value: i64, live: bool }
fn NAME(x: i64) {
    let p = Sample { value: x, live: true };
    ghost let m: Map<i64, Sample> = map_put(map_empty(), 3, p);
    p.live = false;
    assert(GOAL);
}
""", "map_get(m, 3).live", "!map_get(m, 3).live")

    for name, first, second in [
        ("product_first", "a.len == cols * rows", "cols >= 0 && rows >= 0"),
        ("product_last", "cols >= 0 && rows >= 0", "a.len == cols * rows"),
    ]:
        yield Case(name, f"""
fn NAME(view a: Slice<i64>, rows: i64, cols: i64, r: i64, c: i64)
    req {first}
    req {second}
    req 0 <= r && r < rows && 0 <= c && c < cols
{{
    let item = a[r * cols + c];
    assert(GOAL);
}}
""", "item == a[cols * r + c]", "item != a[cols * r + c]")

    yield Case("select_min", """
fn NAME(inout data: [i64; 19]) ens perm(data, old(data)) {
    let least = 0;
    let next = 1;
    while next < 19
        inv 1 <= next && next <= 19
        inv 0 <= least && least < next
        inv forall j in 0..next => data[least] <= data[j]
        dec 19 - next
    {
        if data[next] < data[least] { least = next; }
        next += 1;
    }
    let saved = data[0];
    data[0] = data[least];
    data[least] = saved;
    assert(GOAL);
}
""", "forall k in 0..19 => data[0] <= data[k]", "forall k in 0..19 => data[0] >= data[k]")

    yield Case("slice_copy", """
fn NAME(view src: Slice<i64>) req 0 < src.len && src.len <= 37 eff { mem } {
    let storage: [i64; 37] = [0; 37];
    let out = slice.from_array(storage, 0, 37);
    let i = 0;
    while i < src.len
        inv 0 <= i && i <= src.len
        inv forall j in 0..i => out[j] == src[j]
        dec src.len - i
    {
        out[i] = src[i];
        i += 1;
    }
    assert(GOAL);
}
""", "forall j in 0..src.len => out[j] == src[j]", "forall j in 0..src.len => out[j] != src[j]")

    yield from linked()


def loops():
    yield Case("nested_ten", """
fn NAME() {
    let count = 0;
    for i in 0..10 { for j in 0..10 { count += 1; } }
    assert(GOAL);
}
""", "count == 100", "count == 99")

    yield Case("outer_step", """
fn NAME() {
    let inc = 1;
    let c = 0;
    for i in 0..10 { c += inc; }
    assert(GOAL);
}
""", "c == 10", "c == 11")
    for name, extra, check in [
        ("plain", "", ""), ("inv", "inv i >= 0", ""), ("dec", "dec 13 - i", ""),
        ("assert", "", "assert(i < 13);"),
        ("strengthened", "inv i >= 0 dec 13 - i", "assert(i < 13);"),
    ]:
        yield Case("loop_" + name, f"""
fn NAME() {{
    let sum = 0;
    let i = 0;
    while i < 13 {extra} {{
        {check}
        sum += 2;
        i += 1;
    }}
    assert(GOAL);
}}
""", "sum == 26", "sum == 25")

    for form, head, step in [
        ("for", "for i in 0..7 {", ""),
        ("while", "let i = 0; while i < 7 {", "i += 1;"),
    ]:
        yield Case("nested_" + form, f"""
fn NAME() {{
    let count = 0;
    {head}
        for j in 0..3 {{ count += 1; }}
        {step}
    }}
    assert(GOAL);
}}
""", "count == 21", "count == 22")

        yield Case("two_push_" + form, f"""
opaque struct Stack {{ used: i64 }}
model size: i64 = used
fn push(inout s: Stack) req s.size < 100 ens s.size == old(s.size) + 1 {{ s.used += 1; }}
fn NAME() {{
    let s = Stack {{ used: 0 }};
    {head}
        push(s);
        push(s);
        {step}
    }}
    assert(GOAL);
}}
""", "s.size == 14", "s.size == 7")

    for name, guard in [("guard", "i < v.len"), ("break", "true")]:
        stop = "if i >= v.len { break; }" if name == "break" else ""
        yield Case("loop_" + name, f"""
fn NAME(view v: Slice<i64>) {{
    let i = 0;
    while {guard} {{
        {stop}
        let value = v[i];
        i += 1;
    }}
    assert(GOAL);
}}
""", "i == v.len", "i < v.len")

    for name, guard in [("lookahead", "i + 1 < v.len"), ("lookahead_limit", "i < v.len - 1")]:
        yield Case(name, """
fn NAME(view v: Slice<i64>) req v.len > 0 {
    let i = 0;
    while GUARD {
        let left = v[i];
        let right = v[i + 1];
        i += 1;
    }
    assert(GOAL);
}
""".replace("GUARD", guard), "i == v.len - 1", "i == v.len")

    for name, binding, inc in [("direct", "", "3"), ("alias", "let step = 3; let delta = step;", "delta")]:
        yield Case("loop_" + name, f"""
fn NAME() {{
    let total = 0;
    for i in 0..9 {{
        {binding}
        total += {inc};
    }}
    assert(GOAL);
}}
""", "total == 27", "total == 24")

    yield Case("loop_inout", """
fn NAME() {
    let counter = 0;
    let inout total = counter;
    for i in 0..9 { total += 3; }
    assert(GOAL);
}
""", "total == 27", "total == 24")


def linked():
    yield Case("vec_wrapper", """
struct UserVec { inner: Vec<i64> }
model log: Seq<i64> = inner.items
fn start() -> UserVec
    ens ret.inner.len == 1
    ens seq_get(ret.log, 0) == 3
    eff { mem }
{
    let xs: Vec<i64> = vec_new();
    xs.push(3);
    ret UserVec { inner: xs };
}
fn NAME() eff { mem } {
    let w = start();
    let first = w.inner.get(0);
    assert(GOAL);
}
""", "first == 3", "first == 4", "collections")

    yield Case("vec_break", """
fn NAME(view v: Vec<i64>) eff { mem } {
    let i = 0;
    while true {
        if i >= v.len() { break; }
        let item = v[i];
        i += 1;
    }
    assert(GOAL);
}
""", "i == v.len", "i > v.len", "collections")

    yield Case("vec_pair", """
fn NAME(view v: Vec<i64>) req v.len > 0 eff { mem } {
    let i = 0;
    while i + 1 < v.len() {
        let a = v[i];
        let b = v[i+1];
        i += 1;
    }
    assert(GOAL);
}
""", "i == v.len - 1", "i == v.len", "collections")

    yield Case("vec_two_appends", """
fn NAME() eff { mem } {
    let v: Vec<i64> = vec_new();
    for i in 0..10 { v.push(i); v.push(i); }
    assert(v.len == 20);
    let last = v[19];
    assert(GOAL);
}
""", "last == 9", "last == 10", "collections")

    yield Case("vec_text_get", """
fn NAME() eff { mem } {
    let v: Vec<String> = vec_new();
    v.push(string_from_str("ab"));
    v.push(string_from_str("ac"));
    let saved = v.get(0);
    assert(GOAL);
}
""", "seq_get(saved.units, 1) == 98", "seq_get(saved.units, 1) == 99", "collections")

    yield Case("vec_text_pop", """
fn NAME() eff { mem } {
    let v: Vec<String> = vec_new();
    v.push(string_from_str("ab"));
    match v.pop() {
        Option::Some(s) => { assert(GOAL); }
        Option::None => { assert(false); }
    }
}
""", "seq_get(s.units, 0) == 97", "seq_get(s.units, 0) == 98", "collections")

    yield Case("vec_text_join", """
fn NAME(flag: bool) eff { mem } {
    let v: Vec<String> = vec_new();
    v.push(string_from_str("ab"));
    let next = string_from_str("ac");
    if flag { vec_set(v, 0, next); }
    let s = v.get(0);
    if flag { assert(GOAL); }
    else { assert(seq_get(s.units, 1) == 98); }
}
""", "seq_get(s.units, 1) == 99", "seq_get(s.units, 1) == 98", "collections")

    yield Case("vec_key_fields", """
struct TaggedText { id: i64, text: String }
model key units: Seq<u8> = text.units
fn NAME() eff { mem } {
    let xs: Vec<TaggedText> = vec_new();
    let a = TaggedText { id: 1, text: string_from_str("a") };
    let b = TaggedText { id: 2, text: string_from_str("a") };
    vec_push(xs, a);
    let previous = vec_replace(xs, 0, b);
    ghost let saved: Seq<TaggedText> = seq_push(seq_empty(), previous);
    assert(GOAL);
}
""", "seq_get(saved, 0).id != seq_get(xs.items, 0).id",
         "seq_get(saved, 0).id == seq_get(xs.items, 0).id", "collections")

    yield Case("vec_adjacent_empty", """
fn NAME(view v: Vec<i64>) eff { mem } {
    let i = 0;
    while i + 1 < v.len() {
        let a = v[i];
        let b = v[i + 1];
        i += 1;
    }
    assert(GOAL);
}
""", "i >= 0", "i < 0", "collections")

    yield Case("vec_join", """
fn NAME(x: i64) eff { mem } {
    let v: Vec<i64> = vec_new();
    v.push(x);
    if v[0] < 0 { v[0] = 0; }
    let first = v[0];
    assert(GOAL);
}
""", "first >= 0", "first < 0", "collections")

    for name, loop in [
        ("vec_for", "for i in 0..6 { v.push(i); v.push(i); }"),
        ("vec_while", "let i = 0; while i < 6 { v.push(i); v.push(i); i += 1; }"),
    ]:
        yield Case(name, f"""
fn NAME() eff {{ mem }} {{
    let v: Vec<i64> = vec_new();
    {loop}
    assert(GOAL);
}}
""", "v.len == 12", "v.len == 6", "collections")

    yield Case("vec", """
fn NAME(x: i64) eff { mem } {
    let v: Vec<i64> = vec_new();
    v.push(x);
    let got = v.get(0);
    assert(GOAL);
}
""", "got == x", "got != x", "collections")

    yield Case("wrapper", """
struct History { values: Vec<i64> }
model records: Seq<i64> = values.items
fn record(inout h: History, value: i64)
    ens h.records == seq_push(old(h.records), value)
    eff { mem }
{
    h.values.push(value);
}
fn NAME(inout h: History, x: i64) eff { mem } {
    ghost let before: i64 = seq_len(h.records);
    record(h, x);
    assert(GOAL);
}
""", "seq_get(h.records, before) == x", "seq_get(h.records, before) != x", "collections")

    for name, key, decl in [
        ("i64", "i64", ""),
        ("u64", "u64", ""),
        ("struct", "Label", """
struct Label { id: i64 }
impl Hash for Label {
    fn hash(view self) -> i64 { ret hash_i64(self.id); }
}
impl Eq for Label {
    fn eq(view self, view other: Label) -> bool { ret self.id == other.id; }
}
"""),
    ]:
        yield Case("map_" + name, decl + f"""
fn NAME(key: {key}, x: i64) eff {{ mem }} {{
    let m: HashMap<{key}, i64> = map_new();
    let previous = m.insert(key, x);
    let got = m.get(key);
    assert(GOAL);
}}
""", "got == Option::Some(x)", "got == Option::None", "map")

    yield Case("map_equivalence", """
struct Group { id: i64, metadata: i64 }
impl Hash for Group {
    fn hash(view self) -> i64 { ret hash_i64(self.id); }
}
impl Eq for Group {
    fn eq(view self, view other: Group) -> bool { ret self.id == other.id; }
}
fn NAME() eff { mem } {
    let a = Group { id: 1, metadata: 7 };
    let b = Group { id: 1, metadata: 8 };
    ghost let xs: Seq<Group> = seq_push(seq_push(seq_empty(), a), b);
    assert(seq_get(xs, 0).metadata != seq_get(xs, 1).metadata);
    let m: HashMap<Group, i64> = map_new();
    let x = m.insert(a, 1);
    let y = m.insert(b, 2);
    let last = m.get(b);
    assert(GOAL);
}
""", "last == Option::Some(2)", "m.len == 2", "map")

    yield Case("map_string", """
fn NAME(own key: String, x: i64) eff { mem } {
    let m: HashMap<String, i64> = map_new();
    let previous = m.insert(key, x);
    assert(GOAL);
}
""", "previous == Option::None", "previous == Option::Some(x)", "map")

    yield Case("map_string_get", """
fn NAME(view m: HashMap<String, i64>, view key: String)
    req map_has(m.entries, key)
    eff { mem }
{
    let got = m.get(key);
    assert(GOAL);
}
""", "got == Option::Some(map_value(m, key))", "got == Option::None", "map")

    yield Case("map_record_value", """
struct Record { id: i64, active: bool }
fn NAME(x: i64) eff { mem } {
    let m: HashMap<i64, Record> = map_new();
    let before = m.insert(9, Record { id: x, active: true });
    match m.get(9) {
        Option::Some(p) => {
            assert(p.active);
            assert(GOAL);
        }
        Option::None => { assert(false); }
    }
}
""", "p.id == x", "p.id != x", "map")

    yield Case("map_bytes", """
fn NAME() eff { mem } {
    let m: HashMap<String, i64> = map_new();
    let before = m.insert_str(string_from_str("name"), 31);
    let query = string_from_str("name");
    let a = m.get(query);
    let b = m.get_str("name");
    let missed = m.contains_str("nane");
    assert(!missed && a == Option::Some(31) && b == Option::Some(31));
    let removed = m.remove_str("name");
    assert(m.len == 0);
    assert(GOAL);
}
""", "removed == Option::Some(31)", "removed == Option::None", "map")

    yield Case("map_owned_value", """
fn NAME() eff { mem } {
    let m: HashMap<String, String> = map_new();
    let before = m.insert(string_from_str("key"), string_from_str("hello"));
    match m.get_str("key") {
        Option::Some(s) => { assert(GOAL); }
        Option::None => { assert(false); }
    }
}
""", "s.len == 5", "s.len == 4", "map")

    yield Case("map_owned_contents", """
fn NAME() eff { mem } {
    let m: HashMap<i64, String> = map_new();
    let before = m.insert(3, string_from_str("ab"));
    let prior = m.insert(3, string_from_str("ac"));
    match m.get(3) {
        Option::Some(s) => { assert(seq_get(s.units, 1) == 99); }
        Option::None => { assert(false); }
    }
    match m.remove(3) {
        Option::Some(t) => { assert(GOAL); }
        Option::None => { assert(false); }
    }
}
""", "seq_get(t.units, 1) == 99", "seq_get(t.units, 1) == 98", "map")

    yield Case("map_update", """
fn NAME() eff { mem } {
    let m: HashMap<i64, i64> = map_new();
    let first = m.get_or_insert(9, 17);
    let second = m.get_or_insert(9, 33);
    assert(m.len == 1 && map_value(m, 9) == 17);
    m.update(8, 1, |inout n| { n = 5; });
    let still = m.get(9);
    assert(m.len == 2 && map_has(m, 8));
    assert(GOAL);
}
""", "still == Option::Some(17)", "still == Option::Some(33)", "map")

    yield Case("map_overwrite", """
fn NAME() eff { mem } {
    let m: HashMap<i64, i64> = map_new();
    let prior = m.insert(3, 1);
    m.update(3, 7, |inout n| { n = 9; });
    let value = m.get(3);
    assert(m.len == 1);
    assert(GOAL);
}
""", "value != Option::None", "value == Option::Some(1)", "map")

    yield Case("map_text_entry", """
fn NAME() eff { mem } {
    let m: HashMap<String, i64> = map_new();
    let first = m.get_or_insert(string_from_str("key"), 9);
    let again = m.get_or_insert(string_from_str("key"), 1);
    let key = string_from_str("key");
    let value = m.remove(key);
    let present = m.contains(key);
    assert(!present && m.len == 0);
    assert(GOAL);
}
""", "value == Option::Some(9)", "value == Option::Some(1)", "map")

    yield Case("stream_read", """
fn NAME(inout s: TcpStream, inout buf: Slice<u8>) eff { net, mem } {
    match stream_read_into(s, buf) {
        Result::Ok(n) => {
            assert(n >= 0);
            assert(GOAL);
        }
        Result::Err(e) => { ret; }
    }
}
""", "n <= buf.len", "n > buf.len", "net")


def program(batch, valid):
    groups = {case.group for case in batch}
    source = "" if groups == {"core"} else "use std_core::*;\n"
    if groups & {"collections", "map"}:
        source += "use std_collections::*;\n"
    if "net" in groups:
        source += "use std_net::*;\n"
    sites = {}
    for case in batch:
        body = case.source(valid)
        before, _ = case.template.strip().split("assert(GOAL)")
        line = source.count("\n") + before.count("\n") + 1
        col = len(before.rsplit("\n", 1)[-1]) + 1
        sites[line, col] = case
        source += body + "\n"
    return source + "fn main() -> i64 { ret 0; }\n", sites


def matches_goal(violated, wrong):
    def tokens(text):
        return re.findall(r"\w+|[^\w()\s]", text)

    actual, expected = tokens(violated), tokens(wrong)
    return len(actual) == len(expected) and all(
        token == value or token in value.split("__") for token, value in zip(expected, actual))


def verify(wordc, directory, std, batch, valid):
    source, sites = program(batch, valid)
    name = batch[0].name if len(batch) == 1 else "linked"
    stem = name + ("_true" if valid else "_false")
    file = directory / (stem + ".word")
    file.write_text(source)
    command = [wordc, "verify", file.name, "--no-cache", "--format=agent"]
    if std:
        command.append(f"--std={std}")
    p = subprocess.run(command, cwd=directory, capture_output=True, text=True, timeout=180)
    try:
        result = json.loads(p.stdout)
    except ValueError:
        raise ValueError(f"{stem}: exit {p.returncode} {p.stderr} {p.stdout}") from None
    status = "proven" if valid else "rejected"
    diagnostics = result.get("diagnostics", [])
    verdicts = {}
    errors = []
    for d in diagnostics:
        case = sites.get((d["line"], d["col"]))
        code = d["code"]
        if (not valid and case and d["file"] == file.name
                and d["fn"] == ("root__" if std else "") + case.name
                and matches_goal(d["violated"] or "", case.wrong)
                and code == "E_ASSERT_FAIL"
                and case.name not in verdicts):
            verdicts[case.name] = (code, d["cause"])
        else:
            errors.append(f'{d["file"]}:{d["line"]} {d["fn"]} {code} {d["violated"]} {d["message"]}')
    if not valid:
        errors.extend(f"{c.name}: expected rejection of {c.wrong}" for c in batch if c.name not in verdicts)
    assumptions = result.get("trust_assumptions", [])
    if std and valid and result["ok"] and not {"raw_mem", "trusted_model"}.issubset(assumptions):
        errors.append(f"Missing storage assumptions: {assumptions}")
    if std and Path(result["std_root"]).resolve() != std:
        errors.append(f"Expected std {std}, loaded {result['std_root']}")
    if (p.returncode != int(not valid) or result["ok"] is not valid or result["status"] != status
            or result.get("cache_hits", 0) or result.get("warnings")
            or (valid and (not result["proven_obligations"] or (not std and result["trust_assumptions"])))):
        errors.append(f"exit {p.returncode} {p.stderr} " + str({k: v for k, v in result.items() if k != "diagnostics"}))
    if errors:
        raise ValueError(stem + "\n" + "\n".join(errors))
    return verdicts


def paired(wordc, directory, std, batch):
    verify(wordc, directory, std, batch, True)
    return verify(wordc, directory, std, batch, False)


def copy_std(std, copy):
    files = [std / "Word.toml", *std.glob("crates/*/Word.toml"), *std.glob("crates/*/src/**/*.word")]
    for src in files:
        dst = copy / src.relative_to(std)
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(src, dst)


def verify_library(wordc, root):
    command = [wordc, "ws", "verify", root, "--no-cache", "--format=agent"]
    p = subprocess.run(command, cwd=root, capture_output=True, text=True, timeout=300)
    report = json.loads(p.stdout)
    if (p.returncode or not report["ok"] or report["status"] != "proven"
            or report["cache_hits"] or report["warnings"] or report["diagnostics"]
            or not {"raw_mem", "trusted_model"}.issubset(report["trust_assumptions"])):
        issues = report.get("diagnostics", []) + report.get("warnings", [])
        raise ValueError(f"{root.name}: library verification failed with exit {p.returncode}, "
                         f"cache hits {report.get('cache_hits')}, trust {report.get('trust_assumptions')}, "
                         f"issues {issues[:2]}")
    counts = {c["crate"]: c["functions_verified"] for c in report["crates"]}
    obligations = sum(c["proven_obligations"] for c in report["crates"])
    if (not counts or len(counts) != report["crates_verified"] or not obligations or not sum(counts.values())
            or sum(counts.values()) != report["functions_verified"]):
        raise ValueError(f"{root.name}: incomplete library verification")
    print(root.name, "functions", sum(counts.values()), "obligations", obligations, flush=True)
    return counts, sorted(report["trust_assumptions"])


def mutate(copy):
    def change(crate, function, old, new):
        file = copy / "crates" / crate / "src/lib.word"
        text = file.read_text()
        start = text.index("fn " + function)
        end = text.index("\n}", start)
        body = text[start:end]
        if body.count(old) != 1:
            raise ValueError(f"Expected one mutation site in {function}")
        file.write_text(text[:start] + body.replace(old, new) + text[end:])

    p = "    let p = h & mask;"
    tag = "    let tag = map_tag(h);"
    change("std-collections", "map_probe<", p + "\n" + tag, tag + "\n" + p)
    change("std-core", "hash_i64(", "    ret bits_u64_to_i64(mix_u64(h));",
           "    h = h ^ (h >> 17);\n    ret bits_u64_to_i64(mix_u64(h));")


def erasure(wordc, directory):
    plain = """struct History { n: i64 }
fn main() -> i64 {
    let h = History { n: 0 };
    h.n = 7;
    ret h.n;
}
"""
    tracked = """ghost fn tri(n: i64) -> i64 { ret n * (n + 1) / 2; }
ghost fn valid(n: i64) -> bool { ret n >= 0; }
struct History { n: i64, ghost log: Seq<i64> = seq_empty() }
inv valid(n)
fn main() -> i64 {
    let h = History { n: 0 };
    h.n = 7;
    ghost h.log = seq_push(h.log, h.n);
    assert(tri(seq_get(h.log, 0)) == 28);
    ret h.n;
}
"""
    for target in ("wasm32", "macos-arm64"):
        artifacts = []
        for source in (plain, tracked):
            (directory / "main.word").write_text(source)
            cmd = [wordc, "build", "main.word", "--release", "--no-cache",
                   "--format=agent", f"--target={target}", "-o", "program"]
            p = subprocess.run(cmd, cwd=directory, capture_output=True, text=True, timeout=120)
            result = json.loads(p.stdout)
            if (p.returncode or not result["ok"] or result["status"] != "built" or result["cache_hits"]
                    or result["trust_assumptions"] or result["warnings"] or result["target"] != target
                    or source == tracked and not result["proven_obligations"]):
                raise ValueError(f"{target} build: {result.get('diagnostics')} {p.stderr}")
            artifact = directory / "program"
            data = artifact.read_bytes()
            if not data or sha256(data).hexdigest() != result["sha256"]:
                raise ValueError(f"{target} artifact mismatch")
            artifacts.append(data)
            artifact.unlink()
        if artifacts[0] != artifacts[1]:
            raise ValueError(f"{target} proof erasure changed emitted bytes")
        print(target, "identical", len(artifacts[0]), sha256(artifacts[0]).hexdigest(), flush=True)


def run(args, directory, selected):
    if args.erasure:
        erasure(args.wordc, directory)
    linked_batch = [c for c in selected if c.group != "core"]
    for c in selected:
        if c.group == "core":
            result = paired(args.wordc, directory, None, [c])
            print(c.name, "proven", *result[c.name], flush=True)
    if linked_batch:
        root = args.std
        if args.mutate_std:
            root = directory / "original"
            copy_std(args.std, root)
        result = paired(args.wordc, directory, root, linked_batch)
        for c in linked_batch:
            print(c.name, "proven", *result[c.name], flush=True)
    if args.mutate_std:
        copy = shutil.copytree(root, directory / "mutated")
        mutate(copy)
        if verify_library(args.wordc, root) != verify_library(args.wordc, copy):
            raise ValueError("Mutation changed verified functions or trust assumptions")
        after = paired(args.wordc, directory, copy, linked_batch)
        for c in linked_batch:
            if after[c.name] != result[c.name]:
                raise ValueError(f"{c.name}: {result[c.name]} changed to {after[c.name]}")
            print(c.name, "mutation matched")


def main():
    suite = list(cases())
    parser = argparse.ArgumentParser(description="Verify paired Word contracts",
                                     epilog="Cases: " + ", ".join(c.name for c in suite))
    parser.add_argument("--wordc", required=True)
    parser.add_argument("--std", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--case", action="append", default=[],
                        help="case name, core, std, map, collections or net; repeat or comma-separate")
    parser.add_argument("--mutate-std", action="store_true", help="verify std and linked pairs before and after editing the probe and hash")
    parser.add_argument("--erasure", action="store_true", help="compare release binaries with and without ghost state")
    args = parser.parse_args()
    args.wordc = shutil.which(args.wordc)
    if not args.wordc:
        parser.error("Compiler not found")
    args.wordc = Path(args.wordc).resolve()
    args.std = args.std.resolve()
    names = {s for item in args.case for s in item.split(",")}
    unknown = names - {c.name for c in suite} - {c.group for c in suite} - {"std"}
    if unknown:
        parser.error(f"Unknown cases: {sorted(unknown)}")
    selected = [c for c in suite if not names or c.name in names or c.group in names
                or ("std" in names and c.group != "core")]
    if args.mutate_std and not any(c.group == "map" for c in selected):
        parser.error("--mutate-std requires at least one map case")
    if any(c.group != "core" for c in selected) and not (args.std / "Word.toml").is_file():
        parser.error("Missing standard library manifest")
    args.scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        run(args, Path(tmp).resolve(), selected)
    print(f"PASS {len(selected)} pairs")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        sys.exit(f"FAIL {exc}")
