import argparse
import csv
import difflib
import graphlib
import hashlib
import io
import json
import os
import platform
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import partial
from pathlib import Path

import run_bench
from word3 import ledger, ranges
from word3.cache import measure, scale
from word3.proof import observe


ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "bench/word3"
BASE = "9313f6221c690609c34f032d8f1b20f10c51e973"
BASE_RELEASES = {
    "Darwin-arm64": {
        "default": "359ada61792e6a2c8e90d0f5670db28e4017ac38ec28d23b80f009308ce7e57c",
        "explicit": "b06b8b97708cb75157f0027895d0cd3f95a4fa50555026f1c08fd67d2bb39f70",
    },
}
HOST = f"{platform.system()}-{platform.machine()}"
TARGET = {
    "Darwin-arm64": "macos-arm64", "Linux-x86_64": "linux-x64",
    "Linux-aarch64": "linux-arm64", "Windows-AMD64": "windows-x64",
}.get(HOST)
STD = "--std=std/word-std"
FAMILIES = ("count-up", "count-down", "stride", "two-bound-search", "sum", "length", "mask", "branch-exits")
DENOMINATOR = {"examples": (14, 16, 14), "bench": (13, 13, 13), "std": (29, 34, 28), "negative": (6, 6, 6)}
BAD_EXAMPLES = {
    "examples/bug_counterexamples.word": {"E_LOOP_NO_PROGRESS", "E_POSTCOND_FAIL"},
    "examples/v1_soundness_regressions.word": {"E_LOOP_INV_BREAK", "E_LINEAR_LOOP_VIOLATION", "E_DIV_BY_ZERO"},
}
REPAIR_SHA = "bc13ca733eca284d685b0d45dc74c0a403056c402199097ad209a28f2a6b4993"
GUARD = Path.home() / "dev/fstack/bin/fstack"
TIMINGS = {"codegen_us", "duration_us", "elapsed_us", "parse_us", "total_us", "verify_us"}
BENCH_TIMER = """import subprocess
import sys
import time

start = time.perf_counter_ns()
status = subprocess.call(sys.argv[1:])
elapsed = time.perf_counter_ns() - start
print(f"word3-wall-ns={elapsed}", file=sys.stderr)
raise SystemExit(status)
"""


class Gate(Exception):
    def __init__(self, code, message, verdict="FAIL"):
        self.code, self.verdict = code, verdict
        super().__init__(f"{code}: {message}")


def require(ok, code, detail, verdict="FAIL"):
    if not ok:
        raise Gate(code, detail, verdict)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, allow_nan=False).encode()


def write_json(path, value):
    data = json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2, allow_nan=False)
    tmp = path.with_suffix(".tmp")
    tmp.write_bytes(data.encode() + b"\n")
    tmp.replace(path)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def frozen_tree(path):
    require(git("rev-parse", BASE).decode().strip() == BASE, "revision", BASE)
    data = git("archive", "--format=tar", BASE)
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for entry in archive:
            require(entry.isdir() or entry.isfile(), "archive member", entry.name)
            require((path / entry.name).resolve().is_relative_to(path), "archive path", entry.name)
            if entry.isfile():
                target = path / entry.name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(archive.extractfile(entry).read())
                target.chmod(entry.mode & 0o755)
    return digest(data)


def hashes(root):
    return {p.relative_to(root).as_posix(): digest(p.read_bytes())
            for p in sorted(root.rglob("*")) if p.is_file() and "__pycache__" not in p.parts}


def corpus_hashes():
    return {path: value for path, value in hashes(CORPUS).items()
            if path.endswith((".tsv", ".json", ".word", ".word.in", ".toml"))}


def normalize(value, root, omit=TIMINGS):
    if isinstance(value, dict):
        return {k: normalize(v, root, omit) for k, v in value.items() if k not in omit}
    if isinstance(value, list):
        return [normalize(x, root, omit) for x in value]
    if isinstance(value, str) and root is not None:
        return value.replace(str(root), "$ROOT")
    return value


def first_difference(expected, actual, path="$"):
    if type(expected) is type(actual):
        if isinstance(expected, dict):
            for key in sorted(expected.keys() | actual.keys()):
                if key not in expected or key not in actual:
                    return f"{path}.{key}: {'unexpected' if key in actual else 'missing'}"
                diff = first_difference(expected[key], actual[key], f"{path}.{key}")
                if diff:
                    return diff
            return None
        if isinstance(expected, list):
            if len(expected) != len(actual):
                return f"{path}: expected {len(expected)} entries, got {len(actual)}"
            for i, pair in enumerate(zip(expected, actual)):
                diff = first_difference(*pair, f"{path}[{i}]")
                if diff:
                    return diff
            return None
        if actual == expected:
            return None
    return f"{path}: expected {str(expected)[:180]!r}, got {str(actual)[:180]!r}"


def same(expected, actual, label):
    diff = first_difference(expected, actual, label)
    if diff:
        raise Gate("mismatch", diff)


def tree_rss(group):
    output = subprocess.check_output(["ps", "-axo", "pgid=,rss="], text=True)
    return 1024 * sum(int(rss) for pgid, rss in map(str.split, output.splitlines()) if int(pgid) == group)


class Run:
    def __init__(self, args, wordc, directory):
        self.args, self.wordc, self.out = args, wordc, directory
        self.raw = directory / "raw"
        self.raw.mkdir()
        self.root = directory / "work"
        self.root.mkdir()
        self.env = {k: v for k, v in os.environ.items() if k != "WORD_STD" and not k.startswith("WORD_LOOP_")}
        self.env["PYTHONDONTWRITEBYTECODE"] = "1"
        self.commands = []
        self.observed, self.counters, self.samples = {}, {}, {}
        self.inputs = {"corpus": corpus_hashes()}
        harness = {p.relative_to(ROOT).as_posix(): digest(p.read_bytes())
                   for p in [Path(__file__).resolve(), Path(run_bench.__file__), Path(observe.__file__),
                             Path(scale.__file__), Path(measure.__file__), Path(ranges.__file__), Path(ledger.__file__)]}
        self.report = {
            "revision": git("rev-parse", "HEAD").decode().strip(), "baseline": BASE,
            "host": HOST, "target": TARGET, "suite": args.suite, "seed": 2026, "harness": harness,
            "compiler_sha256": digest(wordc.read_bytes()) if wordc and wordc.is_file() else None,
            "flags": {"target": TARGET, "seed": 2026},
            "inputs": self.inputs, "work": {}, "counters": self.counters,
            "expected": {}, "observed": self.observed, "samples": self.samples,
            "verdict": "BLOCKED", "first_difference": None,
        }

    def record(self, name, result):
        require(name not in self.observed, "duplicate result", name)
        self.observed[name] = result

    def command(self, name, *arguments, cwd=None, exits=(0,), profile=False):
        cwd = cwd or self.root
        args = list(map(str, arguments))
        prefix = f"{len(self.commands):04d}-{name}"
        stdout, stderr = (self.raw / f"{prefix}.{stream}" for stream in ("out", "err"))
        invoked = args
        if GUARD.is_file() and cwd != ROOT:
            invoked = [str(GUARD), "guard", "run", "--repo", str(ROOT), "--cwd", str(cwd), "--", *args]
        start = time.perf_counter_ns()
        rss = []
        with stdout.open("wb") as out, stderr.open("wb") as err:
            child = subprocess.Popen(invoked, cwd=cwd, env=self.env, stdout=out, stderr=err,
                                     start_new_session=os.name == "posix")
            try:
                if profile:
                    while child.poll() is None:
                        rss.append([time.perf_counter_ns() - start, tree_rss(child.pid)])
                        time.sleep(0.05)
                code = child.wait()
            finally:
                if child.poll() is None:
                    child.kill()
                    child.wait()
        wall = time.perf_counter_ns() - start
        receipt = {"command": invoked, "cwd": str(cwd), "exit": code, "wall_ns": wall,
                   "stdout": stdout.name, "stderr": stderr.name}
        self.commands.append(receipt)
        if profile:
            peak = max((v for _, v in rss), default=0)
            self.samples[name] = {"wall_ns": wall, "clock": "perf_counter_ns", "tree_peak_rss_bytes": peak,
                                  "source": "ps pgid,rss (KiB) for isolated process group", "rss": rss}
            require(peak > 0, "missing RSS", name, "BLOCKED")
        require(code in exits, "exit", f"{name}: expected {exits}, got {code} (see {prefix})")
        return code, stdout.read_text(encoding="utf-8"), stderr.read_text(encoding="utf-8")

    def agent(self, name, *args, exits=(0,), cwd=None, record=True, compiler=None, profile=False):
        code, stdout, _ = self.command(name, compiler or self.wordc, *args, "--format=agent",
                                       exits=exits, cwd=cwd, profile=profile)
        data = json.loads(stdout)
        require(data.get("ok") is (code == 0), "agent status", name)
        if "--no-cache" in args:
            require(data.get("cache_hits", 0) == 0, "cache hit with --no-cache", name)
        if record:
            self.record(name, {"exit": code, "result": normalize(data, self.root)})
        return data

    def finish(self):
        self.report["work"].update(commands=len(self.commands), assertions=len(self.observed))
        write_json(self.raw / "commands.json", self.commands)
        self.report["raw_sha256"] = digest(canonical(hashes(self.raw)))
        write_json(self.out / "report.json", self.report)


def checksum(kernel, actual):
    require(actual == run_bench.EXPECTED[kernel], "checksum", kernel)


def oracle(report, name, cases):
    result = report.get(name, {})
    require(cases > 0 and result.get("available") is True and result.get("executed") == cases
            and result.get("release_executed") == cases and result.get("mismatches") == 0
            and result.get("release_mismatches") == 0, "oracle", name)


def cache_record(record, key):
    payload = record.get("payload")
    require(payload == {"schema": 1, "key": key, "verdict": "proven"}
            and digest(canonical(payload)) == record.get("checksum"), "cache record", key)


def helpers(graph):
    live, todo = set(), ["main"]
    while todo:
        node = todo.pop()
        require(node in graph, "missing helper", node)
        if node not in live:
            live.add(node)
            todo.extend(graph[node])
    require(set(graph) == live, "dead helper", sorted(set(graph) - live))


def repair(source, offset):
    require(digest(source) == REPAIR_SHA and len(source) == 25, "repair input", len(source))
    patched = source[:offset] + b")" + source[offset:]
    require(patched == b"fn f() -> i64 { ret (1) }\n", "byte edit", offset)
    return patched


def selected(report):
    tests = report["tests"]
    require(tests and report["passed"] == len(tests) and report["failed"] == 0
            and all(t["status"] == "passed" for t in tests), "test selection", report["passed"])


def detector_controls(run, reference=None):
    run.report["expected"]["rejected_controls"] = 6
    source = (CORPUS / "dx/repair.word.in").read_bytes()
    payload = {"schema": 1, "key": REPAIR_SHA, "verdict": "proven"}
    record = {"payload": payload, "checksum": digest(canonical(payload))}
    graph = {"main": ["println"], "println": ["write"], "write": []}
    reports = {"linux-x64": {"available": True, "executed": 1, "release_executed": 1,
                             "mismatches": 0, "release_mismatches": 0}}
    tests = {"passed": 1, "failed": 0, "tests": [{"status": "passed"}]}
    cases = [
        ("checksum", lambda value: checksum("sum", value), "379213923212553708", "379213923212553709"),
        ("oracle", lambda value: oracle(value, "linux-x64", 1), reports, {}),
        ("cache record", lambda value: cache_record(value, REPAIR_SHA), record,
         {**record, "payload": {**payload, "verdict": "rejected"}}),
        ("dead helper", helpers, graph, {**graph, "dummy": []}),
        ("byte edit", lambda at: repair(source, at), 22, 23),
        ("test selection", selected, tests, {"passed": 0, "failed": 0, "tests": []}),
    ]
    for name, check, good, bad in cases:
        check(good)
        try:
            check(bad)
        except Gate as error:
            require(error.code == name, "wrong detector", error)
            run.record(name, {"valid": "accepted", "mutation": "rejected", "reason": str(error)})
        else:
            raise Gate("escaped control", name)
    run.counters["controls"] = len(cases)
    same(6, run.counters["controls"], "controls")
    if run.wordc and TARGET in ("macos-arm64", "linux-x64", "linux-arm64"):
        (run.root / "selector.word").write_bytes(b"fn test_one() -> i64 { ret 0 }\n")
        valid = run.agent("selected-case", "test", "selector.word", record=False)
        selected(valid)
        empty = run.agent("empty-selection", "test", "selector.word", "--filter=absent",
                          exits=(1,), record=False)
        require(not empty["tests"] and any("no tests matched" in msg for msg in empty["errors"]),
                "no-match behavior", empty)
        run.counters["selector_tests"] = valid["passed"]


def packages(source):
    lock = tomllib.loads((source / "Cargo.lock").read_text())["package"]
    members = tomllib.loads((source / "Cargo.toml").read_text())["workspace"]["members"]
    for member in members:
        path = (source / member).resolve()
        require(path.is_relative_to((source / "crates").resolve()), "nonlocal member", member)
        package = tomllib.loads((path / "Cargo.toml").read_text())
        same(path.name, package["package"]["name"], "package identity")
    names = sorted(Path(member).name for member in members)
    require(len(set(names)) == len(lock) == 23, "package count", len(lock))
    same(names, sorted(p["name"] for p in lock), "workspace packages")
    for package in lock:
        require("source" not in package and "checksum" not in package, "external package", package["name"])
    return names


def loop_manifest(source):
    loops = defaultdict(list)
    counts = defaultdict(Counter)
    for filename in ("positive", "negative"):
        with (CORPUS / f"loops/{filename}.tsv").open(encoding="utf-8", newline="") as f:
            for record in csv.DictReader(f, delimiter="\t"):
                file = record["file"]
                require((file in BAD_EXAMPLES) == (filename == "negative"), "corpus partition", file)
                group = "negative" if file in BAD_EXAMPLES else file.split("/")[0]
                require(group in DENOMINATOR and (source / file).resolve().is_relative_to(source),
                        "corpus path", file)
                start, end, left, right = (int(record[k]) for k in ("start", "end", "from", "to"))
                data = (source / file).read_bytes()
                key = (file, start)
                require(0 <= start < left < right < end <= len(data) and data[start:].startswith(b"while ")
                        and data[end - 1:end] == b"}", "loop span", key)
                same(record["sha256"], digest(data[left:right]), f"{key} clause")
                kind = record["kind"]
                require(kind in ("inv", "dec") and data[left:right].startswith(kind.encode() + b" "),
                        "clause kind", key)
                same(len(loops[key]) + 1, int(record["clause"]), f"{key} ordinal")
                counts[group]["loops"] += int(not loops[key])
                counts[group][kind] += 1
                loops[key].append(record)
    totals = {group: tuple(counts[group][k] for k in ("loops", "inv", "dec")) for group in counts}
    same(DENOMINATOR, totals, "loop denominator")
    return loops


def semantic(data, required):
    codes = {diagnostic["code"] for diagnostic in data["diagnostics"]}
    require(data["status"] == "rejected" and codes and required <= codes and "E_PARSE" not in codes,
            "semantic rejection", sorted(codes))
    return sorted(codes)


def holdout_pairs():
    source = (CORPUS / "loops/holdout.word").read_text()
    mutations = json.loads((CORPUS / "loops/mutations.json").read_bytes())
    same({family: 5 for family in FAMILIES}, dict(Counter(m["family"] for m in mutations)), "families")
    starts = list(re.finditer(r"^(?:pub )?fn (\w+)\(", source, re.M))
    names = [match[1] for match in starts]
    same(names, [m["name"] for m in mutations], "holdout declarations")
    same(40, len(set(names)), "holdout identities")
    for i, mutation in enumerate(mutations):
        name, old, new = (mutation[k] for k in ("name", "before", "after"))
        end = starts[i + 1].start() if i + 1 < len(starts) else len(source)
        positive = source[starts[i].start():end]
        same(["while", "inv", "dec"], re.findall(r"^\s*(while|inv|dec)\b", positive, re.M), name)
        require(positive.count(old) == 1 and old != new, "mutation site", name)
        yield mutation, positive


OVERSHOOT_RANK_MUTATIONS = {
    "trim_blocks",
    "next_page",
    "advance_clock",
    "pair_for_total",
    "rewind_to",
    "walk_back",
    "last_open_day",
}


def invalid_partner(data, mutation):
    expected = mutation["codes"]
    if mutation["name"] in OVERSHOOT_RANK_MUTATIONS:
        expected = [code for code in expected if code != "E_LOOP_NO_PROGRESS"]
    codes = semantic(data, set(expected))
    same(expected, codes, mutation["name"])
    require(any(code.startswith("E_LOOP_") or code in {
        "E_POSTCOND_FAIL", "E_BOUNDS_UNPROVEN", "E_SLICE_BOUNDS", "E_INT_OVERFLOW"
    } for code in codes), "non-verification error", mutation["name"])
    return codes


def holdout(run):
    pairs = list(holdout_pairs())
    run.agent("holdout-all", "verify", "bench/word3/loops/holdout.word", "--target=linux-x64", "--no-cache")
    histogram = Counter()
    for mutation, positive in pairs:
        name, old, new = (mutation[k] for k in ("name", "before", "after"))
        path = f"{name}.word"
        args = ("verify", path, "--target=linux-x64", "--no-cache")
        (run.root / path).write_bytes(positive.encode())
        data = run.agent(f"valid-{name}", *args)
        require(data["status"] == "proven" and data["functions"] == 1 and data["proven_obligations"] > 0,
                "holdout work", name)
        (run.root / path).write_bytes(positive.replace(old, new).encode())
        data = run.agent(f"invalid-{name}", *args, exits=(1,))
        histogram.update(invalid_partner(data, mutation))
    run.counters.update(positive_holdout=len(pairs), rejected_holdout=len(pairs),
                        holdout_diagnostics=dict(histogram))


def loop_commands(loops):
    files = sorted({path for path, _ in loops if not path.startswith("std/")})
    return {file: ("verify", file, STD) for file in files} | {"std": ("ws", "verify", "std/word-std", "--jobs=1")}


def ablate(run, loops):
    copy = run.root / "ablation"
    for path in ("examples", "bench/kernels", "std/word-std"):
        shutil.copytree(run.root / path, copy / path)
    commands = loop_commands(loops)
    removals = Counter()
    accepted = []
    for (file, start), clauses in sorted(loops.items()):
        if file in BAD_EXAMPLES:
            continue
        path = copy / file
        old = path.read_bytes()
        changed = bytearray(old)
        for clause in clauses:
            left, right = int(clause["from"]), int(clause["to"])
            changed[left:right] = b" " * (right - left)
        path.write_bytes(changed)
        group = file.split("/")[0]
        args = commands["std" if group == "std" else file]
        label = f"ablate-{path.stem}-{group}-{start}"
        data = run.agent(label, *args, "--target=linux-x64", "--no-cache", cwd=copy, exits=(0, 1), record=False)
        if data["ok"]:
            removals[group] += len(clauses)
            accepted.append([file, start])
        else:
            semantic(data, set())
            path.write_bytes(old)
    for i, (file, args) in enumerate(commands.items()):
        if file not in BAD_EXAMPLES:
            run.agent(f"combined-{i}", *args, "--target=linux-x64", "--no-cache", cwd=copy)
    same({"examples": 12, "bench": 18, "std": 21}, dict(removals), "ablation")
    same(26, len(accepted), "fully omitted loops")
    run.counters.update(ablated_clauses=sum(removals.values()), ablated_loops=len(accepted))
    run.record("ablation", {"removed": accepted, "clauses": dict(removals)})


def cache_experiments(run):
    root = run.root / "incremental"
    root.mkdir()
    capture = run.args.command == "capture"
    run.env["WORD_CACHE_DIR"] = str(run.root / "work-cache")
    source = (CORPUS / "cache/edits.word").read_text()
    body = source.replace("ret 1", "ret 2")
    contract = body.replace("ret > 0", "ret >= 1", 1)
    bad = source.replace("ret 1", "ret 0")
    for label, text, hits in (("cold", source, 0), ("warm", source, 3), ("body", body, 2),
                              ("contract", contract, 0 if capture else 1), ("failed", bad, None)):
        (root / "edit.word").write_text(text, encoding="utf-8", newline="\n")
        data = run.agent("edit-" + label, "verify", "edit.word", cwd=root, exits=(int(hits is None),))
        if hits is None:
            semantic(data, {"E_POSTCOND_FAIL"})
        else:
            same([3, hits], [data["functions"], data["cache_hits"]], label)
            if not capture:
                same(2, data["proven_obligations"], label + " logical obligations")
                if label == "warm":
                    same(0, data["fresh_queries"], "warm queries")
    for name, leaf in scale.generate(root).items():
        project = root / name
        texts = sorted(project.rglob("*.word"))
        sizes = [len(re.findall(rb"^(?:pub )?fn ", p.read_bytes(), re.M)) for p in texts]
        same([1000] if name == "single" else [100] * 10, sizes, name)
        run.inputs[name] = hashes(project)
        original = leaf.read_text()
        require(original.count(scale.LEAF) == 1, "scale leaf", name)
        for label, result in (("cold", 1), ("warm", 1), ("edited", 2), ("broken", 0)):
            replacement = scale.LEAF.replace("ret 1", f"ret {result}")
            leaf.write_bytes(original.replace(scale.LEAF, replacement).encode())
            data = run.agent(f"{name}-{label}", "ws", "verify", ".", "--target=linux-x64", "--jobs=1",
                             cwd=project, exits=(int(result == 0),))
            if result == 0:
                semantic(data, {"E_POSTCOND_FAIL"})
                continue
            same(len(sizes), data["crates_verified"], f"{name} crates")
            if label == "cold":
                counts = [c["functions_verified"] for c in data["crates"]]
                same([1004] if name == "single" else [102, 104, 104, 108, 110] * 2, counts, name)
                require(not data["warnings"] and data["cache_hits"] == 0, "scale cold", name)
                run.counters[name] = {"source_functions": sum(sizes), "verified_units": sum(counts)}
            if label == "warm":
                same(data["functions_verified"], data["cache_hits"], f"{name} warm")
                if not capture:
                    same(0, data["fresh_queries"], f"{name} warm queries")
                    cold = run.observed[f"{name}-cold"]["result"]
                    same(cache_semantics(cold, run.root), cache_semantics(data, run.root), f"{name} warm semantics")


def artifact(run, label, source, target, *flags, workspace=False):
    name = f"artifacts/{label}"
    path = run.root / name
    command = ("ws", "build") if workspace else ("build",)
    data = run.agent(label, *command, source, f"--target={target}", "--no-cache", *flags, "-o", name)
    same("built", data["status"], label)
    if workspace:
        require(len(data["artifacts"]) == 1, "artifact count", label)
        data = data["artifacts"][0]
    binary = path.read_bytes()
    require(binary, "empty build", label)
    same([len(binary), digest(binary)], [data["bytes"], data["sha256"]], label)
    return name


def pal_vector(run, prefix="pal"):
    vector = json.loads((CORPUS / "abi/pal.json").read_bytes())
    page = bytearray(65536)
    same(len(page), vector["page_bytes"], "PAL bytes")
    for kind in ("input", "output"):
        for offset, values in vector[f"{kind}_words"].items():
            struct.pack_into(f"<{len(values)}q", page, 8 * int(offset), *values)
        if kind == "output":
            page[49152:49156] = vector["text"].encode("utf-8")
        same(vector[f"{kind}_sha256"], digest(page), f"PAL {kind}")
        run.record(f"{prefix}-{kind}", digest(page))


def debug_rows(run, target, profile, *flags):
    name = f"rows-{target}-{profile}"
    path = artifact(run, name, "bench/word3/proof/rows.word", target, "--debug", *flags)
    if platform.system() == "Darwin":
        _, output, _ = run.command(name + "-lines", "dwarfdump", "--debug-line", path)
        rows = [[int(a, 16), int(line), int(file)] for a, line, file in re.findall(
            r"^(0x\w+)\s+(\d+)\s+\d+\s+(\d+)\s+", output, re.M)]
    else:
        _, output, _ = run.command(name + "-lines", "readelf", "--debug-dump=decodedline", path)
        rows = [[int(a, 16), int(line), 1] for line, a in re.findall(
            r"rows\.word\s+(\d+)\s+(0x\w+)", output)]
    require("rows.word" in output and set(range(2, 8)) <= {r[1] for r in rows}
            and len({r[0] for r in rows}) >= 6, "DWARF statement rows", name)
    if run.args.command != "capture":
        tool = ("dwarfdump", "--debug-info") if platform.system() == "Darwin" else ("readelf", "--debug-dump=info")
        _, info, _ = run.command(name + "-locals", *tool, path)
        require("DW_TAG_subprogram" in info and "DW_TAG_base_type" in info
                and info.count("DW_TAG_variable") == info.count("DW_OP_fbreg") == 3,
                "DWARF frame locals", name)
    run.record(name + "-lines", rows)


def artifacts(run):
    (run.root / "artifacts").mkdir()
    targets = ("linux-x64", "linux-arm64", "windows-x64", "macos-arm64", "ios-arm64",
               "android-arm64", "wasm32", "baremetal-x64")
    for target in targets:
        flags = ["--emit=obj"] if target == "macos-arm64" and TARGET != target else []
        artifact(run, f"minimal-{target}", "bench/word3/reach/minimal.word", target, "--release", *flags)
    artifact(run, "minimal-project", "bench/word3/proof/minimal", "linux-x64", "--release", workspace=True)
    artifact(run, "ui-module", "std/word-ui", "wasm32", "--crate=word-ui-draw", "--release", workspace=True)
    bootstrap = artifact(run, "bootstrap-1", "selfhost/wordc_bootstrap.word", "linux-x64", "--release")
    if TARGET == "linux-x64":
        hashes_by_stage = []
        for stage in (2, 3):
            dest = f"artifacts/bootstrap-{stage}"
            run.command(f"bootstrap-{stage}", bootstrap, "selfhost/wordc_bootstrap.word", dest)
            bootstrap = dest
            binary = run.root / dest
            require(binary.stat().st_size > 0, "empty bootstrap", stage)
            binary.chmod(0o700)
            hashes_by_stage.append(digest(binary.read_bytes()))
        same(*hashes_by_stage, "bootstrap fixed point")
        run.record("bootstrap-fixed-point", hashes_by_stage)
    for target in ("linux-x64", "macos-arm64") if TARGET == "macos-arm64" else ("linux-x64",):
        for kind in ("public-object", "executable"):
            name = f"{kind}-{target}"
            flags = ("--emit=obj",) if kind == "public-object" else ()
            path = artifact(run, name, "bench/word3/abi/exports.word", target, "--release", *flags)
            _, symbols, _ = run.command(name + "-symbols", "nm", "-g", path)
            exports = sorted(line.split()[-1] for line in symbols.splitlines() if len(line.split()) == 3)
            if flags:
                require({"visible", "word_entry"} <= {s.lstrip("_") for s in exports},
                        "public symbols", name)
            run.record(name + "-symbols", exports)
        for profile, flags in (("fast", ()), ("release", ("--release",))):
            debug_rows(run, target, profile, *flags)
    specimen = "bench/word3/reach/println.word"
    obj = artifact(run, "println", specimen, "linux-x64", "--release", "--emit=obj")
    _, asm, _ = run.command("println-disassembly", "objdump", "-d", obj)
    main = re.search(r"^([0-9a-f]+) <main>:", asm, re.M)
    calls = re.findall(r"\bcallq?\s+(?:0x)?([0-9a-f]+)\b", asm)
    require(main and len(calls) == 1, "println call graph", calls)
    positions = [int(main[1], 16), int(calls[0], 16)]
    same([195, 131], positions, "known unused integer printer")
    run.record("println-main-and-call", positions)
    for name, file in (("println", specimen), ("showcase", "examples/verified_v1_showcase.word")):
        _, ir, _ = run.command(f"ir-{name}", run.wordc, "ir", file, "--target=linux-x64")
        require("entry @main" in ir and "fn @main(" in ir, "IR entry", name)
        run.record(f"ir-{name}", ir)
    run.counters["artifact_targets"] = len(targets)


def visible_contract(run, loops):
    for path, args in loop_commands(loops).items():
        label = "verify-" + Path(path).stem
        failure = path in BAD_EXAMPLES
        data = run.agent(label, *args, "--target=linux-x64", "--no-cache", exits=(int(failure),))
        if failure:
            semantic(data, BAD_EXAMPLES[path])
        else:
            require(data["status"] == "proven" and data.get("functions", data.get("functions_verified", 0)) > 0,
                    "verify work", path)
    for file in ("examples/verified_v1_showcase.word", "examples/http_loopback_demo.word",
                 "selfhost/wordc_bootstrap.word", "bench/word3/proof/unverified.word"):
        data = run.agent("verify-" + Path(file).stem, "verify", file, "--no-cache")
        if file.endswith("/unverified.word"):
            same(["unverified_generic"], data["trust_assumptions"], "unverified trust")
            same(["W_UNVERIFIED_GENERIC"], [w["code"] for w in data["warnings"]], "generic warning")
    data = run.agent("solver-unknown", "verify", "bench/word3/proof/unknown.word", "--no-cache", exits=(1,))
    semantic(data, {"E_PROOF_UNKNOWN"})
    data = run.agent("cap-denied", "ws", "verify", "bench/word3/proof/denied",
                     "--jobs=1", "--no-cache", exits=(3,))
    semantic(data, {"E_CAP_BUDGET_EXCEEDED"})
    for path in ("std/word-std", "std/word-ui", "bench/word3/proof/minimal"):
        if path != "std/word-std":
            run.agent(f"verify-{Path(path).name}", "ws", "verify", path, "--no-cache", "--jobs=1")
        audit = run.agent(f"audit-{Path(path).name}", "ws", "audit", path)
        require(audit["status"] == "audit_ok" and audit["violations"] == [] and audit["crates"],
                "workspace audit", path)
    collections = "examples/collections_test.word"
    run.agent("inspect", "inspect", collections)
    for name, flags in (("fast", ()), ("release", ("--release",))):
        tests = run.agent("test-" + name, "test", collections, STD, *flags)
        selected(tests)
        same(10, tests["passed"], name)
    run.counters["collection_tests_per_profile"] = tests["passed"]
    run.agent("empty-filter", "test", collections, STD, "--filter=__word3_none__", exits=(1,))
    broken = "bench/word3/dx/repair.word.in"
    error = run.agent("before-repair", "verify", broken, "--no-cache", exits=(2,))
    same(["E_PARSE", 1, 24], [error["code"], error["line"], error["col"]], "repair span")
    (run.root / "fixed.word").write_bytes(repair((run.root / broken).read_bytes(), 22))
    run.agent("after-repair", "verify", "fixed.word", "--no-cache")
    bounds = "bench/bounds_rattle_bench.word"
    run.command("format-bounds", run.wordc, "fmt", bounds)
    same((ROOT / bounds).read_bytes(), (run.root / bounds).read_bytes(), "formatted benchmark")
    _, stdout, stderr = run.command("format-check", run.wordc, "fmt", "--check", "examples",
                                    "std/word-std", "std/word-ui", "bench/kernels", bounds, "selfhost", "bench/word3")
    run.record("format-check", [stdout, stderr])
    pal_vector(run)
    artifacts(run)


def cargo_environment(run):
    _, cargo, _ = run.command("cargo-path", "rustup", "which", "cargo", cwd=ROOT)
    run.env.update(HSTN_CARGO=cargo.strip(), CARGO_TARGET_DIR=str(Path.home() / ".cache/cargo-target-word"),
                   CARGO_BUILD_JOBS="2", RUSTFLAGS="-D warnings", CARGO_TERM_COLOR="never")
    run.report["flags"].update({k: run.env[k] for k in ("HSTN_CARGO", "CARGO_TARGET_DIR", "CARGO_BUILD_JOBS", "RUSTFLAGS")})


def toolchain(run):
    _, version, _ = run.command("toolchain", "rustc", "-vV")
    _, houston, _ = run.command("houston", "hstn", "status", cwd=ROOT)
    run.report["machine"].update(rustc=version.strip(), houston=houston.splitlines()[0])
    run.triple = re.search(r"^host: (\S+)", version, re.M)[1]
    tools = {"cargo": run.env["HSTN_CARGO"], "hstn": shutil.which("hstn"), "python": sys.executable}
    if sysroot := run.env.get("HSTN_SYSROOT"):
        tools["hstn_rustc"] = Path(sysroot) / "bin/rustc"
        _, driver, _ = run.command("houston-rustc", tools["hstn_rustc"], "-vV", cwd=ROOT)
        run.report["machine"]["hstn_rustc"] = driver.strip()
    run.inputs["tools"] = {name: digest(Path(path).read_bytes()) for name, path in tools.items()}


def compiler_sources(root):
    files = [root / "Cargo.toml", root / "Cargo.lock"]
    files.extend(p for p in (root / "crates").rglob("*")
                 if p.is_file() and p.suffix in (".rs", ".toml", ".c", ".h")
                 and not {".wordcache", "target"}.intersection(p.relative_to(root).parts))
    return digest(canonical({p.relative_to(root).as_posix(): digest(p.read_bytes()) for p in files}))


def cargo_executable(log, root):
    messages = [json.loads(line) for line in log.splitlines()]
    outputs = [m for m in messages if m["reason"] == "compiler-artifact" and m["target"]["name"] == "wordc"]
    same(1, len(outputs), "candidate artifact count")
    artifact = outputs[0]
    same(str(root / "crates/word-cli/src/main.rs"), artifact["target"]["src_path"], "candidate entry")
    same(["bin"], artifact["target"]["kind"], "candidate target")
    require(artifact["profile"]["opt_level"] == "3" and not artifact["profile"]["test"]
            and artifact["executable"], "candidate release build", artifact["profile"])
    return Path(artifact["executable"])


def copy_candidate(run, archive):
    shutil.copytree(ROOT / "crates", archive / "crates", copy_function=shutil.copy,
                    ignore=shutil.ignore_patterns("target", ".wordcache", "__pycache__"))
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copy(ROOT / name, archive / name)
    same(run.inputs["candidate_sources_sha256"], compiler_sources(archive), "candidate sources")


def bind_candidate(run):
    run.inputs["candidate_sources_sha256"] = compiler_sources(ROOT)
    target = Path(run.env["CARGO_TARGET_DIR"])
    prefer_explicit = run.wordc == target / run.triple / "release/wordc"
    checked = {}
    for explicit in (prefer_explicit, not prefer_explicit):
        root = ROOT
        flags = []
        if explicit:
            root = run.root / "candidate-build"
            copy_candidate(run, root)
            flags = [f"--target={run.triple}"]
        _, log, _ = run.command("candidate-build", "hstn", "cargo", "--no-reuse", "build", "--frozen",
                                "--release", "--bin", "wordc", "--bin", "smt_oracle",
                                "--message-format=json-render-diagnostics", *flags, cwd=root)
        artifact = cargo_executable(log, root)
        built = digest(artifact.read_bytes())
        checked[str(artifact)] = built
        if run.report["compiler_sha256"] == built:
            run.report["compiler_build"] = {"command": len(run.commands) - 1, "artifact": str(artifact),
                                            "revision": run.report["revision"], "sha256": built,
                                            "source_sha256": run.inputs["candidate_sources_sha256"]}
            return
    raise Gate("candidate compiler", f"{run.report['compiler_sha256']} does not match {checked}")


def rust_cases(stdout, stderr):
    targets = []
    for path, binary in re.findall(r"^\s*Running (?:unittests )?(\S+) \((.+)\)$", stderr, re.M):
        package = re.search(r"/build/(word-[^/]+)/", binary)
        owner = package[1] if package else Path(binary).stem.rsplit("-", 1)[0]
        targets.append(f"{owner}/{path}")
    groups = re.findall(r"^running (\d+) tests?\n(.*?)^test result: ok\. (\d+) passed; 0 failed; 0 ignored;",
                        stdout, re.M | re.S)
    require(targets and len(groups) >= len(targets), "Rust test groups", [len(targets), len(groups)])
    registry = {}
    for i, (total, output, passed) in enumerate(groups):
        if int(total) == 0:
            continue
        target = targets[i] if i < len(targets) else f"doctest-{i}"
        cases = sorted(re.findall(r"^test (.+?) \.\.\. ok$", output.partition("\nsuccesses:")[0], re.M))
        require(target not in registry and len(set(cases)) == len(cases) == int(total) == int(passed),
                "Rust selection", target)
        registry[target] = cases
    count = sum(map(len, registry.values()))
    if TARGET == "macos-arm64":
        require(count >= 1687, "Rust test count", count)
    for group in ("gate_v12", "hir_ssot", "test_command", "os_runtime", "phase2", "exec", "intrinsics"):
        require(any(key.endswith(f"/tests/{group}.rs") for key in registry), "missing Rust group", group)
    return registry


def rust_gate(run, capture, reference):
    directory = run.root if capture else ROOT
    flags = [f"--target={run.triple}"] if capture else []
    mode = ["--no-reuse"] if capture else []
    _, stdout, stderr = run.command("rust-tests", "hstn", "cargo", *mode, "test", "--workspace", "--no-fail-fast",
                                    *flags, "--", "--show-output", cwd=directory)
    cases = rust_cases(stdout, stderr)
    skips = sorted(set(re.findall(r"\bSKIP(?:PED)?\b[^\n]*", stdout + stderr)))
    if TARGET == "linux-x64":
        skips = [s for s in skips if not s.startswith(("SKIP: not a macos-arm64 host", "SKIP: no iphoneos SDK"))]
    require(not skips, "skipped Rust execution", skips, "BLOCKED")
    if not capture:
        for key, expected in reference["rust_cases"].items():
            missing = sorted(set(expected) - set(cases.get(key, ())))
            require(not missing, "lost Rust tests", f"{key}: {missing}")
    run.report["rust_cases"] = cases
    run.counters.update(rust_groups=len(cases), rust_passed=sum(map(len, cases.values())))


def instance_map(run, observer):
    loops = loop_manifest(run.root)
    locations = {f"{file}:{rows[0]['line']}:{rows[0]['col']}" for (file, _), rows in loops.items()}
    result = defaultdict(set)
    for i, (file, arguments) in enumerate(loop_commands(loops).items()):
        code, text, log = run.command(f"loop-trace-{i}", observer, *arguments,
                                      "--no-cache", "--target=linux-x64", "--format=agent",
                                      exits=(int(file in BAD_EXAMPLES),))
        response = json.loads(text)
        same(code == 0, response["ok"], file)
        label = "verify-" + Path(file).stem
        same(cache_semantics(run.observed[label]["result"], run.root), cache_semantics(response, run.root),
             f"observer parity {file}")
        _, instances = observe.trace(log, run.root)
        for location, names in instances.items():
            if location in locations:
                result[location].update(names)
    same(sorted(locations), sorted(result), "observed loop instances")
    return {key: sorted(names) for key, names in sorted(result.items())}


def snapshot_observer(run, archive):
    product = Path(run.env["CARGO_TARGET_DIR"]) / run.triple / "word3-observer/wordc"
    require(product.resolve() != run.wordc, "observer path", product)
    observe.instrument(archive)
    run.command("observer-build", "hstn", "cargo", "--no-reuse", "build", "--frozen",
                "--config", 'profile.word3-observer.inherits="release"', "--profile", "word3-observer",
                f"--target={run.triple}", "--bin", "wordc", cwd=archive)
    observer = run.out / "observer"
    shutil.copy2(product, observer)
    run.inputs["observer_sha256"] = digest(observer.read_bytes())
    instances = instance_map(run, observer)
    same(json.loads((CORPUS / "loops/instances.json").read_bytes()), instances, "instance map")
    run.report["instances"] = instances
    run.counters["loop_instances"] = sum(map(len, instances.values()))
    return observer


def profile_build(run, compiler, project, state, measured):
    name = f"word-{state}" if measured else f"control-{state}"
    data = run.agent(name, "build", "bench/kernels/bsearch.word", "--release", STD,
                     f"--target={TARGET}", "-o", "profile-app", cwd=project, compiler=compiler,
                     record=False, profile=measured)
    binary = (project / "profile-app").read_bytes()
    require(data["functions"] > 0 and binary and data["status"] == "built", "profile work", name)
    same([len(binary), digest(binary)], [data["bytes"], data["sha256"]], name)
    return normalize(data, project)


def verify_capture_compiler(report):
    rebuilt = report["samples"]["rust-clean"]["sha256"]
    same(rebuilt, report["samples"]["rust-incremental"]["sha256"], "pristine rebuild")
    supplied = report["compiler_sha256"]
    require(re.fullmatch(r"[0-9a-f]{64}", rebuilt), "compiler digest", rebuilt)
    if supplied == rebuilt:
        return "explicit"
    same(BASE_RELEASES.get(report["host"]), {"default": supplied, "explicit": rebuilt}, "BASE compiler")
    return "default"


def profile_reference(run, archive, build):
    require(TARGET in ("macos-arm64", "linux-x64"), "profiling host", HOST, "BLOCKED")
    product = Path(run.env["CARGO_TARGET_DIR"]) / run.triple / "release/wordc"
    sources = list((archive / "crates").rglob("*.rs"))
    run.inputs["rust_sources"] = {"files": len(sources), "bytes": sum(p.stat().st_size for p in sources)}
    project = archive / "bench/kernels/bsearch.word"
    run.inputs["word_profile"] = {
        "source": project.relative_to(archive).as_posix(), "sha256": digest(project.read_bytes()),
        "std": hashes(archive / "std/word-std"),
    }
    for state in ("clean", "incremental"):
        if state == "incremental":
            (archive / "crates/word-cli/src/main.rs").touch()
        print(f"Profiling Rust {state} build", flush=True)
        _, _, log = run.command(f"rust-{state}", *build, "--bin", "smt_oracle", cwd=archive, profile=True)
        compiled = re.findall(r"Compiling (word-[\w-]+) ", log)
        expected = packages(archive) if state == "clean" else ["word-cli"]
        same(expected, sorted(compiled), f"{state} build work")
        run.samples[f"rust-{state}"]["packages"] = compiled
        run.samples[f"rust-{state}"]["sha256"] = digest(product.read_bytes())
    run.inputs["reference_build_target"] = verify_capture_compiler(run.report)
    print("Profiling compiler phases in a private archive", flush=True)
    control = run.root / "profile-control"
    for path in ("bench/kernels", "std/word-std"):
        shutil.copytree(archive / path, control / path)
    states = ("cold", "warm")
    expected = {state: profile_build(run, run.wordc, control, state, False) for state in states}
    observer = snapshot_observer(run, archive)
    run.report["profiling"] = {
        "clock": "std::time::Instant", "measurement": "inclusive spans in an instrumented 9313f62 archive",
        "stack_reservation_bytes_per_worker": 60 * 1024 * 1024,
        "memory_scope": "process group, sampled across the entire command, not additive across phases",
        "source": "bench/word3/proof/observe.py",
    }
    for state in states:
        name = f"word-{state}"
        data = profile_build(run, observer, archive, state, True)
        same(cache_semantics(expected[state], archive), cache_semantics(data, archive), f"{name} instrumentation parity")
        same(expected[state]["cache_hits"], data["cache_hits"], f"{name} instrumentation hits")
        log = (run.raw / run.commands[-1]["stderr"]).read_text(encoding="utf-8")
        phases, _ = observe.trace(log, archive)
        if state == "cold":
            required = {phase for phase, _, _ in observe.TIMERS}
            if TARGET == "linux-x64":
                required.remove("link")
            require(required <= phases.keys() and data["cache_hits"] == 0, "phase coverage", required - phases.keys())
        else:
            require(data["cache_hits"] > 0, "warm profile", name)
        for phase in phases.values():
            phase["inclusive_wall_fraction"] = phase["inclusive_ns"] / run.samples[name]["wall_ns"]
        run.samples[name].update(phases=phases, control=expected[state], functions=data["functions"],
                                 cache_hits=data["cache_hits"],
                                 input_bytes=project.stat().st_size, output_sha256=data["sha256"])
    same(run.samples["word-cold"]["functions"], run.samples["word-warm"]["functions"], "profile function count")
    same(run.samples["word-cold"]["output_sha256"], run.samples["word-warm"]["output_sha256"], "profile artifact")


VERIFIER_LEAVES = {
    "word-verify-borrow",
    "word-verify-logic",
    "word-verify-contracts",
    "word-x86-encode",
}


def stage_one_packages(frozen, graph):
    same(23, len(frozen), "frozen package count")
    same(sorted(frozen + list(VERIFIER_LEAVES)), sorted(graph), "Stage 1 packages")
    return sorted(graph)


def baseline_diagnostics_v3(value):
    if isinstance(value, list):
        return [baseline_diagnostics_v3(item) for item in value]
    if not isinstance(value, dict):
        return value
    projected = {key: baseline_diagnostics_v3(item) for key, item in value.items()}
    if {"code", "file", "message", "line", "col", "fix_hint"} <= value.keys():
        projected.update(schema="word.diagnostic.v3", edits=[], trust_assumptions=[])
        if value["code"] == "E_POSTCOND_FAIL" and value["file"] in ("./src/lib.word", "./crates/a/src/lib.word"):
            projected["file"] = value["file"].removeprefix("./")
        if value["code"] == "E_PARSE" and value["file"] == "bench/word3/dx/repair.word.in":
            source = (CORPUS / "dx/repair.word.in").read_bytes()
            same(REPAIR_SHA, digest(source), "baseline repair input")
            projected.update(cause="semantic", known=[], missing=None, violated=None,
                             edits=[expected_edit(value["file"], source, 22, 22, ")", "certain")])
    return projected


def compare_baseline(frozen, actual):
    expected = baseline_diagnostics_v3(frozen)
    same(sorted(frozen), sorted(actual), "baseline observations")
    expected["packages"] = stage_one_packages(frozen["packages"], actual["packages"])
    if "edit-cold" in expected:
        for state, hits in (("warm", 3), ("body", 2), ("contract", 1)):
            expected[f"edit-{state}"]["result"].update(
                cache_hits=hits, proven_obligations=expected["edit-cold"]["result"]["proven_obligations"])
    for fixture in SCALE_COUNTS:
        if f"{fixture}-cold" in expected:
            cold = expected[f"{fixture}-cold"]["result"]["crates"]
            for state in ("warm", "edited", "broken"):
                crates = expected[f"{fixture}-{state}"]["result"]["crates"]
                for i, (crate, original) in enumerate(zip(crates, cold, strict=True)):
                    crate["proven_obligations"] = original["proven_obligations"] - int(state == "broken" and i == 0)
    for name in frozen:
        if re.fullmatch(r"rows-(linux-x64|macos-arm64)-(fast|release)", name):
            report = actual[name]["result"]
            require(report["bytes"] > 0 and re.fullmatch(r"[0-9a-f]{64}", report["sha256"]),
                    "debug artifact", name)
            result = dict(frozen[name]["result"], bytes=report["bytes"], sha256=report["sha256"])
            expected[name] = dict(frozen[name], result=result)
            if name.endswith("-release"):
                key = name + "-lines"
                rows = actual[key]
                same([row[1:] for row in frozen[key]], [row[1:] for row in rows], key)
                same(frozen[key][0][0], rows[0][0], key + " entry")
                require(all(left[0] < right[0] for left, right in zip(rows, rows[1:])),
                        "DWARF instruction order", key)
                expected[key] = rows
    same(expected, normalize(actual, None, {"fresh_queries", "debug_key", *IR_COUNTS}), "baseline")


def baseline(run, reference):
    capture = run.args.command == "capture"
    run.report["flags"].update(verification_target="linux-x64", workspace_jobs=1)
    run.report["expected"].update(loop_counts=DENOMINATOR, holdout_pairs=40, ablated_clauses=51,
                                  local_crates=23 if capture else 26, cache_hits=[0, 3, 2, 0 if capture else 1])
    if not capture:
        run.report["expected"]["minimum_rust_tests"] = reference["counters"]["rust_passed"]
    require(TARGET in ("macos-arm64", "linux-x64"), "baseline host", HOST, "BLOCKED")
    cargo_environment(run)
    run.inputs["archive_sha256"] = frozen_tree(run.root)
    run.report["machine"] = {"python": platform.python_version(), "os": platform.platform(),
                             "cpus": os.cpu_count(), "load": os.getloadavg(),
                             "pe64_image": os.environ.get("WORD_PE64_EXEC_IMAGE", "debian:bookworm-slim")}
    run.report["machine"]["cpu"] = (run_bench.machine()["cpu"] if TARGET == "macos-arm64"
                                     else platform.processor())
    _, compiler_version, _ = run.command("compiler-version", run.wordc, "--version")
    run.report["machine"]["compiler"] = compiler_version.strip()
    toolchain(run)
    if not capture:
        bind_candidate(run)
        same(reference["inputs"]["archive_sha256"], run.inputs["archive_sha256"], "pinned archive")
    frozen = packages(run.root)
    run.record("packages", frozen if capture else stage_one_packages(frozen, product_graph(ROOT)[0]))
    print("Checking named Rust tests", flush=True)
    rust_gate(run, capture, reference)
    shutil.copytree(CORPUS, run.root / "bench/word3", ignore=shutil.ignore_patterns("__pycache__"))
    loops = loop_manifest(run.root)
    for sign in ("positive", "negative"):
        items = [rows for (file, _), rows in loops.items() if (file in BAD_EXAMPLES) == (sign == "negative")]
        run.counters[f"{sign}_loops"] = len(items)
        run.counters[f"{sign}_clauses"] = sum(map(len, items))
    run.record("loop-counts", {k: list(v) for k, v in DENOMINATOR.items()})
    print("Checking CLI results, artifact hashes, symbols and line tables", flush=True)
    visible_contract(run, loops)
    print("Verifying each holdout pair and the incremental fixtures", flush=True)
    holdout(run)
    cache_experiments(run)
    print("Replaying cumulative clause removal", flush=True)
    ablate(run, loops)
    archive = run.out / "profile-source"
    if capture:
        build = ("hstn", "cargo", "--no-reuse", "build", "--frozen", "--release", f"--target={run.triple}", "--bin", "wordc")
        frozen_tree(archive)
        profile_reference(run, archive, build)
    else:
        compare_baseline(reference["observed"], run.observed)
        print("Tracing the candidate's verification instances", flush=True)
        copy_candidate(run, archive)
        snapshot_observer(run, archive)
        same(reference["instances"], run.report["instances"], "candidate loop instances")
        for kind in ("single", "graph"):
            same(reference["inputs"][kind], run.inputs[kind], kind)
        run.report["expected"]["observed_sha256"] = digest(canonical(reference["observed"]))


def benchmark_sample(kernel, output, err):
    match = re.fullmatch(r"(-?\d+)\n(\d+)\n", output)
    rss = re.search(r"(\d+)\s+maximum resident set size", err)
    clock = re.search(r"^word3-wall-ns=(\d+)$", err, re.M)
    require(match and rss and clock and 0 < int(match[2]) <= int(clock[1]) and int(rss[1]) > 0,
            "benchmark sample", kernel)
    checksum(kernel, match[1])
    return int(match[2]), int(clock[1]), int(rss[1])


def compare(run, reference):
    require(TARGET == "macos-arm64", "benchmark platform", HOST, "BLOCKED")
    run.inputs["baseline_compiler_sha256"] = digest(run.args.baseline_wordc.read_bytes())
    same(reference["compiler_sha256"], run.inputs["baseline_compiler_sha256"], "reference binary")
    old = run.root / "pinned"
    current = run.root / "current"
    same(reference["inputs"]["archive_sha256"], frozen_tree(old), "pinned archive")
    for path in ("bench/kernels", "std/word-std"):
        shutil.copytree(ROOT / path, current / path, ignore=shutil.ignore_patterns(".wordcache", ".blood", "target"))
        same(hashes(old / path), hashes(current / path), path)
    run.inputs["workloads"] = {path: hashes(current / path) for path in ("bench/kernels", "std/word-std")}
    require(shutil.which("vein") and shutil.which("blood"), "Blood toolchain", "vein blood", "BLOCKED")
    _, version, err = run.command("blood-version", "vein", "blood", "--version")
    require("0.0.22" in version + err, "Blood version", version + err, "BLOCKED")
    run.report["machine"] = run_bench.machine()
    cargo_environment(run)
    toolchain(run)
    bind_candidate(run)
    run.report["machine"]["load"] = os.getloadavg()
    run.report["machine"]["blood"] = (version + err).strip()
    variants = ["baseline", "candidate", "blood"]
    run.report["flags"].update(variants=variants, profile="release", warmups=1, paired_samples=7,
                               spread_limit=run_bench.SPREAD_LIMIT,
                               wall_clock="perf_counter_ns around /usr/bin/time -l inside the workspace guard")
    results, failures, noisy = {}, [], []
    for kernel in run_bench.KERNELS:
        tests = {}
        for variant in variants:
            label = f"{kernel}-{variant}"
            folder = old if variant == "baseline" else current
            binary = folder / (kernel + ("-blood" if variant == "blood" else "-word"))
            if variant == "blood":
                run.command(f"{label}-build", "vein", "blood", "build", "--release",
                            f"bench_kernels.{kernel}.main", "-o", binary, cwd=folder / "bench/kernels/blood")
            else:
                compiler = run.wordc if variant == "candidate" else run.args.baseline_wordc
                source = f"bench/kernels/{kernel}.word"
                _, ir, _ = run.command(label + "-ir", compiler, "ir", source, STD, "--target=macos-arm64", cwd=folder)
                run_bench.input_graph(ir, kernel, run_bench.INPUTS[kernel])
                run.agent(label + "-build", "build", source, "--target=macos-arm64", "--release",
                          "--no-cache", STD, "-o", binary.name, cwd=folder, compiler=compiler, record=False, profile=True)
            require(binary.stat().st_size > 0, "empty benchmark", label)
            _, size, _ = run.command(label + "-size", "size", "-m", binary)
            text = re.search(r"Section __text: (\d+)", size)
            require(text and int(text[1]) > 0, "code bytes", label)
            tests[variant] = {"binary": binary, "file_bytes": binary.stat().st_size, "code_bytes": int(text[1]),
                              "sha256": digest(binary.read_bytes()), "kernel_ns": [], "wall_ns": [], "rss_bytes": []}
        for iteration in range(8):
            shift = iteration % len(variants)
            for variant in variants[shift:] + variants[:shift]:
                cell = tests[variant]
                label = f"{kernel}-{variant}-{iteration}"
                _, output, err = run.command(label, sys.executable, "-c", BENCH_TIMER,
                                             "/usr/bin/time", "-l", cell["binary"])
                elapsed, wall, rss = benchmark_sample(kernel, output, err)
                if iteration:
                    cell["kernel_ns"].append(elapsed)
                    cell["wall_ns"].append(wall)
                    cell["rss_bytes"].append(rss)
        for variant, cell in tests.items():
            del cell["binary"]
            for metric in ("kernel_ns", "wall_ns", "rss_bytes"):
                cell[metric] = run_bench.stats(cell[metric])
                if cell[metric]["spread"] > run_bench.SPREAD_LIMIT:
                    noisy.append(f"{kernel}/{variant}/{metric}")
        for other in ("baseline", "blood"):
            for field in ("code_bytes", "file_bytes", "kernel_ns", "rss_bytes"):
                a, b = tests["candidate"][field], tests[other][field]
                label = f"{kernel}/{other}/{field}"
                if isinstance(a, dict):
                    if a["max"] >= b["min"] and b["max"] >= a["min"] and (
                        other == "blood" or a["median"] != b["median"]
                    ):
                        noisy.append(label)
                    a, b = a["median"], b["median"]
                if a > b or (other == "blood" and a == b):
                    failures.append(label)
        results[kernel] = tests
        run.record(kernel, {"checksum": run_bench.EXPECTED[kernel], "paired_samples": 7})
    run.samples["kernels"] = results
    run.counters.update(kernel_count=len(results), noisy=noisy, regressions=failures)
    require(len(results) == 4, "missing benchmark", len(results))
    require(not noisy, "uncertain samples", noisy, "INCONCLUSIVE")
    require(not failures, "regression", failures)


def reference_at(path):
    source = path / "report.json"
    require(source.is_file(), "missing reference", path, "BLOCKED")
    data = source.read_bytes()
    same((path / "SHA256").read_text().strip(), digest(data), "reference checksum")
    report = json.loads(data)
    same([BASE, BASE, HOST, "capture", "PASS"], [report[k] for k in
         ("revision", "baseline", "host", "suite", "verdict")], "reference identity")
    verify_capture_compiler(report)
    same(report["inputs"]["corpus"], corpus_hashes(), "frozen corpus")
    same(report["raw_sha256"], digest(canonical(hashes(path / "raw"))), "reference logs")
    return report


def publish_reference(run):
    path = run.args.reference
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent, prefix=".word3-") as tmp:
        staging = Path(tmp) / "reference"
        shutil.copytree(run.raw, staging / "raw")
        report = (run.out / "report.json").read_bytes()
        (staging / "report.json").write_bytes(report)
        (staging / "SHA256").write_text(digest(report) + "\n")
        reference_at(staging)
        for file in staging.rglob("*"):
            if file.is_file():
                file.chmod(0o444)
        staging.rename(path)


def check_compiler_receipt(data, raw, commands, sources, compilers):
    compiler = data["compiler_sha256"]
    require(re.fullmatch(r"[0-9a-f]{64}", compiler), "compiler checksum", raw)
    same(compilers.setdefault(data["host"], compiler), compiler, f"compiler on {data['host']}")
    if data["suite"] not in ("baseline", "compare", "all"):
        return
    build = data["compiler_build"]
    same([data["revision"], compiler, sources, sources],
         [build["revision"], build["sha256"], build["source_sha256"], data["inputs"]["candidate_sources_sha256"]],
         "candidate build")
    index = build["command"]
    require(type(index) is int and 0 <= index < len(commands), "build command", index)
    command = commands[index]
    args = command["command"]
    if args[1:4] == ["guard", "run", "--repo"] and args[5:8] == ["--cwd", command["cwd"], "--"]:
        args = args[8:]
    require(command["exit"] == 0 and args[:4] == ["hstn", "cargo", "--no-reuse", "build"]
            and "--frozen" in args and "--release" in args, "candidate build command", args)
    artifact = cargo_executable((raw / command["stdout"]).read_text(encoding="utf-8"), Path(command["cwd"]))
    same(build["artifact"], str(artifact), "candidate executable")


def release(run, reference):
    require(run.args.revision == run.report["revision"] and re.fullmatch(r"[0-9a-f]{40}", run.args.revision),
            "release revision", run.args.revision)
    require(not git("status", "--porcelain"), "dirty release", ROOT, "BLOCKED")
    hosts = {
        ("macos-arm64", "metal", "default"), ("windows-x64", "d2d", "default"),
        ("linux-x64", "x11", "default"), ("linux-x64", "wayland", "default"),
        ("wasm32", "canvas2d", "default"), ("wasm32", "webgl2", "default"),
        ("ios-arm64", "metal", "simulator"), ("ios-arm64", "metal", "physical"),
        ("android-arm64", "gles", "physical"),
    }
    apps = set()
    required = {
        ("linux-x64", "baseline"), ("linux-x64", "detector-controls"), ("linux-x64", "ci"),
        ("macos-arm64", "compare"), ("macos-arm64", "host-evidence"), ("windows-x64", "host-evidence"),
        ("linux-x64", "host-evidence"), ("wasm32", "host-evidence"), ("android-arm64", "host-evidence"),
        ("ios-arm64", "host-evidence"), ("linux-arm64", "native"), ("baremetal-x64", "compatibility"),
    }
    receipts = {}
    compilers = {}
    sources = compiler_sources(ROOT)
    for path in sorted(run.args.out.rglob("report.json")):
        if path.is_relative_to(run.args.reference):
            continue
        data = json.loads(path.read_bytes())
        if data["suite"] in {"capture", "release"}:
            continue
        key = (data["target"], data["suite"])
        require(data["revision"] == run.args.revision and data["baseline"] == BASE, "mixed revisions", path)
        require(not data["dirty"] and data["verdict"] == "PASS" and data["first_difference"] is None,
                "invalid platform receipt", path)
        require(data["observed"] and data["work"]["assertions"] > 0 and data["compiler_sha256"],
                "empty receipt", path)
        raw = path.parent / "raw"
        same(data["raw_sha256"], digest(canonical(hashes(raw))), str(path))
        commands = json.loads((raw / "commands.json").read_bytes())
        require(commands and data["work"]["commands"] == len(commands), "missing commands", path)
        for entry in commands:
            for stream in ("stdout", "stderr"):
                log = raw / entry[stream]
                require(log.is_file() and log.resolve().is_relative_to(raw), "missing raw stream", log)
        check_compiler_receipt(data, raw, commands, sources, compilers)
        if key[1] == "ci":
            same(run.args.revision, data["observed"]["head_sha"], "CI commit")
            same("success", data["observed"]["conclusion"], "CI status")
        if key[1] == "detector-controls":
            same(6, data["counters"]["controls"], "release controls")
        if key[1] == "host-evidence":
            require(all(data["observed"].get(k) for k in
                        ("renderer", "sdk", "build_sha256", "source_sha256", "frame", "event", "timestamp")),
                    "host evidence", path)
            obs = data["observed"]
            hosts.discard((key[0], obs["renderer"], obs["device"]))
            apps.add(obs["source_sha256"])
        receipts.setdefault(key, []).append(digest(path.read_bytes()))
    run.record("receipts", {f"{t}/{s}": value for (t, s), value in receipts.items()})
    missing = sorted(required - receipts.keys())
    require(not missing and not hosts, "missing platform evidence", missing + sorted(hosts), "BLOCKED")
    same(1, len(apps), "shared application digest")


PRODUCT = {
    "ast": "", "manifest": "", "smt": "",
    "own": "ast", "surface": "ast", "hir": "ast", "ir": "ast",
    "parse": "ast surface", "cap": "ast own", "hash": "ast hir",
    "mono": "ast surface hir", "pkg": "manifest ast parse surface hash",
    "ir-interp": "ir", "ir-opt": "ir", "ir-lower": "ast mono ir ir-opt hir own",
    "c-abi": "ast mono ir",
    "x86-encode": "ir",
    "codegen-x64": "ast ir x86-encode", "codegen-aarch64": "ir",
    "codegen-pe64": "ir x86-encode", "codegen-wasm": "ast ir c-abi",
    "codegen": "ast ir ir-lower c-abi codegen-x64 codegen-aarch64 codegen-pe64 codegen-wasm",
    "verify-borrow": "ast own", "verify-logic": "ast smt", "verify-contracts": "ast hir",
    "verify": "ast cap own hir smt hash ir verify-borrow verify-logic verify-contracts",
    "cli": "manifest ast parse surface cap hash hir ir ir-interp ir-lower ir-opt mono pkg verify codegen",
}


def product_graph(root):
    expected = {f"word-{name}": sorted(f"word-{dep}" for dep in deps.split())
                for name, deps in PRODUCT.items()}
    same(27, len(expected), "product nodes")
    same(78, sum(map(len, expected.values())), "product edges")
    manifest = tomllib.loads((root / "Cargo.toml").read_text())
    workspace = manifest["workspace"]
    same(sorted(f"crates/{name}" for name in expected), sorted(workspace["members"]), "members")
    require(not workspace.get("exclude") and not workspace.get("dependencies"), "workspace overrides", workspace)
    require(not manifest.keys() & {"package", "patch", "replace", "dependencies", "target",
                                   "build-dependencies", "dev-dependencies"}, "virtual workspace", root)
    graph, locked = {}, {}
    for name in expected:
        path = root / "crates" / name / "Cargo.toml"
        data = tomllib.loads(path.read_text())
        same(name, data["package"]["name"], str(path))
        same({"workspace": True}, data["package"]["version"], f"{name}.version")
        require(not data.keys() & {"target", "build-dependencies", "build_dependencies",
                                   "dev_dependencies", "workspace", "patch", "replace"}, "dependency scope", path)
        for section in ("dependencies", "dev-dependencies"):
            for dep, spec in data.get(section, {}).items():
                require(dep in expected, "external dependency", f"{name} -> {dep}")
                same({"path": f"../{dep}"}, spec, f"{name}.{section}.{dep}")
        graph[name] = sorted(data.get("dependencies", {}))
        locked[name] = sorted(set(graph[name]).union(data.get("dev-dependencies", {})))
    try:
        order = list(graphlib.TopologicalSorter(graph).static_order())
    except graphlib.CycleError as error:
        raise Gate("product cycle", error.args[1]) from error
    same(expected, graph, "product dependencies")
    lock = tomllib.loads((root / "Cargo.lock").read_text())
    require(not lock.keys() - {"version", "package"}, "unexpected lock sections", sorted(lock))
    same(sorted(expected), sorted(pkg["name"] for pkg in lock["package"]), "lock packages")
    for pkg in lock["package"]:
        name = pkg["name"]
        require(not pkg.keys() & {"source", "checksum"}, "external lock package", name)
        same(workspace["package"]["version"], pkg["version"], f"{name}.version")
        same(locked[name], sorted(pkg.get("dependencies", [])), f"{name}.locked")
    return graph, order


def dag(run, reference):
    graph, order = product_graph(ROOT)
    run.record("product", graph)
    run.record("dependency_order", order)
    run.counters.update(nodes=len(graph), edges=sum(map(len, graph.values())), external=0)


CLOSURE_PROBES = {
    "empty": ([77], 13, []),
    "scalar": ([85, 51], 17, []),
    "shared": ([85, 51], 17, [58]),
    "unique": ([2, 9], 11, []),
    "moved": ([85, 51, 1], 17, [58, 59]),
    "nested": ([85, 51], 54, []),
}

STAGE_TESTS = {
    ("word-ir-lower", "closure_cost"): tuple(CLOSURE_PROBES),
    ("word-cli", "try_traces"): (
        "arguments", "owned", "nested", "boolean", "loop_condition", "writeback", "aggregate",
        "semantic_rejections",
    ),
    ("word-ir-lower", "try_exits"): (
        "owned_try_transfers_once_on_success_and_failure",
        "aggregate_uses_source_order_for_transfers_and_layout_order_for_drop",
        "while_test_drops_before_body_exit_and_return",
        "loop_reinitialization_survives_until_next_test",
        "checked_edges_do_not_alias_identical_spans",
        "checked_lowering_rejects_missing_or_inconsistent_plans",
        "checked_lowering_rejects_unexpanded_try",
        "conditional_move_and_break_drop_once",
    ),
    ("word-parse", "origins"): (
        "ranges_match_legacy_positions_and_raw_bytes",
        "shadowed_for_loop_survives_path_remap",
        "nested_loops_have_distinct_lexical_parents",
        "imported_types_and_split_angles_keep_original_offsets",
        "consecutive_expressions_have_distinct_roots",
        "failed_expression_leaves_no_open_root",
        "guarded_loop_preserves_operand_and_rewrite_ranges",
        "failed_program_discards_only_uncommitted_origins",
        "repeated_breaks_and_guards_have_distinct_parents",
        "binary_subtrees_follow_precedence_and_associativity",
    ),
    ("word-cli", "origins"): (
        "scan_keeps_raw_literals_and_only_real_comments",
    ),
    ("word-cli", "fix_v3"): (
        "delimiter_digest_mode_and_idempotence",
        "proof_only_variant_replays",
        "range_requires_a_manual_choice",
        "preserves_bom_unicode_crlf_and_eof",
        "empty_replacement_at_scalar_boundaries",
        "reopens_relative_imports_without_rewriting_dependencies",
        "explicit_std_and_target_survive_overlay",
        "failed_proof_rolls_back_syntax_and_preserves_tests",
        "concurrent_writer_blocks_replacement_until_unlock",
        "refuses_links_traversal_and_invalid_bytes",
        "repair_needs_no_cache_or_temporary_workspace",
        "proof_batch_is_bounded_and_preserves_unrelated_diagnostics",
        "package_rechecks_callers_and_preserves_budget",
        "ambiguous_call_and_target_mismatch_are_not_applied",
        "replay_preserves_existing_generic_warning",
        "workspace_ids_disambiguate_same_named_sources",
    ) + (("virtual_std_parse_error_never_names_a_spooled_edit",) if os.name == "posix" else ()),
    ("word-cli", "hir_ssot"): (
        "hir_is_complete_on_every_production_program_form",
        "verifier_and_backend_run_on_one_shared_hir",
        "std_single_file_build_reuses_verified_hir_without_fallbacks",
        "a_hir_of_another_program_cannot_drive_the_backend",
        "a_match_bound_local_is_proven_at_the_width_the_backend_compiles",
        "mixed_bool_and_integer_builtins_cannot_type_as_bool",
        "dep_extern_c_symbol_never_binds_to_app_prefixed_function",
        "checked_cli_preserves_shadowed_locals_and_rejects_unproven_ir_without_caching",
        "baremetal_clock_guard_distinguishes_hardware_cycles_from_host_time",
    ),
    ("word-ir-lower", "hir_ssot"): (
        "lower_program_is_the_hir_path",
        "a_hir_of_another_program_is_rejected",
        "the_let_type_in_the_hir_decides_the_layout",
        "an_edited_scalar_let_type_is_never_silently_ignored",
        "the_call_target_in_the_hir_decides_the_callee",
        "untyped_operands_beside_word_sized_builtins_and_shifts_compute_in_i64",
        "a_let_match_takes_the_type_of_the_first_arm_that_has_a_value",
        "builtin_calls_without_a_result_type_stop_before_lowering",
    ),
    ("word-ir-lower", "fail_closed"): (
        "value_match_arm_without_a_value_is_rejected",
        "value_if_in_a_match_arm_yields_the_taken_branch",
        "value_if_drops_each_branch_local_once",
        "value_match_arms_that_yield_or_diverge_still_run",
        "value_match_must_cover_the_scrutinee",
        "falling_off_a_value_function_is_rejected",
        "exhaustive_returns_need_no_trailing_ret",
        "unit_is_never_a_value",
        "unbindable_or_non_slice_operands_are_rejected",
        "u64_constants_above_i64_max_compare_and_compute_unsigned",
        "u64_and_usize_constants_keep_their_type_through_storage",
        "u64_constant_does_not_narrow_implicitly",
        "builtin_status_calls_stay_usable_as_i64",
    ),
}


def stage_tests(run, package, target, *cases):
    label = f"{package}-{target}"
    required = cases or STAGE_TESTS[package, target]
    selection = ["--test", target]
    if cases:
        selection = ["--bin", "wordc"] if package == "word-cli" else ["--lib"]
    filters = ["--exact", *cases] if cases else []
    _, stdout, stderr = run.command(label, "hstn", "cargo", "test", "--frozen", "-p", package,
                                    *selection, "--", "--format", "pretty", "--show-output", *filters, cwd=ROOT)
    passed = re.findall(r"^test (\S+) \.\.\. ok$", stdout.partition("\nsuccesses:")[0], re.M)
    missing = sorted(set(required) - set(passed))
    require(not missing, "missing Rust cases", f"{label}: {missing}")
    count = len(passed)
    require(len(set(passed)) == count and f"test result: ok. {count} passed; 0 failed; 0 ignored;" in stdout,
            "Rust selection", label)
    require(not re.search(r"\bSKIP(?:PED)?\b", stdout + stderr), "skipped Rust execution", label)
    run.counters[label] = count
    run.record(label, sorted(passed))
    return stdout


def check_lowering_paths(source):
    bypass = re.compile(r"\b(?:unshared|lower_program|compile_to_\w+|compile_with_debug)\b")
    for path in sorted(source.rglob("*.rs")):
        match = bypass.search(path.read_text())
        if match:
            raise Gate("unchecked lowering", f"{path}: {match.group()}")
    require(re.search(r"\bstruct\s+CheckedUnit\b", (source / "pipeline.rs").read_text()),
            "missing checked unit", "pipeline.rs")


def shared_hir(run, reference):
    cargo_environment(run)
    stage_tests(run, "word-cli", "hir_ssot")
    stage_tests(run, "word-cli", "checked-unit",
                "pipeline::tests::concrete_mirror_rejects_wrong_bodies_missing_drops_and_fallbacks",
                "pipeline::tests::both_emitters_consume_the_checked_body",
                "pipeline::tests::open_iface_does_not_mask_incomplete_concrete_method_namesake",
                "link::tests::changed_dependency_body_is_rechecked_after_successful_crate_proofs")
    stage_tests(run, "word-ir-lower", "hir_ssot")
    stage_tests(run, "word-ir-lower", "fail_closed")
    stage_tests(run, "word-hash", "summaries",
                "tests::shared_hir_preserves_proof_digests_and_reuses_the_summary_store")
    stage_tests(run, "word-cap", "effect-bodies",
                "tests::effects_keep_the_declared_body_and_include_implicit_drops")
    stage_tests(run, "word-verify", "unit-selection",
                "unit::frozen_is_sync_and_outcomes_are_send",
                "tests_hir::broken_hir_cannot_read_or_populate_the_proof_cache",
                "tests_hir::retargeting_a_call_never_reuses_or_publishes_the_ast_proof",
                "tests_hir::opaque_indexed_field_uses_the_resolved_hir_owner",
                "tests_hir::overlapping_array_impls_use_their_own_crates_constants",
                "tests::file_and_crate_selection_preserve_foreign_drop_instances",
                "tests::modular_selection_keeps_local_templates_and_their_cache_keys",
                "tests::test_neon4_crate_cache_skips_external_dep_stubs_with_100pct_hit",
                "tests_v3::foreign_generic_instances_are_verified_in_crate_cache_mode",
                "tests_p3b::shadowed_bindings_in_branches_do_not_leak_facts")
    stage_tests(run, "word-codegen", "baremetal", "tests::test_baremetal_rejects_linux_only_intrinsics")
    check_lowering_paths(ROOT / "crates/word-cli/src")
    run.record("unchecked_lowering_calls", 0)


def origins(run, reference):
    cargo_environment(run)
    stage_tests(run, "word-parse", "origins")
    stage_tests(run, "word-cli", "origins")
    stage_tests(run, "word-cli", "wordc",
                "source::tests::imported_loop_origins_survive_entry_replacement_and_path_remapping")
    stage_tests(run, "word-pkg", "origins",
                "tests_workspace::workspace_keeps_origins_in_the_defining_file")



LOOP_CORPUS = "ce26936fb6a8ad884cdcfcb91bc2d4ae03cb1bc24bf6706e0411feccb7458136"
LOOP_FLAGS = ("--target=linux-x64", "--no-cache")


@dataclass(frozen=True)
class LoopClause:
    file: str
    line: int
    col: int
    ordinal: int
    kind: str
    predicate: str
    start: int
    end: int

    @property
    def location(self):
        return f"{self.file}:{self.line}:{self.col}"

    def request(self):
        return f"{self.file}\t{self.line}\t{self.col}\t{self.ordinal}\t{self.kind}\t{self.predicate}\n"

    def tokens(self):
        tokens = re.findall(r"\w+|&&|\|\||[<>!=]=|\S", self.predicate)
        return [self.kind, *tokens]


def original_clauses(root):
    clauses = []
    for (file, _), rows in sorted(loop_manifest(root).items()):
        if file in BAD_EXAMPLES:
            continue
        source = (root / file).read_bytes()
        for row in rows:
            start, end = int(row["from"]), int(row["to"])
            kind, predicate = source[start:end].decode().split(maxsplit=1)
            clause = LoopClause(file, int(row["line"]), int(row["col"]), int(row["clause"]),
                                kind, predicate, start, end)
            same([row["kind"], *row["predicate"].split()], clause.tokens(), clause.location)
            clauses.append(clause)
    return clauses


def pair_clauses(file, source):
    matches = list(re.finditer(rb"^( *)(while|inv|dec) ([^\n]+)$", source, re.M))
    same([b"while", b"inv", b"dec"], [m[2] for m in matches], file)
    line = source.count(b"\n", 0, matches[0].start()) + 1
    col = len(matches[0][1]) + 1
    return [LoopClause(file, line, col, i, m[2].decode(), m[3].decode(), m.start(2), m.end())
            for i, m in enumerate(matches[1:], 1)]


def loop_evidence(log, root, requested):
    traces = Counter()
    replay = Counter()
    for line in log.splitlines():
        if line.startswith(("word3-loop\t", "word3-replay\t")):
            tag, file, row, col, name, *rest = line.split("\t")
            file = (root / file).resolve().relative_to(root).as_posix()
            key = (f"{file}:{row}:{col}", name)
            require(name, "loop identity", key)
            if tag == "word3-loop":
                same([], rest, "loop trace")
                traces[key] += 1
            else:
                ordinal, kind = rest
                replay[(*key, int(ordinal), kind)] += 1
    expected = Counter()
    for clause in requested:
        keys = [key for key in traces if key[0] == clause.location]
        require(keys, "missing loop", clause.location)
        for key in keys:
            expected[(*key, clause.ordinal, clause.kind)] += traces[key]
    same(sorted(expected.items()), sorted(replay.items()), "original property replay")
    return traces, replay


def loop_work(data):
    crates = data.get("crates", [])
    work = data.get("proven_obligations", sum(c["proven_obligations"] for c in crates))
    count = data.get("functions", data.get("functions_verified", 0))
    require(data["status"] == "proven" and count > 0 and work > 0 and data["cache_hits"] == 0
            and not data.get("diagnostics") and not any(c["cache_hits"] for c in crates),
            "loop proof work", (count, work))
    return {"functions": count, "trust": data["trust_assumptions"], "warnings": data["warnings"],
            "crates": sorted((c["crate"], c["functions_verified"]) for c in crates)}


def loop_verify(run, name, args, requests=(), *, exits=(0,), mode=None):
    path = run.raw / f"{len(run.commands):04d}-{name}.tsv"
    path.write_bytes("".join(c.request() for c in requests).encode())
    env = {"WORD_LOOP_REPLAY": str(path)}
    if mode:
        env[mode] = "1"
    previous = run.env
    run.env = previous | env
    index = len(run.commands)
    try:
        data = run.agent(name, *args, *LOOP_FLAGS, exits=exits, record=False)
    finally:
        run.env = previous
        if len(run.commands) > index:
            run.commands[index]["env"] = env
    if not data["ok"]:
        semantic(data, set())
        return data, None, None
    log = (run.raw / run.commands[-1]["stderr"]).read_text(encoding="utf-8")
    traces, replay = loop_evidence(log, run.root, requests)
    require(traces, "missing loop trace", name)
    return data, traces, replay


def erased_source(source, deleted):
    result = bytearray(source)
    for c in deleted:
        same([c.kind, c.predicate], result[c.start:c.end].decode().split(maxsplit=1), c.location)
        result[c.start:c.end] = b" " * (c.end - c.start)
    return bytes(result)


def measure_loops(run, clauses, commands, frozen=None, partner=None):
    originals = {c.file: (run.root / c.file).read_bytes() for c in clauses}
    baseline = {}
    covered = defaultdict(set)
    for label, args in commands.items():
        data, traces, _ = loop_verify(run, "original-" + label, args)
        work = loop_work(data)
        if frozen is None:
            same(1, work["functions"], label)
            same(1, len(traces), label)
            require(next(iter(traces))[1].split("::")[-1] in (label, "root__" + label), "holdout owner", label)
        baseline[label] = work, traces
        for location, name in traces:
            covered[location].add(name)
    locations = {c.location for c in clauses}
    require(locations <= covered.keys(), "unobserved loops", sorted(locations - covered.keys()))
    instances = {key: sorted(covered[key]) for key in sorted(locations)}
    if frozen is not None:
        same(frozen, instances, "Stage 0 concrete loops")
    removed = []
    evidence = set()

    def check(label, phase, requested):
        args = commands[label]
        work, traces = baseline[label]
        relevant = [c for c in requested if any(loc == c.location for loc, _ in traces)]
        name = phase + "-" + label
        if phase == "final":
            ordinary = run.agent(name, *args, *LOOP_FLAGS, record=False)
            same(work, loop_work(ordinary), name)
        data, actual, replay = loop_verify(run, name, args, relevant,
                                           exits=(0, 1) if phase == "trial" else (0,))
        if not data["ok"]:
            return False
        same(work, loop_work(data), name)
        same(sorted(traces.items()), sorted(actual.items()), name)
        if phase == "final":
            same([c["abi_hash"] for c in ordinary.get("crates", [])],
                 [c["abi_hash"] for c in data.get("crates", [])], "audit ABI")
            evidence.update(replay)
        return True

    def attempt(batch):
        affected = {c.location for c in batch}
        path = run.root / batch[0].file
        before = path.read_bytes()
        path.write_bytes(erased_source(before, batch))
        accepted = all(check(label, "trial", removed + batch) for label, (_, traces) in baseline.items()
                       if any(loc in affected for loc, _ in traces))
        if accepted and (partner is None or partner(path)):
            removed.extend(batch)
            return
        path.write_bytes(before)
        if len(batch) > 1:
            cuts = [i for i in range(1, len(batch)) if batch[i - 1].location != batch[i].location]
            mid = min(cuts, key=lambda i: abs(2 * i - len(batch))) if cuts else len(batch) // 2
            attempt(batch[:mid])
            attempt(batch[mid:])

    for file in originals:
        attempt([c for c in clauses if c.file == file])
    for label in commands:
        check(label, "final", removed)
    for file, source in originals.items():
        expected = erased_source(source, [c for c in removed if c.file == file])
        same(digest(expected), digest((run.root / file).read_bytes()), file)
    expected = {(c.location, name, c.ordinal, c.kind) for c in removed for name in instances[c.location]}
    same(sorted(expected), sorted(evidence), "combined replay")
    retained = [c for c in clauses if c not in removed]
    counts = {"loops": len(locations), "instances": sum(map(len, instances.values())),
              "clauses": len(clauses), "removed": len(removed),
              "inv": sum(c.kind == "inv" for c in removed), "dec": sum(c.kind == "dec" for c in removed),
              "fully_omitted_loops": len(locations - {c.location for c in retained}),
              "remaining_tokens": sum(len(c.tokens()) for c in retained),
              "replayed": len(evidence), "requested": len(expected)}
    if frozen is not None:
        counts.update(Counter(c.file.split("/")[0] for c in removed))
    run.record("loop-replay" if frozen is not None else "deletions-" + clauses[0].file,
               {"instances": instances, "removed": [[c.location, c.ordinal, c.kind] for c in removed],
                "replayed": sorted(evidence), "counts": counts, "work": {k: v[0] for k, v in baseline.items()}})
    return counts


def loop_replay(run):
    clauses = original_clauses(run.root)
    instances = json.loads((CORPUS / "loops/instances.json").read_bytes())
    frozen = {k: v for k, v in instances.items() if k.rsplit(":", 2)[0] not in BAD_EXAMPLES}
    inputs = loop_commands([(c.file, c.start) for c in clauses])
    commands = {"std": inputs.pop("std")}
    commands.update((Path(file).stem, args) for file, args in inputs.items())
    minimum = {"examples": 24, "bench": 21, "std": 50, "removed": 95, "inv": 51, "dec": 44}
    run.report["expected"]["loop-replay"] = {"denominator": DENOMINATOR, "minimum": minimum}
    counts = measure_loops(run, clauses, commands, frozen)
    run.counters["loop-replay"] = counts
    require(counts["replayed"] == counts["requested"] >= counts["removed"] > 0, "replay coverage", counts)
    print("loop-replay", json.dumps(counts, sort_keys=True), flush=True)
    for key, limit in minimum.items():
        require(counts.get(key, 0) >= limit, "loop threshold", (key, counts.get(key, 0), limit))


def mutated_source(source, mutation):
    before = mutation["before"]
    same(1, source.count(before), "partner mutation after deletion")
    return source.replace(before, mutation["after"], 1)


def rejected_after_deletion(run, path, mutation, phase):
    candidate = path.read_bytes()
    try:
        path.write_bytes(mutated_source(candidate.decode(), mutation).encode())
        data = run.agent(f"{phase}-partner-{mutation['name']}", "verify", path.name, *LOOP_FLAGS,
                         record=phase == "erased", exits=(0, 1))
    finally:
        path.write_bytes(candidate)
    if data["ok"]:
        return False
    codes = semantic(data, set())
    return any(code in {"E_LOOP_NO_PROGRESS", "E_LOOP_INV_ENTRY", "E_LOOP_INV_PRESERVE",
                        "E_LOOP_INV_BREAK", "E_POSTCOND_FAIL", "E_BOUNDS_UNPROVEN",
                        "E_SLICE_BOUNDS", "E_INT_OVERFLOW", "E_LOOP_DEC_NEG"} for code in codes)


def loop_holdout(run):
    totals = Counter()
    run.report["expected"]["loop-holdout"] = {"loops": 40, "clauses": 80, "minimum": 64, "invalid": 40}
    for mutation, positive in holdout_pairs():
        name = mutation["name"]
        file = name + ".word"
        args = ("verify", file)
        source = positive.encode()
        path = run.root / file
        path.write_bytes(source)
        paired = partial(rejected_after_deletion, run, mutation=mutation, phase="trial")
        totals.update(measure_loops(run, pair_clauses(file, source), {name: args}, partner=paired))
        require(rejected_after_deletion(run, path, mutation, "erased"), "invalid partner after deletion", name)
        totals["invalid_after_deletion"] += 1
        path.write_bytes(mutated_source(positive, mutation).encode())
        data = run.agent("partner-" + name, *args, *LOOP_FLAGS, exits=(1,))
        invalid_partner(data, mutation)
        totals["invalid"] += 1
    run.counters["loop-holdout"] = dict(totals)
    print("loop-holdout", json.dumps(totals, sort_keys=True), flush=True)
    same([40, 80, 40], [totals[k] for k in ("loops", "clauses", "invalid")], "holdout coverage")
    same(40, totals["invalid_after_deletion"], "invalid partners after deletion")
    require(totals["removed"] >= 64 and totals["replayed"] == totals["requested"] == totals["removed"],
            "holdout score", totals)


def mutation_cases():
    count = """fn count(n: i64) -> i64 req n >= 0 ens ret == n {
    let i = 0
    while i < n inv i >= 0 && i <= n dec n - i {
        i = i + 1
    }
    ret i
}"""
    step = "i = i + 1"
    progress = "E_LOOP_NO_PROGRESS"
    yield "distance-one", """fn search() -> i64 {
    let lo = 0
    let hi = 1
    while lo < hi inv 0 <= lo && lo <= hi && hi == 1 dec hi - lo {
        let mid = lo + (hi - lo) / 2
        lo = mid + 1
    }
    ret lo
}""", "lo = mid + 1", "lo = mid", progress
    yield "zero-step", count, step, "i = i", progress
    yield "wrong-sign", count, step, "i = i - 1", progress
    yield "bad-break", count, step, "i = -1; break", "E_LOOP_INV_BREAK"
    yield "shadowed-counter", count, step, "if i < n { let i = 0; i = i + 1; }", progress
    yield "alias-write", """struct Cell { val: i64 }
fn clear(inout s: Cell) ens s.val == 0 { s.val = 0 }
fn check(n: i64) -> i64 req n >= 0 {
    let cell = Cell { val: 5 }
    let i = 0
    while i < n inv i >= 0 && i <= n dec n - i {
        i = i + 1
    }
    ret 100 / cell.val
}""", step, "clear(cell); i = i + 1", "E_DIV_BY_ZERO"
    yield "stale-length", """fn resize() eff { mem, raw_mem } {
    let p = mem.alloc(16)
    let s = slice.from_buf(p, 0, 16)
    let i = 0
    while i < 1 inv i >= 0 && i <= 1 dec 1 - i {
        p = mem.realloc(p, 16, 8)
        i = i + 1
    }
    mem.free(p, 8)
}""", "mem.free(p, 8)", "let x = slice.load_u8(s, 15); mem.free(p, 8)", "E_USE_AFTER_FREE"
    yield "overflow", count, step, "i = i + 2", "E_INT_OVERFLOW"
    yield "dead-branch", count, step, "if i >= n { i = i + 1; }", progress
    yield "conditional-return", count, step, "if i == 0 { ret i; } i = i + 1", "E_POSTCOND_FAIL"


def replay_rejection(data, clause, owner):
    codes = semantic(data, {"E_SHADOW_REPLAY"})
    same(["E_SHADOW_REPLAY"], codes, "replay diagnostic")
    expected = [token for token in clause.tokens() if token not in ("(", ")")]
    for diagnostic in data["diagnostics"]:
        same((clause.file, clause.line, clause.col, owner),
             (Path(diagnostic["file"]).as_posix(), diagnostic["line"], diagnostic["col"], diagnostic["fn"]),
             "replay location")
        actual = re.findall(r"\w+|&&|\|\||[<>!=]=|[^\s()]", diagnostic["violated"] or "")
        same(expected, actual, "replay property")
    return codes


def loop_mutations(run):
    rejected = {}
    for name, source, before, after, code in mutation_cases():
        plain, edits = re.subn(r" inv [^{}\n]+ dec [^{}\n]+(?= \{)", "", source)
        same(1, edits, name)
        for label, program, expected in [(name, source, code),
                                         ("auto-" + name, plain, "E_POSTCOND_FAIL" if name == "bad-break" else code)]:
            same(1, program.count(before), label)
            file = label + ".word"
            args = ("verify", file)
            path = run.root / file
            path.write_bytes(program.encode())
            data, traces, _ = loop_verify(run, label + "-valid", args)
            loop_work(data)
            same(1, len(traces), label)
            path.write_bytes(program.replace(before, after).encode())
            data = run.agent(label + "-invalid", *args, *LOOP_FLAGS, exits=(1,))
            rejected[label] = semantic(data, {expected})

    file = "guard.word"
    args = ("verify", file)
    source = b"fn step(n: i64) -> i64 req n >= 0 {\n    let i = 0\n    while i < n { i = i + 1 }\n    ret i\n}"
    (run.root / file).write_bytes(source)
    valid = [LoopClause(file, 3, 5, 1, "inv", "i >= 0 && i <= n", 0, 0),
             LoopClause(file, 3, 5, 2, "dec", "n - i", 0, 0)]
    data, _, _ = loop_verify(run, "guard-valid", args, valid)
    loop_work(data)
    for label, kind, predicate in [("guard-only", "inv", "i < n"), ("increasing", "dec", "i"),
                                   ("negative-entry", "dec", "n - i - 2")]:
        request = LoopClause(file, 3, 5, 1 if kind == "inv" else 2, kind, predicate, 0, 0)
        data, _, _ = loop_verify(run, label, args, [request], exits=(1,))
        rejected[label] = replay_rejection(data, request, "step")
    data, _, _ = loop_verify(run, "unknown", args, mode="WORD_LOOP_FORCE_UNKNOWN", exits=(1,))
    rejected["unknown"] = semantic(data, {"E_PROOF_UNKNOWN"})

    [bound] = [c for c in original_clauses(run.root) if c.kind == "inv" and
               c.location == "std/word-std/crates/std-collections/src/lib.word:379:9"]
    require(bound.predicate.startswith("k >= 1 &&"), "positive initial bound", bound.predicate)
    path = run.root / bound.file
    source = path.read_bytes()
    args = ("ws", "verify", "std/word-std", "--jobs=1")
    mode = "WORD_LOOP_WRITTEN_ONLY"
    data, original, _ = loop_verify(run, "original-bound", args, [bound], mode=mode)
    work = loop_work(data)
    path.write_bytes(source[:bound.start] + source[bound.start:bound.end].replace(b"k >= 1", b"k >= 0", 1)
                     + source[bound.end:])
    data, traces, _ = loop_verify(run, "weak-valid", args, mode=mode)
    same(work, loop_work(data), "weakened verification work")
    same(sorted(original.items()), sorted(traces.items()), "weakened loop instances")
    data, _, _ = loop_verify(run, "weak-replay", args, [bound], mode=mode, exits=(1,))
    rejected["string_is_utf8"] = replay_rejection(data, bound, "std_collections__string_is_utf8")
    same(25, len(rejected), "mutation controls")
    for file, codes in BAD_EXAMPLES.items():
        data = run.agent("negative-" + Path(file).stem, "verify", file, STD, *LOOP_FLAGS, exits=(1,))
        semantic(data, codes)
    run.record("loop-mutations", rejected)
    run.counters["loop-mutations"] = len(rejected)
    print(f"loop-mutations: rejected {len(rejected)}/25 controls", flush=True)


def stage_two(suite, run, reference):
    same(LOOP_CORPUS, digest(canonical(hashes(CORPUS / "loops"))), "frozen loop corpus")
    run.report["flags"].update(verification_target="linux-x64", workspace_jobs=1, cache=False)
    previous = run.root
    run.root = previous / suite.__name__
    run.root.mkdir()
    try:
        if suite != loop_holdout:
            run.inputs["loop_archive_sha256"] = frozen_tree(run.root)
        suite(run)
    finally:
        run.root = previous


LOOP_SUITES = {"loop-replay": loop_replay, "loop-mutations": loop_mutations, "loop-holdout": loop_holdout}


def range_result(case, data):
    if case.error is None:
        same("proven", data["status"], case.name)
        require(data["functions"] > 0 and not data.get("diagnostics") and not data.get("warnings")
                and not data["trust_assumptions"], "range proof", case.name)
        if case.name in ("read", "slice"):
            require(data["eliminated_bounds_checks"] > 0, "slice bounds check", case.name)
        return
    same("rejected", data["status"], case.name)
    codes = {d["code"] for d in data.get("diagnostics", [])}
    if "code" in data:
        codes.add(data["code"])
    require(codes == {case.error},
            "range diagnostic", f"{case.name}: expected {case.error}, got {sorted(codes)}")


def range_ir(run, suite):
    if suite == "ranges":
        contracts = list(ranges.contracts())
        names = [name for name, *_ in contracts]
        programs = [(label, "\n".join(pair[i] for pair in contracts))
                    for i, label in enumerate(("ranges-ir", "explicit-ir"), 1)]
    else:
        names = ["bounded", "dispatch"]
        programs = [(f"writebacks-{label}", source) for label, source in ranges.writeback_ir()]
    require(len(programs) >= 2 and names, "incomplete release IR comparison", suite)
    outputs = []
    for label, source in programs:
        path = run.raw / f"{label}.word"
        path.write_text(source + "\nfn main() -> i64 { ret 0 }\n", encoding="utf-8")
        run.command(label, run.wordc, "ir", path, "--target=linux-x64")
        output = (run.raw / run.commands[-1]["stdout"]).read_bytes()
        for name in names:
            require(f"pub fn @{name}(".encode() in output, "missing release IR function", name)
        outputs.append(output)
        run.record(label, {"bytes": len(output), "sha256": digest(output)})
    for output in outputs[1:]:
        same(outputs[0], output, "release IR bytes")
    print(f"release IR: {len(names)} functions, {len(outputs[0])} identical bytes, "
          f"sha256={digest(outputs[0])}", flush=True)


def stage_three(label, run, reference):
    cases = list(RANGE_SUITES[label]())
    run.report["flags"].update(verification_target="linux-x64", cache=False)
    run.report["expected"][label] = {c.name: c.error or "proven" for c in cases}
    counts = Counter()
    for case in cases:
        name = f"{label}-{case.name}"
        path = run.raw / f"{name}.word"
        path.write_text(case.source, encoding="utf-8")
        data = run.agent(name, "verify", path, "--target=linux-x64", "--no-cache",
                         exits=(1, 2) if case.error else (0,))
        range_result(case, data)
        counts[case.error or "proven"] += 1
    run.counters[label] = dict(counts)
    print(f"{label}: {sum(counts.values())} cases", json.dumps(counts, sort_keys=True), flush=True)
    range_ir(run, label)


RANGE_SUITES = {"ranges": ranges.ranges, "range-writebacks": ranges.writebacks}


TRY_TRACES = {
    "arguments": [10, 11, 12, 20, 21, 22],
    "owned": [31, 41, 32, 33, 42, 34, 43],
    "nested": [0, 56, 50, 54, 51, 54, 52, 52, 55, 1, 56],
    "boolean": [60, 61, 62],
    "loop": [0, 70, 1, 70, 2, 71, 2, 0, 70, 1, 70, 2, 72],
    "writeback": [80, 81, 82, 83],
    "aggregate": [100, 101, 102, 103, 104, 102, 105, 106, 106, 107, 108, 110],
}
TRY_ERRORS = {
    "borrowed": "E_STACK_ESCAPE", "custom_drop": "E_UNSUPPORTED_DROP", "moved": "E_USE_AFTER_MOVE",
    "leak": "E_RESOURCE_LEAK", "old": "E_POSTCOND_FAIL", "opaque": "E_TYPE_INV",
    "post": "E_POSTCOND_FAIL", "residual": "E_TYPE_MISMATCH",
    "mixed": "E_TYPE_MISMATCH", "shape": "E_TYPE_MISMATCH",
}


def try_evidence(stdout, backends):
    expected = {f"{name}/{form}/{engine}": events for name, events in TRY_TRACES.items()
                for form in ("match", "try") for engine in backends}
    traces, errors, controls = {}, {}, {}
    for line in stdout.splitlines():
        if line.startswith("word3-trace "):
            _, case, form, engine, events = line.split(" ", 4)
            key = f"{case}/{form}/{engine}"
            require(key not in traces, "duplicate trace", key)
            traces[key] = json.loads(events)
        elif line.startswith(("word3-reject ", "word3-control ")):
            kind, case, raw = line.split(" ", 2)
            data = json.loads(raw)
            if kind == "word3-control":
                require(case not in controls and data["ok"] is True and data["status"] == "proven"
                        and data["functions"] > 0 and data["cache_hits"] == 0 and not data.get("diagnostics"),
                        "try control", case)
                controls[case] = data["functions"]
            else:
                codes = {d["code"] for d in data.get("diagnostics", [])}
                if "code" in data:
                    codes.add(data["code"])
                require(case not in errors and data["ok"] is False and data["status"] == "rejected"
                        and len(codes) == 1, "try rejection", case)
                errors[case] = codes.pop()
    same(expected, traces, "try traces")
    same(TRY_ERRORS, errors, "try rejection codes")
    same(sorted(TRY_ERRORS), sorted(controls), "try controls")
    return {"traces": traces, "rejections": errors, "controls": controls}


def try_exits(run, reference):
    cargo_environment(run)
    run.inputs["try-exits"] = hashes(CORPUS / "try-exits")
    same(sorted(f"{case}.word.tpl" for case in TRY_TRACES), sorted(run.inputs["try-exits"]), "try fixtures")
    backends = ["interp", "wasm32"]
    if TARGET in ("macos-arm64", "linux-x64", "linux-arm64"):
        backends.append(TARGET)
    run.report["flags"].update(try_backends=backends, cache=False)
    run.report["expected"]["try-exits"] = {"traces": TRY_TRACES, "rejections": TRY_ERRORS}
    run.env.pop("WORD3_TRY_WORDC", None)
    if run.wordc:
        run.env["WORD3_TRY_WORDC"] = str(run.wordc)
    for package, target in (("word-cli", "try_traces"), ("word-ir-lower", "try_exits")):
        path = Path("crates") / package / "tests" / f"{target}.rs"
        run.report["harness"][path.as_posix()] = digest((ROOT / path).read_bytes())
        output = stage_tests(run, package, target)
        label = f"{package}-{target}"
        same(sorted(STAGE_TESTS[package, target]), run.observed[label], label)
        if target == "try_traces":
            compilers = re.findall(r"^word3-compiler (.+)$", output, re.M)
            same(1, len(compilers), "try compiler")
            compiler = Path(compilers[0]).resolve()
            if run.wordc:
                same(str(run.wordc), str(compiler), "try compiler path")
            else:
                run.report["compiler_sha256"] = digest(compiler.read_bytes())
            evidence = try_evidence(output, backends)
            run.record("try-exits", evidence)
            run.counters["try-exits"] = {name: len(rows) for name, rows in evidence.items()}
    print("try-exits", json.dumps(run.counters, sort_keys=True), flush=True)


def closure_ir(stdout):
    fields = ("functions", "ops", "calls", "copy_bytes", "slot_bytes", "ir_bytes")
    rows = {}
    for line in stdout.splitlines():
        if not line.startswith("word3-cost "):
            continue
        _, label, *values = line.split()
        require(label not in rows and len(values) == len(fields) and all(v.isdecimal() for v in values),
                "closure measurement", line)
        row = dict(zip(fields, map(int, values)))
        require(row["ops"] >= row["functions"] > 0 and row["ir_bytes"] > 0, "empty release IR", label)
        rows[label] = row
    same(sorted(closure_labels()), sorted(rows), "closure IR cases")
    modules = re.findall(r"^word3-ir (\S+)\n(.+?)^word3-end$", stdout, re.M | re.S)
    same(sorted(rows), sorted(label for label, _ in modules), "release IR modules")
    return rows, dict(modules)


def closure_labels():
    return [f"{case}.{form}" for case in CLOSURE_PROBES for form in ("explicit", "closure")]


def wasm_cost(binary):
    def take(stream, size):
        data = stream.read(size)
        require(len(data) == size, "truncated wasm", size)
        return data

    def size(stream):
        value = 0
        for shift in range(0, 35, 7):
            byte = take(stream, 1)[0]
            value |= (byte & 127) << shift
            if byte < 128:
                return value
        raise Gate("invalid wasm", "oversize integer")

    stream = io.BytesIO(binary)
    same(b"\0asm\1\0\0\0", take(stream, 8), "wasm header")
    code = None
    while section := stream.read(1):
        payload = take(stream, size(stream))
        require(section[0] not in (4, 9), "unexpected wasm table", section[0])
        if section[0] == 10:
            require(code is None, "duplicate wasm section", "code")
            code = payload
    require(code, "missing wasm section", "code")
    stream = io.BytesIO(code)
    frames, bodies = [], []
    for _ in range(size(stream)):
        bodies.append(size(stream))
        body = io.BytesIO(take(stream, bodies[-1]))
        for _ in range(size(body)):
            size(body)
            take(body, 1)
        frame = 0
        if take(body, 1) == b"\x23":
            size(body)
            same(b"\x41", take(body, 1), "wasm frame constant")
            frame = size(body)
            same(b"\x6b\x24", take(body, 2), "wasm stack subtraction")
            require(frame > 0 and frame % 16 == 0, "invalid wasm frame", frame)
        frames.append(frame)
    require(frames and not stream.read(), "invalid wasm bodies", len(frames))
    return {"code_bytes": len(code), "body_bytes": sorted(bodies), "frame_bytes": sorted(frames)}


CLOSURE_NODE = """
const moduleBytes = require("fs").readFileSync(process.argv[1]);
const wasm = new WebAssembly.Module(moduleBytes);
const drops = [];
const env = { trace: id => drops.push(Number(id)) };
const api = new WebAssembly.Instance(wasm, {env}).exports;
const result = Number(api.main());
const trace = drops.splice(0);
const probe = Number(api.probe(...JSON.parse(process.argv[2]).map(BigInt)));
console.log(JSON.stringify({result, trace, probe, drops,
    exports: Object.keys(api).filter(k => k !== "memory").sort(),
    imports: WebAssembly.Module.imports(wasm).map(i => i.module + "." + i.name)}));
"""


def closure_program(run, case, form, release_ir):
    args, expected, drops = CLOSURE_PROBES[case]
    label = f"{case}.{form}"
    source = (CORPUS / "closures" / f"{label}.word.tpl").read_text(encoding="utf-8")
    project = run.root / label
    (project / "src").mkdir(parents=True)
    path = project / "src/main.word"
    path.write_text(source, encoding="utf-8")
    _, actual, _ = run.command(label + "-ir", run.wordc, "ir", path, "--target=linux-x64")
    same(release_ir, actual, label + " compiler release IR")
    if label == "moved.closure":
        effect = "FnOnce(i64) -> i64 eff { io }"
        same(1, source.count(effect), "moved callback budget")
        pure = run.root / "pure-callback.word"
        pure.write_text(source.replace(effect, "FnOnce(i64) -> i64"), encoding="utf-8")
        denied = run.agent("pure-callback", "verify", pure, "--target=linux-x64", "--no-cache", exits=(1,))
        same(["E_CLOSURE_EFFECT"], semantic(denied, {"E_CLOSURE_EFFECT"}), "pure callback")
    effects = ["io"] if drops else []
    manifest = '[package]\nname = "cost"\nkind = "bin"\nallowed_effects = '
    (project / "Word.toml").write_text(manifest + json.dumps(effects) + "\n", encoding="utf-8")
    audit = run.agent(label + "-audit", "ws", "audit", project, "--target=linux-x64")
    same("audit_ok", audit["status"], label)
    same(1, len(audit["crates"]), label)
    crate = audit["crates"][0]
    for key in ("allowed_effects", "direct_effects", "transitive_effects"):
        same(effects, crate[key], f"{label} {key}")
    same([], audit["violations"], label)
    if drops:
        (project / "Word.toml").write_text(manifest + "[]\n", encoding="utf-8")
        denied = run.agent(label + "-denied", "ws", "audit", project, "--target=linux-x64", exits=(3,))
        same("E_CAP_BUDGET_EXCEEDED", denied["code"], label)
        same({"io"}, {v["effect"] for v in denied["violations"]}, label)
        path = run.root / f"{label}.word"
        trace = 'extern "C" fn trace(n: i64) eff { ffi };\n'
        path.write_text(trace + source.replace("io.println", "trace").replace("{ io }", "{ ffi }"),
                        encoding="utf-8")
    binary = artifact(run, label, path, "wasm32", "--release", "--size-report")
    build = run.observed[label]["result"]
    same([True, "wasm32", 0, ["ffi"] if drops else []],
         [build["release"], build["target"], build["hir_fallbacks"], build["trust_assumptions"]], label)
    payload = (run.root / binary).read_bytes()
    cost = wasm_cost(payload)
    checked_image(payload, build, "wasm32", "wasm_module")
    same(sorted(build["roots"]["emitted"]), sorted(f["name"] for f in build["size_report"]["functions"]),
         label + " surviving functions")
    same(len(build["roots"]["emitted"]), len(cost["frame_bytes"]), label + " WASM bodies")
    _, stdout, _ = run.command(label + "-execute", "node", "-e", CLOSURE_NODE, binary, json.dumps(args))
    output = json.loads(stdout)
    same({"result": 42, "trace": drops, "probe": expected, "drops": [85] if drops else [],
          "exports": ["main", "probe"], "imports": ["env.trace"] if drops else []}, output, label)
    return cost | {"output": output, "effects": crate["transitive_effects"]}


def closures(run, reference):
    cargo_environment(run)
    run.inputs["closures"] = hashes(CORPUS / "closures")
    same(sorted(f"{label}.word.tpl" for label in closure_labels()), sorted(run.inputs["closures"]), "closure fixtures")
    path = "crates/word-ir-lower/tests/closure_cost.rs"
    run.report["harness"][path] = digest((ROOT / path).read_bytes())
    run.report["flags"].update(closure_target="wasm32", closure_ir_target="linux-x64", closure_release=True, cache=False)
    run.report["expected"]["closures"] = CLOSURE_PROBES
    rows, modules = closure_ir(stage_tests(run, "word-ir-lower", "closure_cost"))
    (run.root / "artifacts").mkdir(exist_ok=True)
    for case in CLOSURE_PROBES:
        pair = {}
        for form in ("explicit", "closure"):
            label = f"{case}.{form}"
            cost = closure_program(run, case, form, modules[label])
            row = rows[label]
            same(row["functions"], len(cost["frame_bytes"]), case)
            same(bool(row["slot_bytes"]), any(cost["frame_bytes"]), label + " stack usage")
            pair[form] = row | cost
        run.record(f"closures-{case}", pair)
        same(pair["explicit"], pair["closure"], f"release costs {case}")
        run.counters[f"closures-{case}"] = pair["closure"]
        print("closures", case, json.dumps(pair["closure"], sort_keys=True), flush=True)


LIBRARY_TARGETS = ("macos-arm64", "linux-x64", "linux-arm64", "windows-x64", "android-arm64", "ios-arm64", "wasm32")
BAREMETAL = "baremetal-x64"
NEW_LIBRARIES = ("std-fmt", "std-json", "std-path")
SEALED_ALLOCATOR = {
    "Word.toml": "16c2a397350875d5268abb4722a3dfa2de40f4cca9bafb8c7e91d090eb2d858d",
    "src/lib.word": "f5ddb5489105b3d608be7d115f6710e042d1dffea05720384f51f99c3904a700",
}
LIBRARY_EXAMPLES = ("alloc", "collections", "fmt", "intro_sort", "json", "path", "pipeline", "rng")


def library_packages(target):
    packages = ["std-core"]
    if target != BAREMETAL:
        packages.extend(("std-alloc", "std-collections", *NEW_LIBRARIES))
        if target != "wasm32":
            packages.extend(("std-fs", "std-net", "std-sync", "std-scoped", "std-os"))
    return sorted(packages)


def library_inputs(run, suite):
    folder = run.root / suite
    std = folder / "std/word-std"
    shutil.copytree(ROOT / "std/word-std", std, ignore=shutil.ignore_patterns("target", ".wordcache"))
    (folder / "examples").mkdir()
    for example in LIBRARY_EXAMPLES if suite == "libraries" else ["pipeline"]:
        file = f"examples/{example}_test.word"
        shutil.copyfile(ROOT / file, folder / file)
    run.inputs[suite] = hashes(folder)
    workspace = tomllib.loads((std / "Word.toml").read_text())["workspace"]
    same(["crates/*"], workspace["members"], "std members")
    same(["std-alloc"], workspace["trusted_seals"], "trusted seals")
    crates = std / "crates"
    names = library_packages("macos-arm64")
    same(names, sorted(p.parent.name for p in crates.glob("*/Word.toml")), "std libraries")
    for name in names:
        manifest = tomllib.loads((crates / name / "Word.toml").read_text())
        package = manifest["package"]
        same([name, "lib", "src/lib.word"], [package[k] for k in ("name", "kind", "entry")], name)
        targets = [t for t in (*LIBRARY_TARGETS, BAREMETAL) if name in library_packages(t)]
        same(sorted(targets), sorted(package["targets"]), name + " targets")
        same(["raw_mem"] if name == "std-alloc" else [], package.get("sealed_effects", []), name + " seals")
        if name in NEW_LIBRARIES:
            same(["std-collections", "std-core"], sorted(package["deps"]), name + " dependencies")
            same(["mem"], package["allowed_effects"], name + " effects")
            same({}, manifest.get("target", {}), name + " target overrides")
        if name == "std-scoped":
            same(["std-core", "std-sync"], sorted(package["deps"]), name + " dependencies")
            same(["diverge", "mem", "sync", "thread"], sorted(package["allowed_effects"]), name + " effects")
            same({}, manifest.get("target", {}), name + " target overrides")
    for part, expected in SEALED_ALLOCATOR.items():
        allocator = f"std/word-std/crates/std-alloc/{part}"
        same(expected, run.inputs[suite][allocator], "sealed allocator")
    run.record(suite + "-manifest", {"packages": names, "trusted_seals": workspace["trusted_seals"],
                                      "allocator_sha256": SEALED_ALLOCATOR})
    return folder


def library_audit(data, target):
    same(["audit_ok", target, [], ["std-alloc"]],
         [data[k] for k in ("status", "target", "violations", "raw_mem_crates")], "std audit")
    same(library_packages("macos-arm64"), sorted(c["crate"] for c in data["crates"]), "audited packages")
    seals = []
    raw = []
    ffi = []
    for crate in data["crates"]:
        name = crate["crate"]
        same([], crate["violations"], name + " violations")
        seals.extend((name, effect) for effect in crate["sealed"])
        if "raw_mem" in crate["direct_effects"]:
            raw.append(name)
        if "ffi" in crate["direct_effects"]:
            ffi.append(name)
        for field in ("allowed_effects", "direct_effects", "transitive_effects"):
            effects = set(crate[field])
            require("ffi" not in effects and ("raw_mem" not in effects or name == "std-alloc"),
                    "raw memory or FFI", (name, field, sorted(effects)))
            if name in NEW_LIBRARIES or name == "std-collections":
                same(["mem"], sorted(effects), name + " " + field)
    same([("std-alloc", "raw_mem")], seals, "effect seals")
    same(data["raw_mem_crates"], raw, "raw memory owners")
    same([], ffi, "direct FFI")
    return {"seals": seals, "raw_mem_crates": raw, "ffi_crates": ffi}


def library_proof(data, target):
    expected = library_packages(target)
    require(data["warnings"] == [], target + " verification warnings", data["warnings"])
    same(["proven", target, 1, 0, [], len(expected)],
         [data[k] for k in ("status", "target", "jobs", "cache_hits", "diagnostics", "crates_verified")],
         target + " verification")
    same(expected, sorted(c["crate"] for c in data["crates"]), target + " verified packages")
    same(data["functions_verified"], sum(c["functions_verified"] for c in data["crates"]), target + " functions")
    for crate in data["crates"]:
        require(crate["functions_verified"] > 0 and crate["proven_obligations"] > 0
                and crate["cache_hits"] == 0 and crate["diagnostics"] == [], "library proof", crate["crate"])


def library_workspace(run, folder, target):
    flag = "--target=" + target
    label = folder.name + "-" + target
    audit = run.agent(label + "-audit", "ws", "audit", "std/word-std", flag, cwd=folder)
    capabilities = library_audit(audit, target)
    proof = run.agent(label, "ws", "verify", "std/word-std", flag, "--no-cache", "--jobs=1", cwd=folder)
    library_proof(proof, target)
    if target != BAREMETAL:
        app = run.agent(label + "-pipeline", "verify", "examples/pipeline_test.word", STD, flag, "--no-cache", cwd=folder)
        same(["proven", target, []], [app["status"], app["target"], app["warnings"]], label + " pipeline")
        require(app["functions"] > 0 and app["proven_obligations"] > 0, "pipeline proof", target)
    run.counters[label] = {"packages": proof["crates_verified"], "functions": proof["functions_verified"],
                           "workspace_audit": capabilities}
    print(label, json.dumps(run.counters[label], sort_keys=True), flush=True)


def library_targets(run, reference):
    folder = library_inputs(run, "library-targets")
    for target in (*LIBRARY_TARGETS, BAREMETAL):
        library_workspace(run, folder, target)


def parser_graph(ir):
    graph = {}
    for name, body in re.findall(r"^(?:pub )?fn @([^ (]+)\([^\n]*\{\n(.*?)^\}", ir, re.M | re.S):
        graph[name] = set(re.findall(r"\bcall @([^ (]+)\(", body))
    pending = ["std_json__parse"]
    reachable = {}
    while pending:
        name = pending.pop()
        if name not in reachable:
            require(name in graph, "missing parser IR", name)
            reachable[name] = graph[name]
            pending.extend(sorted(graph[name]))
    try:
        return sorted(graphlib.TopologicalSorter(reachable).static_order())
    except graphlib.CycleError as error:
        raise Gate("recursive JSON parser", error.args[1]) from error


def library_interp(run, folder, label, file, budget):
    code, out, err = run.command(label, run.wordc, "run", "--interp", "--leak-check", "--format=agent",
                                 f"--steps={budget}", f"--target={TARGET}", STD, file, exits=(0, 4), cwd=folder)
    if code == 4:
        error = json.loads(out)
        same(["E_INTERP", f"interpreter: step budget ({budget}) exceeded"],
             [error["code"], error["message"]], label)
        return False
    same(["live_heap_blocks=0"], err.splitlines(), label + " heap")
    return True


def parser_sample(run, folder, count):
    keys = {f"prefix{i:04x}": [1, 2, 3] for i in range(count)}
    data = json.dumps(keys, separators=(",", ":"))
    file = f"parser-{count}.word"
    source = f"""use std_core::*;
use std_collections::*;
use std_json::*;
fn main() -> i64 eff {{ mem }} {{
    match parse(slice.from_str({json.dumps(data)}), default_limits()) {{
        Result::Err(error) => {{ ret 1; }}
        Result::Ok(doc) => {{
            let node = option_unwrap_or(get(doc, root(doc), slice.from_str("prefix{count - 1:04x}")), -1);
            if option_is_none(at(doc, node, 2)) {{ ret 2; }}
            ret 0;
        }}
    }}
}}
"""
    (folder / file).write_text(source)
    run.inputs[file] = digest(source.encode())
    return file, len(data)


def parser_scaling(run, folder):
    file, size = parser_sample(run, folder, 32)
    _, ir, _ = run.command("json-ir", run.wordc, "ir", file, "--no-opt", f"--target={TARGET}", STD, cwd=folder)
    run.record("json-acyclic", parser_graph(ir))
    low, high = 0, size * 1024
    while not library_interp(run, folder, "json-calibrate", file, high):
        low, high = high, high * 2
        require(high <= 65536 * size, "parser calibration", low)
    while 8 * (high - low) > high:
        mid = (low + high) // 2
        if library_interp(run, folder, "json-calibrate", file, mid):
            high = mid
        else:
            low = mid
    samples = [{"keys": 32, "bytes": size, "steps_above": low, "steps_at_most": high}]
    for count in (128, 512):
        file, length = parser_sample(run, folder, count)
        budget = 5 * low * length // (4 * size)
        require(library_interp(run, folder, f"json-{count}", file, budget), "parser scaling", (length, budget))
        samples.append({"keys": count, "bytes": length, "steps_at_most": budget})
    run.record("json-scaling", samples)
    run.counters["json-scaling"] = samples
    print("json-scaling", json.dumps(samples), flush=True)


def libraries(run, reference):
    folder = library_inputs(run, "libraries")
    library_workspace(run, folder, TARGET)
    for name in LIBRARY_EXAMPLES:
        file = f"examples/{name}_test.word"
        result = run.agent(f"library-{name}", "test", file, STD, "--release", cwd=folder)
        selected(result)
        require(library_interp(run, folder, f"{name}-cleanup", file, 100_000_000), "library cleanup", file)
        run.record(f"{name}-live-heap-blocks", 0)
        run.counters[f"{name}-tests"] = result["passed"]
        if name == "pipeline":
            same(["test_pipeline_eof", "test_pipeline_invalid_path", "test_pipeline_success"],
                 sorted(t["name"] for t in result["tests"]), "pipeline cases")
    parser_scaling(run, folder)
    if "loop-replay" not in run.counters:
        stage_two(loop_replay, run, reference)
    counts = run.counters["loop-replay"]
    same(118, counts["clauses"], "Stage 0 clauses")
    require(counts["removed"] >= 112, "frozen loop replay", counts)


LIBRARY_SUITES = {"libraries": libraries, "library-targets": library_targets}


def scalar_position(source, offset):
    prefix = source[:offset].decode()
    return prefix.count("\n") + 1, len(prefix.rpartition("\n")[2]) + 1


def diagnostic_v3(data, code, file, position):
    diagnostics = data["diagnostics"] if "diagnostics" in data else [data]
    require(isinstance(diagnostics, list) and len(diagnostics) == 1, "single diagnostic", file)
    item = diagnostics[0]
    fields = {"schema", "code", "file", "line", "col", "message", "cause", "fix_hint", "counterexample",
              "known", "missing", "trust_assumptions", "edits"}
    require(isinstance(item, dict) and fields <= item.keys(), "diagnostic fields", item)
    same(["word.diagnostic.v3", code, file, *position, []],
         [item[key] for key in ("schema", "code", "file", "line", "col", "trust_assumptions")], file)
    require(isinstance(item["message"], str) and item["message"] and isinstance(item["cause"], str)
            and item["cause"] and isinstance(item["known"], list)
            and isinstance(item["edits"], list), "diagnostic values", file)
    return item["edits"]


def expected_edit(file, source, start, end, replacement, applicability):
    start_line, start_col = scalar_position(source, start)
    end_line, end_col = scalar_position(source, end)
    return {"group": 0, "file": file, "source_sha256": digest(source),
            "start_byte": start, "end_byte": end, "start_line": start_line, "start_col": start_col,
            "end_line": end_line, "end_col": end_col, "replacement": replacement, "applicability": applicability}


def file_state(path):
    info = path.lstat()
    return [digest(path.read_bytes()), info.st_mode, info.st_ino, info.st_mtime_ns, info.st_nlink]


def repair_diff(run, name, before, after):
    diff = difflib.diff_bytes(difflib.unified_diff, before.splitlines(True), after.splitlines(True),
                              fromfile=b"original", tofile=b"result")
    lines = (line if line.endswith(b"\n") else line + b"\n\\ No newline at end of file\n" for line in diff)
    (run.raw / f"{name}.diff").write_bytes(b"".join(lines))
    (run.raw / f"{name}.before").write_bytes(before)
    (run.raw / f"{name}.after").write_bytes(after)
    run.record(f"{name}-bytes", {"original": digest(before), "result": digest(after)})


def check_repair(run, name, file, source, code, position, start, end, replacement, applicability="certain"):
    path = run.root / file
    path.write_bytes(source)
    path.chmod(0o640)
    original = file_state(path)
    expected = expected_edit(file, source, start, end, replacement, applicability)
    run.report["expected"][name] = expected
    verify = ("verify", file, "--no-cache", f"--target={TARGET}")
    certain = applicability == "certain"

    def invoke(action, *flags, unresolved):
        label = f"{name}-{action}"
        entries = sorted(run.root.iterdir())
        report = run.agent(label, "fix", file, f"--target={TARGET}", *flags, exits=(int(unresolved),))
        same(entries, sorted(run.root.iterdir()), f"{label} leftovers")
        same([], report["trust_assumptions"], f"{label} trust")
        if unresolved:
            require("diagnostics" in report, "missing repair plan", label)
            same([expected], diagnostic_v3(report, code, file, position), label)
        else:
            same([], report["diagnostics"], label)

    rejected = 2 if code == "E_PARSE" else 1
    before = run.agent(f"{name}-original", *verify, exits=(rejected,))
    same([expected], diagnostic_v3(before, code, file, position), name)
    invoke("plan", "--check", unresolved=True)
    same(original, file_state(path), f"{name} dry run")
    invoke("apply", unresolved=not certain)
    result = path.read_bytes()
    repair_diff(run, name, source, result)
    patched = source[:start] + replacement.encode() + source[end:]
    same(patched if certain else source, result, f"{name} final bytes")
    applied = file_state(path)
    same(original[1], applied[1], f"{name} mode")
    if certain:
        proof = run.agent(f"{name}-cold", *verify)
        same(["proven", 1, 0, []], [proof[k] for k in ("status", "functions", "cache_hits", "trust_assumptions")],
             f"{name} verification")
    else:
        same(original, applied, f"{name} suggestion")
        failure = run.agent(f"{name}-unresolved", *verify, exits=(1,))
        same([expected], diagnostic_v3(failure, code, file, position), name)
        (run.root / "manual.word").write_bytes(patched)
        run.agent(f"{name}-manual", "verify", "manual.word", "--no-cache", f"--target={TARGET}")
    invoke("repeat", unresolved=not certain)
    same(applied, file_state(path), f"{name} repeated fix")
    invoke("recheck", "--check", unresolved=not certain)
    same(applied, file_state(path), f"{name} repeated check")
    return result


def edits(run, reference):
    require(os.name in ("posix", "nt") and TARGET, "native test runner unavailable", HOST, "BLOCKED")
    run.report["flags"].update(verification_target=TARGET, cache=False)
    dx = CORPUS / "dx"
    source = (dx / "repair.word.in").read_bytes()
    same(REPAIR_SHA, digest(source), "delimiter input")
    fixed = check_repair(run, "delimiter", "fix.word", source, "E_PARSE", (1, 24), 22, 22, ")")
    same("301cf23a0183e14c3cb29045cce0c186083847f98043c9720a811e179371b1dd", digest(fixed), "delimiter result")
    proof = (dx / "proof.word.fixture").read_bytes()
    unsafe = (dx / "range.word.fixture").read_bytes()
    run.inputs["repair_fixtures"] = {"proof": digest(proof), "range": digest(unsafe)}
    same("44a6d6928fdd971732256b8ad68ebbe57e2d16b9c96e94252b7897c791257ac6", digest(proof), "proof input")
    same("eca4353595047bb73091bfa0df4497f44f5c8438e7b1e3c446abf793af4c38a1", digest(unsafe), "range input")
    check_repair(run, "proof", "proof.word", proof, "E_LOOP_NON_TOTAL", (1, 21), 36, 36, "dec i ")
    check_repair(run, "range", "range.word", unsafe, "E_RANGE_WRITE", (1, 10), 29, 31, "9", "suggested")
    text = '\ufefffn f() -> i64 {\r\n\tlet s = "한글e\u0301🦀"; ret (1 }\r\n'.encode()
    point = text.index(b" }")
    file = 'control"\t\x08\x0c\x1f.word' if os.name == "posix" else "unicode.word"
    check_repair(run, "unicode", file, text, "E_PARSE", scalar_position(text, point + 1), point, point, ")")
    eof = b"fn f() -> i64 { ret 1"
    check_repair(run, "eof", "eof.word", eof, "E_PARSE", (1, len(eof) + 1), len(eof), len(eof), "}")
    (run.root / "lexer.word").write_bytes(b"fn f() { \x01 }")
    failure = run.agent("lexer-control", "verify", "lexer.word", "--no-cache", exits=(2,))
    same([], diagnostic_v3(failure, "E_PARSE", "lexer.word", (1, 10)), "unmapped lexer repair")
    require("\x01" in failure["message"], "control character round trip", failure["message"])
    folder = shutil.copytree(CORPUS / "proof/minimal", run.root / "package")
    (folder / "src/main.word").write_bytes(source)
    package = run.agent("package-parse", "ws", "verify", "package", "--jobs=1", "--no-cache", exits=(2,))
    file = str(Path("package/src/main.word"))
    same([expected_edit(file, source, 22, 22, ")", "certain")],
         diagnostic_v3(package, "E_PARSE_ERROR", file, (1, 24)), "package repair")
    if os.name == "posix":
        (run.root / "broken.word").write_bytes(source)
        failure = run.agent("test-rejected", "test", "broken.word", exits=(1,))
        same([expected_edit("broken.word", source, 22, 22, ")", "certain")],
             diagnostic_v3(failure, "E_PARSE", "broken.word", (1, 24)), "test repair")
    run.counters["edits"] = {"certain": 4, "suggested": 1}


def repair_faults(run, reference):
    require(os.name in ("posix", "nt"), "atomic replacement unavailable", HOST, "BLOCKED")
    cargo_environment(run)
    faults = ("interrupted_write", "failed_rename", "changed_stage", "concurrent_edit", "changed_dependency", "stale_hash",
              "overlapping_groups", "unicode_boundary", "cyclic_proposals", "weakening", "policy_change_invalidates_plan",
              "strict_reduction_rejects_new_and_persistent_failures", "all_or_nothing_at_eight_candidates",
              "missing_caller_invalidates_the_replay")
    stage_tests(run, "word-cli", "repair-faults", *(f"fix::tests::{name}" for name in faults))
    stage_tests(run, "word-cli", "fix_v3")
    root = run.root / "faults"
    root.mkdir()
    denied = shutil.copytree(CORPUS / "proof/denied", root / "denied")
    policy = hashes(denied)
    denied_file = str(Path("denied/src/lib.word"))
    refusal = run.agent("denied-budget", "fix", denied_file, exits=(3,), cwd=root)
    same([], diagnostic_v3(refusal, "E_CAP_BUDGET_EXCEEDED", denied_file, (1, 5)), "budget edits")
    same(policy, hashes(denied), "unchanged policy and source")
    run.record("preserved-budget", policy)
    original = (CORPUS / "dx/repair.word.in").read_bytes()
    cases = {
        "rollback": (b"fn test_choice() -> i64 ens ret == 0 { ret (1 }\n", 1),
        "contract": (b"fn test_choice() -> i64 ens ret == 0 { ret 1 }\n", 1),
        "invalid": (b"fn f() {\xff}", 2),
        "hard": (original, 2),
    }
    if os.name == "posix":
        cases["soft"] = (original, 2)
    for name, (source, exit_code) in cases.items():
        file = root / f"{name}.word"
        file.write_bytes(source)
        alias = root / f"{name}-alias.word"
        if name == "soft":
            alias.symlink_to(file.name)
        if name == "hard":
            alias.hardlink_to(file)
        paths = [file, alias] if alias.exists() else [file]
        states = [file_state(path) for path in paths]
        entries = sorted(root.iterdir())
        failure = run.agent(f"refused-{name}", "fix", paths[-1].name, exits=(exit_code,), cwd=root)
        repair_diff(run, name, source, paths[-1].read_bytes())
        same(states, [file_state(path) for path in paths], f"{name} unchanged")
        same(entries, sorted(root.iterdir()), f"{name} leftovers")
        if name == "rollback":
            same([expected_edit(file.name, source, 45, 45, ")", "certain")],
                 diagnostic_v3(failure, "E_PARSE", file.name, (1, 47)), "rollback plan")
        elif name == "contract":
            proposals = diagnostic_v3(failure, "E_POSTCOND_FAIL", file.name, (1, 40))
            require(all(edit["applicability"] == "suggested" for edit in proposals), "contract weakening", proposals)
        else:
            same([], diagnostic_v3(failure, "E_INVALID_INPUT", paths[-1].name, (None, None)), name)
    run.counters["repair-faults"] = {"internal": len(faults), "refused": len(cases) + 1}


IR_COUNTS = ("lower_hits", "lower_runs", "opt_hits", "opt_runs")
TELEMETRY = {"jobs", "fresh_queries", "cache_hits", *IR_COUNTS}
CACHE_TARGET = "macos-arm64"


def cache_semantics(data, root):
    return normalize(data, root, TIMINGS | TELEMETRY)


def counters(data, fields, label):
    values = {field: data[field] for field in fields}
    require(all(type(n) is int and n >= 0 for n in values.values()), "invalid counters", label)
    return values


def check_output(path, report, label):
    binary = path.read_bytes()
    require(binary, "empty artifact", label)
    same([len(binary), digest(binary)], [report["bytes"], report["sha256"]], label)
    return binary


def cache_case(run, name, source, *, hits=None, flags=None, reject=None, target=CACHE_TARGET):
    folder = run.root / ("objects" if flags is not None else "proofs") / "project"
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "case.word").write_text(source, encoding="utf-8")
    shared = folder.parent / "shared"
    build = flags is not None
    command = ("build", "case.word", *flags, "-o", "case.o") if build else ("verify", "case.word")
    expected = None
    for mode, jobs, cache in (("edit", 1, shared), ("repeat", 2, shared),
                              ("forced", 1, shared), ("clean", 2, folder.parent / ("empty-" + name))):
        label = f"{name}-{mode}"
        run.env["WORD_CACHE_DIR"] = str(cache)
        output = folder / "case.o"
        extra = ("--no-cache",) if mode == "forced" else ()
        if extra:
            before = hashes(cache)
        data = run.agent(label, *command, f"--target={target}", f"--jobs={jobs}", *extra,
                         cwd=folder, record=False, exits=(int(bool(reject)),))
        if extra:
            same(before, hashes(cache), label + " cache writes")
        if reject:
            semantic(data, {reject})
            require(not output.exists(), "emission after rejection", label)
        else:
            same("built" if build else "proven", data["status"], label)
            same(target, data["target"], label)
            count = data["functions"]
            require(count > 0 and not data.get("diagnostics"), "empty proof", label)
            fields = ("cache_hits", "fresh_queries", *(IR_COUNTS if build else ()))
            work = counters(data, fields, label)
            run.counters[label] = work
            expected_hits = {"edit": hits, "repeat": count, "forced": 0, "clean": 0}[mode]
            if expected_hits is not None:
                same(expected_hits, work["cache_hits"], label + " proof hits")
            if work["cache_hits"] == count:
                same(0, work["fresh_queries"], label + " repeated queries")
            if build:
                for phase in ("lower", "opt"):
                    if mode in ("forced", "clean"):
                        same(0, work[phase + "_hits"], label + " " + phase)
                    if mode == "repeat" and (phase == "lower" or "--release" in flags):
                        same(0, work[phase + "_runs"], label + " " + phase)
                        require(work[phase + "_hits"] > 0, "no reusable " + phase, label)
                binary = check_output(output, data, label)
                if expected is None:
                    first_binary = binary
                else:
                    require(first_binary == binary, "binary mismatch", label)
                output.rename(folder / (mode + ".o"))
        result = cache_semantics(data, folder)
        if expected is None:
            expected = result
        else:
            same(expected, result, label)
    run.record(name, expected)
    return expected


def damage_cache(run, domain, kind):
    cache = run.root / ("proofs" if domain == "WORD_PROOF_3" else "objects") / "shared" / domain
    records = sorted(cache.glob("*.v3"))
    require(records, "missing cache records", domain)
    for record in records:
        raw = record.read_bytes()
        require(len(raw) > 1, "short cache record", record)
        if kind == "foreign-build":
            start = raw.index(record.stem.encode()) + len(record.stem)
            body = raw[:start] + b"f" * 64 + raw[start + 64:-32]
            require(body != raw[:-32], "unchanged build id", record)
            damaged = body + hashlib.sha256(body).digest()
        elif kind == "truncated":
            damaged = raw[:len(raw) // 2]
        else:
            damaged = raw[:-1] + bytes([raw[-1] ^ 1])
        record.write_bytes(damaged)
    run.counters[f"{domain}-{kind}"] = len(records)


def cache_matrix(run, reference):
    source = (CORPUS / "cache/edits.word").read_text()
    body = source.replace("ret 1", "ret 2")
    contract = body.replace("ret > 0", "ret >= 1", 1)
    initial = cache_case(run, "initial", source, hits=0)
    same(3, initial["functions"], "fixture units")
    require(initial["proven_obligations"] > 0 and run.counters["initial-edit"]["fresh_queries"] > 0,
            "no proof work", "initial")
    cache_case(run, "body", body, hits=2)
    cache_case(run, "contract", contract, hits=1)
    cache_case(run, "missing-contract", body.replace(" ens ret > 0", "", 1), reject="E_POSTCOND_FAIL")
    cache_case(run, "callee", source.replace("ret 1", "ret 0"), reject="E_POSTCOND_FAIL")
    same(initial, cache_case(run, "revert", source, hits=3), "proof revert")
    root = run.root / "proofs"
    stale = shutil.copytree(root / "shared", root / "project/.wordcache")
    (stale / "proofs.db").write_text("".join(p.stem + "\n" for p in (stale / "WORD_PROOF_3").glob("*.v3")))
    stale_hashes = hashes(stale)
    for fault in ("truncated", "checksum", "foreign-build"):
        damage_cache(run, "WORD_PROOF_3", fault)
        same(initial, cache_case(run, fault, source, hits=0), fault)
    same(stale_hashes, hashes(stale), "legacy cache writes")
    bounded = "const N: i64 = 3;\nfn pick(a: [i64; N]) -> i64 { ret a[2] }\n"
    cache_case(run, "bounds", bounded, hits=0)
    cache_case(run, "shortened", bounded.replace("= 3", "= 2"), reject="E_BOUNDS_UNPROVEN")

    def array_case(mode, body, expected=1):
        return (f"fn mutate({mode}a: [i64; 2]) {body}\n"
                f"fn g() -> i64 ens ret == {expected} {{ let a: [i64; 2] = [1, 2]; mutate(a); ret a[0] }}\n")

    write = "ens a[0] == 9 { a[0] = 9; }"
    cache_case(run, "read", array_case("", "{ }"), hits=0)
    cache_case(run, "copy-write", array_case("", "{ a[0] = 9; }"), hits=1)
    cache_case(run, "inout", array_case("inout ", "ens a[0] == 1 { a[0] = 1; }"), hits=0)
    cache_case(run, "write", array_case("inout ", write), reject="E_POSTCOND_FAIL")
    cache_case(run, "unspecified-write", array_case("inout ", "{ a[0] = 9; }"), reject="E_POSTCOND_FAIL")
    cache_case(run, "writeback", array_case("inout ", write, 9))
    cache_case(run, "unknown", (CORPUS / "proof/unknown.word").read_text(), reject="E_PROOF_UNKNOWN")
    cache_case(run, "target", source, hits=0, target="wasm32")


def ir_equivalence(run, reference):
    release = ("--emit=obj", "--release")
    source = (CORPUS / "cache/edits.word").read_text() + (
        'fn show() eff { io } { io.println("answer") io.println(b()) }\n'
        'fn main() -> i64 eff { io } { show() ret c() }\n')
    original = cache_case(run, "original", source, flags=release, hits=0)
    for domain, phase in (("WORD_LOWER_3", "lower"), ("WORD_OPT_3", "opt")):
        damage_cache(run, domain, "checksum")
        same(original, cache_case(run, phase, source, flags=release), phase + " recovery")
        require(run.counters[phase + "-edit"][phase + "_runs"] > 0, "no recovery", phase)
    shifted = ('fn first() eff { io } { io.println("first") }\n' +
               source.replace("{ show()", "{ first() show()"))
    moved = cache_case(run, "relocated", shifted, flags=release)
    require(run.counters["relocated-edit"]["lower_hits"] > 0 and moved["sha256"] != original["sha256"],
            "relocation not exercised", "function and literal insertion")
    caller = shifted.replace("ret c()", "ret adjust(c())")
    large = "fn adjust(x: i64) -> i64 { let y = x; " + "y = wrapping_mul(y, y); " * 80 + "ret y }\n"
    big = cache_case(run, "large", large + caller, flags=release)
    small = cache_case(run, "shrunk", "fn adjust(x: i64) -> i64 { ret x }\n" + caller, flags=release)
    require(small["sha256"] != big["sha256"] and run.counters["shrunk-edit"]["opt_runs"] >= 2,
            "stale inline", "shrunk")
    cache_case(run, "blocked", source.replace("ret 1", "ret 0"), flags=release, reject="E_POSTCOND_FAIL")
    same(original, cache_case(run, "restored", source, flags=release), "artifact revert")
    same(original, cache_case(run, "rows", "\n\n" + source, flags=release), "release row shift")
    rows = (CORPUS / "proof/rows.word").read_text()
    for label, extra in (("debug", ()), ("debug-release", ("--release",))):
        flags = ("--emit=obj", "--debug", *extra)
        first = cache_case(run, label, rows, flags=flags)
        second = cache_case(run, label + "-moved", "\n\n" + rows, flags=flags)
        require(first["sha256"] != second["sha256"] and first["debug_key"] != second["debug_key"],
                "stale debug rows", label)
        work = run.counters[label + "-moved-edit"]
        require(work["lower_hits"] > 0 and (not extra or work["opt_hits"] > 0),
                "debug relocation not exercised", label)


SCALE_COUNTS = {"single": {"single": 1004}, "graph": dict(zip("abcdefghij", [102, 104, 104, 108, 110] * 2))}


def workspace_result(data, folder, fixture, op, label, legacy=False):
    counts = SCALE_COUNTS[fixture]
    trust = [] if legacy else ["stack_bound"]
    same([True, [], trust], [data["ok"], data["warnings"], data["trust_assumptions"]], label)
    if op == "verify":
        same(["proven", CACHE_TARGET, len(counts), sum(counts.values()), []],
             [data[k] for k in ("status", "target", "crates_verified", "functions_verified", "diagnostics")], label)
        crates = data["crates"]
        same(list(counts.items()), [(c["crate"], c["functions_verified"]) for c in crates], label)
        hits = sum(c["cache_hits"] for c in crates)
        same(data["cache_hits"], hits, label + " hits")
        require(all(0 <= c["cache_hits"] <= c["functions_verified"] and not c["diagnostics"] for c in crates),
                "crate results", label)
        work = counters(data, ("cache_hits",) if legacy else ("cache_hits", "fresh_queries"), label)
    else:
        same(["built", True], [data["status"], data["release"]], label)
        items = data["artifacts"]
        same(list(counts), [a["crate"] for a in items], label)
        fields = ("cache_hits",) if legacy else ("cache_hits", "fresh_queries", *IR_COUNTS)
        work = dict.fromkeys(fields, 0)
        for artifact in items:
            file = f"out/{artifact['crate']}.macos.arm64.o"
            same([CACHE_TARGET, file], [artifact["target"], artifact["output"]], label)
            check_output(folder / file, artifact, label)
            for key, value in counters(artifact, fields, label).items():
                work[key] += value
        (folder / "out").rename(folder / label)
    return cache_semantics(data, folder), work


def workspace_flags(op, jobs):
    extra = ("--release", "-o", "out/") if op == "build" else ()
    return ("ws", op, ".", f"--target={CACHE_TARGET}", f"--jobs={jobs}", *extra)


def scheduler(run, reference):
    root = run.root / "scheduler"
    leaf = scale.generate(root)["graph"]
    folder = root / "graph"
    for op in ("verify", "build"):
        first = None
        for mode, jobs, budget in (("serial", 1, None), ("parallel", 2, None), ("limited", 2, "1")):
            if budget:
                run.env["WORD_MEMORY_BUDGET_MB"] = budget
            else:
                run.env.pop("WORD_MEMORY_BUDGET_MB", None)
            run.env["WORD_CACHE_DIR"] = str(root / f"cache-{op}-{mode}")
            for state in ("cold", "warm"):
                label = f"{op}-{mode}-{state}"
                data = run.agent(label, *workspace_flags(op, jobs), cwd=folder, record=False)
                result, work = workspace_result(data, folder, "graph", op, label)
                run.counters[label] = work
                if op == "verify":
                    same(jobs, data["jobs"], label)
                    if state == "warm":
                        same([data["functions_verified"], 0], [work["cache_hits"], work["fresh_queries"]], label)
                elif state == "warm":
                    same([0, 0, 0], [work[k] for k in ("fresh_queries", "lower_runs", "opt_runs")], label)
                    for phase in ("lower", "opt"):
                        same(cold[phase + "_runs"], work[phase + "_hits"], label + " " + phase)
                if state == "cold":
                    same(0, work["cache_hits"], label)
                    require(work["fresh_queries"] > 0, "missing cold queries", label)
                    if op == "build":
                        cold = work
                        require(cold["lower_runs"] > 0 and cold["opt_runs"] > 0, "missing cold passes", label)
                if first is None:
                    first = result
                else:
                    same(first, result, label)
        run.record(op + "-parity", first)
    run.env.pop("WORD_MEMORY_BUDGET_MB", None)
    for file in (leaf, folder / "crates/f/src/lib.word"):
        file.write_text(file.read_text().replace("ens ret > 0 { ret 1 }", "ens ret > 0 { ret 0 }", 1))
    for name, args, cwd, rejected in (
        ("broken", ("ws", "verify", "."), folder, True),
        ("trust", ("verify", "trust.word"), root, False),
    ):
        if name == "trust":
            shutil.copyfile(CORPUS / "proof/unverified.word", root / "trust.word")
        for jobs in (1, 2):
            label = f"{name}-{jobs}"
            data = run.agent(label, *args, f"--target={CACHE_TARGET}", f"--jobs={jobs}", "--no-cache",
                             cwd=cwd, record=False, exits=(int(rejected),))
            if rejected:
                semantic(data, {"E_POSTCOND_FAIL"})
                require(len(data["diagnostics"]) >= 2, "parallel diagnostics", label)
            else:
                same(["unverified_generic"], data["trust_assumptions"], label)
            result = cache_semantics(data, cwd)
            if jobs == 1:
                run.record(name, result)
            else:
                same(run.observed[name], result, label)


def distribution(values):
    same(5, len(values), "measured trials")
    require(all(v > 0 for v in values), "missing measurement", values)
    return {"median": statistics.median(values), "min": min(values), "max": max(values)}


def compare_samples(samples):
    summary = {}
    for metric in ("wall_ns", "compiler_ns", "compiler_share", "peak_rss_bytes"):
        a, b = [distribution([s[metric] for s in samples[key]]) for key in ("baseline", "candidate")]
        change = "overlap"
        if b["max"] < a["min"]:
            change = "smaller"
        elif b["min"] > a["max"]:
            change = "larger"
        summary[metric] = dict(baseline=a, candidate=b, baseline_over_candidate=a["median"] / b["median"],
                               ranges=change)
    return summary


def scale_sample(run, label, compiler, folder, fixture, op, legacy, forced=False):
    args = workspace_flags(op, 2)
    if forced:
        args += ("--no-cache",)
    _, stdout, stderr = run.command(label, sys.executable, measure.__file__, compiler, *args, "--format=agent",
                                    cwd=folder)
    data = json.loads(stdout)
    sample = json.loads(stderr.strip().splitlines()[-1])
    sample["compiler_ns"] = data["total_us"] * 1000
    require(0 < sample["compiler_ns"] <= sample["wall_ns"] and sample["peak_rss_bytes"] > 0,
            "invalid sample", label)
    sample["compiler_share"] = sample["compiler_ns"] / sample["wall_ns"]
    result, work = workspace_result(data, folder, fixture, op, label, legacy)
    sample["work"] = work
    sample["output_sha256"] = digest(canonical(result))
    run.samples[label] = sample
    return result, sample


def scale_trial(run, root, fixture, op, trial, side, compiler, pairs):
    group = f"{fixture}-{op}"
    label = f"{group}-{trial}-{side}"
    leaf = scale.generate(root)[fixture]
    project = root / fixture
    run.env["WORD_CACHE_DIR"] = str(root / "records")
    inputs = hashes(project)
    same(run.inputs.setdefault(fixture, inputs), inputs, label)
    original = leaf.read_text()
    same(1, original.count(scale.LEAF), "single leaf")
    legacy = side == "baseline"

    def reference(key):
        data = run.observed[key]
        return data if legacy else dict(data, trust_assumptions=["stack_bound"])

    invoke = partial(scale_sample, run, compiler=compiler, folder=project, fixture=fixture, op=op, legacy=legacy)
    cold, first = invoke(f"{label}-cold")
    same(0, first["work"]["cache_hits"], label + " cold")
    if not trial and legacy:
        run.record(group + "-cold", cold)
    same(reference(group + "-cold"), cold, label + " cold")
    leaf.write_text(original.replace(scale.LEAF, scale.LEAF.replace("ret 1", "ret 2")))
    edited, second = invoke(f"{label}-leaf")
    hits = second["work"]["cache_hits"]
    require(hits > 0, "no warm reuse", label)
    if op == "verify":
        require(hits < sum(SCALE_COUNTS[fixture].values()), "leaf skipped", label)
    else:
        require(cold["artifacts"][0]["sha256"] != edited["artifacts"][0]["sha256"],
                "unchanged edited object", label)
    key = group + "-leaf"
    if not trial:
        oracle, control = invoke(f"{label}-oracle", forced=True)
        same(0, control["work"]["cache_hits"], label + " forced cold")
        if legacy:
            run.record(key, oracle)
        same(reference(key), oracle, label + " forced cold")
    expected = reference(key)
    if legacy and op == "verify":
        expected = dict(expected, crates=[dict(crate, proven_obligations=int(i == 0))
                                         for i, crate in enumerate(expected["crates"])])
    same(expected, edited, label + " leaf")
    if trial:
        pairs["cold"][side].append(first)
        pairs["leaf"][side].append(second)


def cache_bench(run):
    baseline = run.args.baseline_wordc
    require(baseline.is_file() and os.access(baseline, os.X_OK), "baseline compiler", baseline, "BLOCKED")
    require(sys.platform in ("darwin", "linux"), "wait4 host", HOST, "BLOCKED")
    run.inputs["baseline_compiler_sha256"] = digest(baseline.read_bytes())
    run.env.pop("WORD_MEMORY_BUDGET_MB", None)
    run.report["flags"].update(jobs=2, target=CACHE_TARGET, release=True, warmups=1, trials=5,
                               order=["baseline", "candidate"])
    run.report["profiling"] = dict(wall_ns="perf_counter_ns spawn through wait4", compiler_ns="agent total_us * 1000",
                                   peak_rss_bytes="wait4 wordc ru_maxrss", compiler_share="compiler_ns / wall_ns")
    run.report["work"].update(measured=0, warmups=0, controls=0)
    for fixture in SCALE_COUNTS:
        for op in ("verify", "build"):
            group = f"{fixture}-{op}"
            print(f"Measuring {group}", flush=True)
            pairs = {state: {"baseline": [], "candidate": []} for state in ("cold", "leaf")}
            for trial in range(6):
                for side, compiler in (("baseline", baseline), ("candidate", run.wordc)):
                    with tempfile.TemporaryDirectory(dir=run.root) as temp:
                        scale_trial(run, Path(temp), fixture, op, trial, side, compiler, pairs)
                        run.report["work"]["measured" if trial else "warmups"] += 2
                        run.report["work"]["controls"] += int(not trial)
            for state, samples in pairs.items():
                run.counters[f"{group}-{state}"] = compare_samples(samples)
    run.report["work"]["errors"] = 0


SIZE_LIMITS = {"linux-x64": 206, "linux-arm64": 196, "wasm32": 61, "baremetal-x64": 23,
               "windows-x64": 1536, "macos-arm64": 264}
KERNEL_TEXT = {"sum": (992, 992), "bsearch": (15500, 6100),
               "collections": (16174, 7512), "hash_churn": (16406, 7976)}
PRINTLN = CORPUS / "reach/println.word"


def checked_image(data, result, target, kind):
    try:
        return ledger.validate(data, result["size_report"], target, kind)
    except (ValueError, KeyError, TypeError, IndexError) as error:
        raise Gate("size report", f"{target} {kind}: {error}") from error


def size_pair(run, label, source, target, *flags, workspace=False, output=None, release=True):
    path = run.root / (output or label)
    command = ("ws", "build") if workspace else ("build",)
    args = (*command, source, f"--target={target}", "--no-cache", *flags, "-o", path)
    if release:
        args += ("--release",)
    pairs = []
    for mode, extra in (("off", ()), ("on", ("--size-report",))):
        data = run.agent(f"{label}-{mode}", *args, *extra, cwd=ROOT)
        same("built", data["status"], label)
        results = data["artifacts"] if workspace else [data]
        same(sorted(target.split(",")), sorted(r["target"] for r in results), label)
        snapshot = {}
        for result in results:
            arch, file = result["target"], Path(result["output"])
            require(file.is_relative_to(run.root) and file.is_file(), "missing artifact", file)
            binary = file.read_bytes()
            same([len(binary), digest(binary)], [result["bytes"], result["sha256"]], label)
            header = file.with_suffix(".h")
            text = header.read_text() if header.exists() else None
            if mode == "off":
                require("size_report" not in result, "unrequested size report", label)
                file.rename(file.with_name(file.name + ".off"))
                if text is not None:
                    header.rename(header.with_name(header.name + ".off"))
            snapshot[arch] = (binary, text, result)
        pairs.append((data, snapshot))
    (off, before), (on, after) = pairs
    for field in ("trust_assumptions", "warnings", "proven_obligations", "functions"):
        same(off.get(field), on.get(field), f"{label} {field}")
    checked = {}
    for arch, (binary, header, result) in after.items():
        previous, previous_header, _ = before[arch]
        require(binary == previous, "report changed file", label)
        same(previous_header, header, label + " header")
        obj = "--emit=obj" in flags or "--linker=none" in flags or arch == "ios-arm64"
        kind = "object" if obj else "wasm_module" if arch == "wasm32" else "executable"
        image = checked_image(binary, result, arch, kind)
        checked[arch] = (binary, header, result, image)
    return checked if workspace else checked[target]


def root_gate(run, reference):
    source = run.root / "visibility.word"
    source.write_text("pub struct Pair { left: i64, right: i64 }\n" +
                      (CORPUS / "abi/exports.word").read_text() +
                      'fn unused() -> i64 { ret str.len("unreachable-s9") }\n')
    variants = [("linux-x64", ()), ("linux-x64", ("--emit=obj",)), ("macos-arm64", ("--emit=obj",)),
                ("macos-arm64", ("--linker=none",)), ("wasm32", ()), ("windows-x64", ())]
    if TARGET == "macos-arm64":
        variants.append((TARGET, ()))
    for i, (target, flags) in enumerate(variants):
        label = f"roots-{i}-{target}"
        binary, header, result, image = size_pair(run, label, source, target, *flags)
        public = image.kind != "executable"
        expected = {"word_entry", "main"} | ({"visible"} if public else set())
        names = {s["name"] for s in result["size_report"]["functions"]}
        same(sorted(expected), sorted(names), label + " bodies")
        require(b"unreachable-s9" not in binary, "dead literal", label)
        if image.kind == "object":
            require("struct Pair" in header and "visible(" in header and "word_entry(" in header,
                    "object ABI", label)
        if image.kind == "executable" and header is not None:
            require("word_entry(" in header and "visible(" not in header and "struct Pair" not in header,
                    "executable ABI", label)
        exports = expected
        if image.format == "elf":
            exports = expected - {"main"} if public else set()
        if image.format == "pe":
            exports = {"word_entry"}
        same(sorted(exports), sorted(image.exports), label + " exports")
        telemetry = result["roots"]
        same(["hidden", "main", "unused", "visible", "word_entry"], sorted(telemetry["check"]), label + " check")
        for field in ("emit", "expose"):
            same(sorted(expected), sorted(telemetry[field]), label + " " + field)
        same(["Pair"] if public else [], telemetry["abi_types"], label + " ABI types")
        require(all(telemetry["reason"].get(k) for k in expected), "missing root reasons", label)
        if target == "wasm32":
            run.command("roots-wasm", "node", "-e", """
const e = new WebAssembly.Instance(new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))).exports
if (e.main() !== 0n || e.visible() !== 7n || e.word_entry(41n) !== 42n) process.exit(1)
""", result["output"])
    bad = run.root / "unreachable.word"
    bad.write_text("fn broken(x: i64) -> i64 ens ret == x { ret 1 }\nfn main() -> i64 { ret 0 }\n")
    for op in ("verify", "build"):
        out = run.root / "broken"
        flags = ("--release", "--size-report", "-o", out) if op == "build" else ()
        rejected = run.agent("roots-bad-" + op, op, bad, "--target=linux-x64", "--no-cache", *flags, exits=(1,))
        require(not out.exists() and any(d["code"] == "E_POSTCOND_FAIL" and d["fn"] == "broken"
                                        for d in rejected["diagnostics"]), "unreachable verification", op)
    if TARGET == "macos-arm64":
        tests = run.root / "selection.word"
        tests.write_text("fn main() -> i64 { ret 42 }\nfn test_kept() -> i64 { ret wrapping_sub(main(), 42) }\n"
                         "fn test_unused() -> i64 { ret 1 }\n")
        selected = run.agent("roots-selected", "test", tests, "--filter=kept", "--release")
        same([("test_kept", "passed")], [(case["name"], case["status"]) for case in selected["tests"]],
             "selected test dispatch")


def dead_runtime(run, reference):
    _, _, report, image = size_pair(run, "runtime-println-obj", PRINTLN, "linux-x64", "--emit=obj")
    same([image.start, image.start], list(image.calls.values()), "string write and exit flush share the first helper")
    same(1, len(report["size_report"]["helpers"]), "string helper count")
    for label, operation in (("string", 'io.println("abc")'), ("integer", "io.println(42)"),
                             ("one", "io.write(41)"), ("two", 'io.print("abc")'),
                             ("three", 'io.write(1, str.ptr("abc"), 3)')):
        source = run.root / f"{label}.word"
        source.write_text(f"fn main() -> i64 eff {{ io }} {{ {operation} ret 0 }}\n")
        for target in ("linux-x64", "linux-arm64", "windows-x64", "macos-arm64"):
            flags = ("--emit=obj",) if target == "macos-arm64" else ()
            size_pair(run, f"runtime-{label}-{target}", source, target, *flags)
    wasm = run.root / "host.word"
    wasm.write_text('extern "C" { fn host(x: i64) -> i64 eff { ffi }; fn unused(x: i64) -> i64 eff { ffi }; }\n'
                    'fn main() -> i64 eff { ffi, mem } { let p = mem.alloc(8) mem.free(p, 8) ret host(41) }\n')
    binary, _, result, image = size_pair(run, "runtime-heap", wasm, "wasm32")
    same(["host"], sorted(image.imports), "WASM used imports")
    require(image.virtual and "memory" in image.exports, "WASM memory", image.exports)
    run.command("runtime-host", "node", "-e", """
const mod = new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))
const e = new WebAssembly.Instance(mod, {env:{host: x => x + 1n}}).exports
if (e.main() !== 42n) process.exit(1)
""", result["output"])
    try:
        run.record("runtime-controls", ledger.controls(binary, result["size_report"]))
    except ledger.Invalid as error:
        raise Gate("runtime mutation", str(error)) from error
    if TARGET == "macos-arm64":
        _, _, result, _ = size_pair(run, "runtime-linked", PRINTLN, TARGET)
        _, stdout, _ = run.command("runtime-execute", result["output"])
        same("abc\n", stdout, "native println")


def size_ledger(run, reference):
    run.report["expected"].update(minimal_bytes=SIZE_LIMITS, kernel_text_bytes=KERNEL_TEXT)
    for target, limit in SIZE_LIMITS.items():
        flags = ("--emit=obj",) if target == "macos-arm64" else ()
        binary, _, result, _ = size_pair(run, "ledger-" + target, CORPUS / "reach/minimal.word", target, *flags)
        require(len(binary) <= limit, "minimal size", f"{target}: {len(binary)} > {limit}")
        same(0, result["size_report"]["runtime_bytes"], target + " minimal runtime")
    for target in ("ios-arm64", "android-arm64"):
        size_pair(run, "ledger-" + target, PRINTLN, target)
    size_pair(run, "ledger-workspace", CORPUS / "proof/minimal", "linux-x64,linux-arm64",
              "--jobs=2", workspace=True)
    size_pair(run, "ledger-fast", PRINTLN, "linux-x64", release=False)
    literals = run.root / "literals.word"
    literals.write_text('fn main() -> i64 eff { io } { io.println("abc") io.println("xyz") ret 0 }\n')
    binary, _, result, image = size_pair(run, "ledger-literals", literals, "macos-arm64", "--emit=obj")
    table = next(s for s in result["size_report"]["sections"] if s["name"] == "__text.relocations")
    sites, common = [], []
    for p in range(table["start"] + 4, table["end"], 8):
        if binary[p + 3] == 0x4c:
            page = image.start + int.from_bytes(binary[p - 4:p], "little") - 4
            (common if page in image.common_sites else sites).append(p)
    same(2, len(sites), "literal PAGEOFF12 count")
    same(1, len(common), "stdio PAGEOFF12 count")
    damaged = bytearray(binary)
    damaged[next(iter(image.common_sites))] ^= 1
    try:
        ledger.validate(damaged, result["size_report"], "macos-arm64", "object")
    except ledger.Invalid as error:
        require("common reference" in str(error), "wrong common symbol rejection", error)
        run.record("stdio-relocation-mutation", str(error))
    else:
        raise Gate("relocation mutation", "invalid common reference was accepted")
    damaged = bytearray(binary)
    damaged[sites[0]:sites[0] + 3] = binary[sites[1]:sites[1] + 3]
    try:
        ledger.validate(damaged, result["size_report"], "macos-arm64", "object")
    except ledger.Invalid as error:
        require("PAGEOFF12" in str(error), "wrong relocation rejection", error)
        run.record("pageoff12-mutation", str(error))
    else:
        raise Gate("relocation mutation", "inconsistent PAGEOFF12 was accepted")
    for op, source in ((("build",), PRINTLN), (("ws", "build"), CORPUS / "proof/minimal")):
        label = "human-" + "-".join(op)
        _, text, _ = run.command(label, run.wordc, *op, source, "--target=linux-x64", "--no-cache",
                                 "--size-report", "-o", run.root / label, cwd=ROOT)
        require("SIZE [linux-x64]" in text and "dead_runtime_bytes=0" in text
                and "unattributed_word_bytes=0" in text, "human size report", label)
    if TARGET != "macos-arm64":
        run.record("kernel-lane", {"skipped": HOST, "requires": "macos-arm64"})
        return
    size_pair(run, "ledger-linked-workspace", CORPUS / "proof/minimal", TARGET,
              "--linker=system", workspace=True)
    size_pair(run, "ledger-debug", literals, TARGET, "-g")
    for kernel, (ceiling, probe) in KERNEL_TEXT.items():
        source = f"bench/kernels/{kernel}.word"
        run.inputs[source] = digest((ROOT / source).read_bytes())
        _, header, result, image = size_pair(run, "ledger-" + kernel, source, TARGET, STD, output=kernel + "-word")
        size = image.end - image.start
        require(size <= ceiling, "kernel text", f"{kernel}: {size} > {ceiling}")
        same(["bench_input", "main"], sorted(image.exports), kernel + " public symbols")
        require("bench_input(" in header, "missing C ABI", kernel)
        _, output, _ = run.command("ledger-exec-" + kernel, result["output"])
        match = re.fullmatch(r"(-?\d+)\n(\d+)\n", output)
        require(match and int(match[2]) > 0, "kernel output", output)
        checksum(kernel, match[1])
        run.record("ledger-text-" + kernel, {"bytes": size, "probe_delta": size - probe, "checksum": match[1]})


SIZE_SUITES = {"roots": root_gate, "dead-runtime": dead_runtime, "size-ledger": size_ledger}


def pal_inputs():
    files = [CORPUS / f"abi/pal.{ext}" for ext in ("c", "mjs", "json")]
    files.extend([ROOT / "crates/word-cli/tests/pal_abi.rs", ROOT / "crates/word-c-abi/src/pal.rs"])
    files.extend((ROOT / "crates/word-c-abi/src/pal").rglob("*.rs"))
    for directory in ("std/word-pal", "std/word-ui/crates", "examples/pal-dashboard"):
        files.extend(p for p in (ROOT / directory).rglob("*")
                     if p.suffix in (".toml", ".word", ".json", ".h", ".mjs")
                     and not {"target", ".wordcache"}.intersection(p.parts))
    return {p.relative_to(ROOT).as_posix(): digest(p.read_bytes()) for p in sorted(files)}


def pal_tests(run, label, package, *selection):
    _, stdout, stderr = run.command(label, "hstn", "cargo", "test", "-p", package, *selection,
                                    "--", "--format", "pretty", "--show-output", cwd=ROOT)
    passed = re.findall(r"^test (\S+) \.\.\. ok$", stdout.partition("\nsuccesses:")[0], re.M)
    require(passed and f"test result: ok. {len(passed)} passed; 0 failed; 0 ignored;" in stdout
            and not re.search(r"\bSKIP(?:PED)?\b", stdout + stderr), "PAL execution", label)
    if package == "word-cli":
        same([label.replace("-", "_")], passed, label)
        same([run.report["compiler_sha256"]], re.findall(r"^pal-compiler (\w+)$", stdout, re.M), label)
    else:
        require(all(name.startswith("pal::host::") for name in passed), "PAL host selection", passed)
        required = {"every_region_accepts_its_exact_maximum_in_one_page",
                    "retry_retains_input_state_and_ids_until_the_whole_batch_succeeds",
                    "failure_to_reserve_terminals_rejects_the_batch_before_execution",
                    "older_completions_precede_new_input_and_a_full_page_defers_the_remainder",
                    "reservation_can_be_extended_without_replacing_the_failed_input",
                    "capacity_is_distinct_from_busy_and_control_operations_can_make_progress",
                    "undeclared_services_and_fabricated_handles_never_dispatch",
                    "file_handles_are_instance_scoped_typed_and_invalidated_at_close",
                    "lifecycle_rejects_replays_and_only_resume_can_replace_the_surface"}
        missing = required - {name.rsplit("::", 1)[-1] for name in passed}
        require(not missing, "missing PAL host tests", sorted(missing))
    run.record(label, sorted(passed))
    run.counters[label] = len(passed)
    return stdout


def pal_suite(label, run, reference):
    cargo_environment(run)
    run.inputs[label] = pal_inputs()
    run.env["WORD3_PAL_COMPILER"] = str(run.wordc)
    if label == "pal-bindings":
        run.command(label + "-check", "hstn", "cargo", "run", "-p", "word-c-abi",
                    "--example", "pal_bindings", "--", "--check", cwd=ROOT)
        golden = json.loads((ROOT / "std/word-pal/bindings/golden.json").read_bytes())
        fixture = json.loads((CORPUS / "abi/pal.json").read_bytes())
        same(fixture, {key: golden[key] for key in fixture}, "independent PAL vector")
        same("little", golden["byte_order"], "PAL byte order")
        run.record(label + "-regions", golden["regions"])
        run.agent(label + "-verify", "ws", "verify", "std/word-pal", "--no-cache", "--jobs=1", cwd=ROOT)
    if label == "pal-wire":
        pal_vector(run, label)
    if label in ("pal-wire", "pal-faults"):
        require(TARGET == "macos-arm64", "PAL native host", HOST, "BLOCKED")
    if label == "pal-faults":
        for mode, flags in (("fast", []), ("release", ["--release"])):
            data = run.agent(label + "-" + mode, "test", "std/word-pal", "--filter=test_pal_", *flags, cwd=ROOT)
            passed = {test["name"] for test in data["tests"] if test["status"] == "passed"}
            required = {"test_pal_capacity", "test_pal_clip_stack", "test_pal_draw_assets",
                        "test_pal_requests", "test_pal_text_rejection"}
            require(required <= passed, "missing WORD cases", sorted(required - passed))
    stdout = pal_tests(run, label, "word-cli", "--test", "pal_abi", label.replace("-", "_"))
    reports = [json.loads(line) for line in re.findall(r"^pal-agent (.+)$", stdout, re.M)]
    if label == "pal-grants":
        grants = re.findall(r"^pal-constructor (\w+) (\d+)$", stdout, re.M)
        same(14, len(dict(grants)), "PAL constructors")
        run.record(label + "-constructors", {name: int(bits) for name, bits in grants})
        audits = [r for r in reports if r.get("status") == "audit_ok"]
        require(len(audits) >= 3, "missing workspace audits", label)
        run.record(label + "-audits", [normalize(r, run.root) for r in audits[:3]])
    if label in ("pal-wire", "pal-faults"):
        rows = re.findall(r"^pal-run (\S+) (true|false) (\d+) ([a-f0-9]{64}) ([a-f0-9]{64})$", stdout, re.M)
        same([(target, mode) for mode in ("false", "true") for target in ("wasm32", TARGET)],
             [(target, mode) for target, mode, *_ in rows], label + " builds")
        same(1, len({(count, result) for _, _, count, _, result in rows}), label + " parity")
        same([artifact for _, _, _, artifact, _ in rows],
             [a["sha256"] for report in reports for a in report["artifacts"]], label + " artifact provenance")
        run.counters[label + "-pages"] = int(rows[0][2])
        run.record(label + "-builds", [{"target": t, "release": m == "true", "artifact_sha256": a,
                                       "results_sha256": r} for t, m, _, a, r in rows])
    if label in ("pal-faults", "pal-grants"):
        pal_tests(run, label + "-host", "word-c-abi", "pal::host")
    same(run.inputs[label], pal_inputs(), label + " inputs changed")


PAL_SUITES = {name: partial(pal_suite, name) for name in ("pal-bindings", "pal-wire", "pal-faults", "pal-grants")}
CACHE_SUITES = {"cache-matrix": cache_matrix, "ir-equivalence": ir_equivalence, "scheduler": scheduler}
REPAIR_SUITES = {"edits": edits, "repair-faults": repair_faults}


STANDALONE = {"detector-controls": detector_controls, "dag": dag, "shared-hir": shared_hir, "origins": origins,
              "try-exits": try_exits, "closures": closures,
              **{name: partial(stage_three, name) for name in RANGE_SUITES},
              **{name: partial(stage_two, suite) for name, suite in LOOP_SUITES.items()},
              **LIBRARY_SUITES, **REPAIR_SUITES, **CACHE_SUITES, **SIZE_SUITES, **PAL_SUITES}
SUITES = {"baseline": baseline, **STANDALONE}


def arguments():
    parser = argparse.ArgumentParser(description="WORD 3.0 frozen experiments (Python 3.11+)")
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("capture", "check", "compare", "release", "cache-bench"):
        command = commands.add_parser(name)
        command.set_defaults(suite=name)
        if name == "check":
            command.add_argument("suite", choices=(*SUITES, "all"))
        if name in ("capture", "release"):
            command.add_argument("--revision", required=True)
        if name in ("capture", "compare", "cache-bench"):
            command.add_argument("--baseline-wordc", type=Path, required=True)
        command.add_argument("--wordc", type=Path)
        command.add_argument("--reference", type=Path)
        command.add_argument("--out", type=Path)
    args = parser.parse_args()
    for key in ("wordc", "baseline_wordc", "reference", "out"):
        if path := getattr(args, key, None):
            setattr(args, key, path.expanduser().resolve())
    if args.suite in (*SIZE_SUITES, *PAL_SUITES) and not args.wordc and os.environ.get("WORDC"):
        args.wordc = Path(os.environ["WORDC"]).expanduser().resolve()
    if args.suite in (*SIZE_SUITES, *LOOP_SUITES, *RANGE_SUITES, *LIBRARY_SUITES, *REPAIR_SUITES,
                      *CACHE_SUITES, *PAL_SUITES, "cache-bench", "closures") and not args.wordc:
        target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
        args.wordc = (target / "release" / ("wordc.exe" if os.name == "nt" else "wordc")).resolve()
    if args.suite not in STANDALONE and args.command != "cache-bench":
        if not args.reference or not args.out:
            parser.error("--reference and --out are required")
        if args.command in ("check", "compare") and not args.wordc:
            parser.error("--wordc is required")
    if args.out and args.reference and args.out.is_relative_to(args.reference):
        parser.error("output must be outside the immutable reference")
    return args


def execute(run):
    args = run.args
    run.report["dirty"] = bool(git("status", "--porcelain"))
    run.report["harness_revision"] = run.report["revision"]
    if run.wordc:
        require(run.wordc.is_file() and os.access(run.wordc, os.X_OK), "compiler", run.wordc, "BLOCKED")
        run.env["WORDC"] = str(run.wordc)
    if args.command == "cache-bench":
        return cache_bench(run)
    if args.command == "capture":
        same(BASE, args.revision, "capture revision")
        run.report["revision"] = BASE
        if args.reference.exists() and any(args.reference.iterdir()):
            previous = reference_at(args.reference)
            same(previous["compiler_sha256"], run.report["compiler_sha256"], "immutable compiler")
            same(previous["inputs"]["archive_sha256"], digest(git("archive", "--format=tar", BASE)), "immutable sources")
            run.record("existing-reference", digest(canonical(previous)))
            return
        baseline(run, None)
        return
    reference = None
    if args.suite not in STANDALONE:
        reference = reference_at(args.reference)
        run.report["reference_sha256"] = digest(canonical(reference))
    if args.command == "compare":
        return compare(run, reference)
    if args.command == "release":
        return release(run, reference)
    for suite in SUITES if args.suite == "all" else [args.suite]:
        old = len(run.observed)
        SUITES[suite](run, reference)
        require(len(run.observed) > old, "empty suite", suite)


def main():
    args = arguments()
    wordc = args.baseline_wordc if args.command == "capture" else args.wordc
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=f"{args.suite}-", dir=args.out)).resolve()
    print(f"Evidence: {out}", flush=True)
    run = Run(args, wordc, out)
    try:
        execute(run)
        if wordc:
            same(run.report["compiler_sha256"], digest(wordc.read_bytes()), "input compiler changed")
        if args.command in ("compare", "cache-bench"):
            same(run.inputs["baseline_compiler_sha256"], digest(args.baseline_wordc.read_bytes()), "baseline changed")
        if "compiler_build" in run.report:
            same(run.inputs["candidate_sources_sha256"], compiler_sources(ROOT), "candidate sources changed")
            same(run.report["revision"], git("rev-parse", "HEAD").decode().strip(), "candidate revision changed")
        require(run.observed, "empty suite", args.suite)
        run.report["verdict"] = "PASS"
        run.finish()
        if args.command == "capture" and "existing-reference" not in run.observed:
            publish_reference(run)
    except (Gate, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError, SystemExit) as error:
        run.report["verdict"] = error.verdict if isinstance(error, Gate) else "BLOCKED"
        run.report["first_difference"] = str(error)
        run.finish()
        print(f"{run.report['verdict']}: {error}", file=sys.stderr)
        return 1
    finally:
        shutil.rmtree(run.root, ignore_errors=True)
    print(f"PASS {args.suite}: {len(run.observed)} observations, {len(run.commands)} commands")
    return 0


if __name__ == "__main__":
    sys.exit(main())
