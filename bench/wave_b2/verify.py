import argparse
import csv
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "crates/word-cli/tests/fixtures"
GUARD = Path.home() / "dev/fstack/bin/fstack"
WARM = """use std_core::*;
use std_alloc::*;
use std_collections::*;
fn main() -> i64 { ret 71; }
"""
SWITCH = """use std_core::*;
use std_alloc::*;
use std_collections::*;
use std_json::*;
use std_sync::*;
fn main() -> i64 ens ret == 0 { ret 0; }
"""
CONDITIONAL = """use std_core::*;
use std_alloc::*;
fn finish(own b: Box<i64>) eff { mem } {}
fn choose(own b: Box<i64>, take: bool) eff { mem } {
    if take { finish(b); }
}
fn main() -> i64 eff { mem } {
    choose(box_new(1), true);
    choose(box_new(2), false);
    ret 0;
}
"""
HEAD = """fn release_read(a: i64, b: i64) -> i64 eff { mem, raw_mem } {
    mem.free(a, 8);
    ret mem.load_i64(b, 0);
}
fn main() -> i64 eff { mem, raw_mem } {
    let p = mem.alloc(8);
"""
MODES = {
    "strict": [],
    "z3": ["--solver=z3"],
    "runtime": ["--runtime-checks"],
    "both": ["--solver=z3", "--runtime-checks"],
}
FIELDS = ("case", "mode", "variant", "trial", "source_sha256", "status", "codes",
          "functions", "cache_hits", "fresh_queries", "runtime_checks", "solver_queries",
          "assumptions", "verify_us", "total_us", "wall_us")


@dataclass(frozen=True)
class Compiler:
    name: str
    tree: Path
    binary: Path

    def verify(self, path, cache, flags=(), limit=180):
        cmd = [self.binary, "verify", path, f"--std={self.tree / 'std/word-std'}",
               "--format=agent", "--jobs=2", *flags]
        if GUARD.is_file():
            cmd = [GUARD, "guard", "run", "--repo", ROOT, "--cwd", self.tree, "--", *cmd]
        env = dict(os.environ, WORD_CACHE_DIR=str(cache))
        start = time.perf_counter_ns()
        with subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, start_new_session=True) as proc:
            try:
                stdout, stderr = proc.communicate(timeout=limit)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.communicate()
                if self.name == "B1" and path.stem in ("bis_show", "expr"):
                    return {"status": "timeout", "wall_us": (time.perf_counter_ns() - start) // 1000}
                raise
        wall = (time.perf_counter_ns() - start) // 1000
        if proc.returncode not in (0, 1) or not stdout:
            raise RuntimeError((cmd, proc.returncode, stdout[:1000], stderr[:1000]))
        data = json.loads(stdout)
        if data["ok"] != (proc.returncode == 0) or data.get("warnings") or stderr:
            raise ValueError((cmd, data, stderr))
        data["wall_us"] = wall
        data["codes"] = ",".join(sorted({d["code"] for d in data.get("diagnostics", [])}))
        return data


def row(compiler, path, trial, mode, report):
    data = {k: report.get(k, "") for k in FIELDS}
    data.update(case=path.stem, mode=mode, variant=compiler.name, trial=trial,
                source_sha256=sha256(path.read_bytes()).hexdigest(),
                assumptions=",".join(sorted(report.get("trust_assumptions", []))))
    if report["status"] == "proven":
        data.update(runtime_checks=report.get("runtime_checks", 0),
                    solver_queries=report.get("solver_fallback", {}).get("queries", 0))
    return data


def source(folder, name, text):
    file = folder / f"{name}.word"
    file.write_text(text)
    return file


def cases(folder, repros):
    for name in ("bis_show", "expr", "bis_fold"):
        yield repros / f"{name}.word", ""
    sibling = FIXTURES / "sibling_descent.word"
    yield sibling, ""
    parent = sibling.read_text().replace("box_at(b)", "e").replace("box_at(r)", "e")
    yield source(folder, "parent", parent), "E_RECURSION_DEC_FAIL"
    yield source(folder, "conditional", CONDITIONAL), ""
    for name, expr in (
        ("derived", "let q = wrapping_add(p, 0); mem.free(p, 8); ret mem.load_i64(q, 0);"),
        ("shared", "ret release_read(p, p);"),
        ("distinct", "let q = mem.alloc(8); let x = release_read(p, q); mem.free(q, 8); ret x;"),
    ):
        yield source(folder, name, HEAD + "    " + expr + "\n}\n"), (
            "" if name == "distinct" else "E_USE_AFTER_FREE")


def order(compilers, trial):
    return compilers if trial % 2 else reversed(compilers)


def roots(compilers, folder, args):
    primer = source(folder, "warm", WARM)
    for compiler in compilers:
        cold = compiler.verify(primer, folder / compiler.name)
        if cold["status"] != "proven" or cold["cache_hits"]:
            raise ValueError(cold)
    for path, expected in cases(folder, args.repros.resolve()):
        for trial in range(args.trials + 1):
            for compiler in order(compilers, trial):
                with tempfile.TemporaryDirectory(dir=folder) as tmp:
                    cache = shutil.copytree(folder / compiler.name, Path(tmp) / "cache")
                    limit = args.timeout if path.stem in ("bis_show", "expr") else 180
                    report = compiler.verify(path, cache, limit=limit)
                if compiler.name == "B2" and (
                    report["codes"] != expected or report["ok"] != (not expected)
                ):
                    raise ValueError((path, report))
                if trial:
                    yield row(compiler, path, trial, "root", report)
    if args.cold:
        for name in ("bis_show", "expr"):
            path = args.repros.resolve() / f"{name}.word"
            for trial in range(args.cold + 1):
                report = compilers[-1].verify(path, folder / "uncached", ["--no-cache"])
                if report["status"] != "proven" or report["cache_hits"]:
                    raise ValueError((path, report))
                if trial:
                    yield row(compilers[-1], path, trial, "no-cache", report)


def switches(compilers, folder, args):
    path = source(folder, "switch", SWITCH)
    for trial in range(args.trials + 1):
        for compiler in order(compilers, trial):
            with tempfile.TemporaryDirectory(dir=folder) as tmp:
                seed = Path(tmp) / "strict-seed"
                base = compiler.verify(path, seed)
                if base["status"] != "proven" or base["cache_hits"] or base["functions"] < 1000:
                    raise ValueError(base)
                if trial:
                    yield row(compiler, path, trial, "empty", base)
                for mode, flags in MODES.items():
                    cache = shutil.copytree(seed, Path(tmp) / mode)
                    report = compiler.verify(path, cache, flags)
                    data = row(compiler, path, trial, mode, report)
                    for key in ("status", "functions", "proven_obligations", "eliminated_bounds_checks",
                                "eliminated_div_checks", "trust_assumptions"):
                        if report[key] != base[key]:
                            raise ValueError((mode, key, report, base))
                    if compiler.name == "B2" or mode == "strict":
                        if (data["cache_hits"] != base["functions"] or data["fresh_queries"]
                                or data["runtime_checks"] or data["solver_queries"]):
                            raise ValueError((mode, data))
                    if trial:
                        yield data


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--wordc", required=True, type=Path)
    p.add_argument("--b1", required=True, type=Path)
    p.add_argument("--repros", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    p.add_argument("--trials", default=5, type=int)
    p.add_argument("--cold", default=3, type=int)
    p.add_argument("--timeout", default=15, type=int)
    p.add_argument("--suite", choices=("all", "roots", "switches"), default="all")
    args = p.parse_args()
    if args.trials < 1 or args.cold < 0 or args.timeout < 1:
        p.error("invalid trial count or timeout")
    b1 = args.b1.resolve()
    compilers = [Compiler("B1", b1, b1 / "wordc"), Compiler("B2", ROOT, args.wordc.resolve())]
    for compiler in compilers:
        print(compiler.name, sha256(compiler.binary.read_bytes()).hexdigest(), flush=True)
    target = args.output.with_suffix(".csv.tmp")
    with tempfile.TemporaryDirectory() as tmp, target.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=FIELDS, lineterminator="\n")
        writer.writeheader()
        for suite in (roots, switches):
            if args.suite in ("all", suite.__name__):
                for data in suite(compilers, Path(tmp), args):
                    print(*(data[k] for k in ("case", "mode", "variant", "trial", "status",
                                              "cache_hits", "fresh_queries", "verify_us")), flush=True)
                    writer.writerow(data)
                    file.flush()
    target.replace(args.output)


if __name__ == "__main__":
    main()
