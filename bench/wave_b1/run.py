import argparse
import hashlib
import json
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns


HERE = Path(__file__).resolve().parent
SIZES = (1, 4, 7, 8, 9, 12, 16, 24, 64, 65, 128, 256)
KEYS = ("seq", "random", "shift16", "shift32", "shift46")
MASK = (1 << 64) - 1
PROOF_CODES = {"E_PROOF_UNKNOWN", "E_CONTRACT_UNDECIDABLE", "E_POSTCOND_FAIL", "E_ASSERT_FAIL"}


def proofs(sizes=SIZES):
    for valid in (True, False):
        for n in sizes:
            yield "fill", n, valid, f"""
fn fill(inout xs: [i64; {n}])
    ens forall j in 0..{n} => xs[j] == {"j" if valid else "j + 1"}
{{
    for i in 0..{n}
        inv forall j in 0..i => xs[j] == j
    {{
        xs[i] = i;
    }}
}}
"""
            yield "perm", n, valid, f"""
fn swap(inout xs: [i64; {n}], i: i64{{0..{n}}}, j: i64{{0..{n}}})
    ens perm(xs, old(xs))
{{
    let tmp = xs[i];
    xs[i] = xs[j];
    xs[j] = {"tmp" if valid else "wrapping_add(tmp, 1)"};
}}
"""
        yield "monotonic", 8, valid, f"""
fn ordered(view xs: [i64; 8], n: i64)
    req n == 8
    req forall i in 0..n - 1 => xs[i] <= xs[i + 1]
{{
    assert(xs[0] {"<=" if valid else ">"} xs[7]);
}}
"""


def fingerprint(kind, n):
    seen = set()
    result = 0
    for i in range(n):
        if kind == "random":
            x = (42 + (i + 1) * 11400714819323198485) & MASK
            x = ((x ^ (x >> 30)) * 13787848793156543929) & MASK
            x = ((x ^ (x >> 27)) * 10723151780598845931) & MASK
            x ^= x >> 31
        else:
            x = i << (0 if kind == "seq" else int(kind[5:]))
        seen.add(x)
        result = (result * 31 + x) & MASK
    if len(seen) != n:
        raise ValueError("Duplicate reference keys")
    return result if result < 1 << 63 else result - (1 << 64)


def invoke(directory, command, data=b""):
    start = perf_counter_ns()
    p = subprocess.run(command, cwd=directory, input=data, capture_output=True, timeout=120)
    elapsed = (perf_counter_ns() - start) / 1e6
    if p.returncode and (data or p.returncode != 1):
        raise ValueError(f"{command} exited {p.returncode}: {p.stdout!r} {p.stderr!r}")
    if data:
        return elapsed, list(map(int, p.stdout.split()))
    try:
        result = json.loads(p.stdout)
    except ValueError:
        raise ValueError(f"{command}: {p.stdout!r} {p.stderr!r}") from None
    if result["ok"] != (p.returncode == 0) or result.get("cache_hits", 0):
        raise ValueError(result)
    if result["ok"] and (result["warnings"] or not result["proven_obligations"]):
        raise ValueError(result)
    return elapsed, result


def verify(directory, side):
    elapsed, result = invoke(directory, [side["wordc"], "verify", "case.word", *side["flags"]])
    reasons = sorted({(d["code"], d["cause"]) for d in result.get("diagnostics", [])})
    if result["ok"]:
        if result["status"] != "proven" or result["trust_assumptions"] or reasons:
            raise ValueError(result)
    elif result["status"] != "rejected" or not reasons or any(c not in PROOF_CODES for c, _ in reasons):
        raise ValueError(result)
    return dict(status=result["status"], diagnostics=reasons), dict(
        elapsed_ms=elapsed, verify_ms=result["verify_us"] / 1000)


def measure(directory, side, selector, expected):
    elapsed, values = invoke(directory, [directory / side["label"]], bytes([selector]))
    length, key_hash, checksum, insert, get, distinct = values
    if ((length, key_hash, checksum) != expected or min(insert, get) <= 0
            or not 1 <= distinct <= min(length, 65536)):
        raise ValueError(f"Invalid counts or timings, expected {expected}, received {values}")
    return dict(status="checked", length=length, fingerprint=key_hash, checksum=checksum,
                distinct_low16=distinct), dict(
        elapsed_ms=elapsed, insert_ms=insert / 1e6, get_ms=get / 1e6,
        insert_get_ms=(insert + get) / 1e6, timed_share=(insert + get) / 1e6 / elapsed)


def sample(report, directory, case, n, valid, *args):
    run = measure if valid is None else verify
    sides = report["sides"]
    rows = []
    for side in sides:
        row = dict(case=case, n=n, valid=valid, work=2 * n if valid is None else 1, errors=0)
        side["cases"].append(row)
        rows.append(row)
    for trial in range(report["trials"] + 1):
        for side, row in zip(sides, rows):
            try:
                outcome, times = run(directory, side, *args)
                if not trial:
                    row.update(outcome, warmup=times, samples=[])
                    if valid is False and row["status"] == "proven":
                        raise ValueError("False proof accepted")
                elif any(row[key] != value for key, value in outcome.items()):
                    raise ValueError(f"Unstable result {outcome}")
                else:
                    row["samples"].append(times)
            except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as exc:
                row["errors"] += 1
                raise ValueError(f'{side["label"]} {case} {n} valid={valid} trial={trial}: {exc}') from exc
    for row in rows:
        for key in row["warmup"]:
            values = [s[key] for s in row["samples"]]
            row[key] = dict(median=median(values), min=min(values), max=max(values))
        if valid and row["status"] != "proven":
            report["unproved"] += 1
    if valid is False:
        expected = "E_ASSERT_FAIL" if case == "monotonic" else "E_POSTCOND_FAIL"
        if {code for code, _ in rows[-1]["diagnostics"]} != {expected}:
            rows[-1]["errors"] += 1
            report["errors"].append(f"Expected {expected} for {case} {n}, got {rows[-1]['diagnostics']}")
    elif valid and rows[0]["status"] == "proven" and rows[-1]["status"] != "proven":
        rows[-1]["errors"] += 1
        report["errors"].append(f"Lost proof for {case} {n}")
    elif valid and rows[-1]["status"] != "proven":
        rows[-1]["errors"] += 1
        report["errors"].append(f"Candidate did not prove {case} {n}")


def benchmark(report, directory):
    if report["mode"] != "verify":
        shutil.copyfile(HERE / "map.word", directory / "map.word")
        for side in report["sides"]:
            elapsed, build = invoke(directory, [side["wordc"], "build", "map.word", "--release",
                                                *side["flags"], "-o", directory / side["label"]])
            trust = set(build["trust_assumptions"])
            if (not build["ok"] or not build["release"] or build["status"] != "built"
                    or Path(build["std_root"]).resolve() != Path(side["std"])
                    or trust - {"raw_mem", "trusted_model", "diverge", "rt.trap"}
                    or (side is report["sides"][-1] and not {"raw_mem", "trusted_model"} <= trust)):
                raise ValueError(build)
            fields = ("target", "sha256", "trust_assumptions", "proven_obligations", "fresh_queries")
            side["build"] = {key: build[key] for key in fields}
            side["build"]["elapsed_ms"] = elapsed
        for index, n in enumerate((16000, 40000, 80000)):
            for kind, name in enumerate(KEYS):
                expected = (n, fingerprint(name, n), n * (n + 1) // 2)
                sample(report, directory, name, n, None, index * len(KEYS) + kind, expected)
    if report["mode"] != "map":
        for case, n, valid, program in proofs(report["sizes"]):
            (directory / "case.word").write_text(program + "fn main() -> i64 { ret 0; }\n")
            sample(report, directory, case, n, valid)


def main():
    parser = argparse.ArgumentParser(
        description="Wave B1 native map and uncached proof benchmarks",
        epilog="All candidate proofs and all negative controls must have the expected outcome.")
    parser.add_argument("--wordc", action="append", help="release compiler, repeat for alternating A/B")
    parser.add_argument("--std", type=Path, action="append", help="shared root or one per compiler in order")
    parser.add_argument("--trials", type=int, default=5, help="measured trials after one warmup (default 5)")
    parser.add_argument("--mode", choices=("all", "map", "verify"), default="all")
    parser.add_argument("--all-sizes", action="store_true", help="verify every array length from 1 through 256")
    parser.add_argument("--output", type=Path, help="JSON report path (default stdout)")
    parser.add_argument("--scratch", type=Path, help="parent directory for temporary files")
    args = parser.parse_args()
    compilers = args.wordc or ["wordc"]
    roots = args.std or [HERE.parents[1] / "std/word-std"]
    if len(compilers) > 2 or len(roots) > len(compilers) or args.trials < 1:
        parser.error("Use one or two compiler/std pairs and a positive trial count")
    if args.all_sizes and args.mode == "map":
        parser.error("--all-sizes requires verification")
    sizes = list(range(1, max(SIZES) + 1)) if args.all_sizes else SIZES
    report = dict(mode=args.mode, trials=args.trials, sizes=sizes, sides=[], errors=[], unproved=0)
    if len(roots) == 1:
        roots *= len(compilers)
    for label, compiler, root in zip("AB", compilers, roots):
        path = shutil.which(compiler)
        if not path or not (root / "Word.toml").is_file():
            parser.error(f"Check compiler {compiler} and standard library {root}")
        wordc = Path(path).resolve()
        flags = ["--no-cache", "--format=agent", f"--std={root.resolve()}"]
        report["sides"].append(dict(label=label, wordc=str(wordc), std=str(root.resolve()), flags=flags, cases=[],
                                    sha256=hashlib.sha256(wordc.read_bytes()).hexdigest()))
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        try:
            benchmark(report, Path(tmp).resolve())
            for side in report["sides"]:
                if hashlib.sha256(Path(side["wordc"]).read_bytes()).hexdigest() != side["sha256"]:
                    raise ValueError(f"Compiler changed during run: {side['wordc']}")
        except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as exc:
            report["errors"].append(str(exc))
    data = json.dumps(report, indent=2) + "\n"
    if args.output:
        with tempfile.NamedTemporaryFile("w", dir=args.output.parent, delete=False) as out:
            out.write(data)
        Path(out.name).replace(args.output)
    else:
        sys.stdout.write(data)
    for error in report["errors"]:
        print(error, file=sys.stderr)
    return int(bool(report["errors"]))


if __name__ == "__main__":
    sys.exit(main())
