import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from measure import samples, sha256


ROOT = Path(__file__).resolve().parents[2]
APPS = ROOT / "examples/stage12"
STD = ROOT / "std/word-std"
CASES = {
    "jsonl_analytics": (
        b'{"svc":"api","ms":7,"ok":1}\n{"svc":"api","ms":13,"ok":0}\n{',
        b'{"rows":2,"ok":1,"err":1,"sum_ms":20,"max_ms":13,"malformed":0,"truncated":1,'
        b'"oversized":0,"services":1,"top":[{"svc":"api","sum_ms":20}]}\n',
    ),
    "http_server": (b"", b"1\n"),
    "verified_btree": (b"5\n4\n1\n2\n-3\n0\n", b"-3\n0\n1\n2\n4\n"),
    "ast_interpreter": (
        b"let x=7;max(-3,min(x,8),sum(2,prod(4,10)))",
        b"let x = 7; max(-3, min(x, 8), sum(2, prod(4, 10))) => 42\n",
    ),
}


def measure(wordc, source, binary, trials, cache):
    env = dict(os.environ, WORD_CACHE_DIR=str(cache))

    def invoke(action, *flags, data=None):
        cmd = [wordc, action, source, f"--std={STD}", *flags]
        start = time.perf_counter_ns()
        run = subprocess.run(cmd, env=env, input=data, capture_output=True, timeout=900)
        wall = time.perf_counter_ns() - start
        if run.returncode:
            raise AssertionError((cmd, run.returncode, run.stdout, run.stderr))
        if data is not None:
            return run
        report = json.loads(run.stdout)
        if not report["ok"] or report.get("warnings") or report.get("diagnostics"):
            raise AssertionError(report)
        report["wall_ns"] = wall
        return report

    direct = invoke("inspect", "--format=agent")["declaration_counts"]
    flags = ["--jobs=2", "--format=agent"]
    build = invoke("build", *flags, "--release", "-o", binary)
    if (not build["release"] or build["hir_fallbacks"] or build["bytes"] != binary.stat().st_size
            or build["sha256"] != sha256(binary)):
        raise AssertionError(build)
    times = {"no_cache": [], "warm": []}
    for trial in range(trials + 1):
        for mode in times:
            extra = ["--no-cache"] if mode == "no_cache" else []
            report = invoke("verify", *flags, *extra)
            if (report["status"] != "proven" or bool(report["cache_hits"]) != (mode == "warm")
                    or report["functions"] != build["functions"]
                    or report["trust_assumptions"] != build["trust_assumptions"]):
                raise AssertionError(report)
            if trial:
                times[mode].append(report)
    data, expected = CASES[source.stem]
    native = subprocess.run([binary.resolve()], input=data, capture_output=True, check=True, timeout=30)
    if native.stdout != expected or native.stderr:
        raise AssertionError((source, native.stdout, native.stderr))
    run = invoke("run", "--interp", "--leak-check", "--steps=100000000", "--jobs=2", data=data)
    if run.stdout != expected or b"live_heap_blocks=0" not in run.stderr.splitlines():
        raise AssertionError((source, run.stdout, run.stderr))
    keys = ("target", "functions", "proven_obligations", "trust_assumptions", "sha256", "bytes")
    fields = ("verify_us", "total_us", "wall_ns", "cache_hits", "fresh_queries")
    return dict(source_sha256=sha256(source), declarations=direct, live_heap_blocks=0,
                build={key: build[key] for key in keys},
                verify={mode: {k: samples([r[k] for r in rows]) for k in fields}
                        for mode, rows in times.items()})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--wordc", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--trials", type=int, default=5)
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("expected positive --trials")
    compiler = args.wordc.resolve(strict=True)
    digest = sha256(compiler)
    args.out.mkdir(parents=True, exist_ok=True)
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        for name in CASES:
            result = measure(compiler, APPS / f"{name}.word", args.out / name, args.trials, Path(tmp) / name)
            results[name] = result
            print(json.dumps(dict(app=name, **result)), flush=True)
    if digest != sha256(compiler):
        raise AssertionError("compiler changed during measurement")
    print(json.dumps(dict(wordc_sha256=digest, trials=args.trials, apps=results)))


if __name__ == "__main__":
    main()
