import argparse
import contextlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from collections import defaultdict

from measure import samples, sha256


BENCH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BENCH))
import run_wave_a as wave_a
from wave_b2 import run as wave_b2


def earlier_kernels(args, folder):
    cases = [*wave_a.RECORDS, *wave_a.CONTEXTS, "ikj", "echo"]
    wave_a.build(argparse.Namespace(wordc=args.wordc, std=BENCH.parent / "std/word-std",
                                    out=folder, cases=cases, peers=False))
    manifest = wave_a.checked_manifest(folder)
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                    f"-I{args.json_c}/include", f"-L{args.json_c}/lib", BENCH / "wave_a/io.c",
                    "-ljson-c", "-o", folder / "io"], check=True)
    data, _ = wave_a.io_cases()["echo"]
    lines = data.splitlines(keepends=True)
    if len(lines) != 300000:
        raise AssertionError(len(lines))
    inputs = {n: b"".join(lines[:n]) for n in (100000, 300000)}
    groups = defaultdict(list)
    for trial in range(args.trials + 1):
        for case in cases if trial % 2 == 0 else reversed(cases):
            if case == "echo":
                for n, content in inputs.items():
                    for side in (("word", "c") if trial % 2 else ("c", "word")):
                        result = wave_a.run(folder, manifest, case, side, {case: (content, content)}, trial)
                        if trial:
                            groups[f"pipe-{n}-{side}"].append(result["wall_ns"])
            else:
                result = wave_a.run(folder, manifest, case, "wave", {}, trial)
                if trial:
                    groups[case].append(result["kernel_ns"])
        print(f"Wave A round {trial}", flush=True)
    if wave_a.checked_manifest(folder) != manifest:
        raise AssertionError("changed Wave A inputs")
    wave_a.check_sweeps({k: samples(v)["median"] for k, v in groups.items()})
    return {name: samples(values) for name, values in groups.items()}


def library_kernels(args, folder):
    groups = defaultdict(list)
    os.environ["WORD_CACHE_DIR"] = str(folder / "cache")
    for case in ("sort", "strings", "json"):
        def build(name):
            return wave_b2.build(BENCH.parent, args.wordc, name, folder, "stage12")

        commands = {"word": build(case)}
        if case == "json":
            commands["cursor"] = build("cursor")
            commands["CPython"] = [sys.executable, BENCH / "wave_b2/loads.py"]
            rows = wave_b2.jsonl(commands, folder, args.trials)
        else:
            rows = wave_b2.sorts(commands, case, args.trials)
        for method, kind, n, variant, _, _, elapsed, _, wall in rows:
            key = f"{method}-{kind}-{n}-{variant}"
            groups[key].append(wall if case == "json" else elapsed)
    return {name: samples(values) for name, values in groups.items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--wordc", type=Path, required=True)
    parser.add_argument("--json-c", type=Path, default=Path("/opt/homebrew/opt/json-c"))
    parser.add_argument("--trials", type=int, default=5)
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("expected positive --trials")
    args.wordc = args.wordc.resolve(strict=True)
    compiler = sha256(args.wordc)
    with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(sys.stderr):
        folder = Path(directory).resolve()
        timings = earlier_kernels(args, folder) | library_kernels(args, folder)
    if sha256(args.wordc) != compiler or any(len(v["samples"]) != args.trials for v in timings.values()):
        raise AssertionError("inconsistent compiler or trial count")
    print(json.dumps(dict(wordc_sha256=compiler, trials=args.trials, ns=timings)))


if __name__ == "__main__":
    main()
