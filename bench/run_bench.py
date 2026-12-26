#!/usr/bin/env python3
import argparse
import datetime
import hashlib
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

BENCH = Path(__file__).resolve().parent
ROOT = BENCH.parent
INPUTS = {
    "sum": (12345, 150000000),
    "bsearch": (1048576, 12345, 1500000),
    "collections": (200000, 16),
    "hash_churn": (200000, 4),
    "array_count": (1048579, 1973, 128),
}
WORKLOADS = {
    "string": (20000,),
    "json": (5000,),
    "sort": (131072, 12345),
    "network": (1024,),
}
EXPECTED = {
    "sum": "379213923212553708",
    "bsearch": "311071555929346233",
    "collections": "-3404350292748359104",
    "hash_churn": "-4012820092227209216",
    "array_count": "67289811",
    "string": "4923160853789835784",
    "json": "8134553253588636928",
    "sort": "-9079003691396700448",
    "network": "6877379733507418112",
}
KERNELS = ("sum", "bsearch", "collections", "hash_churn")
DEFAULT_VARIANTS = ("word-fast", "word", "cc-O0", "cc-O2")
SPREAD_LIMIT = 0.20


def capture(cmd, **kw):
    done = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if done.returncode != 0:
        sys.exit(f"FAIL: {' '.join(map(str, cmd))} exited {done.returncode}\n{done.stdout}{done.stderr}")
    return done.stdout


def find_wordc(explicit):
    if explicit:
        path = Path(explicit).resolve()
    else:
        target = Path.home() / ".cache" / "cargo-target-word"
        env = dict(os.environ, HSTN_CARGO=capture(["rustup", "which", "cargo"]).strip(),
                   CARGO_TARGET_DIR=str(target), RUSTFLAGS="-D warnings", CARGO_BUILD_JOBS="2")
        capture(["hstn", "cargo", "build", "--release", "--bin", "wordc"], cwd=ROOT, env=env)
        path = target / "release" / "wordc"
    if not path.is_file():
        sys.exit(f"FAIL: wordc not found at {path}")
    return path


def find_blood(explicit):
    if explicit:
        p = Path(explicit).expanduser().resolve()
        return [p] if p.is_file() else None
    found = shutil.which("blood")
    path = Path(found) if found else Path.home() / ".blood" / "bin" / "blood"
    if not path.is_file():
        return None
    vein = shutil.which("vein")
    return [vein, "blood"] if vein else [path.resolve()]


def input_graph(ir, kernel, expected):
    main = ir.partition("fn @main(")[2].partition("\n}")[0]
    setup, clock, _ = main.partition("intrinsic clock_now_ns()")
    literal = r"(?m)^[ \t]*(v\d+): i64 = const\.i64 (-?\d+)\n"
    constants = dict(re.findall(literal, main))
    calls = re.findall(r"(v\d+): i64 = call @bench_input\((v\d+)\)", setup)
    inputs = tuple(int(constants[arg]) for _, arg in calls if arg in constants)
    if not clock or inputs != expected or len(calls) != len(inputs):
        sys.exit(f"FAIL: {kernel} expected opaque inputs {expected}, found {inputs}")
    for value, arg in calls:
        aliases = {value}
        for dst, src in re.findall(r"(v\d+): \w+ = cast\.\w+\.\w+ (v\d+)", main):
            if src in aliases:
                aliases.add(dst)
        if not any(re.search(rf"(?:\blt |\bjmp bb|\bcall @)[^\n]*\b{v}\b", main) for v in aliases):
            sys.exit(f"FAIL: {kernel} bypasses the opaque input for {constants[arg]}")
    names = {}

    def operand(match):
        name = match[0]
        if name in constants:
            return f"i64({constants[name]})"
        return names.setdefault(name, f"v{len(names)}")

    body = re.sub(literal, "", main)
    body = re.sub(r"call @bench_input\(v\d+\)", "call @bench_input()", body)
    return re.sub(r"\bv\d+\b", operand, body)


def word_source(kernel):
    return BENCH / ("kernels" if kernel in KERNELS else "workloads") / f"{kernel}.word"


def check_inputs(wordc, kernel):
    def graph(path, values):
        ir = capture([wordc, "ir", path, "--target=macos-arm64", f"--std={ROOT / 'std' / 'word-std'}"])
        return input_graph(ir, kernel, values)

    source = word_source(kernel)
    expected = WORKLOADS[kernel] if kernel in WORKLOADS else INPUTS[kernel]
    original = graph(source, expected)
    changed = re.sub(r"\bbench_input\((\d+)\)", lambda m: f"bench_input({int(m[1]) + 1})", source.read_text())
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / source.name
        probe.write_text(changed)
        if graph(probe, tuple(x + 1 for x in expected)) != original:
            sys.exit(f"FAIL: {kernel} optimized computation depends on constant input values")
    return expected


def build(wordc, blood, variants, out, baseline=None, kernels=KERNELS):
    binaries = {}
    build_times = {}
    if baseline:
        (out / "old").mkdir()
    for kernel in kernels:
        for variant in variants:
            previous = variant.startswith("old-")
            folder = out / "old" if previous else out
            name = variant.removeprefix("old-")
            binary = folder / f"{kernel}-{name}"
            cwd = None
            if name in ("word", "word-fast"):
                compiler = baseline if previous else wordc
                profile = [] if name == "word-fast" else ["--release"]
                cmd = [compiler, "build", word_source(kernel), "--target=macos-arm64", *profile,
                       "--no-cache", f"--std={ROOT / 'std' / 'word-std'}", "-o", binary]
            elif variant in ("blood-release", "blood-dev"):
                cmd = [*blood, "build", "--" + variant[6:], f"bench_kernels.{kernel}.main", "-o", binary]
                cwd = word_source(kernel).parent / "blood"
            else:
                flags = ["-O2", "-DWORD_BENCH_COMPACT_MAP"] if variant == "cc-compact-O2" else [variant[2:]]
                cmd = ["cc", *flags, "-Wall", "-Wextra", "-Werror", word_source(kernel).with_suffix(".c"), "-o", binary]
            t0 = time.perf_counter()
            capture(cmd, cwd=cwd)
            build_times[f"{kernel}-{variant}"] = time.perf_counter() - t0
            binaries[kernel, variant] = binary
    return binaries, build_times


def text_bytes(binary):
    for line in capture(["size", "-m", binary]).splitlines():
        if line.strip().startswith("Section __text:"):
            return int(line.split(":")[1])
    sys.exit(f"FAIL: no __text section in {binary}")


def run_once(binary):
    start = time.perf_counter()
    done = subprocess.run(["/usr/bin/time", "-l", str(binary)], capture_output=True, text=True, timeout=300)
    wall = time.perf_counter() - start
    if done.returncode != 0:
        sys.exit(f"FAIL: {binary} exited {done.returncode}\n{done.stdout}{done.stderr}")
    output = re.fullmatch(r"(-?[0-9]+)\n([0-9]+)\n", done.stdout)
    if not output or int(output[2]) == 0:
        sys.exit(f"FAIL: {binary} printed {done.stdout!r}, expected result and positive nanoseconds")
    m = re.search(r"(\d+)\s+maximum resident set size", done.stderr)
    if not m or not int(m.group(1)):
        sys.exit(f"FAIL: missing maximum resident set size for {binary}")
    rss = int(m.group(1))
    return output[1], int(output[2]) / 1e9, wall, rss


def stats(samples):
    median = statistics.median(samples)
    return {"median": median, "min": min(samples), "max": max(samples),
            "spread": (max(samples) - min(samples)) / median if median else 0.0, "samples": samples}


def measure(binaries, kernels, variants, runs):
    cells = [(k, v) for k in kernels for v in variants]
    samples = {c: ([], [], []) for c in cells}
    results = {k: set() for k in kernels}
    for i in range(runs):
        shift = i % len(variants)
        order = variants[shift:] + variants[:shift]
        for cell in ((k, v) for k in kernels for v in order):
            result, inner, wall, rss = run_once(binaries[cell])
            if result != EXPECTED[cell[0]]:
                sys.exit(f"FAIL: {cell} returned {result}, expected {EXPECTED[cell[0]]}")
            results[cell[0]].add((cell[1], result))
            samples[cell][0].append(inner)
            samples[cell][1].append(wall)
            samples[cell][2].append(rss)
    out = {}
    for kernel in kernels:
        values = {r for _, r in results[kernel]}
        if len(values) != 1:
            sys.exit(f"FAIL: {kernel} result mismatch: {sorted(results[kernel])}")
        out[kernel] = {"result": values.pop(), "variants": {
            v: {
                "kernel_s": stats(samples[kernel, v][0]),
                "process_s": stats(samples[kernel, v][1]),
                "rss_bytes": int(statistics.median(samples[kernel, v][2])),
                "rss_samples_bytes": samples[kernel, v][2],
            }
            for v in variants}}
    return out


def worst_spread(entry):
    return max(v["kernel_s"]["spread"] for v in entry["variants"].values())


def machine():
    def sysctl(key):
        return capture(["sysctl", "-n", key]).strip()
    return {"cpu": sysctl("machdep.cpu.brand_string"), "cpus": int(sysctl("hw.ncpu")),
            "memory_bytes": int(sysctl("hw.memsize")), "arch": platform.machine(),
            "os": "macOS " + capture(["sw_vers", "-productVersion"]).strip(),
            "cc": capture(["cc", "--version"]).splitlines()[0]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", help="also write a JSON report with all samples")
    parser.add_argument("--runs", type=int, default=7)
    parser.add_argument("--attempts", type=int, default=3, help="max measurement rounds per kernel")
    parser.add_argument("--wordc", help="prebuilt wordc; default: release build using hstn")
    parser.add_argument("--baseline-wordc", help="interleave the same WORD variants built by a previous compiler")
    parser.add_argument("--blood", help="prebuilt blood compiler path")
    parser.add_argument("--include-blood", action="store_true", help="include blood-release variant")
    parser.add_argument("--check-inputs", action="store_true", help="check optimized WORD input dependencies without timing")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--workloads", action="store_true", help="run WORD string, JSON, sort and TCP loopback workloads")
    selection.add_argument("--array-count", action="store_true", help="include the signed i32 count benchmark alongside the four kernels")
    parser.add_argument("--variants", help="comma-separated builds, including cc-compact-O2 for the compact collections map")
    args = parser.parse_args()
    selected = tuple(WORKLOADS) if args.workloads else KERNELS
    if args.array_count:
        selected = tuple(INPUTS)
    if args.check_inputs:
        wordc = find_wordc(args.wordc)
        for kernel in selected:
            print(f"{kernel} runtime inputs {check_inputs(wordc, kernel)}")
        return
    if args.runs < 3 or args.attempts < 1:
        parser.error("--runs must be >= 3 and --attempts >= 1")
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        sys.exit("FAIL: this benchmark only runs on macOS arm64")

    blood = find_blood(args.blood)
    if args.variants:
        variants = tuple(v.strip() for v in args.variants.split(",") if v.strip())
    else:
        variants = ("word",) if args.workloads else DEFAULT_VARIANTS
    if args.workloads and (args.include_blood or any(v not in ("word", "word-fast") for v in variants)):
        parser.error("workloads support only word and word-fast")
    if args.include_blood and blood and "blood-release" not in variants:
        variants += ("blood-release",)
    if any(v.startswith("blood") for v in variants) and not blood:
        sys.exit("FAIL: blood variant requested but blood binary not found")
    if not variants or len(set(variants)) != len(variants):
        parser.error("choose at least one variant and list each only once")
    if any(v not in ("word", "word-fast", "blood-release", "blood-dev") and not v.startswith("cc-")
           for v in variants):
        parser.error("expected word, word-fast, cc-*, blood-release or blood-dev")
    baseline = find_wordc(args.baseline_wordc) if args.baseline_wordc else None
    if baseline:
        profiles = [v for v in variants if v in ("word", "word-fast")]
        if not profiles:
            parser.error("--baseline-wordc requires a WORD variant")
        variants = tuple(label for v in variants for label in ((f"old-{v}", v) if v in profiles else (v,)))

    report = {"date": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
              "machine": machine(), "runs": args.runs, "variants": list(variants)}
    wordc = find_wordc(args.wordc)
    if "word" in variants:
        report["opaque_inputs"] = {name: check_inputs(wordc, name) for name in selected}
    report["word_source_sha256"] = {name: hashlib.sha256(word_source(name).read_bytes()).hexdigest()
                                    for name in selected}
    report["wordc"] = {"path": str(wordc), "bytes": wordc.stat().st_size,
                       "sha256": hashlib.sha256(wordc.read_bytes()).hexdigest(),
                       "git_head": capture(["git", "rev-parse", "HEAD"], cwd=ROOT).strip(),
                       "tree_dirty": bool(capture(["git", "status", "--porcelain", "--", "crates", "std"], cwd=ROOT).strip())}
    if baseline:
        report["baseline_wordc"] = {"path": str(baseline), "bytes": baseline.stat().st_size,
                                    "sha256": hashlib.sha256(baseline.read_bytes()).hexdigest()}
    if blood and any(v.startswith("blood") for v in variants):
        report["blood"] = {"command": list(map(str, blood)), "version": capture([*blood, "--version"]).strip()}

    with tempfile.TemporaryDirectory() as tmp:
        binaries, build_times = build(wordc, blood, variants, Path(tmp), baseline, selected)
        sizes = {f"{k}-{v}": {"file": b.stat().st_size, "text": text_bytes(b),
                              "sha256": hashlib.sha256(b.read_bytes()).hexdigest()}
                 for (k, v), b in binaries.items()}
        if any(s["file"] <= 0 or s["text"] <= 0 for s in sizes.values()):
            sys.exit("FAIL: empty binary or code section")
        for (kernel, variant), binary in binaries.items():
            checksum = run_once(binary)[0]
            if checksum != EXPECTED[kernel]:
                sys.exit(f"FAIL: {kernel} {variant} warmup checksum {checksum}, expected {EXPECTED[kernel]}")
        load_before = os.getloadavg()[0]
        first = measure(binaries, selected, variants, args.runs)
        kernels = {}
        for name in selected:
            tries = [first[name]]
            while worst_spread(tries[-1]) > SPREAD_LIMIT and len(tries) < args.attempts:
                print(f"{name}: spread {worst_spread(tries[-1]):.0%} > {SPREAD_LIMIT:.0%}, rerunning", file=sys.stderr)
                tries.append(measure(binaries, (name,), variants, args.runs)[name])
            best = min(tries, key=worst_spread)
            if any(t["result"] != first[name]["result"] for t in tries):
                sys.exit(f"FAIL: {name} result changed between attempts")
            kernels[name] = dict(best, attempts=tries, attempt_spreads=[worst_spread(t) for t in tries],
                                 noisy=worst_spread(best) > SPREAD_LIMIT)
        report.update(load_1m_before=load_before, load_1m_after=os.getloadavg()[0],
                      build_s=build_times, sizes=sizes, kernels=kernels)

    if args.json:
        destination = Path(args.json)
        with tempfile.TemporaryDirectory(dir=destination.parent) as folder:
            saved = Path(folder) / "results.json"
            saved.write_text(json.dumps(report, indent=2) + "\n")
            saved.replace(destination)
    m = report["machine"]
    print(f"{m['cpu']}, {m['cpus']} CPUs, {m['os']} {m['arch']}; {m['cc']}")
    w = report["wordc"]
    print(f"wordc {w['bytes']} B, sha256 {w['sha256'][:16]}, git {w['git_head'][:7]}, dirty: {w['tree_dirty']}")
    if baseline:
        old = report["baseline_wordc"]
        print(f"old wordc {old['bytes']} B, sha256 {old['sha256'][:16]}")
    if "blood" in report:
        print(f"blood: {report['blood']['version']}")
    print(f"load: {report['load_1m_before']:.2f} -> {report['load_1m_after']:.2f}; {args.runs} runs/cell\n")
    print("| kernel | build | kernel_s (median [min,max]) | spread | vs cc-O2 | build_s | peak RSS | file B | __text B |")
    print("|---|---|---|---|---|---|---|---|---|")
    for name, entry in kernels.items():
        o2 = entry["variants"].get("cc-O2", {}).get("kernel_s", {}).get("median")
        for variant, v in entry["variants"].items():
            k = v["kernel_s"]
            ratio = f"{k['median'] / o2:.2f}x" if o2 else "-"
            size = sizes[f"{name}-{variant}"]
            bt = build_times[f"{name}-{variant}"]
            rss_kb = v["rss_bytes"] // 1024
            print(f"| {name} | {variant} | {k['median']:.9f} [{k['min']:.9f}, {k['max']:.9f}] | {k['spread']:.0%} "
                  f"| {ratio} | {bt:.3f}s | {rss_kb} KB | {size['file']} | {size['text']} |")
    print()
    for name, entry in kernels.items():
        history = ", ".join(f"{s:.0%}" for s in entry["attempt_spreads"])
        verdict = "NOISY (spread still > 20%)" if entry["noisy"] else "ok"
        print(f"{name}: result {entry['result']} identical in all builds; worst spread {history}; {verdict}")


if __name__ == "__main__":
    main()
