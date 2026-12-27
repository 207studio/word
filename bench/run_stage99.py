import argparse
import csv
import hashlib
import os
import platform
import re
import statistics
import subprocess
import time
from pathlib import Path

import run_bench as common

CASES = ("matmul400", "matvecfn", "sort3m", "sort_by3m", *common.KERNELS)
EXPECTED = {**common.EXPECTED, "sort3m": "2201076134850825328", "sort_by3m": "2201076134850825328"}
PEERS = ("cc-O2", "blood-release")
COMPACT = "cc-compact-O2"


def matrix_control(name, code, varied):
    factor = "((i * 7 + 2) & 15)" if name == "matmul400" else "(i & 15)"
    expected = f"(3000 * {factor}) as f64"
    inputs = ""
    if varied:
        inputs = """
        a.set(i, (i / 400 + i % 400) as f64);
        b.set(i, (i / 400 + 2 * (i % 400)) as f64);"""
        expected = (
            "((i / 400) as f64) * (79800.0 + 800.0 * ((i % 400) as f64))"
            " + 21253400.0 + 159600.0 * ((i % 400) as f64)"
        )
    reset = f"""for i in 0..160000 inv a.len == 160000 && b.len == 160000 && c.len == 160000 {{{inputs}
        c.set(i, -1.0);
    }}
    """
    check = f"""
    for i in 0..160000 {{
        if c.get(i) != {expected} {{ ret 1; }}
    }}"""
    markers = [("let t = clock.now_ns();", "io.println(c.get(777));")] if name == "matmul400" else [
        ("let t = clock.now_ns();", "mul(a, b, c);"),
        ("let t2 = clock.now_ns();", "mulat(a, b, c);"),
    ]
    for start, end in markers:
        if code.count(start) != 1 or code.count(end) != 1 or code.index(start) >= code.index(end):
            raise ValueError(f"unexpected matrix operation {name}: {start} ... {end}")
        code = code.replace(start, reset + start).replace(end, end + check)
    return code


def build(args):
    root = args.out.resolve()
    root.mkdir(parents=True, exist_ok=True)
    compiler = args.wordc.resolve()
    std = args.std.resolve()
    flags = ["--target=macos-arm64", "--release", "--no-cache", "--jobs=2", f"--std={std}"]

    def compile_case(source, name):
        result = common.capture([compiler, "build", source, *flags, "-o", root / name])
        print(result.strip(), flush=True)

    for name in CASES:
        if name in common.KERNELS:
            source = common.word_source(name)
        elif name == "sort_by3m":
            code = (common.BENCH / "stage99/sort3m.word").read_text()
            if code.count("xs.sort();") != 1:
                raise ValueError("missing sort call")
            source = root / f"{name}.word"
            source.write_text(code.replace("xs.sort();", "xs.sort_by(|a, b| cmp_i64(a, b));"))
        else:
            source = common.BENCH / "stage99" / f"{name}.word"
        compile_case(source, name)
        if name in ("matmul400", "matvecfn"):
            for label, varied in (("check", False), ("varied", True)):
                stem = f"{name}-{label}"
                control = root / f"{stem}.word"
                control.write_text(matrix_control(name, source.read_text(), varied))
                compile_case(control, stem)
                common.capture([root / stem])
    if args.peers:
        blood = common.find_blood(None)
        if not blood:
            raise SystemExit("Blood is required for peer measurements")
        print(common.capture([*blood, "--version"]).strip(), flush=True)
        print(common.capture(["cc", "--version"]).strip(), flush=True)
        common.build(compiler, blood, PEERS, root)
        common.build(compiler, blood, [COMPACT], root, kernels=["collections"])


def results_for(path, name, output, wall):
    if name == "matvecfn":
        first, borrowed, second, sliced = output.splitlines()
        if borrowed != "27000.0" or sliced != "27000.0":
            raise ValueError(f"{path} cell 777 = {borrowed}, {sliced}")
        results = [("borrowed", borrowed, int(first) * 1000), ("slice", sliced, int(second) * 1000)]
    elif name == "matmul400":
        first, second = output.splitlines()
        if second != "3000.0":
            raise ValueError(f"{path} cell 777 = {second}")
        results = [(name, second, int(first) * 1000)]
    else:
        first, second = output.splitlines()
        if first != EXPECTED[name]:
            raise ValueError(f"{path} checksum = {first}")
        results = [(name, first, int(second))]
    if any(ns <= 0 or ns > wall for _, _, ns in results):
        raise ValueError(f"{path} invalid timing {output!r}")
    return results


def write_csv(path, header, rows):
    tmp = path.with_suffix(".tmp")
    with tmp.open("w", newline="") as data:
        writer = csv.writer(data, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)
    tmp.replace(path)


def order_for(cells, trial):
    offset = (trial * 7) % len(cells)
    order = cells[offset:] + cells[:offset]
    return list(reversed(order)) if trial % 2 else order


def sample(args):
    if args.runs < 1:
        raise SystemExit("--runs must be positive")
    rows = []
    values = {}
    cells = []
    for name in CASES:
        cells.extend([(name, "before", args.before / name), (name, "after", args.after / name)])
        if name in common.KERNELS:
            peers = (*PEERS, COMPACT) if name == "collections" else PEERS
            cells.extend((name, tag, args.peers / f"{name}-{tag}") for tag in peers)
    print(platform.platform(), platform.machine(), "load", os.getloadavg(), flush=True)
    for trial in range(args.runs + 1):
        for position, (name, variant, path) in enumerate(order_for(cells, trial)):
            path = path.resolve()
            start = time.perf_counter_ns()
            output = common.capture([path], timeout=300)
            wall = time.perf_counter_ns() - start
            for case, checksum, ns in results_for(path, name, output, wall):
                rows.append((trial, position, case, variant, checksum, ns, wall))
                if trial:
                    values.setdefault((case, variant), []).append(ns / 1e6)
        print("warmup" if not trial else f"round {trial}", os.getloadavg(), flush=True)
    write_csv(args.csv, ("round", "position", "case", "variant", "checksum", "kernel_ns", "process_ns"), rows)
    for (case, variant), data in sorted(values.items()):
        print(f"{case:14} {variant:14} {statistics.median(data):12.6f} [{min(data):.6f}, {max(data):.6f}]")


def counters(args):
    if args.runs < 1:
        raise SystemExit("--runs must be positive")
    cells = []
    for name in CASES:
        for variant in ("before", "after"):
            path = (getattr(args, variant) / name).resolve()
            cells.append((name, variant, path, common.text_bytes(path), hashlib.sha256(path.read_bytes()).hexdigest()))
    rows = []
    for trial in range(args.runs + 1):
        for position, (name, variant, path, size, digest) in enumerate(order_for(cells, trial)):
            start = time.perf_counter_ns()
            p = subprocess.run(["/usr/bin/time", "-l", path], capture_output=True, text=True, check=True, timeout=300)
            results_for(path, name, p.stdout, time.perf_counter_ns() - start)
            count = re.search(r"(\d+)\s+instructions retired", p.stderr)
            if not count or int(count[1]) == 0:
                raise ValueError(f"{path} missing instruction count")
            if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                raise ValueError(f"{path} changed during counter measurements")
            rows.append((trial, position, name, variant, count[1], size, digest))
    write_csv(args.csv, ("round", "position", "case", "variant", "instructions", "text_bytes", "sha256"), rows)


def main():
    cli = argparse.ArgumentParser()
    sub = cli.add_subparsers(required=True)
    compile_cmd = sub.add_parser("build")
    compile_cmd.add_argument("--wordc", required=True, type=Path)
    compile_cmd.add_argument("--std", default=common.ROOT / "std/word-std", type=Path)
    compile_cmd.add_argument("--out", required=True, type=Path)
    compile_cmd.add_argument("--peers", action="store_true")
    compile_cmd.set_defaults(run=build)
    for name, command, runs in [("sample", sample, 15), ("counters", counters, 5)]:
        measure = sub.add_parser(name)
        for tag in ("before", "after", "csv"):
            measure.add_argument(f"--{tag}", type=Path, required=True)
        if command is sample:
            measure.add_argument("--peers", type=Path, required=True)
        measure.add_argument("--runs", type=int, default=runs)
        measure.set_defaults(run=command)
    args = cli.parse_args()
    args.run(args)


if __name__ == "__main__":
    main()
