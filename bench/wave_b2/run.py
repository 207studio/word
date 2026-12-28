import argparse
import csv
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KINDS = ("random", "already_sorted", "reverse_sorted", "nearly_sorted",
         "pipe_organ", "all_equal", "dup_1000")
METHODS = ("sort", "sort_by", "strings")
SIZES = (100_000, 500_000, 3_000_000)
WIDTHS = (50, 256, 512)
ROWS = (10_000, 50_000, 200_000)


def build(tree, compiler, case, folder, label):
    source = HERE / f"{case}.word"
    output = folder / f"{case}-{label}"
    if case == "strings" and label == "B1":
        original = source.read_text()
        if original.count("xs.sort();") != 1:
            raise ValueError("expected a single String sort call")
        source = output.with_suffix(".word")
        source.write_text(original.replace(
            "xs.sort();", "xs.sort_by(|a, b| cmp_bytes(string_as_slice(a), string_as_slice(b)));"))
    cmd = [compiler, "build", source, "--release", "--jobs=2",
           f"--std={tree / 'std/word-std'}", "-o", output]
    guard = Path.home() / "dev/fstack/bin/fstack"
    if tree != ROOT and guard.is_file():
        cmd = [guard, "guard", "run", "--repo", ROOT, "--cwd", tree, "--", *cmd]
    subprocess.run(cmd, cwd=ROOT, check=True, timeout=600)
    print(output.name, sha256(output.read_bytes()).hexdigest(), flush=True)
    return [output]


def timed(cmd, stdin=None):
    start = time.perf_counter_ns()
    result = subprocess.run(cmd, stdin=stdin, capture_output=True, text=True, timeout=300)
    wall = time.perf_counter_ns() - start
    if result.returncode or result.stderr:
        raise RuntimeError((cmd, result.returncode, result.stdout, result.stderr))
    return result.stdout, wall


def trials(commands, repeats):
    for i in range(repeats + 1):
        for name in (commands if i % 2 else reversed(commands)):
            yield i, name, commands[name]


@lru_cache(None)
def digest(n, kind):
    value = 0
    for i in range(n):
        if kind == 4:
            item = i // 2
        elif kind == 5:
            item = 11
        elif kind == 6:
            item = i // (n // 1000)
        elif kind == 7:
            item = 10_000_000 + i
        else:
            item = i
        value = (value * 31 + item) & ((1 << 64) - 1)
    return value - (1 << 64) if value >= (1 << 63) else value


def sorts(commands, case, repeats):
    variants = [(0, 2)] if case == "strings" else [(k, m) for k in range(7) for m in range(2)]
    expected = {(n, k, m): digest(n, 7 if m == 2 else k if k >= 4 else 0)
                for n in SIZES for k, m in variants}
    for trial, label, cmd in trials(commands, repeats):
        out, process = timed(cmd)
        seen = {}
        for line in out.splitlines():
            n, k, m, check, elapsed, total = map(int, line.split())
            key = n, k, m
            if key in seen or check != expected[key] or not 0 < elapsed <= total:
                raise ValueError((case, trial, label, line))
            seen[key] = check
            if trial:
                kind = "permuted" if m == 2 else KINDS[k]
                yield (METHODS[m], kind, n, label, trial, check, elapsed, total, process)
        if seen != expected:
            raise ValueError((label, "missing sort results", expected.keys() - seen.keys()))
        print(case, trial, label, f"{process / 1e9:.3f}s", flush=True)


def records(path, width, count):
    ids = total = 0
    with path.open("wb") as f:
        for i in range(count):
            key = 100_000 + i
            ms = 1000 + (i * 104729) % 9000
            ok = "true" if i % 3 else "false"
            start = f'{{"id":{key},"ms":{ms},"ok":{ok},"path":"/'.encode()
            f.write(start + bytes([97 + i % 26]) * (width - len(start) - 3) + b'"}\n')
            ids += key
            total += key * ms
    if path.stat().st_size != width * count:
        raise ValueError((width, count, "invalid record width"))
    return count, ids, total


def jsonl(commands, folder, repeats):
    path = folder / "records.jsonl"
    for width in WIDTHS:
        for count in ROWS:
            expected = records(path, width, count)
            for trial, label, cmd in trials(commands, repeats):
                with path.open("rb") as stdin:
                    out, wall = timed(cmd, stdin)
                rows, ids, total, elapsed = map(int, out.split())
                if (rows, ids, total) != expected or not 0 < elapsed <= wall:
                    raise ValueError((label, width, count, expected, out))
                if trial:
                    yield ("jsonl", width, rows, label, trial, total, elapsed, wall, wall)
            print("jsonl", width, count, expected, flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--b1", type=Path, required=True, help="c288b0c tree containing wordc and std/")
    parser.add_argument("--wordc", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--trials", type=int, default=7)
    parser.add_argument("--suite", choices=("all", "json", "sort", "strings"), default="all")
    args = parser.parse_args()
    if args.trials <= 0:
        parser.error("trials must be positive")
    b1 = args.b1.resolve()
    compilers = {"B1": (b1, b1 / "wordc"), "B2": (ROOT, args.wordc.resolve())}
    print(sys.version)
    for label, (_, compiler) in compilers.items():
        print(label, sha256(compiler.read_bytes()).hexdigest())
    suites = ("json", "sort", "strings") if args.suite == "all" else (args.suite,)
    tmp = args.output.with_suffix(".csv.tmp")
    with tempfile.TemporaryDirectory() as scratch, tmp.open("w", newline="") as f:
        folder = Path(scratch)
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("case", "distribution_or_bytes", "n", "variant", "trial", "checksum",
                         "kernel_ns", "total_ns", "process_ns"))
        for case in suites:
            commands = {label: build(tree, compiler, case, folder, label)
                        for label, (tree, compiler) in compilers.items()}
            if case == "json":
                commands["cursor"] = build(ROOT, args.wordc.resolve(), "cursor", folder, "B2")
                commands["CPython"] = [sys.executable, HERE / "loads.py"]
                samples = jsonl(commands, folder, args.trials)
            else:
                samples = sorts(commands, case, args.trials)
            for row in samples:
                writer.writerow(row)
                f.flush()
    tmp.replace(args.output)


if __name__ == "__main__":
    main()
