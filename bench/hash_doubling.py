import argparse
from pathlib import Path
from statistics import median
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SIZES = (10000, 20000, 40000, 80000)
TRIALS = 5
PROGRAM = """use std_core::*;
use std_collections::*;

fn measure(n: i64{1..=80000}) -> i64 eff { io, mem, clock } {
    let m: HashMap<i64, i64> = map_new();
    let start = clock.now_ns();
    for i in 0..n {
        if m.insert(i, i + 1) != Option::None { ret 1; }
    }
    let middle = clock.now_ns();
    let sum = 0;
    for i in 0..n {
        let value = option_unwrap_or(m.get(i), 0);
        if value != i + 1 { ret 2; }
        sum = wrapping_add(sum, value);
    }
    let end = clock.now_ns();
    if m.len() != n { ret 3; }
    io.println(n);
    io.println(sum);
    io.println(wrapping_sub(middle, start));
    io.println(wrapping_sub(end, middle));
    ret 0;
}

fn main() -> i64 eff { io, mem, clock } {
%s
    ret 0;
}
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--wordc", default="wordc")
    parser.add_argument("--std", type=Path, default=ROOT / "std/word-std")
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    calls = "\n".join(f"    if measure({n}) != 0 {{ ret 1; }}" for n in SIZES)
    samples = {n: ([], []) for n in SIZES}
    with tempfile.TemporaryDirectory(dir=args.scratch) as directory:
        source = Path(directory) / "doubling.word"
        binary = source.with_suffix("")
        source.write_text(PROGRAM % calls)
        subprocess.run([args.wordc, "build", str(source), "--no-cache", "--release",
                        f"--std={args.std}", "-o", str(binary)], check=True)
        for trial in range(TRIALS + 1):
            output = subprocess.check_output([binary], text=True, timeout=60)
            rows = list(map(int, output.split()))
            if len(rows) != 4 * len(SIZES):
                raise ValueError(output)
            for index, size in enumerate(SIZES):
                n, total, insert, get = rows[4 * index:4 * index + 4]
                if n != size or total != n * (n + 1) // 2 or min(insert, get) <= 0:
                    raise ValueError(output)
                if trial:
                    samples[n][0].append(insert)
                    samples[n][1].append(get)
    failed = []
    for column, operation in enumerate(("insert", "get")):
        previous = None
        ratios = []
        for n, data in samples.items():
            values = data[column]
            elapsed = median(values)
            if previous:
                ratios.append(elapsed / previous)
            print(operation, n, f"{elapsed} ns [{min(values)}, {max(values)}]",
                  f"{ratios[-1]:.2f}x" if ratios else "")
            previous = elapsed
        if median(ratios) >= 3 or previous >= 27 * median(samples[SIZES[0]][column]):
            failed.append(operation)
    if failed:
        raise SystemExit("Superlinear doubling trend in " + ", ".join(failed))


if __name__ == "__main__":
    main()
