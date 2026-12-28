import math
import operator
from pathlib import Path
import random
import subprocess
import sys
import time


def generated(rng, depth):
    if depth == 0:
        n = rng.randrange(1, 6)
        return str(n), n
    if rng.randrange(3):
        op, apply = rng.choice([("+", operator.add), ("-", operator.sub), ("*", operator.mul)])
        left, a = generated(rng, depth - 1)
        right, b = generated(rng, depth - 1)
        return f"({left} {op} {right})", apply(a, b)
    name, combine = rng.choice([("min", min), ("max", max), ("sum", sum), ("prod", math.prod)])
    items = [generated(rng, depth - 1) for _ in range(2)]
    args = ", ".join(text for text, _ in items)
    return f"{name}({args})", combine(n for _, n in items)


def valid():
    yield "001 + 2 * 3 - 8/4/2", "((1 + (2 * 3)) - ((8 / 4) / 2))", 6
    yield "1-2-3", "((1 - 2) - 3)", -4
    yield " -(2 + 5)/3", "(-(2 + 5) / 3)", -2
    yield "2 * --5", "(2 * --5)", 10
    yield "let _a2=3;\nlet _a2=_a2+4; _a2*6", "let _a2 = 3; let _a2 = (_a2 + 4); (_a2 * 6)", 42
    yield "let x=7;max(-3,min(x,8),sum(2,prod(4,10)))", "let x = 7; max(-3, min(x, 8), sum(2, prod(4, 10)))", 42
    yield "-9223372036854775807-1", "(-9223372036854775807 - 1)", -(2**63)
    yield " " * 16383 + "1", "1", 1
    yield "(" * 63 + "42" + ")" * 63, "42", 42
    yield "-" * 63 + "7", "-" * 63 + "7", -7
    yield "+".join(["1"] * 64), "(" * 63 + "1" + " + 1)" * 63, 64
    right = "(1 + " * 63 + "1" + ")" * 63
    yield right, right, 64
    yield "sum(" + "1," * 1023 + "1)", "sum(" + "1, " * 1023 + "1)", 1024
    program = "".join(f"let x{i} = {i}; " for i in range(512)) + "sum(x0, x255, x511)"
    yield program, program, 766
    rng = random.Random(12)
    for _ in range(64):
        text, value = generated(rng, 4)
        yield text.replace(" ", ""), text, value


def invalid():
    yield "", 0, "expected expression"
    yield "1+*", 2, "expected expression"
    yield "1 2", 2, "trailing token"
    yield "2 + é", 4, "invalid character"
    yield "1\x00", 1, "invalid character"
    yield "let 2=0;2", 4, "expected name"
    yield "let a 3;a", 6, "expected '='"
    yield "let x=3 x", 8, "expected ';'"
    yield "(1+2", 4, "expected ')'"
    yield "min(1,)", 6, "expected expression"
    yield "max()", 0, "expected argument"
    yield "missing(2)", 0, "unknown function"
    yield "let x=x;x", 6, "unknown variable"
    yield "sum(2, 1/(4-4))", 8, "division by zero"
    yield "9223372036854775808", 0, "integer overflow"
    yield "9223372036854775807+1", 19, "integer overflow"
    yield "3037000500*3037000500", 10, "integer overflow"
    yield "(-9223372036854775807-1)/-1", 24, "integer overflow"
    yield "prod(9223372036854775807,2)", 0, "integer overflow"
    yield "(" * 8000 + "1" + ")" * 8000, 64, "depth limit"
    yield "-" * 8000 + "1", 64, "depth limit"
    yield "min(" * 2000 + "1" + ")" * 2000, 256, "depth limit"
    yield "1+" * 8000 + "1", 127, "depth limit"
    yield "1+(" * 64 + "1" + ")" * 64, 192, "depth limit"
    yield "sum(" + "1," * 1024 + "1)", 2051, "argument limit"
    yield "let x=1;" * 513 + "x", 4096, "binding limit"
    yield "1" + " " * 16384, 16384, "input limit"


def check(command, source, status, expected):
    leak = "--leak-check" in command
    run = subprocess.run(command, input=source.encode(), capture_output=True, timeout=240 if leak else 10)
    stderr = b"live_heap_blocks=0\n" if leak else b""
    if (run.returncode, run.stdout, run.stderr) != (status, (expected + "\n").encode(), stderr):
        raise AssertionError(
            f"input {source[:120]!r} ({len(source)} chars), expected {status} {expected[:160]!r}, "
            f"got {run.returncode} {run.stdout[:160]!r} {run.stderr[:160]!r}"
        )


def main():
    if len(sys.argv) < 2:
        raise SystemExit("usage: python3 ast_stress.py BINARY [ARGS ...]")
    command = [Path(sys.argv[1]).resolve(), *sys.argv[2:]]
    start = time.monotonic()
    successes = failures = replays = 0
    for source, pretty, value in valid():
        check(command, source, 0, f"{pretty} => {value}")
        successes += 1
        if source != pretty:
            check(command, pretty, 0, f"{pretty} => {value}")
            replays += 1
    for source, offset, reason in invalid():
        check(command, source, 1, f"error at byte {offset}: {reason}")
        failures += 1
    elapsed = time.monotonic() - start
    leak = " live_heap_blocks=0" if "--leak-check" in command else ""
    print(f"passed {successes} valid, {replays} replays and {failures} invalid inputs in {elapsed:.3f}s{leak}")


if __name__ == "__main__":
    main()
