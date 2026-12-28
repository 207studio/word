import random
import subprocess
import sys


def cases(count):
    sequential = list(range(count))
    shuffled = sequential.copy()
    random.Random(207).shuffle(shuffled)
    yield "sequential", sequential
    yield "permutation", shuffled
    yield "shifted", [(key - count // 2) << 32 for key in shuffled]
    yield "limits", [0, -(1 << 63), (1 << 63) - 1, -1, 1, (1 << 63) - 2, 1 - (1 << 63)]
    yield "empty", []


def check(command, name, keys):
    data = f"{len(keys)}\n" + "".join(f"{key}\n" for key in keys)
    result = subprocess.run(command, input=data, text=True, capture_output=True, timeout=240)
    if result.returncode:
        raise SystemExit(f"{name} exited {result.returncode}\n{result.stderr}")
    if "--leak-check" in command and "live_heap_blocks=0" not in result.stderr.splitlines():
        raise SystemExit(f"{name} failed leak check\n{result.stderr}")
    if "--leak-check" not in command and result.stderr:
        raise SystemExit(f"{name} unexpected stderr\n{result.stderr}")
    actual = result.stdout.splitlines()
    if len(actual) != len(keys):
        raise SystemExit(f"{name} returned {len(actual)} of {len(keys)} keys")
    for index, key in enumerate(sorted(keys)):
        if actual[index] != str(key):
            raise SystemExit(f"{name}[{index}] expected {key}, got {actual[index]!r}")
    leak = " live_heap_blocks=0" if "--leak-check" in command else ""
    print(f"{name} keys={len(keys)} insert lookup duplicate inorder OK{leak}", flush=True)


def main(command):
    if not command:
        raise SystemExit("usage: python3 btree_stress.py BINARY [ARGS ...]")
    for name, keys in cases(50_000):
        check(command, name, keys)


if __name__ == "__main__":
    main(sys.argv[1:])
