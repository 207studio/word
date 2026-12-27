import sys

if sys.argv[1] == "jsonl":
    import collections
    import json
    rows = collections.defaultdict(lambda: [0, 0])
    bad = 0
    for line in sys.stdin.buffer:
        try:
            d = json.loads(line)
        except ValueError:
            bad += 1
            continue
        row = rows[d["path"]]
        row[0] += 1
        row[1] += d["ms"]
    for key in sorted(rows, key=lambda k: -rows[k][0])[:5]:
        print(*rows[key], key)
    print("bad", bad)
elif sys.argv[1] == "echo":
    for line in sys.stdin.buffer:
        sys.stdout.buffer.write(line)
elif sys.argv[1] == "print":
    for i in range(300000):
        print(i)
elif sys.argv[1] == "print1m":
    for i in range(8192):
        print("x" * 127)
else:
    read = sys.stdin.buffer.readline if sys.argv[1] == "line" else sys.stdin.buffer.read
    print(sum(map(len, iter(lambda: read(4096), b""))))
