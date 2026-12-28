import json
import sys
import time


def read(stream):
    rows = ids = total = 0
    loads = json.loads
    start = time.perf_counter_ns()
    for line in stream:
        record = loads(line)
        key, ms = record["id"], record["ms"]
        if key < 0 or ms < 0:
            raise ValueError(record)
        ids += key
        total += key * ms
        rows += 1
    return rows, ids, total, time.perf_counter_ns() - start


if __name__ == "__main__":
    print(*read(sys.stdin), sep="\n")
