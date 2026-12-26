import json
import sys
import unittest
from ctypes import c_int64
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import run_bench


def hash_bytes(data):
    h = 14695981039346656037
    for b in data:
        h = c_int64((h ^ b) * 1099511628211).value
    return h


def checksum(values):
    acc = 0
    for value in values:
        acc = c_int64(acc * 31 + value).value
    return str(acc)


def reference_string(count):
    fields = '  info|서울|café "α"|/api/metrics\t'.strip().split('|')
    text = ':'.join(json.dumps(f, ensure_ascii=False)[1:-1] for f in fields)
    return checksum(hash_bytes(f'{i}:{text}'.encode()) for i in range(count))


def reference_json(count):
    doc = {"events": [{"label": "init", "ms": 0}, {"label": "café\nready", "ms": 12.5}],
           "ok": True, "error": None}
    data = json.dumps(doc, ensure_ascii=False, separators=(',', ':')).encode()
    label = json.loads(data)["events"][1]["label"].encode()
    return checksum([hash_bytes(data) + hash_bytes(label)] * count)


def reference_sort(count, seed):
    xs = []
    for _ in range(count):
        seed = c_int64(seed * 6364136223846793005 + 1442695040888963407).value
        xs.append(((seed >> 32) & 65535) - 32768)
    xs.sort()
    return checksum(x for pair in zip(xs, reversed(xs)) for x in pair)


def reference_network(count):
    payloads = (b'0123456789abcdef' * 2, b'abcdefghijklmnop0123456789abcdefabcdefghijklmnop')
    frames = [hash_bytes(bytes([len(data)]) + data) for data in payloads]
    return checksum(frames[i % 2] for i in range(count))


class WorkloadTests(unittest.TestCase):
    def test_signed_array_count(self):
        length, state, passes = run_bench.INPUTS["array_count"]
        histogram = [0] * 65536
        for _ in range(length):
            state = (state * 1664525 + 1013904223) % (1 << 32)
            histogram[state >> 16] += 1
        total = sum(sum(histogram[16385 + 257 * step:]) for step in range(passes))
        self.assertEqual(str(total), run_bench.EXPECTED["array_count"])

    def test_reference_checksums(self):
        references = {"string": reference_string, "json": reference_json,
                      "sort": reference_sort, "network": reference_network}
        self.assertEqual(set(run_bench.WORKLOADS), set(references))
        for name, reference in references.items():
            with self.subTest(name=name):
                self.assertEqual(reference(*run_bench.WORKLOADS[name]), run_bench.EXPECTED[name])


if __name__ == "__main__":
    unittest.main()
