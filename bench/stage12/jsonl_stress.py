import argparse
import hashlib
import io
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from jsonl_reference import encode, summarize
from measure import paired, sha256


ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "examples/stage12/jsonl_analytics.word"
REFERENCE = Path(__file__).with_name("jsonl_reference.py")


def generate(path, rows, width, cardinality):
    with path.open("wb") as out:
        for i in range(rows):
            prefix = (b'{"svc":"s%05d","ms":%d,"ok":%d,"pad":"' %
                      (i % cardinality, (i * 997 + 17) % 2000, int(i % 13 != 0)))
            line = prefix + b"x" * (width - len(prefix) - 3) + b'"}\n'
            if len(line) != width:
                raise ValueError((i, width, line))
            out.write(line)


def expected(data):
    return encode(summarize(io.BytesIO(data)))


def check(cmd, data, want, leak=False):
    result = subprocess.run(cmd, input=data, capture_output=True, timeout=240)
    if (result.returncode or result.stdout != want or
            (leak and b"live_heap_blocks=0" not in result.stderr.splitlines()) or
            (not leak and result.stderr)):
        raise AssertionError((cmd, result.returncode, result.stdout[:1000], want[:1000], result.stderr[:2000]))


def edge_cases(binary, wordc):
    good = b'{"svc":"api","ms":19,"ok":1}'
    bad = b'{"svc":"api","ms":'
    escaped = (b'{"svc":"a\\u0070i","ms":4,"ok":0}\n'
               b'{"svc":"\\u0000\\n\\"\\\\\\ud83d\\ude00","ms":23,"ok":1}\r\n')
    boundary = good + b" " * (16384 - len(good))
    nested = good[:-1] + b',"extra":'
    cases = {
        "empty": b"",
        "valid_eof": good,
        "truncated": good + b"\n" + bad,
        "recovery": bad + b"\n\n[]\n{}\n" + good + b"\n" + bad + b"\n" + good,
        "oversized": boundary + b"\n" + boundary + b" \n" + good + b"\n",
        "oversized_eof": good + b"\n" + b"z" * 200000,
        "drain": b"q" * 1_000_000 + good + b"\n" + good + b"\n",
        "escaped_ties": escaped + good + b'\n{"svc":"","ms":23,"ok":0}\n',
        "schema": b"".join(good.replace(b"19", v) + b"\n"
                            for v in [b"-1", b"1.5", b"null", b'"1"', b"9223372036854775808"])
                  + good.replace(b":1}", b":2}") + b"\n" + good.replace(b'"api"', b"13") + b"\n",
        "wrapping": good.replace(b"19", b"9223372036854775807") + b"\n" + good + b"\n",
        "split_buffer": (good + b"\r\n") * 3000,
        "depth_limit": nested + b"[" * 255 + b"]" * 255 + b"}\n",
        "field_counts": b"".join(good[:-1] + b"".join(b',"k%d":1' % k for k in range(n)) + b"}\n"
                                 for n in (4, 5, 6)),
    }
    for name, data in cases.items():
        try:
            check([binary], data, expected(data))
        except AssertionError as exc:
            raise AssertionError(name) from exc
    invalid = [b'{"svc":"a","ms":1,"ok":1,"ok":0}', good.replace(b"api", b"\xff"),
               good.replace(b"api", b"\\uD800"), nested + b"[" * 256 + b"]" * 256 + b"}"]
    failures = summarize(io.BytesIO(good))
    failures["malformed"] = len(invalid)
    check([binary], b"\n".join([*invalid, good]), encode(failures))
    if wordc:
        data = good + b"\n" + escaped + bad + b"\n" + b"z" * 17000 + b"\n" + good + b"\n" + bad
        check([wordc, "run", APP, "--interp", "--leak-check", "--steps=100000000",
               f"--std={ROOT / 'std/word-std'}"], data, expected(data), leak=True)
    return dict(reference=list(cases), strict_json=len(invalid))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("--wordc", type=Path)
    parser.add_argument("--trials", type=int, default=7)
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("expected positive --trials")
    binary = args.binary.resolve()
    cases = edge_cases(binary, args.wordc)
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        data = Path(tmp) / "records.jsonl"
        for n, width, keys in [(50003, 50, 50003)] + [
                (n, width, 257) for width in (50, 256, 512) for n in (50000, 200000)]:
            generate(data, n, width, keys)
            with data.open("rb") as stream:
                summary = summarize(stream)
            if summary["rows"] != n or summary["services"] != keys:
                raise AssertionError(summary)
            want = encode(summary)
            times = paired({"word": [binary], "python": [sys.executable, REFERENCE]},
                           data, want, args.trials)
            rows.append(dict(rows=n, bytes_per_line=width, services=keys, input_sha256=sha256(data),
                             output_sha256=hashlib.sha256(want).hexdigest(), ms=times))
    print(json.dumps(dict(binary_sha256=sha256(binary), reference_sha256=sha256(REFERENCE),
                          python=sys.version, edge_cases=cases, leak_checked=bool(args.wordc), runs=rows)))


if __name__ == "__main__":
    main()
