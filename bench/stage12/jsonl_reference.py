import json
import sys


def signed(n):
    return (n + 2**63) % 2**64 - 2**63


def summarize(stream):
    ok = err = total = largest = malformed = truncated = oversized = 0
    totals = {}
    for line in stream:
        ended = line.endswith(b"\n")
        if len(line) - ended > 16384:
            oversized += 1
            continue
        try:
            row = json.loads(line)
        except (ValueError, UnicodeError, RecursionError):
            if ended:
                malformed += 1
            else:
                truncated += 1
            continue
        try:
            key, ms, flag = row["svc"], row["ms"], row["ok"]
        except (KeyError, TypeError):
            malformed += 1
            continue
        if (type(key) is not str or type(ms) is not int or not 0 <= ms < 2**63
                or type(flag) is not int or flag not in (0, 1)):
            malformed += 1
            continue
        totals[key] = totals.get(key, 0) + ms
        if flag:
            ok += 1
        else:
            err += 1
        total += ms
        if ms > largest:
            largest = ms
    ordered = sorted(totals, key=lambda k: (-signed(totals[k]), k))
    top = [dict(svc=k, sum_ms=signed(totals[k])) for k in ordered[:10]]
    return dict(rows=ok + err, ok=ok, err=err, sum_ms=signed(total), max_ms=largest,
                malformed=malformed, truncated=truncated, oversized=oversized,
                services=len(totals), top=top)


def encode(summary):
    return (json.dumps(summary, separators=(",", ":"), ensure_ascii=False) + "\n").encode()


if __name__ == "__main__":
    sys.stdout.buffer.write(encode(summarize(sys.stdin.buffer)))
