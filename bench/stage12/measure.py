import hashlib
import statistics
import subprocess
import time


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def samples(values):
    return dict(median=statistics.median(values), minimum=min(values),
                maximum=max(values), samples=values)


def paired(commands, data, expected, trials):
    times = {name: [] for name in commands}
    for trial in range(trials + 1):
        for name, cmd in commands.items():
            with data.open("rb") as stream:
                start = time.perf_counter_ns()
                result = subprocess.run(cmd, stdin=stream, capture_output=True, check=True, timeout=120)
                elapsed = time.perf_counter_ns() - start
            if result.stdout != expected or result.stderr:
                raise AssertionError((name, trial, result.stdout[:1000], result.stderr[:1000], expected[:1000]))
            if trial:
                times[name].append(elapsed / 1e6)
    return {name: samples(values) for name, values in times.items()}
