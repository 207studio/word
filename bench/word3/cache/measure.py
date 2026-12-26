import json
import os
import sys
import time


def measure(argv):
    start = time.perf_counter_ns()
    pid = os.posix_spawn(argv[0], argv, os.environ)
    _, status, resources = os.wait4(pid, 0)
    wall = time.perf_counter_ns() - start
    peak = resources.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    print(json.dumps(dict(wall_ns=wall, peak_rss_bytes=peak)), file=sys.stderr)
    return os.waitstatus_to_exitcode(status)


if __name__ == "__main__":
    sys.exit(measure(sys.argv[1:]))
