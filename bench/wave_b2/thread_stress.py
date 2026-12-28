import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
HOST = "127.0.0.1"
HEADER = b"HTTP/1.1 200 OK\r\nContent-Length: 8\r\nConnection: close\r\n\r\n"


def sample(pid):
    if sys.platform == "darwin":
        rows = subprocess.check_output(["ps", "-M", "-p", str(pid)]).splitlines()
        rss = subprocess.check_output(["ps", "-o", "rss=", "-p", str(pid)])
        return len(rows) - 1, int(rss)
    status = Path(f"/proc/{pid}/status").read_text().splitlines()
    fields = dict(row.split(":", 1) for row in status)
    return int(fields["Threads"]), int(fields["VmRSS"].split()[0])


def request(port, index):
    token = f"{index:08x}".encode("ascii")
    deadline = time.monotonic() + 5
    while True:
        try:
            conn = socket.create_connection((HOST, port), timeout=10)
            break
        except ConnectionRefusedError:
            if index or time.monotonic() > deadline:
                raise
            time.sleep(0.01)
    with conn:
        conn.sendall(b"GET /" + token + b" HTTP/1.1\r\nHost: localhost\r\n\r\n")
        with conn.makefile("rb") as source:
            response = source.read(len(HEADER) + 9)
    if response != HEADER + token:
        raise RuntimeError(f"request {index} received {response!r}")


def stress(server, count):
    with socket.socket() as reservation:
        reservation.bind((HOST, 0))
        port = reservation.getsockname()[1]
    proc = subprocess.Popen([server, str(port), str(count)])
    try:
        request(port, 0)
        samples = [sample(proc.pid)]
        with ThreadPoolExecutor(max_workers=16) as clients:
            for start in range(1, count, 128):
                end = min(start + 128, count)
                pending = [clients.submit(request, port, i) for i in range(start, end)]
                if end < count:
                    samples.append(sample(proc.pid))
                for future in pending:
                    future.result()
        if proc.wait(timeout=10):
            raise RuntimeError(f"server exited with {proc.returncode}")
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
    threads, rss = zip(*samples)
    growth = max(rss) - rss[0]
    print(f"responses={count} samples={len(samples)} threads={min(threads)}..{max(threads)} "
          f"peak_rss_kib={max(rss)} growth_kib={growth}")
    if set(threads) != {5} or max(rss) > 65536 or growth > 8192:
        raise RuntimeError("expected four workers, one listener, RSS <= 64 MiB and growth <= 8 MiB")


def main():
    parser = argparse.ArgumentParser(description="Exercise a fixed-size WORD HTTP worker pool on macOS or Linux.")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--wordc", type=Path)
    source.add_argument("--server", type=Path)
    parser.add_argument("--requests", type=int, default=4096)
    args = parser.parse_args()
    if not 2 <= args.requests <= 2**32:
        parser.error("request count must be between 2 and 2**32")
    if args.server:
        stress(args.server.resolve(), args.requests)
        return
    with tempfile.TemporaryDirectory() as directory:
        server = Path(directory) / "server"
        subprocess.run([args.wordc.resolve(), "build", ROOT / "examples/http_worker_pool.word",
                        f"--std={ROOT / 'std/word-std'}", "--release", "-o", server], check=True)
        stress(server, args.requests)


if __name__ == "__main__":
    main()
