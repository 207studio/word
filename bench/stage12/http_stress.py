import argparse
import asyncio
import concurrent.futures
import json
import select
import socket
import statistics
import struct
import subprocess
import sys
import time
from pathlib import Path

HOST = "127.0.0.1"
HEADER_LIMIT = 8192
BODY_LIMIT = 65536
RSS_LIMIT_KIB = 64 * 1024
GROWTH_LIMIT_KIB = 8192
THREAD_LIMIT = 9
BURST = 512
GET = b"GET /health HTTP/1.1\r\nHost: localhost\r\n"
HEALTH = GET + b"\r\n"
STATS = b"GET /stats HTTP/1.1\r\nHost: localhost\r\n\r\n"
POST = b"POST /echo HTTP/1.1\r\nhOsT: localhost\r\n"
LENGTH = b"cOnTeNt-LeNgTh:\t"
BINARY = bytes(range(256))
REASONS = {200: b"OK", 400: b"Bad Request", 404: b"Not Found"}


def echo(body):
    return POST + LENGTH + str(len(body)).encode() + b" \t\r\n\r\n" + body


def padded(size):
    prefix = GET + b"X-Fill: "
    return prefix + b"x" * (size - len(prefix) - 4) + b"\r\n\r\n"


INVALID = [
    b"GET /health HTTP/1.1\nHost: x\n\n",
    b"GET /health HTTP/1.1\r\n\r\n",
    b"GET /health HTTP/1.1\r\nHost: \t\r\n\r\n",
    b"GET  /health HTTP/1.1\r\nHost: x\r\n\r\n",
    b"GET /health HTTP/1.0\r\nHost: x\r\n\r\n",
    b"GET /health HTTP/1.1\rX: y\r\nHost: x\r\n\r\n",
    GET + b"hOsT: second\r\n\r\n",
    GET + b"X-A: a\x00b\r\n\r\n",
    GET + b"X-A: a\r\n folded\r\n\r\n",
    GET + b"X-Test\r\n\r\n",
    GET + b"Bad Name: value\r\n\r\n",
    GET + b" Content-Length: 0\r\n\r\n",
    GET + b"tRaNsFeR-EnCoDiNg: chunked\r\n\r\n0\r\n\r\n",
    POST + b"\r\n",
    POST + b"Content-Length : 0\r\n\r\n",
    POST + b"Content-Length: 0\r\nTransfer-Encoding: identity\r\n\r\n",
    POST + b"Content-Length: 0\r\n" + LENGTH + b"0\r\n\r\n",
    POST + b"Content-Length: 1\r\n" + LENGTH + b"0\r\n\r\nx",
    POST + LENGTH + b"7\r\n\r\nshort",
    POST + b"X-Content-Length: 0\r\n\r\n",
    echo(b"x" * (BODY_LIMIT + 1)),
    padded(HEADER_LIMIT + 1),
    GET + b"X: " + b"a" * HEADER_LIMIT,
    *[
        POST + LENGTH + value + b"\r\n\r\n"
        for value in (b"", b"+0", b"-0", b"0x", b"0, 0", b"1 2", b"65537", b"9" * 24)
    ],
]

FULL = BINARY * (BODY_LIMIT // len(BINARY))
VALID = [
    (HEALTH.replace(b"/health", b"/health?x"), 404, b""),
    (HEALTH.replace(b"/health", b"/stats/"), 404, b""),
    (POST.replace(b"/echo", b"/echoes") + LENGTH + b"0\r\n\r\n", 404, b""),
    (HEALTH.replace(b"/health", b"/echo"), 404, b""),
    (padded(HEADER_LIMIT), 200, b"OK"),
    (echo(b""), 200, b""),
    (echo(BINARY), 200, BINARY),
    (echo(FULL), 200, FULL),
]


def connect(port):
    return socket.create_connection((HOST, port), timeout=6)


def response(status, body):
    return (
        b"HTTP/1.1 %d %s\r\nConnection: close\r\nContent-Length: %d\r\n\r\n"
        % (status, REASONS[status], len(body))
    ) + body


def check_response(client, status, body=b""):
    expected = response(status, body)
    received = bytearray()
    while chunk := client.recv(65536):
        received.extend(chunk)
        if len(received) > len(expected):
            raise AssertionError(f"extra response bytes for {status}")
    if received != expected:
        raise AssertionError(
            f"expected {len(expected)} bytes {expected[:100]!r}, "
            f"got {len(received)} bytes {received[:100]!r}"
        )


def exchange(port, request, status, body=b"", bytewise=False, half_close=False):
    with connect(port) as client:
        if bytewise:
            client.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            for byte in request:
                client.sendall(bytes([byte]))
                time.sleep(0.0001)
        else:
            client.sendall(request)
        if half_close:
            client.shutdown(socket.SHUT_WR)
        check_response(client, status, body)


def sample(pid):
    if sys.platform == "darwin":
        rss = subprocess.check_output(["ps", "-p", str(pid), "-o", "rss="])
        rows = subprocess.check_output(["ps", "-M", "-p", str(pid)])
        return int(rss), len(rows.splitlines()) - 1
    lines = Path(f"/proc/{pid}/status").read_text().splitlines()
    fields = dict(line.split(":", 1) for line in lines)
    return int(fields["VmRSS"].split()[0]), int(fields["Threads"])


def exercise(port, index):
    kind = index % 10
    if kind == 0:
        exchange(port, HEALTH, 200, b"OK")
    elif kind == 1:
        exchange(port, HEALTH.replace(b"/health", b"/healthz"), 404)
    elif kind == 2:
        exchange(port, INVALID[(index // 10) % len(INVALID)], 400, half_close=True)
        return 0
    elif kind == 3:
        with connect(port) as client:
            client.sendall(POST + LENGTH + b"100\r\n\r\nab")
            client.setsockopt(
                socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)
            )
        return 0
    else:
        payload = struct.pack(">Q", index) + BINARY * (index % 17)
        if kind == 4:
            payload = payload[:15] + b"\xff\r\n\r\n"
        exchange(port, echo(payload), 200, payload, bytewise=kind == 4)
    return 1


def check_protocol(port):
    for index, request in enumerate(INVALID):
        try:
            exchange(port, request, 400, half_close=True)
        except Exception as error:
            raise AssertionError(f"malformed case {index}: {error}") from error
    with connect(port) as paused:
        paused.sendall(POST + LENGTH + b"2\r\n\r\na")
        exchange(port, HEALTH, 200, b"OK")
        paused.sendall(b"b")
        check_response(paused, 200, b"ab")
    with connect(port) as idle:
        idle.sendall(GET)
        check_response(idle, 400)
    with connect(port) as slow:
        slow.sendall(GET + b"X-Partial: ")
        deadline = time.monotonic() + 4
        while not select.select([slow], [], [], 0.1)[0]:
            if time.monotonic() >= deadline:
                raise AssertionError("request deadline exceeded")
            slow.sendall(b"a")
        check_response(slow, 400)
    for request, status, body in VALID:
        exchange(port, request, status, body, bytewise=body == BINARY)
    return len(VALID) + 2


async def burst(port, observe):
    opening = asyncio.Semaphore(8)
    ready = asyncio.Barrier(BURST + 1)

    async def client(index):
        body = struct.pack(">Q", index) + BINARY
        async with opening:
            reader, writer = await asyncio.open_connection(HOST, port)
        try:
            writer.write(echo(body)[:-1])
            await writer.drain()
            await ready.wait()
            writer.write(body[-1:])
            await writer.drain()
            if await reader.read() != response(200, body):
                raise AssertionError(f"echo mismatch for client {index}")
        finally:
            writer.close()
            await writer.wait_closed()

    async with asyncio.timeout(30), asyncio.TaskGroup() as group:
        tasks = [group.create_task(client(i)) for i in range(BURST)]
        while ready.n_waiting < BURST:
            await asyncio.sleep(0.001)
        concurrent = ready.n_waiting
        observe()
        await ready.wait()
        while tasks:
            _, tasks = await asyncio.wait(tasks, timeout=0.05)
            observe()
    return concurrent


def run(server, batches, requests, clients):
    with socket.socket() as reservation:
        reservation.bind((HOST, 0))
        port = reservation.getsockname()[1]
    protocol_connections = len(INVALID) + len(VALID) + 4
    connections = 2 + protocol_connections + batches * (requests + 1) + BURST + 1
    samples = []
    durations = []
    counts = []

    def observe():
        rss, threads = sample(process.pid)
        if not 0 < rss <= RSS_LIMIT_KIB or threads != THREAD_LIMIT:
            raise AssertionError(f"resource bounds exceeded: {rss=} KiB, {threads=}")
        if samples and rss - samples[0][0] > GROWTH_LIMIT_KIB:
            raise AssertionError(f"RSS grew from {samples[0][0]} to {rss} KiB")
        samples.append((rss, threads))

    command = [server, str(port), str(connections)]
    with subprocess.Popen(command, stdout=subprocess.DEVNULL) as process:
        try:
            deadline = time.monotonic() + 10
            while True:
                try:
                    exchange(port, STATS, 200, b"0")
                    break
                except ConnectionRefusedError:
                    if process.poll() is not None or time.monotonic() >= deadline:
                        raise
                    time.sleep(0.01)
            observe()
            count = check_protocol(port)
            exchange(port, STATS, 200, str(count).encode())
            with concurrent.futures.ThreadPoolExecutor(max_workers=clients) as executor:
                for batch in range(batches):
                    start = time.monotonic()
                    pending = {
                        executor.submit(exercise, port, i + batch * requests)
                        for i in range(requests)
                    }
                    while pending:
                        observe()
                        done, pending = concurrent.futures.wait(pending, timeout=0.05)
                        count += sum(future.result() for future in done)
                    durations.append(time.monotonic() - start)
                    exchange(port, STATS, 200, str(count).encode())
                    counts.append(count)
            concurrent_requests = asyncio.run(burst(port, observe))
            count += BURST
            exchange(port, STATS, 200, str(count).encode())
            if process.wait(timeout=10) != 0:
                raise AssertionError(f"server exit {process.returncode}")
        finally:
            if process.poll() is None:
                process.kill()
    peak_rss = max(r for r, _ in samples)
    return {
        "batches": batches,
        "requests_per_batch": requests,
        "clients": clients,
        "concurrent_requests": concurrent_requests,
        "final_stats": count,
        "connections": connections,
        "malformed_cases": len(INVALID),
        "stats": counts,
        "samples": len(samples),
        "peak_rss_kib": peak_rss,
        "rss_growth_kib": peak_rss - samples[0][0],
        "growth_limit_kib": GROWTH_LIMIT_KIB,
        "rss_limit_kib": RSS_LIMIT_KIB,
        "peak_threads": max(t for _, t in samples),
        "thread_limit": THREAD_LIMIT,
        "batch_seconds": durations,
        "median_batch_seconds": statistics.median(durations),
        "failures": 0,
        "exit": process.returncode,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server", type=Path)
    parser.add_argument("--batches", type=int, default=5)
    parser.add_argument("--requests", type=int, default=500)
    parser.add_argument("--clients", type=int, default=12)
    args = parser.parse_args()
    if args.batches < 2 or args.requests < 500 or not 2 <= args.clients <= 32:
        parser.error("require batches >= 2, requests >= 500, 2 <= clients <= 32")
    try:
        result = run(args.server.resolve(), args.batches, args.requests, args.clients)
    except Exception as error:
        print(json.dumps({"failures": 1, "error": str(error)}))
        raise
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
