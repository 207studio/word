import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import random
import resource
import select
import shlex
import statistics
import subprocess
import sys
import tempfile
import time
from collections import defaultdict

import run_bench as common


FIXTURES = common.BENCH / "wave_a"
SIZES = (16000, 20000, 40000, 80000)
WIDTHS = (8, 12, 16, 20, 24, 32, 40, 64)
RECORDS = {f"record{width}_{kind}": (width, kind) for width in WIDTHS for kind in ("named", "closure")}
MAPS = {f"map_{kind}_{size}": (size, kind) for size in (16000, 40000, 80000)
        for kind in ("seq", "random", "shift16", "shift32", "shift46")}
IO = ("jsonl", "echo", "print", "line", "read", "line300k", "echo1m", "print1m")
MATRICES = ("ijk", "ikj")
BLOOD = (*common.KERNELS, *MATRICES)
CONTEXTS = {"stencil10": 0, "stencil200": 200}
PROOFS = ("daily", "perm64", "perm65", "perm128")


def mix_result(count):
    value = 7
    for k in range(count):
        value = (value * 6364136223846793005 + k + 2**63) % 2**64 - 2**63
        value ^= value >> 17
    return value


EXPECTED = {
    **{k: [int(common.EXPECTED[k])] for k in common.KERNELS},
    **{f"map{n}": [3 * n * (n - 1) // 2] for n in SIZES},
    **{name: [3 * n * (n - 1) // 2] for name, (n, _) in MAPS.items()},
    **{name: [mix_result(count)] for name, count in CONTEXTS.items()},
    **{name: [width, -5259702990850544392, *([-16722951945196771] if width > 8 else [])]
       for name, (width, _) in RECORDS.items()},
    "specialized": [3 * 80000 * 79999 // 2],
    **{k: [2201076134850825328] for k in ("random", "random_named", "random_closure")},
    **{k: [-5259702990850544392, -16722951945196771] for k in ("record_named", "record_closure")},
    "dup": [-150601062751864320],
    "dup1m": [-3859206389989048832],
    "sorted": [1176801454690149216],
    "reverse": [1176801454690149216],
    "ijk": [160000],
    "ikj": [160000],
}
CASES = (*EXPECTED, *IO, *PROOFS)


def record_source(width, kind):
    code = source(f"record_{kind}")
    lane = 8 if width % 8 == 0 else 4
    ty = f"i{lane * 8}"
    fields = ["key", "val", *(f"tag{i}" for i in range(2, width // lane))][:width // lane]
    layout = ", ".join(f"{name}: {ty}" for name in fields)
    values = ["key", "i", *(f"(i + {i})" for i in range(2, len(fields)))]
    literal = ", ".join(f"{name}: {v} as {ty}" for name, v in zip(fields, values))
    tags = "".join(f"        if item.{field} as i64 != wrapping_add(item.val as i64, {i}) {{ ret 4; }}\n"
                   for i, field in enumerate(fields[2:], 2))
    code = code.replace("key: i64, val: i64", layout)
    code = code.replace("rs.push(Rec { key: x >> 40, val: i });",
                        "let key = x >> 40;\n        rs.push(Rec { " + literal + " });")
    code = code.replace("        if item.key < prev", tags + "        if (item.key as i64) < prev")
    code = code.replace("prev = item.key;", "prev = item.key as i64;")
    code = code.replace("31), item.key);", "31), item.key as i64);")
    if len(fields) == 1:
        code = "\n".join(line for line in code.splitlines() if "pairs" not in line) + "\n"
    else:
        code = code.replace("item.key, item.val", "item.key as i64, item.val as i64")
    return code.replace("io.println(acc);", "io.println(mem.size_of::<Rec>());\n    io.println(acc);")


def map_source(size, kind):
    code = source(f"map{size}")
    if kind == "seq":
        return code
    if kind == "random":
        code = code.replace("let start =", "let key = 999;\n    let start =")
        code = code.replace("let total =", "key = 999;\n    let total =")
        step = "key = wrapping_add(wrapping_mul(key, 6364136223846793005), 1442695040888963407);"
    else:
        step = f"let key = i << {int(kind.removeprefix('shift'))};"
    return (code.replace("let _ = m.insert(i,", step + " let _ = m.insert(key,")
            .replace("match m.get(i)", step + "\n        match m.get(key)"))


def source(name):
    if name in common.KERNELS:
        return common.word_source(name).read_text()
    if name in RECORDS:
        return record_source(*RECORDS[name])
    if name in MAPS:
        return map_source(*MAPS[name])
    if name in CONTEXTS:
        calls = "".join(f"    state = mix(state, {k});\n" for k in range(CONTEXTS[name]))
        return (FIXTURES / "stencil.word").read_text().replace("    let start =", calls + "    let start =")
    if name in ("line300k", "echo1m"):
        return source("echo" if name == "echo1m" else "line")
    if name == "print1m":
        return source("print").replace("300000", "8192").replace("println(i)", 'println("' + "x"*127 + '")')
    if name.startswith("map"):
        return (FIXTURES / "map.word").read_text().replace("16000", name[3:])
    if name == "specialized":
        return source("map80000").replace("m.insert(", "m.insert_i64(").replace("m.get(", "m.get_i64(")
    if name == "dup1m":
        return source("dup").replace("3000000", "1000000")
    if name.startswith("record"):
        code = (FIXTURES / "records.word").read_text()
        call = "rs.sort_by(cmp_rec);"
        closure = "rs.sort_by(|a, b| if a.key < b.key { Ordering::Less } else if a.key > b.key { Ordering::Greater } else { Ordering::Equal });"
        return code.replace(call, closure) if name.endswith("closure") else code
    if name.startswith("random") or name in ("dup", "sorted", "reverse"):
        code = (common.BENCH / "stage99/sort3m.word").read_text()
        inputs = {"dup": "i % 1000", "sorted": "i", "reverse": "2999999 - i"}
        if name in inputs:
            return code.replace("xs.push(x);", f"xs.push({inputs[name]});")
        if name == "random":
            return code
        comparator = "cmp_i64" if name.endswith("named") else "|a, b| if a < b { Ordering::Less } else if a > b { Ordering::Greater } else { Ordering::Equal }"
        return code.replace("xs.sort();", f"xs.sort_by({comparator});")
    if name == "ijk":
        code = (common.BENCH / "stage99/matmul400.word").read_text()
        check = (FIXTURES / "ikj.word").read_text().split("    matmul(a, b, c, n);\n")[1]
        return code.split("    io.println(wrapping_sub")[0] + check
    if name == "read":
        return source("line").replace("io.read_line(", "io.read(")
    if name.startswith("perm"):
        n = int(name[4:])
        lines = ["fn main() -> i64 {"]
        for prefix, values in (("a", range(n)), ("b", reversed(range(n)))):
            previous = "seq_empty()"
            for i, v in enumerate(values):
                lines.append(f"    ghost let {prefix}{i}: Seq<i64> = seq_push({previous}, {v});")
                previous = f"{prefix}{i}"
        lines.extend([f"    assert(perm(a{n-1},b{n-1}));", "    ret 0;", "}"])
        return "\n".join(lines) + "\n"
    return (FIXTURES / f"{name}.word").read_text()


def io_cases():
    randomizer = random.Random(2026)
    counts = defaultdict(lambda: [0, 0])
    data = bytearray()
    for _ in range(300000):
        key = randomizer.randrange(randomizer.randrange(1, 257))
        ms = randomizer.randrange(1000)
        data.extend(('{"path":"/api/%d","ms":%d,"ok":true}\n' % (key, ms)).encode())
        counts[key][0] += 1
        counts[key][1] += ms
    top = sorted(counts, key=lambda k: -counts[k][0])[:6]
    if len({counts[k][0] for k in top}) != 6:
        raise ValueError("ambiguous top five")
    result = "".join(f"{counts[k][0]} {counts[k][1]} /api/{k}\n" for k in top[:5])
    pipe = ((b"x" * 127 + b"\n") * 8192, b"1048576\n")
    data = bytes(data)
    return {"jsonl": (data, (result + "bad 0\n").encode()),
            "echo": (data, data),
            "print": (b"", b"".join(f"{i}\n".encode() for i in range(300000))),
            "line": pipe, "read": pipe, "line300k": (data, f"{len(data)}\n".encode()),
            "echo1m": (pipe[0], pipe[0]), "print1m": (b"", pipe[0])}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def word_sources(cases):
    return {name: source(name).encode() for name in cases}


def source_hashes(std, words):
    files = sorted((p.relative_to(std).as_posix(), digest(p)) for p in std.rglob("*")
                   if (p.name == "Word.toml" or p.suffix == ".word") and p.is_file())
    if not files:
        raise ValueError(f"no standard library inputs in {std}")
    references = {name: digest(FIXTURES / name) for name in ("io.c", "io.py")}
    references.update({p.name: digest(p) for p in sorted((common.BENCH / "kernels").iterdir())
                       if p.suffix in (".c", ".h")})
    references.update({p.name: digest(p) for p in sorted((common.BENCH / "kernels/blood").glob("*.blood"))
                       if p.is_file()})
    references.update({f"{name}.word": hashlib.sha256(data).hexdigest() for name, data in words.items()})
    return {"std_sha256": hashlib.sha256(json.dumps(files).encode()).hexdigest(),
            "references": references}


def peer_hashes(folder):
    names = ["io", *(f"{name}-blood-release" for name in BLOOD),
             *(f"{name}-cc-compact-O2" for name in common.KERNELS)]
    return {name: digest(folder / name) for name in names}


def build(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    compiler, std = args.wordc.resolve(), args.std.resolve()
    words = word_sources(getattr(args, "cases", None) or CASES)
    sources = source_hashes(std, words)
    manifest = {"wordc": str(compiler), "sha256": digest(compiler), "std": str(std), "cases": list(words), **sources}
    env = dict(os.environ, WORD_CACHE_DIR=str(out / "cache"))
    for name, data in words.items():
        src = out / f"{name}.word"
        src.write_bytes(data)
        if name not in PROOFS:
            cmd = [compiler, "build", src, "--release", "--jobs=2", "--target=macos-arm64", f"--std={std}", "-o", out / name]
            subprocess.run(cmd, check=True, env=env)
            manifest[name] = digest(out / name)
    if args.peers:
        common.build(compiler, ["vein", "blood"], ["blood-release"], out, kernels=BLOOD)
        common.build(compiler, None, ["cc-compact-O2"], out)
        subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                        f"-I{args.json_c}/include", f"-L{args.json_c}/lib",
                        FIXTURES / "io.c", "-ljson-c", "-o", out / "io"], check=True)
        manifest["peers"] = peer_hashes(out)
    if digest(compiler) != manifest["sha256"]:
        raise RuntimeError("compiler changed during build")
    if source_hashes(std, word_sources(words)) != sources:
        raise RuntimeError("standard library or reference sources changed during build")
    for name, data in words.items():
        if (out / f"{name}.word").read_bytes() != data:
            raise RuntimeError(f"changed input for {name} during build")
    with tempfile.NamedTemporaryFile("w", dir=out, delete=False) as temp:
        temp.write(json.dumps(manifest, indent=2) + "\n")
    Path(temp.name).replace(out / "manifest.json")


def checked_manifest(folder):
    manifest = json.loads((folder / "manifest.json").read_text())
    if "std_sha256" not in manifest:
        raise ValueError(f"missing standard library fingerprint for {folder}, rebuild the benchmark")
    words = word_sources(manifest["cases"])
    for key, value in source_hashes(Path(manifest["std"]), words).items():
        if manifest.get(key) != value:
            raise ValueError(f"changed {key} for {folder}")
    if "peers" in manifest and manifest["peers"] != peer_hashes(folder):
        raise ValueError(f"changed peer executable for {folder}")
    if digest(Path(manifest["wordc"])) != manifest["sha256"]:
        raise ValueError(f"changed compiler for {folder}")
    for name, data in words.items():
        if (folder / f"{name}.word").read_bytes() != data:
            raise ValueError(f"changed input for {name}")
        if name not in PROOFS and digest(folder / name) != manifest[name]:
            raise ValueError(f"changed executable for {name}")
    return manifest


def run(folder, manifest, name, side, io, trial):
    data, expected = io.get(name, (b"", None))
    env = dict(os.environ, WORD_CACHE_DIR=str(folder / "cache"))
    if name in PROOFS:
        cmd = [manifest["wordc"], "verify", folder / f"{name}.word", "--jobs=2",
               "--target=macos-arm64", "--format=agent",
               f"--std={manifest['std']}" if name == "daily" else "--no-cache"]
    elif side == "blood":
        cmd = [folder / f"{name}-blood-release"]
    elif side == "c" and name in common.KERNELS:
        cmd = [folder / f"{name}-cc-compact-O2"]
    elif side in ("c", "python"):
        action = {"line300k": "line", "echo1m": "echo"}.get(name, name)
        cmd = [folder / "io", action] if side == "c" else [sys.executable, FIXTURES / "io.py", action]
    else:
        cmd = [folder / name]
    system = resource.getrusage(resource.RUSAGE_CHILDREN).ru_stime
    start = time.perf_counter_ns()
    p = subprocess.run(cmd, env=env, input=data, capture_output=True, timeout=300)
    wall = time.perf_counter_ns() - start
    system = resource.getrusage(resource.RUSAGE_CHILDREN).ru_stime - system
    result = {"status": "ok", "wall_ns": wall, "system_ns": round(system * 1e9)}
    if p.returncode:
        if side == "base" and name in ("perm65", "perm128") and p.returncode == 1:
            report = json.loads(p.stdout)
            if (report["status"] == "rejected"
                    and [d["code"] for d in report["diagnostics"]] == ["E_PROOF_UNKNOWN"]):
                result.update(status="unknown", parse_us=report["parse_us"], verify_us=report["verify_us"])
                return result
        raise RuntimeError(f"{shlex.join(map(str, cmd))}: {p.returncode} {p.stderr[:500]} {p.stdout[:500]}")
    if name in PROOFS:
        report = json.loads(p.stdout)
        if report["status"] != "proven" or (name == "daily" and trial and (
                report["fresh_queries"] or report["cache_hits"] != report["functions"])):
            raise ValueError(str(report)[:800])
        result.update({k: report[k] for k in ("functions", "cache_hits", "fresh_queries", "parse_us", "verify_us")})
    elif name in IO:
        if p.stdout != expected:
            raise ValueError(f"{name} {side}: output length {len(p.stdout)} first bytes {p.stdout[:100]!r}")
    else:
        values = list(map(int, p.stdout.splitlines()))
        n = len(EXPECTED[name])
        times = values[n:]
        if (values[:n] != EXPECTED[name] or len(times) != (2 if name.startswith("map") or name == "specialized" else 1)
                or min(times) <= 0 or sum(times) > wall):
            raise ValueError(f"{name} {side}: {values} wall={wall}")
        result["kernel_ns"] = sum(times)
        if len(times) == 2:
            result.update(insert_ns=times[0], get_ns=times[1])
    return result


def check_sweeps(medians):
    ratios = {}
    for kind in ("named", "closure"):
        names = [f"record{width}_{kind}" for width in WIDTHS]
        if all(name in medians for name in names):
            times = [medians[name] for name in names]
            steps = [max(a, b) / min(a, b) for a, b in zip(times, times[1:])]
            ratios[kind] = max(steps)
            if max(steps) > 3:
                i = steps.index(max(steps))
                raise ValueError(f"{names[i]} to {names[i+1]}: {max(steps):.4f}x")
    if CONTEXTS.keys() <= medians.keys():
        ratios["context"] = medians["stencil200"] / medians["stencil10"]
        if ratios["context"] > 1.3:
            raise ValueError(f"stencil slowdown: {ratios['context']:.4f}x")
    return ratios


def sample(args):
    if args.runs < 1:
        raise ValueError("at least one measured trial is required")
    folders = {"base": args.base.resolve(), "wave": args.wave.resolve()}
    manifests = {side: checked_manifest(path) for side, path in folders.items()}
    cases = args.cases or CASES
    if "peers" not in manifests["wave"] and any(name in BLOOD or name in IO for name in cases):
        raise ValueError("rebuild the wave benchmark with --peers for these cases")
    io = io_cases()
    groups = {}
    samples = defaultdict(lambda: defaultdict(list))
    for name in cases:
        if name not in manifests["wave"]["cases"]:
            raise ValueError(f"missing candidate {name}")
        sides = ["base", "wave"] if name in manifests["base"]["cases"] else ["wave"]
        if name in BLOOD:
            sides.append("blood")
            if name in common.KERNELS:
                sides.append("c")
        elif name in IO:
            sides.extend(("python", "c"))
        groups[name] = sides
    keys = ["trial", "case", "side", "status", "wall_ns", "system_ns", "kernel_ns", "insert_ns", "get_ns",
            "functions", "cache_hits", "fresh_queries", "parse_us", "verify_us"]
    with args.csv.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        for trial in range(args.runs + 1):
            for name in cases if trial % 2 == 0 else reversed(cases):
                sides = groups[name]
                order = sides[trial % len(sides):] + sides[:trial % len(sides)]
                for side in order:
                    root = "base" if side == "base" else "wave"
                    row = run(folders[root], manifests[root], name, side, io, trial)
                    writer.writerow(dict(trial=trial, case=name, side=side, **row))
                    handle.flush()
                    if trial:
                        key = side if row["status"] == "ok" else f"{side} ({row['status']})"
                        samples[name][key].append(row.get("kernel_ns", row["wall_ns"]) / 1e6)
            print(f"completed round {trial}/{args.runs}", flush=True)
    for side, path in folders.items():
        if checked_manifest(path) != manifests[side]:
            raise ValueError(f"changed manifest for {path}")
    medians = {}
    for name in cases:
        values = {key: statistics.median(v) for key, v in samples[name].items()}
        print(name, {key: round(v, 4) for key, v in values.items()})
        medians[name] = values["wave"]
    print("ratios", check_sweeps(medians))


def measure_cache(compiler, std, folder, env, trial, name, text, *flags, side="wave"):
    src = folder / "input.word"
    src.write_text(text)
    build_image = "--runtime-checks" in flags
    failed = name in ("first_failure", "edit_fail")
    cmd = [compiler, "build" if build_image else "verify", src, "--format=agent",
           "--jobs=2", "--target=macos-arm64", f"--std={std}", *flags]
    image = folder / "checked"
    if build_image:
        cmd.extend(["--release", "-o", image])
    start = time.perf_counter_ns()
    p = subprocess.run(cmd, env=env, capture_output=True, timeout=180)
    wall = time.perf_counter_ns() - start
    if p.returncode != int(failed):
        raise RuntimeError(f"{name} exit={p.returncode} {p.stderr[:300]} {p.stdout[:300]}")
    report = json.loads(p.stdout)
    status = "rejected" if failed else "built" if build_image else "proven"
    if report["status"] != status:
        raise ValueError(f"{name} status={report['status']}")
    row = {"trial": trial, "side": side, "case": name, "status": status, "wall_ns": wall}
    fields = ("parse_us", "verify_us", "cache_hits", "functions", "fresh_queries", "runtime_checks",
              "lower_runs", "lower_hits", "opt_runs", "opt_hits")
    row.update({k: report[k] for k in fields if k in report})
    if failed:
        codes = [d["code"] for d in report["diagnostics"]]
        if codes != ["E_POSTCOND_FAIL"]:
            raise ValueError(f"{name} diagnostics={codes}")
        row["diagnostic"] = codes[0]
    if name == "cold" and (row["cache_hits"] or not row["fresh_queries"]):
        raise ValueError(f"expected fresh proofs {row}")
    if name == "warm" or (side == "wave" and name in ("z3_warm", "checked_warm")):
        if row["fresh_queries"] or row["cache_hits"] != row["functions"]:
            raise ValueError(f"incomplete proof reuse {row}")
    if side == "wave" and name == "repair" and (
            row["cache_hits"] != row["functions"] - 1 or not row["fresh_queries"]):
        raise ValueError(f"partial proofs were lost {row}")
    if "--solver=z3" in flags:
        row["z3_queries"] = report["solver_fallback"]["queries"]
        if ("z3" not in report["trust_assumptions"] or report["solver_fallback"]["errors"]
                or (name == "z3_cold" and not report["solver_fallback"]["unsat"])
                or (side == "wave" and name == "z3_warm" and row["z3_queries"])):
            raise ValueError(f"unexpected solver reuse {row}")
    if build_image:
        row["image"] = digest(image)
        if row["runtime_checks"] != 2 or subprocess.check_output([image], timeout=5) != b"18\n":
            raise ValueError(f"invalid checked image {row}")
        for stage in ("lower", "opt"):
            runs, hits = row[f"{stage}_runs"], row[f"{stage}_hits"]
            if (runs + hits == 0 or (name == "checked_cold" and hits)
                    or (side == "wave" and name == "checked_warm" and runs)):
                raise ValueError(f"unexpected {stage} reuse {row}")
    return row


def cache(args):
    if bool(args.base_wordc) != bool(args.base_std):
        raise ValueError("provide both baseline compiler and standard library")
    configs = {"wave": (args.wordc.resolve(), args.std.resolve())}
    if args.base_wordc:
        configs["base"] = (args.base_wordc.resolve(), args.base_std.resolve())
    daily = source("daily")
    retry = "fn retry() -> i64 ens ret == 7 { ret VALUE; }\n"
    failed = daily.replace("fn main", retry + "fn main")
    bits = [f"x{i}" for i in range(10)]
    params = ", ".join(f"{x}: i64" for x in bits)
    req = " && ".join(f"({x} == 0 || {x} == 1)" for x in bits)
    pack = f"fn pack({params}) -> i64 req {req} ens {' + '.join(bits)} <= 10 {{ ret 0; }}\n"
    z3 = daily.replace("fn main", pack + "fn main")
    checked = daily.replace("fn main", "fn divide(x: i64, d: i64) -> i64 { ret x / d; }\nfn main")
    checked = checked.replace("let s = 4;", "let s = divide(28, 7);")
    cases = (("cold", daily), ("warm", daily), ("first_failure", failed.replace("VALUE", "8")),
             ("edit_fail", failed.replace("VALUE", "9")), ("repair", failed.replace("VALUE", "7")),
             ("z3_cold", z3, "--solver=z3"), ("z3_warm", z3, "--solver=z3"),
             ("checked_cold", checked, "--runtime-checks"), ("checked_warm", checked, "--runtime-checks"))
    if args.runs < 1:
        raise ValueError("at least one measured trial is required")
    samples = defaultdict(list)
    def inputs():
        return {side: (digest(compiler), source_hashes(std, word_sources(["daily"])))
                for side, (compiler, std) in configs.items()}

    before = inputs()
    with args.csv.open("w", newline="") as handle:
        keys = ("trial", "side", "case", "status", "wall_ns", "parse_us", "verify_us", "cache_hits", "functions",
                "fresh_queries", "z3_queries", "runtime_checks", "lower_runs", "lower_hits", "opt_runs",
                "opt_hits", "diagnostic", "image")
        writer = csv.DictWriter(handle, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        for trial in range(args.runs + 1):
            with tempfile.TemporaryDirectory() as tmp:
                folders = {side: Path(tmp).resolve() / side for side in configs}
                for folder in folders.values():
                    folder.mkdir()
                images = {}
                order = list(configs)[::1 if trial % 2 == 0 else -1]
                for name, text, *flags in cases:
                    for side in order:
                        compiler, std = configs[side]
                        folder = folders[side]
                        cache_dir = "proofs" if name in ("cold", "warm") else "edits"
                        env = dict(os.environ, WORD_CACHE_DIR=str(folder / cache_dir))
                        row = measure_cache(compiler, std, folder, env, trial, name, text, *flags, side=side)
                        if name == "checked_cold":
                            images[side] = row["image"]
                        elif name == "checked_warm" and row["image"] != images[side]:
                            raise ValueError("cached image differs")
                        writer.writerow(row)
                        handle.flush()
                        if trial:
                            samples[f"{side}.{name}"].append(row["wall_ns"] / 1e6)
    if before != inputs():
        raise ValueError("compiler, standard library or inputs changed")
    print({name: round(statistics.median(rows), 3) for name, rows in samples.items()})


def prompts(args):
    if args.runs < 1:
        raise ValueError("at least one measured trial is required")
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        env = dict(os.environ, WORD_CACHE_DIR=str(folder / "cache"))
        image = folder / "prompt"
        subprocess.run([args.wordc, "build", FIXTURES / "prompt.word", "--target=macos-arm64", "--release",
                        "-o", image], check=True, env=env, capture_output=True)
        pipe = subprocess.run([image], input=b"xyZ\n", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              check=True, timeout=10)
        if pipe.stdout != b"readyfile>text>line>":
            raise ValueError(f"early pipe flush {pipe.stdout!r}")
        samples = []
        for trial in range(args.runs + 1):
            master, slave = os.openpty()
            with os.fdopen(master, "rb", buffering=0) as output, os.fdopen(slave, "wb") as terminal:
                t = time.perf_counter_ns()
                with subprocess.Popen([image], stdin=subprocess.PIPE, stdout=terminal, stderr=subprocess.PIPE) as p:
                    try:
                        waits = []
                        for prompt, data in zip((b"file>", b"text>", b"line>"), (b"x", b"y", b"Z\n")):
                            if not select.select([output], [], [], 5)[0] or output.read(5) != prompt:
                                raise ValueError(f"missing prompt {prompt!r}")
                            waits.append(time.perf_counter_ns() - t)
                            t = time.perf_counter_ns()
                            p.stdin.write(data)
                            p.stdin.flush()
                        if p.communicate(timeout=5)[1] != b"ready" or p.returncode:
                            raise ValueError("unexpected terminal result")
                        if trial:
                            samples.append(waits)
                    finally:
                        if p.poll() is None:
                            p.kill()
        print("pipe", pipe.stdout, "PTY ns (median, min, max)",
              [(statistics.median(x), min(x), max(x)) for x in zip(*samples)])


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cmds = cli.add_subparsers(required=True)
    b = cmds.add_parser("build")
    b.add_argument("--wordc", type=Path, required=True)
    b.add_argument("--std", type=Path, required=True)
    b.add_argument("--out", type=Path, required=True)
    b.add_argument("--peers", action="store_true")
    b.add_argument("--cases", nargs="+", choices=CASES)
    b.add_argument("--json-c", type=Path, default=Path("/opt/homebrew/opt/json-c"))
    b.set_defaults(action=build)
    s = cmds.add_parser("sample")
    s.add_argument("--base", type=Path, required=True)
    s.add_argument("--wave", type=Path, required=True)
    s.add_argument("--csv", type=Path, required=True)
    s.add_argument("--runs", type=int, default=7)
    s.add_argument("--cases", nargs="+", choices=CASES)
    s.set_defaults(action=sample)
    c = cmds.add_parser("cache")
    c.add_argument("--wordc", type=Path, required=True)
    c.add_argument("--std", type=Path, required=True)
    c.add_argument("--base-wordc", type=Path)
    c.add_argument("--base-std", type=Path)
    c.add_argument("--csv", type=Path, required=True)
    c.add_argument("--runs", type=int, default=7)
    c.set_defaults(action=cache)
    t = cmds.add_parser("prompts")
    t.add_argument("--wordc", type=Path, required=True)
    t.add_argument("--runs", type=int, default=7)
    t.set_defaults(action=prompts)
    options = cli.parse_args()
    options.action(options)
