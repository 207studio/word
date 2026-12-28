import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from measure import paired, samples, sha256


ROOT = Path(__file__).resolve().parents[2]
WORD = Path(__file__).with_name("logagg.word").resolve()
FIXTURES = {
    "events.jsonl": "905cdb4f6a1e6e2e72b7c7863d903714e96587952e8cb99dd06adc544b412849",
    "expected.txt": "804b0b05cc54a9bb26c48fba8b7aa9ade50871055074d55ea3cec86d25c57fe0",
    "blood_proj/main.blood": "18abb6e3baed4ba3f5bccd54fa5058b3a6b462b091651a61b4d7b5f3570ecaec",
    "blood_bug/main.blood": "0c92258ffaca1e2392a5399358402bbc189b683252c41f7c8861102fdad68a32",
    "blood_proj/package.blood": "8edeafd36b045a6bb4cc8db97527a573928954dfb413aefe6179b88514544c37",
    "blood_bug/package.blood": "8edeafd36b045a6bb4cc8db97527a573928954dfb413aefe6179b88514544c37",
}


def timed(cmd, cwd, cache=None, status=0, stdin=None):
    env = os.environ.copy()
    if cache is not None:
        env["WORD_CACHE_DIR"] = str(cache)
    if cmd[:3] == ["vein", "blood", "build"]:
        env.update(VEIN_HOME=str(cwd.parent / "vein"), VEIN_LOG="1")
        for key in ("VEIN_REMOTE_URL", "VEIN_WORKERS", "VEIN_LIB_BUNDLE_ROOT"):
            env.pop(key, None)
    start = time.perf_counter_ns()
    run = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, stdin=stdin, timeout=900)
    elapsed = (time.perf_counter_ns() - start) / 1e9
    if run.returncode != status:
        raise AssertionError((cmd, run.returncode, run.stderr, run.stdout))
    return elapsed, run


def copy_blood(src, dst):
    dst.mkdir()
    for name in ["main.blood", "package.blood"]:
        shutil.copyfile(src / name, dst / name)


def edit(path):
    text = path.read_text()
    if text.count("if ok == 1") != 1:
        raise ValueError(path)
    path.write_text(text.replace("if ok == 1", "if ok != 0"))


def snapshot(directory):
    return {str(p.relative_to(directory)): (sha256(p), p.stat().st_mtime_ns)
            for p in directory.rglob("*") if p.is_file()}


def rss(binary, data, expected):
    with data.open("rb") as stream:
        _, result = timed(["/usr/bin/time", "-lp", binary], binary.parent, stdin=stream)
    if result.stdout != expected:
        raise AssertionError(result.stdout)
    return int(re.search(rb"(\d+)\s+maximum resident set size", result.stderr)[1])


def measure(args, work):
    compiler = sha256(args.wordc)
    fixtures = {name: sha256(args.reference / name) for name in FIXTURES}
    if fixtures != FIXTURES:
        raise ValueError(fixtures)
    data, expected = args.reference / "events.jsonl", (args.reference / "expected.txt").read_bytes()
    _, version = timed(["vein", "blood", "--version"], work)
    version = (version.stdout + version.stderr).decode().strip()
    if "blood 0.0.22 " not in version:
        raise ValueError(version)
    std = work / "word-std"
    shutil.copytree(ROOT / "std/word-std", std, ignore=shutil.ignore_patterns("target", ".wordcache"))
    seed_s, seed = timed([args.wordc, "ws", "verify", "--seed-std-cache", std, "--jobs=2",
                          "--target=macos-arm64", "--format=agent"], work, work / "seed-user")
    info = json.loads(seed.stdout)
    original = snapshot(std / ".wordcache")
    if not original or not info["ok"] or info["warnings"] or info["status"] != "proven" or info["cache_hits"]:
        raise AssertionError(info)
    print(f"Seeded {len(original)} records in {seed_s:.3f}s", file=sys.stderr, flush=True)
    times = {name: [] for name in ("word_seeded", "word_uncached", "word_edit",
                                   "blood_cold", "blood_edit")}
    proofs, blood_builds = [], []
    for iteration in range(args.build_trials + 1):
        project = work / str(iteration)
        project.mkdir()
        source = project / WORD.name
        shutil.copyfile(WORD, source)
        blood = project / "blood"
        copy_blood(args.reference / "blood_proj", blood)
        cache = project / "user-cache"
        binaries = {"word": project / "word_logagg", "blood": blood / "blood_logagg"}
        word = [args.wordc, "build", source, "--release", "--jobs=2", "--format=agent",
                f"--std={std}", "--target=macos-arm64"]
        other = ["vein", "blood", "build", "main.blood", "--release"]
        builds = [
            ("word_seeded", binaries["word"], word, project),
            ("blood_cold", binaries["blood"], other, blood),
            ("word_edit", project / "word_edit", word, project),
            ("blood_edit", blood / "blood_edit", other, blood),
            ("word_uncached", binaries["word"], word + ["--no-cache"], project),
        ]
        for name, target, cmd, cwd in builds:
            if name == "word_edit":
                edit(source)
            if name == "blood_edit":
                edit(blood / "main.blood")
            if name == "word_uncached":
                shutil.copyfile(WORD, source)
                target.rename(project / "seeded")
            if name == "word_seeded" and cache.exists():
                raise AssertionError(cache)
            if name == "blood_cold" and ((project / "vein").exists() or (blood / ".blood").exists()):
                raise AssertionError("expected a new Blood project and store")
            elapsed, result = timed([*cmd, "-o", target], cwd, cache if cwd == project else None)
            if name.startswith("word"):
                report = json.loads(result.stdout)
                if (not report["release"] or report["warnings"] or report["sha256"] != sha256(target)
                        or report["hir_fallbacks"] or bool(report["cache_hits"]) == (name == "word_uncached")
                        or (name != "word_edit" and (report["lower_hits"] or report["opt_hits"]))):
                    raise AssertionError(report)
                proofs.append(dict(trial=iteration, mode=name, **{k: report[k] for k in (
                    "functions", "cache_hits", "fresh_queries", "parse_us", "verify_us", "codegen_us",
                    "lower_hits", "opt_hits", "trust_assumptions", "sha256")}))
            else:
                log = result.stderr.decode()
                if "vein: miss " not in log:
                    raise AssertionError((name, log))
                blood_builds.append(dict(trial=iteration, mode=name, log=log.strip()))
            with data.open("rb") as stream:
                _, run = timed([target], project, stdin=stream)
            if run.stdout != expected or run.stderr:
                raise AssertionError((name, run.stdout, run.stderr))
            if iteration:
                times[name].append(elapsed)
            print(iteration, name, round(elapsed, 4), file=sys.stderr, flush=True)
        if sha256(binaries["word"]) != sha256(project / "seeded"):
            raise AssertionError("seeded and uncached executables differ")
        (project / "seeded").replace(binaries["word"])
    text = WORD.read_text()
    loop = "for k in keys {"
    if text.count(loop) != 1:
        raise ValueError(loop)
    indexed = "let j = 0; while j < keys.len() { let k = keys.at(j); j += 1;"
    source.write_text(text.replace(loop, indexed))
    control = project / "word_indexed"
    timed([*word, "-o", control], project, cache)
    with data.open("rb") as stream:
        _, valid = timed([control], project, stdin=stream)
    if valid.stdout != expected or valid.stderr:
        raise AssertionError((valid.stdout, valid.stderr))
    source.write_text(text.replace(loop, indexed.replace("j <", "j <=")))
    rejected = project / "word_invalid"
    rejection_s, result = timed([*word, "-o", rejected], project, cache, status=1)
    diagnostics = json.loads(result.stdout)["diagnostics"]
    codes = [d["code"] for d in diagnostics]
    if rejected.exists() or codes != ["E_PRECOND_FAIL"] or diagnostics[0]["violated"] != "0..self.len":
        raise AssertionError((codes, result.stdout))
    invalid = work / "blood_invalid"
    copy_blood(args.reference / "blood_bug", invalid)
    executable = invalid / "invalid"
    timed([*other, "-o", executable], invalid)
    with data.open("rb") as stream:
        _, panic = timed([executable], invalid, stdin=stream, status=101)
    if b"index 16 out of bounds for len 16" not in panic.stderr:
        raise AssertionError(panic.stderr)
    if snapshot(std / ".wordcache") != original:
        raise AssertionError("changed standard cache")
    runtime = paired({k: [v] for k, v in binaries.items()}, data, expected, args.trials)
    peaks = {k: [] for k in binaries}
    for _ in range(args.trials):
        for name, binary in binaries.items():
            peaks[name].append(rss(binary, data, expected))
    if sha256(args.wordc) != compiler:
        raise AssertionError("compiler changed during measurement")
    return dict(wordc_sha256=compiler, blood=version, fixtures=fixtures, seed_s=seed_s,
                rows=len(data.read_bytes().splitlines()), input_bytes=data.stat().st_size,
                output_bytes=len(expected), output_matches=True, failures=0,
                seed_records=len(original), seed_bytes=sum(p.stat().st_size for p in
                (std / ".wordcache").rglob("*") if p.is_file()), read_only=True,
                build_s={k: samples(v) for k, v in times.items()}, proofs=proofs, blood_builds=blood_builds,
                binary={k: dict(bytes=p.stat().st_size, sha256=sha256(p)) for k, p in binaries.items()},
                source={k: dict(lines=len(p.read_bytes().splitlines()), sha256=sha256(p)) for k, p in
                        [("word", WORD), ("blood", args.reference / "blood_proj/main.blood")]},
                runtime_ms=runtime, rss_bytes={k: samples(v) for k, v in peaks.items()},
                bounds=dict(word_codes=codes, word_s=rejection_s, word_diagnostics=diagnostics,
                            indexed_control=True, blood_status=panic.returncode,
                            blood_stderr=panic.stderr.decode(errors="replace")[:300]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--wordc", required=True, type=Path)
    parser.add_argument("--reference", required=True, type=Path)
    parser.add_argument("--trials", type=int, default=11)
    parser.add_argument("--build-trials", type=int, default=5)
    args = parser.parse_args()
    if min(args.trials, args.build_trials) < 1 or sys.platform != "darwin":
        parser.error("requires macOS and positive trial counts")
    args.wordc = args.wordc.resolve(strict=True)
    args.reference = args.reference.resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(measure(args, Path(directory).resolve())))


if __name__ == "__main__":
    main()
