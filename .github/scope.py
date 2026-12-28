import json
import re
import subprocess
import sys
from pathlib import Path


def affected(paths: list[str], packages: list[dict]) -> list[str]:
    graph = {p["name"]: {d["name"] for d in p["dependencies"]} for p in packages}
    shared = {"word-ast", "word-hash", "word-hir", "word-ir", "word-codegen-x64"}
    selected = set()
    for path in paths:
        match = re.fullmatch(r"crates/(word-[a-z0-9-]+)/(src|tests)/(.+\.rs)", path)
        if not match:
            return ["--workspace"]
        name, area, file = match.groups()
        if name not in graph or name in shared or "release" in file or "shared" in file:
            return ["--workspace"]
        selected.add(name)
        if area == "src":
            selected.add("word-hash")

    while more := {name for name, deps in graph.items() if deps & selected} - selected:
        selected.update(more)
    if not selected or not selected < graph.keys():
        return ["--workspace"]
    return [arg for name in sorted(selected) for arg in ("-p", name)]


def scope(base: str) -> list[str]:
    if not re.fullmatch("[0-9a-f]{40}", base):
        return ["--workspace"]
    if subprocess.run(["git", "merge-base", "--is-ancestor", base, "HEAD"]).returncode:
        return ["--workspace"]
    diff = subprocess.run(
        ["git", "diff", "--no-renames", "--name-only", "-z", base, "HEAD"],
        stdout=subprocess.PIPE,
    )
    if diff.returncode:
        return ["--workspace"]
    paths = diff.stdout.decode(errors="replace").split("\0")[:-1]
    packages = json.loads(subprocess.check_output([
        "hstn", "cargo", "metadata", "--frozen", "--no-deps", "--format-version", "1"
    ]))["packages"]
    for package in packages:
        if Path(package["manifest_path"]) != Path.cwd() / "crates" / package["name"] / "Cargo.toml":
            return ["--workspace"]
    return affected(paths, packages)


if __name__ == "__main__":
    print(*scope(sys.argv[1]))
