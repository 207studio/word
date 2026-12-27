from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[2]
BASE = "f877699"
NON_LIBRARY_NAMES = {
    "len": "array and slice length",
    "root": "diagnostic crate label",
    "join": "fresh SSA variable",
    "eq": "loop clause kind",
    "exit": "loop clause kind",
}
STD = "std/word-std/crates"
AST = Path("crates/word-ast/src")
DECL = re.compile(r"^\s*(?:pub\s+)?(?:opaque\s+)?(fn|struct|enum|iface|resource|type)\s+(\w+)", re.M)
TOKEN = re.compile(
    r"""//[^\n]*|/\*.*?\*/|'(?:\\.|[^'\\\n])'"""
    r'|\br(?P<hash>#*)"(?P<raw>.*?)"(?P=hash)|"(?P<string>(?:\\.|[^"\\])*)"'
    r"|(?P<test>#\s*\[\s*(?:test|cfg\(\s*test\s*\))\s*\])"
    r"|\bmod\s+(?P<module>\w+)\s*;|(?P<unsupported>#\[path\b|\binclude!|/\*|\"|\*/)|[{};]", re.S
)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def literals(source, modules):
    skip = False
    depth = 0
    for token in TOKEN.finditer(source):
        if token["unsupported"] or token[0].startswith("/*") and "/*" in token[0][2:]:
            raise ValueError(f"unsupported token: {token[0]!r}")
        if skip:
            depth += (token[0] == "{") - (token[0] == "}")
            if not depth and (token[0] in (";", "}") or token["module"]):
                skip = False
        elif token["test"]:
            skip = True
        elif token["module"]:
            modules.append(token["module"])
        elif token.lastgroup in ("raw", "string"):
            value = token[token.lastgroup]
            if token["string"]:
                value = re.sub(r"\\\n\s*", "", value)
                if re.search(r"\\[xu]", value):
                    raise ValueError(f"encoded literal requires review: {value!r}")
            yield source.count("\n", 0, token.start()) + 1, value
    if skip:
        raise ValueError("unterminated test item")


def measure(rev=None):
    if rev:
        files = set(map(Path, git("ls-tree", "-r", "--name-only", rev, "crates", STD).splitlines()))
    else:
        files = {p.relative_to(ROOT) for glob in ("crates/word-verify*/src/**/*.rs", f"{STD}/**/*", f"{AST}/*.rs")
                 for p in ROOT.glob(glob) if p.is_file()}

    def read(path):
        return git("show", f"{rev}:{path}") if rev else (ROOT / path).read_text()

    packages = {}
    names = defaultdict(set)
    for path in sorted(files):
        if path.match(f"{STD}/*/Word.toml"):
            packages[path.parent] = re.search(r'^name\s*=\s*"([^"]+)"', read(path), re.M)[1]
        elif path.is_relative_to(STD) and path.suffix == ".word":
            package = packages[Path(STD) / path.relative_to(STD).parts[0]]
            for kind, name in DECL.findall(read(path)):
                names[name].add((package, "function" if kind == "fn" else "type"))
    prefixes = tuple(s.replace("-", "_") + sep for s in packages.values() for sep in ("__", "::"))
    ast = read(AST / "ast.rs")
    builtins = {"Seq", "Map"}
    for body in re.findall(r"fn is_(?:\w+_collection_call|builtin_os_resource)\(.*?\n}", ast, re.S):
        builtins.update(value for _, value in literals(body, []))
    if AST / "spec_read.rs" in files:
        builtins.update(value for _, value in literals(read(AST / "spec_read.rs"), []))

    todo = sorted(p for p in files if p.match("crates/word-verify*/src/lib.rs"))
    if not todo or not packages or not names:
        raise ValueError("missing verifier or standard library inputs")
    counts = Counter(crate=0, qualified=0, function=0, type=0, primitive=0)
    matched = Counter(crate=0, qualified=0, function=0, type=0)
    sites = set()
    scanned = 0
    print(rev or "working tree")
    while todo:
        path = todo.pop()
        scanned += 1
        modules = []
        for line, name in literals(read(path), modules):
            owner = ""
            if name in packages.values():
                kind = "crate"
            elif name.startswith(prefixes):
                kind = "qualified"
            elif name in names:
                kind = "/".join(sorted({k for _, k in names[name]}))
                owner = " " + ",".join(sorted({pkg for pkg, _ in names[name]}))
            elif name in builtins:
                kind = "primitive"
            else:
                continue
            counts[kind] += 1
            incidental = NON_LIBRARY_NAMES.get(name) if kind == "function" else None
            if kind != "primitive" and not incidental:
                matched[kind] += 1
            if kind != "primitive":
                sites.add((path, line))
            overlap = " (AST builtin)" if name in names and name in builtins else ""
            context = f" ({incidental})" if incidental else ""
            print(f"{path}:{line} {kind} {name}{owner}{overlap}{context}")
        folder = path.parent if path.name in ("lib.rs", "mod.rs") else path.with_suffix("")
        for module in modules:
            child = folder / f"{module}.rs"
            todo.append(child if child in files else folder / module / "mod.rs")
    total = sum(counts.values()) - counts["primitive"]
    print(rev or "working tree", f"files={scanned} std candidates={total} lines={len(sites)}", dict(counts))
    print(rev or "working tree", f"production std matchers={sum(matched.values())}", dict(matched))
    return matched, counts


def check(matchers, counts):
    if sum(matchers.values()):
        raise SystemExit("standard library matchers remain in verifier")
    if sum(counts.values()) - counts["primitive"] > 13:
        raise SystemExit("review new bare standard names in verifier")


if __name__ == "__main__":
    assert list(literals('match x { "a" | r#"b"# => true }', [])) == [(1, "a"), (1, "b")]
    assert not list(literals('#[cfg(test)] mod t { fn f() { "a"; } } // "b"', []))
    baseline, _ = measure(BASE)
    if baseline != Counter(crate=18, qualified=5, function=6, type=13):
        raise SystemExit("Wave A baseline mismatch")
    check(*measure())
