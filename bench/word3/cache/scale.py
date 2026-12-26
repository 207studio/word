import json
from pathlib import Path


EDGES = ((), (0,), (0,), (1, 2), (0, 3))
LEAF = "fn a_leaf() -> i64 ens ret > 0 { ret 1 }"


def component(prefix: str, count: int, dependencies: list[str]) -> str:
    p = prefix
    imports = [f"use {dep}::{dep}_root;" for dep in dependencies]
    declarations = [
        f"struct Ticket{p} {{ value: i64 }}",
        f"drop Ticket{p}(self) {{ let _ = {p}_leaf(); }}",
        f"fn {p}_leaf() -> i64 ens ret > 0 {{ ret 1 }}",
        f"fn {p}_id<T>(x: T) -> T {{ ret x }}",
        f"fn {p}_even(n: i64) -> i64 req n >= 0 dec n {{ if n == 0 {{ ret 1 }} ret {p}_odd(n - 1) }}",
        f"fn {p}_odd(n: i64) -> i64 req n >= 0 dec n {{ if n == 0 {{ ret 0 }} ret {p}_even(n - 1) }}",
    ]
    calls = [f"let _ = {dep}_root();" for dep in dependencies]
    calls += [
        f"let ticket = Ticket{p} {{ value: {p}_id::<i64>({p}_even(6)) }};",
        f"let _ = {p}_id::<bool>(true);",
    ]
    for i in range(count - 5):
        callee = f"{p}_leaf" if i % 8 == 0 else f"{p}_f{i - 1}"
        declarations.append(f"fn {p}_f{i}() -> i64 ens ret > 0 {{ ret {callee}() }}")
        if i % 8 == 7 or i == count - 6:
            calls.append(f"let _ = {p}_f{i}();")
    declarations.append(f"pub fn {p}_root() -> i64 {{ {' '.join(calls)} ret {p}_leaf() }}")
    return "\n".join(imports + declarations) + "\n"


def package(path: Path, name: str, deps: list[str], body: str) -> None:
    (path / "src").mkdir(parents=True)
    (path / "Word.toml").write_text(
        f'[package]\nname = "{name}"\nkind = "lib"\ndeps = {json.dumps(deps)}\n',
        encoding="utf-8", newline="\n",
    )
    (path / "src/lib.word").write_text(body, encoding="utf-8", newline="\n")


def generate(root: Path) -> dict[str, Path]:
    single = root / "single"
    package(single, "single", [], component("a", 500, []) + component("b", 500, []))
    graph = root / "graph"
    graph.mkdir()
    (graph / "Word.toml").write_bytes(b'[workspace]\nmembers = ["crates/*"]\n')
    for first in (0, 5):
        names = "abcdefghij"[first:first + len(EDGES)]
        for name, predecessors in zip(names, EDGES, strict=True):
            deps = [names[i] for i in predecessors]
            package(graph / "crates" / name, name, deps, component(name, 100, deps))
    return {"single": single / "src/lib.word", "graph": graph / "crates/a/src/lib.word"}
