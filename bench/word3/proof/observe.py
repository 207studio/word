from collections import defaultdict
from pathlib import Path


TIMERS = (
    ("parse", "parse/src/parser.rs", "fn parse_items("),
    ("resolution", "pkg/src/resolve/pipeline.rs", "fn resolve_graph("),
    ("mono", "mono/src/mono.rs", "fn monomorphize_program("),
    ("hir", "hir/src/build/mod.rs", "fn build_hir("),
    ("summaries", "hir/src/summary.rs", "fn compute(program: &Program, _defs:"),
    ("proof_lookup", "hash/src/cache.rs", "fn is_verified(&self, hash:"),
    ("proof_lookup", "hash/src/cache.rs", "fn is_verified(&self, proof_hash:"),
    ("proof", "verify/src/stmt.rs", "fn verify_fn("),
    ("smt", "smt/src/lib.rs", "fn check_sat(&self,"),
    ("ir", "ir-lower/src/lower.rs", "fn lower_typed("),
    ("opt", "ir-opt/src/opt.rs", "fn optimize_module("),
    ("emit", "codegen-aarch64/src/macho64.rs", "fn compile_ir_to_macho_arm64_bytes("),
    ("emit", "codegen-x64/src/lib.rs", "fn compile_ir_to_elf_bytes("),
    ("link", "cli/src/link.rs", "fn run_linker("),
)

TIMER = r"""
    struct Word3Timer(std::time::Instant);
    impl Drop for Word3Timer {
        fn drop(&mut self) {
            eprintln!("word3-time\tPHASE\t{}", self.0.elapsed().as_nanos());
        }
    }
    let _word3_timer = Word3Timer(std::time::Instant::now());
"""

LOOP = r"""
    let (_, file) = self.resolve_location(&f.crate_name, &stmt.span);
    eprintln!("word3-loop\t{}\t{}\t{}\t{}", file, stmt.span.line, stmt.span.col, crate::cap::fn_canonical_key(f));
"""


def instrument(archive: Path) -> None:
    if (archive / ".git").exists() or (archive / "bench/word3").exists():
        raise ValueError("instrumentation requires a private archive of 9313f62")

    def insert(source, signature, code):
        path = archive / "crates" / f"word-{source}"
        text = path.read_text(encoding="utf-8")
        if text.count(signature) != 1:
            raise ValueError(f"unexpected probe point in {source}: {signature}")
        start = text.index("{", text.index(signature)) + 1
        path.write_text(text[:start] + code + text[start:], encoding="utf-8")

    for phase, source, signature in TIMERS:
        insert(source, signature, TIMER.replace("PHASE", phase))
    insert("verify/src/stmt_loop.rs", "fn while_stmt(", LOOP)


def trace(log: str, root: Path) -> tuple[dict, dict]:
    phases = defaultdict(lambda: {"calls": 0, "inclusive_ns": 0})
    instances = defaultdict(set)
    for line in log.splitlines():
        if line.startswith("word3-time\t"):
            _, phase, elapsed = line.split("\t")
            phases[phase]["calls"] += 1
            phases[phase]["inclusive_ns"] += int(elapsed)
        elif line.startswith("word3-loop\t"):
            _, file, row, col, name = line.split("\t")
            file = (root / file).resolve().relative_to(root.resolve()).as_posix()
            instances[f"{file}:{row}:{col}"].add(name)
    return dict(phases), dict(instances)
