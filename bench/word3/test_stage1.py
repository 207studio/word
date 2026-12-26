import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import word3_metrics as metrics


class StageOneTests(unittest.TestCase):
    def test_stage_one_allows_only_the_declared_package_and_debug_changes(self):
        graph, _ = metrics.product_graph(metrics.ROOT)
        old = sorted(set(graph) - metrics.VERIFIER_LEAVES)
        name = "rows-linux-x64-fast"
        key = name + "-lines"
        frozen = {"packages": old, "minimal": "abc", key: [[9, 2, 1]],
                  name: {"result": {"bytes": 9, "sha256": "a" * 64, "functions": 1}}}
        actual = dict(frozen, packages=sorted(graph))
        actual[name] = {"result": {"bytes": 23, "sha256": "b" * 64, "functions": 1}}
        metrics.compare_baseline(frozen, actual)
        for field, value in [("minimal", "bad"), (key, []), ("packages", old),
                             (name, {"result": dict(actual[name]["result"], functions=0)})]:
            with self.subTest(field=field), self.assertRaises(metrics.Gate):
                metrics.compare_baseline(frozen, {**actual, field: value})
        self.assertEqual(frozen[name]["result"]["bytes"], 9)

    def test_only_debug_release_addresses_can_move_with_frame_stores(self):
        graph, _ = metrics.product_graph(metrics.ROOT)
        old = sorted(set(graph) - metrics.VERIFIER_LEAVES)
        name = "rows-macos-arm64-release"
        key = name + "-lines"
        frozen = {"packages": old, name: {"result": {"bytes": 9, "sha256": "a" * 64}},
                  key: [[48, 1, 1], [52, 2, 1], [56, 3, 1]]}
        actual = dict(frozen, packages=sorted(graph))
        actual[key] = [[48, 1, 1], [56, 2, 1], [64, 3, 1]]
        metrics.compare_baseline(frozen, actual)
        for row in [[48, 2, 1], [50, 3, 1], [50, 2, 4]]:
            with self.subTest(row=row), self.assertRaises(metrics.Gate):
                metrics.compare_baseline(frozen, {**actual, key: [[48, 1, 1], row, [64, 3, 1]]})

    def test_cli_cannot_bypass_the_checked_unit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "pipeline.rs").write_text("struct CheckedUnit {}")
            source = root / "main.rs"
            source.write_text("unit.to_ir(opts, opt)")
            metrics.check_lowering_paths(root)
            for bypass in ("word_ir_lower::lower_program(unit.program(), opts)",
                           "use word_ir_lower::lower_program as lower;",
                           "word_ir_lower::compile_to_ir(p, opts)",
                           "CodegenX64::compile_to_baremetal_bytes(p)"):
                with self.subTest(bypass=bypass):
                    source.write_text(bypass)
                    with self.assertRaisesRegex(metrics.Gate, "unchecked lowering"):
                        metrics.check_lowering_paths(root)

    def test_product_graph_rejects_mutations(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in [metrics.ROOT / "Cargo.toml", metrics.ROOT / "Cargo.lock",
                         *metrics.ROOT.glob("crates/word-*/Cargo.toml")]:
                copy = root / path.relative_to(metrics.ROOT)
                copy.parent.mkdir(parents=True, exist_ok=True)
                copy.write_bytes(path.read_bytes())
            graph, order = metrics.product_graph(root)
            self.assertEqual((len(order), sum(map(len, graph.values()))), (26, 80))
            self.assertIn("word-c-abi", graph["word-codegen-wasm"])
            self.assertEqual(graph["word-hir"], ["word-ast"])
            for owner, before, after, error in [
                ("word-codegen-wasm", 'word-c-abi = { path = "../word-c-abi" }', "", "product dependencies"),
                ("word-ir-lower", 'word-own = { path = "../word-own" }', "", "product dependencies"),
                ("word-ir-lower", "[dependencies]", '[dependencies]\nword-cap = { path = "../word-cap" }', "product dependencies"),
                ("word-hir", "[dependencies]", '[dependencies]\nword-cli = { path = "../word-cli" }', "product cycle"),
                ("word-hir", "[dev-dependencies]", '[dev-dependencies]\nexternal = "1"', "external dependency"),
                ("word-hir", 'word-ast = { path = "../word-ast" }', "", "product dependencies"),
                ("word-hir", "../word-ast", "../word-cli", "word-hir.dependencies"),
                ("word-hir", "[dependencies]", "[build-dependencies]", "dependency scope"),
                ("Cargo.toml", '"crates/word-hir",', "", "members"),
                ("Cargo.lock", 'name = "word-ast"', 'name = "external"', "lock packages"),
                ("Cargo.lock", 'name = "word-ast"', 'name = "word-ast"\nsource = "registry+remote"', "external lock"),
            ]:
                with self.subTest(owner=owner, after=after):
                    path = root / owner if owner.startswith("Cargo.") else root / "crates" / owner / "Cargo.toml"
                    original = path.read_text()
                    self.assertIn(before, original)
                    path.write_text(original.replace(before, after, 1))
                    with self.assertRaisesRegex(metrics.Gate, error):
                        metrics.product_graph(root)
                    path.write_text(original)

    def test_successful_exit_cannot_hide_lost_cases(self):
        for (package, target), cases in metrics.STAGE_TESTS.items():
            with self.subTest(package=package, target=target):
                run = Mock()
                output = "".join(f"test {case} ... ok\n" for case in cases[1:])
                run.command.return_value = (0, output + f"test result: ok. {len(cases)-1} passed; 0 failed; 0 ignored;", "")
                with self.assertRaisesRegex(metrics.Gate, "missing Rust cases"):
                    metrics.stage_tests(run, package, target)
