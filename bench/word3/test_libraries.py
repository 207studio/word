import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import word3_metrics as metrics


class LibraryTests(unittest.TestCase):
    def test_target_matrix(self):
        hosted = [
            "std-alloc", "std-collections", "std-core", "std-fmt", "std-fs",
            "std-json", "std-net", "std-os", "std-path", "std-scoped", "std-sync",
        ]
        for target in ("macos-arm64", "linux-x64", "linux-arm64", "windows-x64"):
            self.assertEqual(metrics.library_packages(target), hosted, target)
        self.assertEqual(metrics.library_packages("baremetal-x64"), ["std-core"])
        self.assertEqual(metrics.library_packages("wasm32"), [
            "std-alloc", "std-collections", "std-core", "std-fmt", "std-json", "std-path"
        ])

    def test_parser_rejects_indirect_recursion(self):
        ir = """fn @std_json__parse() {
    call @std_json__scan()
}
fn @std_json__scan() {
}
"""
        metrics.parser_graph(ir)
        for bad in ("", ir.replace("scan() {", "scan() {\n    call @std_json__parse()")):
            with self.assertRaises(metrics.Gate):
                metrics.parser_graph(bad)

    def test_proof_requires_every_crate_and_no_warnings(self):
        proof = {"status": "proven", "target": "baremetal-x64", "jobs": 1, "cache_hits": 0,
                 "warnings": [], "diagnostics": [], "crates_verified": 1, "functions_verified": 1,
                 "crates": [{"crate": "std-core", "functions_verified": 1, "proven_obligations": 1,
                             "diagnostics": [], "cache_hits": 0}]}
        metrics.library_proof(proof, "baremetal-x64")
        for change in ({"crates": []}, {"warnings": ["W_UNVERIFIED_GENERIC"]},
                       {"crates_verified": 0}, {"target": "wasm32"}):
            with self.assertRaises(metrics.Gate):
                metrics.library_proof(proof | change, "baremetal-x64")


if __name__ == "__main__":
    unittest.main()
