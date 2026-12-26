import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import word3_metrics as metrics


class LoopEvidenceTests(unittest.TestCase):
    def test_replay_rejection_must_identify_the_intended_property(self):
        clause = metrics.LoopClause("lib.word", 8, 9, 1, "inv", "k >= 1 && k <= n", 0, 0)
        diagnostic = {"code": "E_SHADOW_REPLAY", "fn": "f", "file": "lib.word", "line": 8,
                      "col": 9, "violated": "inv ((k >= 1) && (k <= n))"}
        report = {"status": "rejected", "diagnostics": [diagnostic]}
        self.assertEqual(["E_SHADOW_REPLAY"], metrics.replay_rejection(report, clause, "f"))
        for change in ({"line": 7}, {"col": 5}, {"file": "other.word"}, {"fn": "g"},
                       {"violated": "reachable loop body"}, {"violated": "inv (k >= 0 && k <= n)"}):
            with self.subTest(change=change), self.assertRaises(metrics.Gate):
                metrics.replay_rejection(report | {"diagnostics": [diagnostic | change]}, clause, "f")

    def test_paired_mutation_keeps_measured_deletions(self):
        source = b"fn f() {\n    while i < n\n        inv i >= 0\n        dec n - i\n    { i = i + 1; }\n}"
        clauses = metrics.pair_clauses("input.word", source)
        mutation = {"before": "i = i + 1", "after": "i = i"}
        erased = metrics.erased_source(source, clauses).decode()
        expected = source.decode().replace("inv i >= 0", " " * 10).replace("dec n - i", " " * 9)
        self.assertEqual(expected.replace("i = i + 1", "i = i"), metrics.mutated_source(erased, mutation))
        for invalid in (erased * 2, erased.replace("i = i + 1", "")):
            with self.assertRaises(metrics.Gate):
                metrics.mutated_source(invalid, mutation)

    def test_pairs_require_ordinary_semantic_rejection_after_the_same_deletion(self):
        mutation = {"name": "counter", "before": "i = i + 1", "after": "i = i"}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "counter.word"
            original = b"while i < n            { i = i + 1 }"
            path.write_bytes(original)

            def check(data):
                def verify(label, *args, **kwargs):
                    self.assertIn("--no-cache", args)
                    self.assertEqual(path.read_bytes(), original.replace(b"i = i + 1", b"i = i"))
                    return data
                return metrics.rejected_after_deletion(SimpleNamespace(agent=verify), path, mutation, "trial")

            self.assertFalse(check({"ok": True}))
            for code, valid in [("E_LOOP_INV_ENTRY", True), ("E_LOOP_NO_PROGRESS", True),
                                ("E_PROOF_UNKNOWN", False), ("E_SHADOW_REPLAY", False)]:
                self.assertEqual(valid, check({"ok": False, "status": "rejected", "diagnostics": [{"code": code}]}))
            with self.assertRaises(metrics.Gate):
                check({"ok": False, "status": "rejected", "diagnostics": [{"code": "E_PARSE"}]})
            self.assertEqual(original, path.read_bytes())

    def test_one_replay_per_concrete_execution_and_clause(self):
        root = Path.cwd().resolve()
        clause = metrics.LoopClause("lib.word", 3, 5, 2, "dec", "n - i", 0, 0)
        trace = "word3-loop\tlib.word\t3\t5\tcrate::drop_i64\n"
        proof = "word3-replay\tlib.word\t3\t5\tcrate::drop_i64\t2\tdec\n"
        other = (trace + proof).replace("i64", "u8")
        valid = trace + proof + other
        _, replay = metrics.loop_evidence(valid, root, [clause])
        self.assertEqual(sum(replay.values()), 2)
        for log in ["", trace + other, trace + valid, valid + proof,
                    valid.replace("dec", "inv"), valid.replace("\t2\t", "\t1\t"),
                    valid.replace("replay\tlib.word", "replay\tother.word")]:
            with self.subTest(log=log), self.assertRaises(metrics.Gate):
                metrics.loop_evidence(log, root, [clause])

    def test_single_clause_fallback_preserves_source_and_rechecks_every_unit(self):
        source = b"fn count() {\n    while i < n\n        inv i >= 0\n        dec n - i\n    {}\n}"
        clauses = metrics.pair_clauses("input.word", source)
        data = dict(ok=True, status="proven", functions=1, cache_hits=0, proven_obligations=2,
                    trust_assumptions=[], warnings=[])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            run = metrics.Run(SimpleNamespace(suite="smoke"), None, root)
            path = run.root / "input.word"
            path.write_bytes(source)
            stored = {"input.word:2:5": ["generic_i64", "generic_u8"]}
            units = {"first": ("verify", "generic_i64"), "second": ("verify", "generic_u8")}

            def verify(name, command, unit, *flags, **options):
                self.assertIn("--no-cache", flags)
                if "WORD_LOOP_REPLAY" not in run.env:
                    return data
                requests = Path(run.env["WORD_LOOP_REPLAY"]).read_text()
                stem = f"input.word\t2\t5\t{unit}"
                log = f"word3-loop\t{stem}\n"
                for row in requests.splitlines():
                    _, _, _, ordinal, kind, predicate = row.split("\t")
                    if kind == "inv" and unit == "generic_u8":
                        return dict(ok=False, status="rejected", diagnostics=[{"code": "E_SHADOW_REPLAY"}])
                    self.assertNotIn(predicate.encode(), path.read_bytes())
                    log += f"word3-replay\t{stem}\t{ordinal}\t{kind}\n"
                (run.raw / name).write_text(log)
                run.commands.append({"stderr": name})
                return data

            with patch.object(run, "agent", verify):
                counts = metrics.measure_loops(run, clauses, units, stored)
                self.assertEqual((counts["removed"], counts["replayed"], counts["remaining_tokens"]), (1, 2, 4))
                self.assertEqual(path.read_bytes(), source.replace(b"dec n - i", b" " * 9))
                path.write_bytes(source)
                with self.assertRaisesRegex(metrics.Gate, "Stage 0 concrete loops"):
                    metrics.measure_loops(run, clauses, {"first": units["first"]}, stored)


if __name__ == "__main__":
    unittest.main()
