import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import word3_metrics as metrics


class MetricsTests(unittest.TestCase):
    def test_cache_comparisons_preserve_semantics(self):
        cold = dict(jobs=1, trust_assumptions=[], crates=[dict(cache_hits=0, fresh_queries=8,
                    verify_us=300, proven_obligations=4, diagnostics=[], lower_runs=5)])
        warm = dict(cold, jobs=2, crates=[dict(cold["crates"][0], cache_hits=4, fresh_queries=0,
                    verify_us=50, lower_runs=0)])
        expected = metrics.cache_semantics(cold, None)
        self.assertEqual(expected, metrics.cache_semantics(warm, None))
        for field, value in (("proven_obligations", 0), ("diagnostics", [{"code": "E_PROOF_UNKNOWN"}])):
            changed = dict(warm, crates=[warm["crates"][0] | {field: value}])
            self.assertNotEqual(expected, metrics.cache_semantics(changed, None))
        self.assertNotEqual(expected, metrics.cache_semantics(dict(warm, trust_assumptions=["ffi"]), None))

    def test_stage8_keeps_capture_immutable_and_requires_contract_hit(self):
        graph, _ = metrics.product_graph(metrics.ROOT)
        frozen = {"packages": sorted(set(graph) - metrics.VERIFIER_LEAVES)}
        candidate = {"packages": sorted(graph)}
        for state, hits, old in (("cold", 0, 2), ("warm", 3, 0), ("body", 2, 1), ("contract", 0, 2)):
            key = f"edit-{state}"
            frozen[key] = dict(result=dict(cache_hits=hits, proven_obligations=old))
            candidate[key] = dict(result=dict(cache_hits=1 if state == "contract" else hits,
                                              proven_obligations=2, fresh_queries=2 - min(hits, 2)))
        before = metrics.canonical(frozen)
        metrics.compare_baseline(frozen, candidate)
        self.assertEqual(before, metrics.canonical(frozen))
        for state in ("warm", "body", "contract"):
            key = f"edit-{state}"
            with self.subTest(state=state), self.assertRaises(metrics.Gate):
                metrics.compare_baseline(frozen, candidate | {key: frozen[key]})

    def test_measurements_require_five_positive_trials_and_report_overlap(self):
        samples = {side: [dict.fromkeys(("wall_ns", "compiler_ns", "compiler_share", "peak_rss_bytes"), n)
                          for n in values] for side, values in (("baseline", [8, 4, 6, 5, 7]),
                                                               ("candidate", [1, 3, 2, 5, 4]))}
        wall = metrics.compare_samples(samples)["wall_ns"]
        self.assertEqual(wall["baseline"], dict(median=6, min=4, max=8))
        self.assertEqual((wall["baseline_over_candidate"], wall["ranges"]), (2, "overlap"))
        for values in ([1, 2, 3, 4], [0, 2, 3, 4, 5]):
            with self.assertRaises(metrics.Gate):
                metrics.distribution(values)

    def invoke(self, out, *args):
        return subprocess.run([sys.executable, metrics.__file__, *args, "--out", out],
                              capture_output=True, text=True, timeout=60)

    def test_baseline_v3_is_additive_and_pins_the_original_repair(self):
        item = dict(code="E_PARSE", file="bench/word3/dx/repair.word.in", message="old",
                    line=1, col=24, fix_hint="hint", counterexample=None)
        frozen = {"before-repair": {"exit": 2, "result": item}}
        expected = metrics.baseline_diagnostics_v3(frozen)
        diagnostic = expected["before-repair"]["result"]
        self.assertEqual({key: diagnostic[key] for key in item}, item)
        self.assertNotIn("edits", item)
        self.assertEqual(diagnostic["schema"], "word.diagnostic.v3")
        self.assertEqual(diagnostic["edits"][0]["source_sha256"], metrics.REPAIR_SHA)
        self.assertEqual(diagnostic["edits"][0]["start_byte"], 22)
        for bad in ({"edits": []}, {"message": "changed"}, {"trust_assumptions": ["ffi"]}):
            with self.assertRaises(metrics.Gate):
                metrics.same(diagnostic, diagnostic | bad, "diagnostic")

    def test_edit_coordinates_are_scalars_but_offsets_are_bytes(self):
        source = "\ufeff한\r\n\te\u0301🦀".encode()
        edit = metrics.expected_edit("f.word", source, 12, 16, "", "suggested")
        self.assertEqual((edit["start_line"], edit["start_col"], edit["end_line"], edit["end_col"]),
                         (2, 4, 2, 5))
        self.assertEqual(edit["replacement"], "")
        with self.assertRaises(UnicodeDecodeError):
            metrics.expected_edit("f.word", source, 13, 16, "", "suggested")

    def test_v3_requires_diagnostics_with_legacy_fields_and_no_new_trust(self):
        item = dict(schema="word.diagnostic.v3", code="E_PARSE", message="missing delimiter", file="f.word",
                    cause="semantic", line=1, col=24, known=[], missing=None, counterexample=None,
                    trust_assumptions=[], fix_hint=None, edits=[])
        def check(data):
            return metrics.diagnostic_v3(data, "E_PARSE", "f.word", (1, 24))

        self.assertEqual(check(item), [])
        self.assertEqual(check({"diagnostics": [item]}), [])
        for bad in ({"diagnostics": []}, {"diagnostics": [item, item]}, item | {"col": 23},
                    item | {"edits": None}, item | {"trust_assumptions": ["ffi"]},
                    {key: value for key, value in item.items() if key != "fix_hint"}):
            with self.subTest(bad=bad), self.assertRaises(metrics.Gate):
                check(bad)

    def test_closure_ir_requires_one_dump_and_measurement_per_form(self):
        records = [f"word3-ir {label}\nentry @main\nword3-end\nword3-cost {label} 4 8 0 0 0 300\n"
                   for label in metrics.closure_labels()]
        output = "".join(records)
        rows, modules = metrics.closure_ir(output)
        self.assertEqual(len(rows), 12)
        self.assertEqual(modules["empty.closure"], "entry @main\n")
        for bad in (output + records[0], "".join(records[1:]), output.replace("word3-end", "", 1),
                    output.replace("4 8", "4 0", 1), output.replace("word3-cost", "lost", 1)):
            with self.assertRaises(metrics.Gate):
                metrics.closure_ir(bad)

    def test_closure_wasm_counts_code_and_stack_and_rejects_tables(self):
        header = b"\0asm\1\0\0\0"
        body = bytes.fromhex("00 23 00 41 80 01 6b 24 00 0b")
        section = bytes([10, len(body) + 2, 1, len(body)]) + body
        self.assertEqual(metrics.wasm_cost(header + section),
                         {"code_bytes": 12, "frame_bytes": [128], "body_bytes": [10]})
        for invalid in (b"", section[:-1], section + section, b"\x04\x01\x00" + section,
                        section.replace(b"\x6b", b"\x6a")):
            with self.assertRaises(metrics.Gate):
                metrics.wasm_cost(header + invalid)

    def test_range_rejection_requires_the_expected_diagnostic(self):
        case = next(c for c in metrics.ranges.writebacks() if c.name == "direct")
        metrics.range_result(case, {"status": "rejected", "diagnostics": [{"code": "E_RANGE_WRITE"}]})
        for result in ({"status": "proven"}, {"status": "rejected", "code": "E_PARSE"},
                       {"status": "rejected", "diagnostics": [{"code": "E_RANGE_WRITE"}, {"code": "E_HIR_DISAGREE"}]},
                       {"status": "rejected", "diagnostics": [{"code": "E_REFINEMENT_FAIL"}]}):
            with self.subTest(result=result), self.assertRaises(metrics.Gate):
                metrics.range_result(case, result)

    def test_slice_range_requires_checked_proof_work(self):
        case = next(c for c in metrics.ranges.ranges() if c.name == "read")
        proof = {"status": "proven", "functions": 1, "trust_assumptions": [], "eliminated_bounds_checks": 1}
        metrics.range_result(case, proof)
        for change in ({"functions": 0}, {"trust_assumptions": ["unchecked"]}, {"eliminated_bounds_checks": 0}):
            with self.subTest(change=change), self.assertRaises(metrics.Gate):
                metrics.range_result(case, proof | change)

    def test_prepared_controls_reject_each_mutation(self):
        with tempfile.TemporaryDirectory() as out:
            result = self.invoke(out, "check", "detector-controls")
            self.assertEqual(result.returncode, 0, result.stderr)
            [path] = Path(out).glob("*/report.json")
            report = json.loads(path.read_bytes())
            self.assertEqual(report["verdict"], "PASS")
            self.assertEqual(set(report["observed"]), {
                "checksum", "oracle", "cache record", "dead helper", "byte edit", "test selection",
            })
            for name, control in report["observed"].items():
                self.assertEqual(control["valid"], "accepted")
                self.assertEqual(control["mutation"], "rejected")
                self.assertTrue(control["reason"].startswith(name + ":"))

    def test_missing_inputs_and_empty_selections_fail_closed(self):
        with tempfile.TemporaryDirectory() as out:
            root = Path(out)
            reference = root / "absent"
            attempts = [
                ("check", "baseline", "--reference", reference, "--wordc", sys.executable),
                ("check", "detector-controls", "--wordc", root / "missing"),
                ("capture", "--revision", "0" * 40, "--reference", reference, "--baseline-wordc", sys.executable),
                ("check", "unregistered"),
            ]
            for args in attempts:
                result = self.invoke(out, *args)
                self.assertNotEqual(result.returncode, 0, args)
            self.assertFalse(reference.exists())
            reports = [json.loads(p.read_bytes()) for p in root.glob("*/report.json")]
            self.assertEqual(len(reports), 3)
            for report in reports:
                self.assertIn(report["verdict"], ("FAIL", "BLOCKED"))
                self.assertTrue(report["first_difference"])

    def test_normalization_preserves_diagnostic_and_work_changes(self):
        data = {"verify_us": 100, "functions": 2, "diagnostics": [
            {"code": "E_PROOF_UNKNOWN", "line": 1, "file": "/old/source.word", "cause": "unsupported_theory"},
        ]}
        old = metrics.normalize(data, Path("/old"))
        raw = json.loads(json.dumps(data).replace("/old", "/new"))
        raw["verify_us"] = 500
        self.assertEqual(old, metrics.normalize(raw, Path("/new")))
        raw["diagnostics"][0]["line"] = 2
        self.assertIn("diagnostics[0].line", metrics.first_difference(old, metrics.normalize(raw, Path("/new"))))
        self.assertIn("functions", metrics.first_difference(old, {**old, "functions": 0}))

    def test_invalid_cache_and_helper_graph_do_not_pass(self):
        payload = {"schema": 1, "key": "a", "verdict": "proven"}
        record = {"payload": payload, "checksum": metrics.digest(metrics.canonical(payload))}
        metrics.cache_record(record, "a")
        for invalid, key in ((record, "b"), ({**record, "checksum": "b"}, "a"), ({}, "a")):
            with self.assertRaisesRegex(metrics.Gate, "cache record"):
                metrics.cache_record(invalid, key)
        metrics.helpers({"main": ["helper"], "helper": ["main"]})
        with self.assertRaisesRegex(metrics.Gate, "missing helper"):
            metrics.helpers({"main": ["absent"]})
        with self.assertRaisesRegex(metrics.Gate, "dead helper"):
            metrics.helpers({"main": [], "a": ["b"], "b": ["a"]})

    def test_subcentisecond_wall_time_and_missing_samples(self):
        output = "-3404350292748359104\n6793000\n"
        err = "0.00 real\n 7979008  maximum resident set size\nword3-wall-ns=8575000\n"
        self.assertEqual(metrics.benchmark_sample("collections", output, err), (6793000, 8575000, 7979008))
        for invalid in (err.replace("8575000", "0"), err.replace("7979008", "0"), err.split("word3-")[0]):
            with self.assertRaisesRegex(metrics.Gate, "benchmark sample"):
                metrics.benchmark_sample("collections", output, invalid)
        with self.assertRaisesRegex(metrics.Gate, "benchmark sample"):
            metrics.benchmark_sample("collections", output.replace("6793000", "0"), err)
        with self.assertRaisesRegex(metrics.Gate, "checksum"):
            metrics.benchmark_sample("collections", output.replace("9104", "9105"), err)

    def test_no_suite_can_write_into_the_reference(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for path in (root, root / "child"):
                result = self.invoke(path, "check", "detector-controls", "--reference", root)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(list(root.iterdir()))

    def test_a_first_capture_must_match_the_pristine_build(self):
        builds = metrics.BASE_RELEASES["Darwin-arm64"]
        evidence = {
            "host": "Darwin-arm64", "compiler_sha256": builds["default"],
            "samples": {k: {"sha256": builds["explicit"]} for k in ("rust-clean", "rust-incremental")},
        }
        self.assertEqual(metrics.verify_capture_compiler(evidence), "default")
        evidence["compiler_sha256"] = "0" * 64
        with self.assertRaisesRegex(metrics.Gate, "BASE compiler"):
            metrics.verify_capture_compiler(evidence)
        evidence["compiler_sha256"] = builds["explicit"]
        self.assertEqual(metrics.verify_capture_compiler(evidence), "explicit")
        evidence["samples"]["rust-incremental"]["sha256"] = "1" * 64
        with self.assertRaisesRegex(metrics.Gate, "pristine rebuild"):
            metrics.verify_capture_compiler(evidence)

    def test_release_requires_consistent_builds_and_real_cargo_artifacts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            command = {"cwd": tmp, "exit": 0, "stdout": "build.out",
                       "command": ["hstn", "cargo", "--no-reuse", "build", "--frozen", "--release"]}
            artifact = {"reason": "compiler-artifact", "executable": str(root / "release/wordc"),
                        "profile": {"test": False, "opt_level": "3"},
                        "target": {"kind": ["bin"], "name": "wordc", "src_path": str(root / "crates/word-cli/src/main.rs")}}
            path = root / command["stdout"]
            path.write_text(json.dumps(artifact))
            compiler, source = "a" * 64, "b" * 64
            build = {"sha256": compiler, "source_sha256": source, "revision": "c" * 40,
                     "command": 0, "artifact": artifact["executable"]}
            data = {"host": "test", "suite": "baseline", "compiler_sha256": compiler,
                    "revision": build["revision"], "compiler_build": build, "inputs": {"candidate_sources_sha256": source}}
            compilers = {}
            metrics.check_compiler_receipt(data, root, [command], source, compilers)
            with self.assertRaisesRegex(metrics.Gate, "compiler on"):
                metrics.check_compiler_receipt({**data, "compiler_sha256": "0" * 64}, root, [command], source, compilers)
            with self.assertRaisesRegex(metrics.Gate, "candidate build"):
                metrics.check_compiler_receipt(data, root, [command], "d" * 64, compilers)
            path.write_text("")
            with self.assertRaisesRegex(metrics.Gate, "artifact count"):
                metrics.check_compiler_receipt(data, root, [command], source, compilers)

    def test_copied_candidate_is_matched_by_bytes_across_host_builds(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entry = Path("crates/word-cli/src/main.rs")
            (root / entry).parent.mkdir(parents=True)
            for name in (entry, "Cargo.toml", "Cargo.lock"):
                (root / name).touch()
            copy = root / "renamed"
            copy.write_bytes(b"explicit")

            def build(label, *args, cwd):
                mode = "explicit" if "--target=host" in args else "default"
                artifact = root / mode
                artifact.write_bytes(mode.encode())
                run.commands.append(mode)
                result = {"reason": "compiler-artifact", "executable": str(artifact),
                          "profile": {"test": False, "opt_level": "3"},
                          "target": {"kind": ["bin"], "name": "wordc", "src_path": str(cwd / entry)}}
                return 0, json.dumps(result), ""

            run = SimpleNamespace(wordc=copy, root=root / "work", triple="host", commands=[], command=build,
                                  inputs={}, env={"CARGO_TARGET_DIR": tmp},
                                  report={"compiler_sha256": metrics.digest(copy.read_bytes()), "revision": "a" * 40})
            with patch.object(metrics, "ROOT", root):
                metrics.bind_candidate(run)
                self.assertEqual(run.commands, ["default", "explicit"])
                self.assertEqual(run.report["compiler_build"]["command"], 1)
                self.assertEqual(copy.read_bytes(), b"explicit")
                run.root = root / "other"
                run.report["compiler_sha256"] = metrics.digest(b"foreign build")
                with self.assertRaisesRegex(metrics.Gate, "candidate compiler"):
                    metrics.bind_candidate(run)

    def test_loop_trace_requires_complete_coverage_and_semantic_parity(self):
        snapshot = tempfile.TemporaryDirectory()
        self.addCleanup(snapshot.cleanup)
        root = Path(snapshot.name).resolve()
        metrics.frozen_tree(root)
        expected = json.loads((metrics.CORPUS / "loops/instances.json").read_bytes())
        commands = metrics.loop_commands(metrics.loop_manifest(root))
        responses, traces = {}, {}
        for file in commands:
            key = "verify-" + Path(file).stem
            responses[key] = {"result": {"ok": file not in metrics.BAD_EXAMPLES, "functions": 1}}
            prefix = "std/" if file == "std" else file + ":"
            traces[file] = "".join(
                "word3-loop\t" + location.replace(":", "\t") + "\t" + name + "\n"
                for location, names in expected.items() if location.startswith(prefix) for name in names
            )

        def command(label, observer, action, path, *flags, exits):
            file = "std" if action == "ws" else path
            return exits[0], json.dumps({"ok": exits[0] == 0, "functions": 1}), traces[file]

        run = SimpleNamespace(root=root, observed=responses, command=command)
        self.assertEqual(metrics.instance_map(run, "observer"), expected)
        traces["std"] = ""
        with self.assertRaisesRegex(metrics.Gate, "observed loop instances"):
            metrics.instance_map(run, "observer")
        responses["verify-std"]["result"]["functions"] = 0
        with self.assertRaisesRegex(metrics.Gate, "observer parity"):
            metrics.instance_map(run, "observer")

    def test_rust_gate_rejects_missing_groups_duplicate_names_and_runtime_skips(self):
        groups = ("gate_v12", "hir_ssot", "test_command", "os_runtime", "phase2", "exec", "intrinsics")
        stderr = "".join(f"    Running tests/{g}.rs (/build/word-cli/id/out/{g}-xyz)\n" for g in groups)
        pair = "running 2 tests\ntest a ... ok\ntest b ... ok\ntest result: ok. 2 passed; 0 failed; 0 ignored;\n"
        stdout = pair * len(groups)
        with patch.object(metrics, "TARGET", "linux-x64"):
            cases = metrics.rust_cases(stdout, stderr)
            self.assertEqual(len(cases), len(groups))
            empty = "running 0 tests\ntest result: ok. 0 passed; 0 failed; 0 ignored;\n"
            with self.assertRaisesRegex(metrics.Gate, "missing Rust group"):
                metrics.rust_cases(stdout.replace(pair, empty, 1), stderr)
            with self.assertRaisesRegex(metrics.Gate, "Rust selection"):
                metrics.rust_cases(stdout.replace("test b", "test a", 1), stderr)
            run = SimpleNamespace(command=lambda *args, **kw: (0, stdout + "SKIPPED execution: no image\n", stderr))
            with self.assertRaisesRegex(metrics.Gate, "skipped Rust execution"):
                metrics.rust_gate(run, False, {"rust_cases": cases})


if __name__ == "__main__":
    unittest.main()
