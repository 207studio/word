from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from word3 import ledger


MODULE = bytes.fromhex("""
    0061736d01000000
    010401600000
    020c0103656e7604686f73740000
    030403000000
    070801046d61696e0001
    0a100308001002100310000b02000b02000b
""")


def fixture():
    start = len(MODULE) - 14

    def span(name, kind, offset, size, edges):
        return dict(name=name, owner=name, section="code", kind=kind, start=offset, end=offset + size,
                    bytes=size, relocations=[dict(offset=offset + i * 2 + 1, target=t) for i, t in enumerate(edges)])

    main = span("main", "function", start, 8, ["alloc", "free", "host"])
    helpers = [span("alloc", "helper", start + 9, 2, []), span("free", "helper", start + 12, 2, [])]
    return dict(target="wasm32", artifact_kind="wasm_module", format="wasm", file_bytes=len(MODULE),
                sections=[dict(name="headers", kind="metadata", start=0, end=start - 4, bytes=start - 4),
                          dict(name="code", kind="code", start=start - 4, end=len(MODULE), bytes=18)],
                functions=[main], helpers=helpers, startup=[], data=[], spans=[main, *helpers],
                imports=["host"], exports=["main"], roots=["main"], planned=["alloc", "free"],
                emitted=["alloc", "free"], reachable=["alloc", "free"], runtime_bytes=4, dead_runtime_bytes=0,
                dead_runtime_ratio=0, padding_bytes=0, external_bytes=0, virtual_bytes=0, unattributed_word_bytes=0,
                root_paths=[["main"], ["main", "alloc"], ["main", "free"], ["main", "host"]])


class LedgerTests(unittest.TestCase):
    def validate(self, report, data=MODULE):
        return ledger.validate(data, report, "wasm32", "wasm_module")

    def test_file_disagrees_with_consistent_helper_and_import_sets(self):
        original = fixture()
        image = self.validate(original)
        self.assertEqual({"host"}, image.imports)
        self.assertEqual({"omitted helper", "omitted import", "extra helper"}, set(ledger.controls(MODULE, original)))
        self.assertEqual(fixture(), original)

    def test_changed_call_in_file(self):
        changed = MODULE.replace(b"\x10\x02", b"\x10\x03")
        with self.assertRaisesRegex(ledger.Invalid, "call mismatch"):
            self.validate(fixture(), changed)

    def test_fake_live_helper_and_bad_ledger(self):
        for mutation in (dict(dead_runtime_bytes=2), dict(unattributed_word_bytes=1), dict(dead_runtime_ratio=None),
                         dict(roots=["main", "free"]), dict(runtime_bytes=3), dict(planned=["alloc"]),
                         dict(root_paths=[["main"]]), dict(virtual_bytes=65536)):
            with self.subTest(mutation=mutation), self.assertRaises(ledger.Invalid):
                self.validate(fixture() | mutation)
        report = fixture()
        report["functions"][0]["relocations"].pop(1)
        with self.assertRaisesRegex(ledger.Invalid, "unreachable"):
            self.validate(report)

    def test_section_gaps_overlaps_and_truncation(self):
        for delta in (-1, 1):
            report = fixture()
            report["sections"][0]["end"] += delta
            report["sections"][0]["bytes"] += delta
            with self.assertRaises(ledger.Invalid):
                self.validate(report)
        for target in ("linux-x64", "macos-arm64", "windows-x64", "wasm32", "baremetal-x64"):
            with self.subTest(target=target), self.assertRaises(ledger.Invalid):
                ledger.read(b"", target)
