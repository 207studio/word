from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import run_wave_a as wave


class WaveATests(unittest.TestCase):
    def test_width_and_context_thresholds(self):
        times = {case: 100 for case in (*wave.RECORDS, *wave.CONTEXTS)}
        times.update(stencil200=130, record20_named=300)
        self.assertEqual(wave.check_sweeps(times), {"named": 3, "closure": 1, "context": 1.3})
        for key, value in [("record20_named", 301), ("record64_closure", 301), ("stencil200", 131)]:
            with self.subTest(case=key), self.assertRaises(ValueError):
                wave.check_sweeps(times | {key: value})

    @patch.object(wave, "CASES", ("line",))
    @patch.object(wave, "source", return_value="first\n")
    @patch.object(subprocess, "run")
    def test_failed_rebuild_rejects_stale_executable(self, compile_word, source):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            args = SimpleNamespace(out=root / "out", wordc=root / "wordc", std=root / "std", peers=False)
            args.wordc.touch()
            args.std.mkdir()
            (args.std / "Word.toml").touch()
            args.out.mkdir()
            (args.out / "line").write_bytes(b"image")
            wave.build(args)
            wave.checked_manifest(args.out)

            source.return_value = "second\n"
            compile_word.side_effect = subprocess.CalledProcessError(1, "wordc")
            with self.assertRaises(subprocess.CalledProcessError):
                wave.build(args)
            self.assertEqual((args.out / "line.word").read_bytes(), b"second\n")
            with self.assertRaises(ValueError):
                wave.checked_manifest(args.out)
