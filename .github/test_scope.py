import unittest

from scope import affected, scope


def package(name, *deps):
    return {"name": name, "dependencies": [{"name": dep} for dep in deps]}


class Selection(unittest.TestCase):
    packages = [
        package("word-ast"),
        package("word-hash"),
        package("word-pkg", "word-hash"),
        package("word-smt"),
        package("word-verify", "word-smt"),
        package("word-codegen-x64"),
        package("word-cli", "word-verify", "word-pkg"),
    ]

    def test_includes_transitive_consumers_and_build_id(self):
        self.assertEqual(
            affected(["crates/word-smt/src/lib.rs"], self.packages),
            ["-p", "word-cli", "-p", "word-smt", "-p", "word-verify"],
        )
        self.assertEqual(
            affected(["crates/word-codegen-x64/src/lib.rs"], self.packages),
            ["-p", "word-cli", "-p", "word-codegen-x64"],
        )

    def test_local_tests(self):
        self.assertEqual(
            affected(["crates/word-cli/tests/runtime_guards.rs"], self.packages),
            ["-p", "word-cli"],
        )

    def test_uncertain_or_shared_inputs(self):
        for path in (
            "Cargo.lock", ".github/workflows/ci.yml", "std/word-std/lib.word",
            "crates/word-ast/src/lib.rs", "crates/word-cli/src/release.rs",
            "crates/word-cli/Cargo.toml", "crates/removed/src/lib.rs",
        ):
            with self.subTest(path=path):
                self.assertEqual(
                    affected(["crates/word-cli/src/main.rs", path], self.packages),
                    ["--workspace"],
                )
        self.assertEqual(affected([], self.packages), ["--workspace"])
        self.assertEqual(scope(""), ["--workspace"])
