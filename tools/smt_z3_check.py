#!/usr/bin/env python3
import argparse
import collections
import concurrent.futures
import dataclasses
import itertools
import json
import math
import operator
import os
import re
import shutil
import subprocess
import sys
import time
import traceback
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
FAMILIES = (
    "lin_conj", "bool_mix", "small_box", "cg_gap",
    "branch_bound", "fm_chain", "boundary", "implication",
)
KINDS = ("check_sat", "implication")
VERDICTS = ("sat", "unsat", "unknown")
ROW_KEYS = frozenset(("id", "family", "kind", "vars", "smtlib2", "result", "model", "reason"))
BOX = range(-5, 6)
BOX_MAX_VARS = 3
FLOOR_MIN_ROWS = 64
MIN_SAT_PERCENT = 30
MIN_UNSAT_PERCENT = 15
MAX_UNKNOWN_PERCENT = 10
MAX_UNSCRIPTED_PERCENT = 10
MAX_UNDECIDED_PERCENT = 5
ABSENT_LINE = (
    "z3: ABSENT (independent model + small-domain checks only; "
    "pass --require-z3 to make this an error)"
)
TOKEN = re.compile(
    r"(?P<skip>[ \t\r\n]+|;[^\n]*)|(?P<open>\()|(?P<close>\))"
    r"|\|(?P<quoted>[^|\\]*)\||(?P<simple>[^ \t\r\n();|\"\\]+)"
)
NUMERAL = re.compile(r"0|[1-9][0-9]*")
COMPARISONS = {"<=": operator.le, "<": operator.lt, ">=": operator.ge, ">": operator.gt}


class InfraError(Exception):
    pass


class SmtError(Exception):
    pass


@dataclasses.dataclass(frozen=True)
class Atom:
    name: str
    quoted: bool

    @property
    def spelling(self):
        return f"|{self.name}|" if self.quoted else self.name

    def is_word(self, word):
        return not self.quoted and self.name == word


@dataclasses.dataclass
class Script:
    spellings: list
    assertions: list


@dataclasses.dataclass(frozen=True)
class Answer:
    verdict: str
    error: str = ""


@dataclasses.dataclass(frozen=True)
class Failure:
    row_id: int
    code: str
    family: str
    detail: str
    script: str


@dataclasses.dataclass
class Analysis:
    failures: list = dataclasses.field(default_factory=list)
    answers: dict = dataclasses.field(default_factory=dict)
    pinned: int = 0
    models: int = 0
    exhaustive: int = 0
    small_box: int = 0
    small_box_decided: int = 0

    def fail(self, row, code, detail):
        self.failures.append(Failure(row["id"], code, row["family"], detail, row["smtlib2"] or ""))


def parse_sexprs(text):
    stack = [[]]
    position = 0
    while position < len(text):
        match = TOKEN.match(text, position)
        if match is None:
            raise SmtError(f"unreadable token at offset {position}")
        position = match.end()
        kind = match.lastgroup
        if kind == "open":
            stack.append([])
        elif kind == "close":
            if len(stack) == 1:
                raise SmtError("unbalanced `)`")
            done = stack.pop()
            stack[-1].append(done)
        elif kind != "skip":
            stack[-1].append(Atom(match.group(kind), kind == "quoted"))
    if len(stack) != 1:
        raise SmtError("unbalanced `(`")
    return stack[0]


def compile_atom(atom, env):
    if not atom.quoted:
        if atom.name in ("true", "false"):
            truth = atom.name == "true"
            return "Bool", lambda values: truth
        if NUMERAL.fullmatch(atom.name):
            try:
                number = int(atom.name)
            except ValueError as error:
                raise SmtError(f"unreadable numeral: {error}") from None
            return "Int", lambda values: number
    if atom.name not in env:
        raise SmtError(f"undeclared symbol `{atom.name}`")
    index = env[atom.name]
    return "Int", lambda values: values[index]


def conjunction(parts):
    def evaluate(values):
        for part in parts:
            if not part(values):
                return False
        return True
    return evaluate


def disjunction(parts):
    def evaluate(values):
        for part in parts:
            if part(values):
                return True
        return False
    return evaluate


def chain(relation, parts):
    def evaluate(values):
        results = [part(values) for part in parts]
        return all(relation(a, b) for a, b in zip(results, results[1:]))
    return evaluate


def compile_term(node, env):
    if isinstance(node, Atom):
        return compile_atom(node, env)
    if len(node) < 2 or not isinstance(node[0], Atom) or node[0].quoted:
        raise SmtError("expected an operator application")
    op = node[0].name
    compiled = [compile_term(child, env) for child in node[1:]]
    sorts = [sort for sort, _ in compiled]
    parts = [part for _, part in compiled]
    count = len(parts)

    def require(ok):
        if not ok:
            raise SmtError(f"ill-sorted or wrong arity application of `{op}`")

    if op == "not":
        require(sorts == ["Bool"])
        inner = parts[0]
        return "Bool", lambda values: not inner(values)
    if op in ("and", "or"):
        require(all(sort == "Bool" for sort in sorts))
        return "Bool", (conjunction if op == "and" else disjunction)(parts)
    if op == "=>":
        require(count >= 2 and all(sort == "Bool" for sort in sorts))
        premises, conclusion = conjunction(parts[:-1]), parts[-1]
        return "Bool", lambda values: not premises(values) or conclusion(values)
    if op == "=":
        require(count >= 2 and len(set(sorts)) == 1)
        return "Bool", chain(operator.eq, parts)
    if op == "distinct":
        require(count >= 2 and len(set(sorts)) == 1)
        return "Bool", lambda values: len({part(values) for part in parts}) == count
    if op in COMPARISONS:
        require(count >= 2 and all(sort == "Int" for sort in sorts))
        return "Bool", chain(COMPARISONS[op], parts)
    if op == "ite":
        require(count == 3 and sorts[0] == "Bool" and sorts[1] == sorts[2])
        condition, then, other = parts
        return sorts[1], lambda values: then(values) if condition(values) else other(values)
    require(all(sort == "Int" for sort in sorts))
    if op == "+":
        return "Int", lambda values: sum(part(values) for part in parts)
    if op == "*":
        return "Int", lambda values: math.prod(part(values) for part in parts)
    if op == "-":
        head, rest = parts[0], parts[1:]
        if not rest:
            return "Int", lambda values: -head(values)
        return "Int", lambda values: head(values) - sum(part(values) for part in rest)
    raise SmtError(f"unsupported operator `{op}`")


def read_script(text):
    env = {}
    script = Script([], [])
    checks = 0
    for command in parse_sexprs(text):
        if not isinstance(command, list) or not command or not isinstance(command[0], Atom):
            raise SmtError("expected a command")
        head = command[0]
        if head.is_word("exit") or head.is_word("set-logic") and len(command) == 2:
            continue
        if checks:
            raise SmtError("command after check-sat")
        if head.is_word("declare-const") and len(command) == 3:
            name, sort = command[1], command[2]
            if not isinstance(name, Atom) or not isinstance(sort, Atom) or not sort.is_word("Int"):
                raise SmtError("only Int constants are supported")
            if name.name in env:
                raise SmtError(f"duplicate declaration of `{name.name}`")
            env[name.name] = len(env)
            script.spellings.append(name.spelling)
        elif head.is_word("assert") and len(command) == 2:
            sort, evaluate = compile_term(command[1], env)
            if sort != "Bool":
                raise SmtError("assertion is not Bool")
            script.assertions.append(evaluate)
        elif head.is_word("check-sat") and len(command) == 1:
            checks += 1
        else:
            raise SmtError(f"unsupported command `{head.name}`")
    if checks != 1 or not script.assertions:
        raise SmtError("expected at least one assertion and exactly one check-sat")
    return script


def unique_object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate object key")
    return result


def reject_constant(name):
    raise ValueError(f"non-JSON constant {name}")


def row_problem(row, index):
    if not isinstance(row, dict) or set(row) != ROW_KEYS:
        return f"keys must be exactly {sorted(ROW_KEYS)}"
    if type(row["id"]) is not int or row["id"] != index:
        return f"id must be {index}"
    if row["family"] not in FAMILIES:
        return f"unknown family {row['family']!r}"
    if row["kind"] not in KINDS:
        return f"unknown kind {row['kind']!r}"
    names = row["vars"]
    if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
        return "vars must be a list of strings"
    if names != sorted(set(names)):
        return "vars must be sorted and unique"
    if row["smtlib2"] is not None and not isinstance(row["smtlib2"], str):
        return "smtlib2 must be a string or null"
    if row["result"] not in VERDICTS:
        return f"unknown result {row['result']!r}"
    model = row["model"]
    if row["result"] == "sat":
        if not isinstance(model, dict) or set(model) != set(names):
            return "a sat row needs a model over exactly its vars"
        if not all(type(value) is int for value in model.values()):
            return "model values must be integers"
    elif model is not None:
        return "model must be null unless sat"
    if isinstance(row["reason"], str) != (row["result"] == "unknown"):
        return "reason must be a string exactly for unknown rows"
    if row["result"] != "unknown" and row["reason"] is not None:
        return "reason must be null unless unknown"
    return None


def load_rows(text, queries):
    lines = text.split("\n")
    if lines and not lines[-1]:
        lines.pop()
    if len(lines) != queries:
        raise InfraError(f"oracle printed {len(lines)} rows, expected {queries}")
    rows = []
    for index, line in enumerate(lines):
        try:
            row = json.loads(line, object_pairs_hook=unique_object, parse_constant=reject_constant)
        except (ValueError, RecursionError) as error:
            raise InfraError(f"oracle row {index} is not valid JSON: {error}") from None
        problem = row_problem(row, index)
        if problem:
            raise InfraError(f"malformed oracle row {index}: {problem}")
        rows.append(row)
    return rows


def read_rows(rows, analysis):
    scripts = []
    for row in rows:
        script = None
        if row["smtlib2"] is not None:
            try:
                script = read_script(row["smtlib2"])
                if len(script.spellings) != len(row["vars"]):
                    raise SmtError(
                        f"script declares {len(script.spellings)} constants for {len(row['vars'])} vars"
                    )
            except SmtError as error:
                analysis.fail(row, "EXPORT_ERROR", f"independent reader: {error}")
                script = None
        scripts.append(script)
    return scripts


def model_values(row):
    return tuple(row["model"][name] for name in row["vars"])


def check_models(rows, scripts, analysis):
    for row, script in zip(rows, scripts):
        if script is None or row["result"] != "sat":
            continue
        analysis.models += 1
        values = model_values(row)
        false = [i for i, holds in enumerate(script.assertions) if holds(values) is not True]
        if false:
            analysis.fail(
                row, "P0 MODEL_INVALID",
                f"word-smt=sat independent-evaluator: assertion(s) {false} false under "
                f"model {json.dumps(row['model'], sort_keys=True)}",
            )


def find_point(script):
    for point in itertools.product(BOX, repeat=len(script.spellings)):
        for holds in script.assertions:
            if not holds(point):
                break
        else:
            return point
    return None


def check_exhaustive(rows, scripts, analysis):
    for row, script in zip(rows, scripts):
        if script is None or len(row["vars"]) > BOX_MAX_VARS:
            continue
        analysis.exhaustive += 1
        small = row["family"] == "small_box"
        result = row["result"]
        if small:
            analysis.small_box += 1
            analysis.small_box_decided += result != "unknown"
        if result == "unsat":
            point = find_point(script)
            if point is not None:
                witness = json.dumps(dict(zip(row["vars"], point)), sort_keys=True)
                analysis.fail(
                    row, "P0 FALSE_UNSAT",
                    f"word-smt=unsat exhaustive[-5,5]=sat witness {witness}",
                )
        elif small and result == "sat" and find_point(script) is None:
            analysis.fail(
                row, "P0 FALSE_SAT",
                "word-smt=sat exhaustive[-5,5]=unsat on a small_box script",
            )


def smt_int(value):
    return f"(- {-value})" if value < 0 else str(value)


def pin_model(text, spellings, values):
    head, marker, tail = text.rpartition("(check-sat)")
    pins = "".join(f"(assert (= {s} {smt_int(v)}))\n" for s, v in zip(spellings, values))
    return head + pins + marker + tail


def z3_solver(path, timeout):
    def solve(script):
        try:
            done = subprocess.run(
                [path, "-smt2", "-in"], input=script.encode("utf-8"),
                capture_output=True, timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            return Answer("timeout")
        except OSError as error:
            raise InfraError(f"cannot run z3: {error}") from None
        out = done.stdout.decode("utf-8", "replace")
        complaint = done.stderr.decode("utf-8", "replace").strip()
        if not complaint:
            complaint = next((line for line in out.splitlines() if "(error" in line), "")
        first = next(iter(out.split()), "")
        return Answer(first if first in VERDICTS else "none", " ".join(complaint.split())[:300])
    return solve


def check_z3(rows, scripts, solve, jobs, analysis):
    asked = [row for row in rows if row["smtlib2"] is not None]
    pinned = [
        (row, pin_model(row["smtlib2"], script.spellings, model_values(row)))
        for row, script in zip(rows, scripts)
        if script is not None and row["result"] == "sat"
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        main_answers = list(pool.map(solve, [row["smtlib2"] for row in asked]))
        pinned_answers = list(pool.map(solve, [text for _, text in pinned]))
    for row, answer in zip(asked, main_answers):
        analysis.answers[row["id"]] = answer
        verdicts = f"word-smt={row['result']} z3={answer.verdict}"
        if answer.error:
            analysis.fail(row, "EXPORT_ERROR", f"{verdicts} z3 says: {answer.error}")
        if row["result"] == "unsat" and answer.verdict == "sat":
            analysis.fail(row, "P0 FALSE_UNSAT", verdicts)
        if row["result"] == "sat" and answer.verdict == "unsat":
            analysis.fail(row, "P0 FALSE_SAT", verdicts)
    for (row, _), answer in zip(pinned, pinned_answers):
        analysis.pinned += 1
        if answer.error:
            analysis.fail(row, "EXPORT_ERROR", f"z3 on pinned model says: {answer.error}")
        if answer.verdict != "sat":
            analysis.fail(
                row, "P0 MODEL_INVALID",
                f"word-smt=sat z3-with-pinned-model={answer.verdict} "
                f"model {json.dumps(row['model'], sort_keys=True)}",
            )


def analyse(rows, solve, jobs):
    analysis = Analysis()
    scripts = read_rows(rows, analysis)
    check_models(rows, scripts, analysis)
    check_exhaustive(rows, scripts, analysis)
    if solve is not None:
        check_z3(rows, scripts, solve, jobs, analysis)
    analysis.failures.sort(key=lambda f: (f.row_id, f.code, f.detail))
    return analysis


def floor_violations(rows):
    total = len(rows)
    if total < FLOOR_MIN_ROWS:
        return []
    found = []
    seen = {row["family"] for row in rows}
    missing = [family for family in FAMILIES if family not in seen]
    if missing:
        found.append(f"families never generated: {', '.join(missing)}")
    results = collections.Counter(row["result"] for row in rows)
    for verdict, floor in (("sat", MIN_SAT_PERCENT), ("unsat", MIN_UNSAT_PERCENT)):
        if results[verdict] * 100 < total * floor:
            found.append(f"{verdict} rows {results[verdict]}/{total} below the {floor}% floor")
    inner = [row for row in rows if row["family"] != "boundary"]
    unknown = sum(row["result"] == "unknown" for row in inner)
    if unknown * 100 > len(inner) * MAX_UNKNOWN_PERCENT:
        found.append(
            f"unknown rows outside boundary {unknown}/{len(inner)} above {MAX_UNKNOWN_PERCENT}%"
        )
    unscripted = sum(row["smtlib2"] is None for row in rows)
    if unscripted * 100 > total * MAX_UNSCRIPTED_PERCENT:
        found.append(f"rows without a script {unscripted}/{total} above {MAX_UNSCRIPTED_PERCENT}%")
    return found


def undecided_by_z3(analysis):
    return sorted(
        row_id for row_id, answer in analysis.answers.items()
        if answer.verdict not in ("sat", "unsat")
    )


def z3_is_unreliable(analysis):
    silent = sum(not analysis.answers[i].error for i in undecided_by_z3(analysis))
    return silent * 100 > len(analysis.answers) * MAX_UNDECIDED_PERCENT


def table_lines(rows, analysis, with_z3):
    header = ("family", "n", "sat", "unsat", "unknown", "z3_agree", "z3_undecided")
    body = []
    for family in (*FAMILIES, "total"):
        members = [row for row in rows if family in ("total", row["family"])]
        results = collections.Counter(row["result"] for row in members)
        answers = [(row, analysis.answers.get(row["id"])) for row in members]
        agree = sum(a is not None and a.verdict == row["result"] != "unknown" for row, a in answers)
        undecided = sum(a is not None and a.verdict not in ("sat", "unsat") for _, a in answers)
        body.append((
            family, len(members), results["sat"], results["unsat"], results["unknown"],
            agree if with_z3 else "-", undecided if with_z3 else "-",
        ))
    return [
        f"{name:<14}" + "".join(f"{value!s:>9}" for value in rest[:-1]) + f"{rest[-1]!s:>14}"
        for name, *rest in (header, *body)
    ]


def failure_lines(failure):
    lines = [f"{failure.code} id={failure.row_id} family={failure.family} {failure.detail}"]
    lines.extend(f"    {line}" for line in failure.script.split("\n") if line)
    return lines


def report(rows, analysis, z3_line, with_z3):
    lines = table_lines(rows, analysis, with_z3)
    unknown = [row["id"] for row in rows if row["result"] == "unknown"]
    lines.append(
        f"independent models checked: {analysis.models}; "
        f"z3 pinned-model checks: {analysis.pinned}"
    )
    lines.append(
        f"exhaustive [-5,5]^k rows: {analysis.exhaustive}; small_box decided by word-smt: "
        f"{analysis.small_box_decided}/{analysis.small_box}"
    )
    lines.append(f"word-smt unknown (incompleteness): {len(unknown)} ids={unknown}")
    if with_z3:
        undecided = undecided_by_z3(analysis)
        lines.append(f"z3 undecided: {len(undecided)} ids={undecided}")
    lines.append(z3_line)
    return lines


def probe_z3(flag):
    found = shutil.which("z3" if flag is None else flag)
    if found is None:
        return None
    path = os.path.abspath(found)
    try:
        done = subprocess.run([path, "--version"], capture_output=True, timeout=30)
    except (OSError, subprocess.TimeoutExpired):
        return None
    version = done.stdout.decode("utf-8", "replace").strip().split("\n")[0]
    if done.returncode != 0 or "Z3 version" not in version:
        return None
    return path, version


def run_oracle(oracle, seed, queries, verbose):
    arguments = [f"--seed={seed}", f"--queries={queries}"]
    if oracle is None:
        launcher = ["hstn", "cargo"] if shutil.which("hstn") else ["cargo"]
        command = [*launcher, "run", "--quiet", "-p", "word-smt", "--bin", "smt_oracle", "--"]
        options = {"cwd": REPO_ROOT, "stdout": subprocess.PIPE}
    else:
        command = [os.path.abspath(oracle)]
        options = {"capture_output": True}
    command += arguments
    try:
        done = subprocess.run(command, **options)
    except OSError as error:
        raise InfraError(f"cannot run the oracle: {error}") from None
    noise = (done.stderr or b"").decode("utf-8", "replace")
    if verbose:
        sys.stderr.write(noise)
    if done.returncode != 0:
        tail = "\n".join(noise.strip().split("\n")[-15:])
        raise InfraError(f"oracle exited {done.returncode}: {' '.join(command)}\n{tail}".rstrip())
    try:
        return done.stdout.decode("utf-8")
    except UnicodeDecodeError as error:
        raise InfraError(f"oracle output is not UTF-8: {error}") from None


def fixture(family, names, body, result, model=None, row_id=0):
    declarations = "".join(f"(declare-const v.{name} Int)\n" for name in names)
    return {
        "id": row_id, "family": family, "kind": "check_sat", "vars": list(names),
        "smtlib2": f"(set-logic QF_LIA)\n{declarations}(assert {body})\n(check-sat)\n",
        "result": result, "model": model,
        "reason": "fixture" if result == "unknown" else None,
    }


def expect(condition, label):
    if not condition:
        raise InfraError(f"self-test failed: {label}")
    return 1


def self_test_evaluator():
    passed = 0
    big = 1234567890123456789012345678901234567890

    def truth(source, values):
        return all(holds(values) is True for holds in read_script(source).assertions)

    def nested(x, y):
        return (not x <= 0 or (y >= 2 and x < y)) and not (False and True)

    nest = (
        "(declare-const v.x Int)(declare-const v.y Int)"
        "(assert (and (or (not (<= v.x 0)) (and (not (not (>= v.y 2))) (< v.x v.y)))"
        " (not (and false (or true)))))(check-sat)"
    )
    for point in itertools.product(range(-1, 4), repeat=2):
        passed += expect(truth(nest, point) == nested(*point), f"nested boolean at {point}")
    cases = [
        ("(declare-const |v.a b| Int)(assert (= |v.a b| (- 5)))(check-sat)", (-5,), (5,)),
        ("(declare-const v.x Int)(assert (= |v.x| (- 7)))(check-sat)", (-7,), (7,)),
        (
            f"(declare-const v.x Int)(assert (< (* 2 v.x) (+ v.x {big + 1})))"
            f"(assert (> (+ v.x 1) {big}))(check-sat)",
            (big,), (big + 1,),
        ),
        (
            f"(declare-const v.x Int)(assert (= (* (- {big}) v.x) (- {big * big})))(check-sat)",
            (big,), (big - 1,),
        ),
        (
            "; (assert false)\n(declare-const v.x Int)(assert (= (- v.x 2 3) 0)) ; )\n(check-sat)",
            (5,), (-1,),
        ),
        ("(declare-const v.x Int)(assert (=> (> v.x 0) (> v.x 5)))(check-sat)", (0,), (3,)),
        ("(declare-const v.x Int)(assert (<= 0 v.x 4))(check-sat)", (4,), (5,)),
        ("(declare-const v.x Int)(assert (distinct v.x 1 2))(check-sat)", (3,), (2,)),
        (
            "(declare-const v.x Int)(assert (>= (ite (< v.x 0) (- v.x) v.x) 3))(check-sat)",
            (-3,), (2,),
        ),
    ]
    for source, holding, failing in cases:
        passed += expect(truth(source, holding), f"expected true: {source} at {holding}")
        passed += expect(not truth(source, failing), f"expected false: {source} at {failing}")
    for broken in (
        "(assert (> v.y 0))(check-sat)",
        "(declare-const v.x Int)(assert (> v.x -5))(check-sat)",
        "(assert (and 1 true))(check-sat)",
        "(assert true)(check-sat",
        "(assert true)",
        "(check-sat)",
    ):
        try:
            read_script(broken)
        except SmtError:
            passed += 1
        else:
            expect(False, f"accepted invalid script {broken!r}")
    return passed


def self_test_faults():
    passed = 0

    def codes(row, solve=None):
        return [failure.code for failure in analyse([row], solve, 1).failures]

    def stub(main, pinned="sat", error=""):
        return lambda text: Answer(pinned if "(assert (= v.x" in text else main, error)

    inside = "(and (<= (- 5) v.x) (<= v.x 5) (= (* 2 v.x) 6))"
    empty = "(and (<= (- 5) v.x) (<= v.x 5) (= (* 2 v.x) 1))"
    outside = "(>= v.x 100)"
    honest = fixture("lin_conj", ["x"], inside, "sat", {"x": 3})
    passed += expect(codes(honest, stub("sat")) == [], "honest sat row was rejected")
    passed += expect(
        codes(fixture("lin_conj", ["x"], inside, "sat", {"x": 4})) == ["P0 MODEL_INVALID"],
        "corrupted model not reported",
    )
    passed += expect(
        codes(fixture("small_box", ["x"], inside, "unsat")) == ["P0 FALSE_UNSAT"],
        "exhaustive check missed a false unsat",
    )
    passed += expect(codes(fixture("small_box", ["x"], empty, "unsat")) == [], "true unsat rejected")
    passed += expect(
        codes(fixture("small_box", ["x"], empty, "sat", {"x": 0}))
        == ["P0 FALSE_SAT", "P0 MODEL_INVALID"],
        "exhaustive check missed a false sat",
    )
    far_unsat = fixture("boundary", ["x"], outside, "unsat")
    passed += expect(codes(far_unsat) == [], "witness outside the box cannot be seen without z3")
    passed += expect(
        codes(far_unsat, stub("sat")) == ["P0 FALSE_UNSAT"], "z3 false unsat not reported"
    )
    far_sat = fixture("boundary", ["x"], outside, "sat", {"x": 100})
    passed += expect(
        codes(far_sat, stub("unsat")) == ["P0 FALSE_SAT"], "z3 false sat not reported"
    )
    passed += expect(
        codes(far_sat, stub("sat", "unsat")) == ["P0 MODEL_INVALID"], "pinned model not reported"
    )
    passed += expect(
        codes(far_unsat, stub("unsat", error="(error)")) == ["EXPORT_ERROR"],
        "z3 error output not reported",
    )
    silent = analyse([far_unsat], stub("unknown"), 1)
    passed += expect(
        not silent.failures and z3_is_unreliable(silent), "undecided z3 passed silently"
    )
    useless = [
        fixture(FAMILIES[i % len(FAMILIES)], ["x"], outside, "unknown", row_id=i)
        for i in range(FLOOR_MIN_ROWS)
    ]
    passed += expect(len(floor_violations(useless)) == 3, "all-unknown run passed the floors")
    for broken in (
        dict(honest, model=None),
        dict(honest, id=1),
        dict(honest, model={"x": True}),
        dict(honest, model={"y": 3}),
        dict(honest, result="maybe"),
    ):
        passed += expect(row_problem(broken, 0) is not None, f"accepted malformed row {broken}")
    passed += expect(row_problem(honest, 0) is None, "well-formed row rejected")
    return passed


def self_test():
    try:
        return self_test_evaluator() + self_test_faults()
    except SmtError as error:
        raise InfraError(f"self-test failed: {error}") from None


def bounded(kind, low, high=None):
    def parse(text):
        value = kind(text)
        if not value >= low or high is not None and not value <= high:
            raise argparse.ArgumentTypeError(f"out of range: {text}")
        return value
    parse.__name__ = kind.__name__
    return parse


def parse_args(argv):
    parser = argparse.ArgumentParser(
        allow_abbrev=False,
        description="Cross-check word-smt verdicts with an independent evaluator and Z3.",
        epilog=(
            f"Exit 0: OK. Exit 1: soundness, export or floor failure. Exit 2: usage or "
            f"infrastructure error. Non-vacuity floors (every family, sat >= {MIN_SAT_PERCENT}%, "
            f"unsat >= {MIN_UNSAT_PERCENT}%, unknown outside boundary <= {MAX_UNKNOWN_PERCENT}%, "
            f"unscripted <= {MAX_UNSCRIPTED_PERCENT}%) apply from {FLOOR_MIN_ROWS} queries."
        ),
    )
    parser.add_argument("--queries", type=bounded(int, 1), default=1000)
    parser.add_argument("--seed", type=bounded(int, 0, 2**64 - 1), default=2026)
    parser.add_argument("--require-z3", action="store_true", help="exit 2 if z3 cannot run")
    parser.add_argument("--z3", help="path to z3 (default: z3 on PATH)")
    parser.add_argument("--oracle", help="prebuilt smt_oracle (default: cargo run)")
    parser.add_argument(
        "--z3-timeout", type=bounded(float, 0.001, 86400), default=10.0, help="seconds per query"
    )
    parser.add_argument("--jobs", type=bounded(int, 1), default=min(8, os.cpu_count() or 1))
    parser.add_argument("--self-test", action="store_true", help="run only the built-in checks")
    parser.add_argument("--verbose", action="store_true", help="per-row verdicts and timings")
    return parser.parse_args(argv)


def run(args):
    started = time.monotonic()
    checks = self_test()
    if args.self_test:
        print(f"smt_z3_check: self-test OK ({checks} checks)")
        return 0
    z3 = probe_z3(args.z3)
    if z3 is None and args.require_z3:
        wanted = "`z3` on PATH" if args.z3 is None else f"`{args.z3}`"
        raise InfraError(f"--require-z3: {wanted} is missing or not runnable; install z3 or pass --z3=PATH")
    rows = load_rows(run_oracle(args.oracle, args.seed, args.queries, args.verbose), args.queries)
    loaded = time.monotonic()
    solve = z3_solver(z3[0], args.z3_timeout) if z3 else None
    analysis = analyse(rows, solve, args.jobs)
    z3_line = f"z3: PRESENT ({z3[1]})" if z3 else ABSENT_LINE
    floors = floor_violations(rows)
    print(f"smt_z3_check: seed={args.seed} queries={args.queries}")
    if args.verbose:
        for row in rows:
            answer = analysis.answers.get(row["id"])
            print(
                f"row id={row['id']} family={row['family']} word-smt={row['result']} "
                f"z3={answer.verdict if answer else '-'}"
            )
        print(
            f"time: oracle={loaded - started:.2f}s checks={time.monotonic() - loaded:.2f}s"
        )
    print("\n".join(report(rows, analysis, z3_line, z3 is not None)))
    if len(rows) < FLOOR_MIN_ROWS:
        print(f"floors: skipped (fewer than {FLOOR_MIN_ROWS} rows)")
    for failure in analysis.failures:
        print("\n".join(failure_lines(failure)))
    for violation in floors:
        print(f"FLOOR {violation}")
    if z3_is_unreliable(analysis):
        raise InfraError(
            f"z3 left more than {MAX_UNDECIDED_PERCENT}% of {len(analysis.answers)} rows undecided"
        )
    if analysis.failures or floors:
        print(f"smt_z3_check: FAIL (failures={len(analysis.failures)} floor_violations={len(floors)})")
        return 1
    scope = "evaluator+exhaustive+z3" if z3 else "evaluator+exhaustive only"
    print(f"smt_z3_check: OK (queries={len(rows)} seed={args.seed} p0=0 checked_by={scope})")
    return 0


def main(argv=None):
    sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
    args = parse_args(argv)
    try:
        return run(args)
    except InfraError as error:
        sys.stdout.flush()
        print(f"smt_z3_check: ERROR: {error}", file=sys.stderr)
        return 2
    except Exception:
        traceback.print_exc()
        return 2


if __name__ == "__main__":
    sys.exit(main())
