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
import tempfile
import time
import traceback
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LIA_FAMILIES = (
    "lin_conj", "bool_mix", "small_box", "cg_gap",
    "branch_bound", "fm_chain", "boundary", "implication",
)
LOGICS = {
    "QF_LIA": LIA_FAMILIES,
    "QF_NIA": ("square", "product", "index_2d", "quadratic"),
    "QF_ALIA": ("store_same", "store_diff"),
    "QF_BV": ("xor_cancel", "low_mask", "shift_bound", "high_bits"),
    "LIA": ("bounded_forall", "bounded_exists"),
    "ALIA": ("quantified_frame",),
}
FAMILIES = tuple(itertools.chain.from_iterable(LOGICS.values()))
THEORIES = FAMILIES[len(LIA_FAMILIES):]
KINDS = ("check_sat", "implication")
VERDICTS = ("sat", "unsat", "unknown")
ROW_KEYS = frozenset(("id", "family", "kind", "vars", "smtlib2", "result", "model", "reason"))
WORD_KEYS = (ROW_KEYS - {"result", "model", "reason"}) | {"word"}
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
    sorts: list
    logic: str = ""
    signed: set = dataclasses.field(default_factory=set)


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
        source = row.get("word", "")
        script = (source + "\n" if source else "") + (row["smtlib2"] or "")
        self.failures.append(Failure(row["id"], code, row["family"], detail, script))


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


CONST_ARRAY = parse_sexprs("(as const (Array Int Int))")[0]


def compile_atom(atom, env):
    if not atom.quoted:
        if re.fullmatch(r"#x[0-9a-fA-F]+", atom.name):
            number = int(atom.name[2:], 16)
            return 4 * (len(atom.name) - 2), lambda values: number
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
    index, sort = env[atom.name]
    return sort, lambda values: values[index]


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


def compile_quantifier(node, env):
    universal = node[0].is_word("forall")
    if (len(node) != 3 or not isinstance(node[1], list) or len(node[1]) != 1
            or not isinstance(node[1][0], list) or len(node[1][0]) != 2):
        raise SmtError("expected one bounded integer binder")
    name, sort = node[1][0]
    if not isinstance(name, Atom) or name.name in env or read_sort(sort) != "Int":
        raise SmtError("invalid integer binder")
    body = node[2]
    if not isinstance(body, list) or len(body) != 3 or body[0] != Atom("=>" if universal else "and", False):
        raise SmtError("missing quantifier guard")
    guard = body[1]
    if not isinstance(guard, list) or len(guard) != 3 or guard[0] != Atom("and", False):
        raise SmtError("missing finite range")
    lower, upper = guard[1:]
    if (not all(isinstance(limit, list) and len(limit) == 3 for limit in (lower, upper))
            or lower[0] != Atom("<=", False) or lower[2] != name or upper[1] != name
            or upper[0] not in (Atom("<", False), Atom("<=", False))
            or not all(isinstance(n, Atom) and NUMERAL.fullmatch(n.spelling) and len(n.spelling) <= 10
                       for n in (lower[1], upper[2]))):
        raise SmtError("unsupported quantifier bounds")
    lo, end = int(lower[1].name), int(upper[2].name) + int(upper[0].is_word("<="))
    if end - lo > 64:
        raise SmtError("quantifier domain exceeds evaluator budget")
    sort, holds = compile_term(body[2], {**env, name.name: (len(env), "Int")})
    if sort != "Bool":
        raise SmtError("quantifier body is not Bool")
    combine = all if universal else any
    return "Bool", lambda values: combine(holds((*values, i)) for i in range(lo, end))


def compile_term(node, env):
    if isinstance(node, Atom):
        return compile_atom(node, env)
    if len(node) == 2 and node[0] == CONST_ARRAY:
        sort, initial = compile_term(node[1], env)
        if sort != "Int":
            raise SmtError("expected an integer array initializer")
        return "Array", lambda values: lambda index: initial(values)
    if len(node) < 2 or not isinstance(node[0], Atom) or node[0].quoted:
        raise SmtError("expected an operator application")
    op = node[0].name
    if op in ("forall", "exists"):
        return compile_quantifier(node, env)
    compiled = [compile_term(child, env) for child in node[1:]]
    sorts = [sort for sort, _ in compiled]
    parts = [part for _, part in compiled]
    count = len(parts)

    def require(ok):
        if not ok:
            raise SmtError(f"ill-sorted or wrong arity application of `{op}`")

    if op == "store":
        require(sorts == ["Array", "Int", "Int"])
        array, key, value = parts
        return "Array", lambda v: lambda i: value(v) if key(v) == i else array(v)(i)
    if op == "select":
        require(sorts == ["Array", "Int"])
        array, key = parts
        return "Int", lambda v: array(v)(key(v))
    if op in ("bvxor", "bvand", "bvshl", "bvlshr", "bvashr", "bvult", "bvule", "bvsle", "bvsub"):
        width = sorts[0]
        require(isinstance(width, int) and sorts == [width, width])
        left, right = parts
        if op == "bvsub":
            return width, lambda v: (left(v) - right(v)) % (1 << width)
        if op == "bvsle":
            sign = 1 << (width - 1)
            return "Bool", lambda v: (left(v) ^ sign) <= (right(v) ^ sign)
        if op in ("bvult", "bvule"):
            return "Bool", chain(operator.lt if op == "bvult" else operator.le, parts)
        if op == "bvshl":
            def shift(v):
                amount = right(v)
                return 0 if amount >= width else (left(v) << amount) & ((1 << width) - 1)
            return width, shift
        if op == "bvashr":
            sign = 1 << (width - 1)
            mask = (1 << width) - 1

            def arithmetic_shift(v):
                signed = (left(v) ^ sign) - sign
                return (signed >> right(v)) & mask

            return width, arithmetic_shift
        operation = {"bvxor": operator.xor, "bvand": operator.and_, "bvlshr": operator.rshift}[op]
        return width, lambda v: operation(left(v), right(v))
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
        require(count >= 2 and len(set(sorts)) == 1 and sorts[0] != "Array")
        return "Bool", chain(operator.eq, parts)
    if op == "distinct":
        require(count >= 2 and len(set(sorts)) == 1 and sorts[0] != "Array")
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


def read_sort(sort):
    if isinstance(sort, Atom) and sort.is_word("Int"):
        return "Int"
    if (isinstance(sort, list) and len(sort) == 3 and all(isinstance(s, Atom) for s in sort)
            and sort[0].is_word("_") and sort[1].is_word("BitVec")
            and sort[2].spelling in ("8", "16", "32", "64")):
        return int(sort[2].name)
    raise SmtError("unsupported constant sort")


def read_script(text):
    env = {}
    script = Script([], [], [])
    checks = 0
    for command in parse_sexprs(text):
        if not isinstance(command, list) or not command or not isinstance(command[0], Atom):
            raise SmtError("expected a command")
        head = command[0]
        if head.is_word("exit"):
            continue
        if checks:
            raise SmtError("command after check-sat")
        if head.is_word("set-logic") and len(command) == 2 and isinstance(command[1], Atom):
            if script.logic or env or script.assertions:
                raise SmtError("misplaced set-logic")
            script.logic = command[1].spelling
        elif head.is_word("declare-const") and len(command) == 3:
            name, sort = command[1], read_sort(command[2])
            if not isinstance(name, Atom):
                raise SmtError("expected a constant name")
            if name.name in env:
                raise SmtError(f"duplicate declaration of `{name.name}`")
            env[name.name] = len(env), sort
            script.spellings.append(name.spelling)
            script.sorts.append(sort)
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


def row_problem(row, index, pending=False):
    keys = WORD_KEYS if pending else ROW_KEYS
    if not pending and isinstance(row, dict) and row.get("family") in THEORIES:
        keys = ROW_KEYS | {"word"}
    if not isinstance(row, dict) or set(row) != keys:
        return f"keys must be exactly {sorted(keys)}"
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
    if pending:
        if not isinstance(row["word"], str) or not row["word"] or not row["smtlib2"]:
            return "expected both WORD and SMT-LIB2 sources"
        if row["kind"] != "implication" or not names:
            return "expected an implication with inputs"
        return None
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
        pending = isinstance(row, dict) and row.get("family") in THEORIES
        problem = row_problem(row, index, pending)
        if problem:
            raise InfraError(f"malformed oracle row {index}: {problem}")
        rows.append(row)
    return rows


def word_result(row, status, report):
    if not isinstance(report, dict):
        raise InfraError(f"invalid wordc response for row {row['id']}")
    if (status == 0 and report.get("ok") is True and report.get("status") == "proven"
            and report.get("functions") == 1 and report.get("proven_obligations", 0) > 0
            and report.get("cache_hits") == 0 and not report.get("diagnostics")
            and not report.get("warnings") and not report.get("trust_assumptions")):
        return "unsat", None, None
    diagnostics = report.get("diagnostics", [])
    if (status == 1 and report.get("ok") is False and report.get("status") == "rejected"
            and isinstance(diagnostics, list) and len(diagnostics) == 1
            and isinstance(diagnostics[0], dict)):
        diag = diagnostics[0]
        if diag.get("fn") == "f" and diag.get("code") == "E_POSTCOND_FAIL":
            model = diag.get("counterexample")
            if diag.get("cause") == "real_counterexample" and isinstance(model, dict):
                return "sat", {k: model[k] for k in row["vars"] if k in model}, None
            return "unknown", None, str(diag.get("cause"))
    raise InfraError(f"unexpected wordc response for row {row['id']} (exit {status}): {report}")


def verify_theories(rows, wordc, jobs):
    pending = [row for row in rows if "word" in row]
    if not pending:
        return
    with tempfile.TemporaryDirectory(prefix="smt-word-") as directory:
        def verify(row):
            path = Path(directory) / f"case_{row['id']}.word"
            path.write_text(row["word"], encoding="utf-8")
            try:
                done = subprocess.run(
                    [wordc, "verify", path, "--format=agent", "--no-cache"],
                    capture_output=True, cwd=directory, timeout=30,
                )
                report = json.loads(done.stdout, object_pairs_hook=unique_object,
                                    parse_constant=reject_constant)
            except (OSError, ValueError, subprocess.TimeoutExpired) as error:
                raise InfraError(f"cannot verify row {row['id']} with {wordc}: {error}") from None
            result, model, reason = word_result(row, done.returncode, report)
            resolved = dict(row, result=result, model=model, reason=reason)
            problem = row_problem(resolved, row["id"])
            if problem:
                raise InfraError(f"malformed wordc result for row {row['id']}: {problem}")
            return resolved

        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            for row in pool.map(verify, pending):
                rows[row["id"]] = row


def read_rows(rows, analysis):
    scripts = []
    for row in rows:
        script = None
        if row["smtlib2"] is not None:
            try:
                script = read_script(row["smtlib2"])
                if row["family"] not in LOGICS.get(script.logic, ()):
                    raise SmtError(f"unexpected logic {script.logic!r}")
                if len(script.spellings) != len(row["vars"]):
                    raise SmtError("declaration count does not match row variables")
                if row["family"] in THEORIES and script.spellings != [f"v.{name}" for name in row["vars"]]:
                    raise SmtError("declarations do not match row variables")
                if any((sort != "Int") != (script.logic == "QF_BV") for sort in script.sorts):
                    raise SmtError("declaration sort does not match logic")
                if script.logic == "QF_BV" and "word" in row:
                    params = row["word"].partition(")")[0]
                    for name, width in zip(row["vars"], script.sorts):
                        decl = re.search(rf"\b{re.escape(name)}\s*:\s*([iu]){width}\b", params)
                        if not decl:
                            raise SmtError(f"WORD parameter {name} does not match BitVec {width}")
                        if decl[1] == "i":
                            script.signed.add(name)
            except SmtError as error:
                analysis.fail(row, "EXPORT_ERROR", f"independent reader: {error}")
                script = None
        scripts.append(script)
    return scripts


def model_values(row, script):
    values = []
    for name, sort in zip(row["vars"], script.sorts):
        value = row["model"][name]
        if sort != "Int":
            lower = -(1 << (sort - 1)) if name in script.signed else 0
            if not lower <= value < lower + (1 << sort):
                return None
            value %= 1 << sort
        values.append(value)
    return tuple(values)


def check_models(rows, scripts, analysis):
    models = []
    for row, script in zip(rows, scripts):
        if script is None or row["result"] != "sat":
            continue
        analysis.models += 1
        values = model_values(row, script)
        if values is None:
            analysis.fail(row, "P0 MODEL_INVALID", "model value outside declared integer range")
            continue
        models.append((row, script, values))
        false = [i for i, holds in enumerate(script.assertions) if holds(values) is not True]
        if false:
            analysis.fail(
                row, "P0 MODEL_INVALID",
                f"word-smt=sat independent-evaluator: assertion(s) {false} false under "
                f"model {json.dumps(row['model'], sort_keys=True)}",
            )
    return models


def find_point(script):
    domains = [BOX if sort == "Int" else range(6) for sort in script.sorts]
    for point in itertools.product(*domains):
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


def pin_model(text, script, values):
    head, marker, tail = text.rpartition("(check-sat)")
    pins = ""
    for name, sort, v in zip(script.spellings, script.sorts, values):
        literal = smt_int(v) if sort == "Int" else f"(_ bv{v} {sort})"
        pins += f"(assert (= {name} {literal}))\n"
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
        if not complaint and done.returncode:
            complaint = f"z3 exited {done.returncode}"
        first = next(iter(out.split()), "")
        return Answer(first if first in VERDICTS else "none", " ".join(complaint.split())[:300])
    return solve


def check_z3(rows, models, solve, jobs, analysis):
    asked = [row for row in rows if row["smtlib2"] is not None]
    pinned = [
        (row, pin_model(row["smtlib2"], script, values))
        for row, script, values in models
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
    models = check_models(rows, scripts, analysis)
    check_exhaustive(rows, scripts, analysis)
    if solve is not None:
        check_z3(rows, models, solve, jobs, analysis)
    for row in rows:
        if row["family"] in THEORIES:
            if row["result"] == "unknown":
                analysis.fail(row, "WORD_UNDECIDED", row["reason"])
            answer = analysis.answers.get(row["id"])
            if answer and answer.verdict not in ("sat", "unsat"):
                analysis.fail(row, "Z3_UNDECIDED", answer.verdict)
    analysis.failures.sort(key=lambda f: (f.row_id, f.code, f.detail))
    return analysis


def floor_violations(rows):
    found = []
    if len(rows) < FLOOR_MIN_ROWS:
        return found
    extended = len(rows) // 5
    for family in THEORIES:
        seen = [row["result"] for row in rows if row["family"] == family]
        if len(seen) < extended // len(THEORIES):
            found.append(f"too few {family} queries: {len(seen)}")
        if extended >= 2 * len(THEORIES) and not {"sat", "unsat"} <= set(seen):
            found.append(f"{family} needs both sat and unsat")
    lia = [row for row in rows if row["family"] in LIA_FAMILIES]
    if len(lia) != len(rows) - extended:
        found.append(f"unexpected QF_LIA count {len(lia)}/{len(rows)}")
    return found + lia_floor_violations(lia)


def lia_floor_violations(rows):
    total = len(rows)
    found = []
    seen = {row["family"] for row in rows}
    missing = [family for family in LIA_FAMILIES if family not in seen]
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


def z3_is_unreliable(analysis, rows):
    def unreliable(answers):
        silent = sum(not a.error and a.verdict not in ("sat", "unsat") for a in answers)
        return silent * 100 > len(answers) * MAX_UNDECIDED_PERCENT

    lia = [analysis.answers[row["id"]] for row in rows
           if row["family"] in LIA_FAMILIES and row["id"] in analysis.answers]
    return unreliable(analysis.answers.values()) or unreliable(lia)


def table_lines(rows, analysis, with_z3):
    header = ("family", "n", "sat", "unsat", "unknown", "z3_agree", "z3_undecided")
    body = []
    for family in (*FAMILIES, *LOGICS, "total"):
        group = LOGICS.get(family, (family,))
        members = [row for row in rows if family == "total" or row["family"] in group]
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
        f"exhaustive [-5,5]^k rows (unsigned BV [0,5]): {analysis.exhaustive}; small_box decided by word-smt: "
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


def build_oracle():
    target = Path.home() / ".cache" / "cargo-target-word"
    try:
        cargo = subprocess.check_output(["rustup", "which", "cargo"], text=True).strip()
        env = dict(os.environ, HSTN_CARGO=cargo, CARGO_TARGET_DIR=str(target),
                   RUSTFLAGS="-D warnings", CARGO_BUILD_JOBS="2")
        subprocess.run(
            ["hstn", "cargo", "build", "--quiet", "--bin", "smt_oracle", "--bin", "wordc"],
            check=True, cwd=REPO_ROOT, env=env,
        )
    except (OSError, subprocess.CalledProcessError) as error:
        raise InfraError(f"cannot build the oracle and wordc: {error}; specify --oracle and --wordc") from None
    return target / "debug" / "smt_oracle"


def run_oracle(oracle, seed, queries, verbose):
    command = [os.path.abspath(oracle), f"--seed={seed}", f"--queries={queries}", "--mixed"]
    try:
        done = subprocess.run(command, capture_output=True)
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
    for width in (8, 16, 32, 64):
        modulus = 1 << width
        for op in ("bvashr", "bvlshr"):
            script = read_script(
                "".join(f"(declare-const {var} (_ BitVec {width}))" for var in ("x", "k", "y"))
                + f"(assert (= ({op} x k) y))(check-sat)"
            )
            for x in (-8, -9, -1, -modulus // 2, 0, modulus // 2 - 1):
                value = x if op == "bvashr" else x % modulus
                for k in range(width + 1):
                    expected = value // (1 << k) % modulus
                    passed += expect(script.assertions[0]((x % modulus, k, expected)),
                                     f"{op} {width}: {x} >> {k}")
    cases = [
        ("(declare-const x (_ BitVec 8))(assert (bvsle (bvsub x #x01) #x00))(check-sat)",
         (0,), (128,)),
        ("(declare-const v.x Int)(assert (= (* v.x v.x) 81))(check-sat)", (-9,), (8,)),
        (
            "(declare-const v.x Int)"
            "(assert (= (select (store ((as const (Array Int Int)) 5) 2 9) v.x) 5))(check-sat)",
            (1,), (2,),
        ),
        (
            "(declare-const v.x (_ BitVec 8))"
            "(assert (= (bvlshr (bvshl v.x #x01) #x01) #x01))(check-sat)",
            (129,), (130,),
        ),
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
        "(assert (bvule #x01 #x0002))(check-sat)",
        "(assert (= (select 1 2) 3))(check-sat)",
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
    for logic, family, sort, body in (
        ("QF_NIA", "square", "Int", "(= (* v.x v.x) 81)"),
        ("QF_ALIA", "store_same", "Int",
         "(= (select (store ((as const (Array Int Int)) 0) 9 1) v.x) 1)"),
        ("QF_BV", "low_mask", "(_ BitVec 16)", "(= (bvand v.x #x00ff) #x0009)"),
        ("LIA", "bounded_forall", "Int", "(forall ((i Int)) (=> (and (<= 9 i) (<= i 9)) (= i v.x)))"),
        ("LIA", "bounded_exists", "Int", "(exists ((i Int)) (and (and (<= 9 i) (< i 10)) (= i v.x)))"),
        ("ALIA", "quantified_frame", "Int", "(forall ((i Int)) (=> (and (<= 0 i) (< i 2)) "
         "(= (select (store ((as const (Array Int Int)) 9) 1 v.x) i) 9)))"),
    ):
        row = fixture(family, ["x"], body, "sat", {"x": 9})
        row["smtlib2"] = (
            f"(set-logic {logic})(declare-const v.x {sort})(assert {body})(check-sat)"
        )
        rejected = dict(row, result="unsat", model=None)
        passed += expect(codes(row, stub("sat")) == [], f"{logic} valid model rejected")
        passed += expect(codes(row, stub("unsat")) == ["P0 FALSE_SAT"], f"{logic} false sat")
        passed += expect(codes(rejected, stub("sat")) == ["P0 FALSE_UNSAT"], f"{logic} false unsat")
        passed += expect(codes(rejected, stub("unknown")) == ["Z3_UNDECIDED"], f"{logic} Z3 unknown")
        passed += expect(codes(dict(row, model={"x": 8})) == ["P0 MODEL_INVALID"], f"{logic} witness")
    for width in (8, 16, 32, 64):
        bits = (1 << width) - 8
        for prefix, value, invalid in (("i", -8, bits), ("u", bits, -8)):
            ty = f"{prefix}{width}"
            row = fixture("shift_bound", ["x"], "", "sat", {"x": value})
            row["word"] = f"fn f(x: {ty}) -> {ty} {{ ret x >> 1 }}"
            row["smtlib2"] = (
                f"(set-logic QF_BV)(declare-const v.x (_ BitVec {width}))"
                f"(assert (= v.x #x{bits:0{width // 4}x}))(check-sat)"
            )
            passed += expect(codes(row, stub("sat")) == [], f"{ty} model representation")
            passed += expect(codes(dict(row, model={"x": invalid})) == ["P0 MODEL_INVALID"],
                             f"{ty} accepted a value outside the declared range")
            wrong = dict(row, word=row["word"].replace(ty, "i16" if width == 8 else "i8"))
            passed += expect(codes(wrong) == ["EXPORT_ERROR"], f"{ty} declaration width mismatch")
    diag = {"fn": "f", "code": "E_POSTCOND_FAIL", "cause": "unconfirmed_counterexample"}
    report = {"ok": False, "status": "rejected", "diagnostics": [diag]}
    verdict, model, reason = word_result(honest, 1, report)
    unresolved = dict(honest, family="square", result=verdict, model=model, reason=reason,
                      smtlib2=honest["smtlib2"].replace("QF_LIA", "QF_NIA"))
    passed += expect(codes(unresolved) == ["WORD_UNDECIDED"], "unconfirmed witness counted")
    diag.update(cause="real_counterexample", counterexample={"x": 3, "a[0]": 7})
    passed += expect(word_result(honest, 1, report) == ("sat", {"x": 3}, None), "input projection")
    diag["code"] = "E_INT_OVERFLOW"
    try:
        word_result(honest, 1, report)
    except InfraError:
        passed += 1
    else:
        expect(False, "unrelated diagnostic counted as a counterexample")
    passed += expect(
        codes(far_unsat, stub("unsat", error="(error)")) == ["EXPORT_ERROR"],
        "z3 error output not reported",
    )
    silent = analyse([far_unsat], stub("unknown"), 1)
    passed += expect(
        not silent.failures and z3_is_unreliable(silent, [far_unsat]), "undecided z3 passed silently"
    )
    useless = [
        fixture(LIA_FAMILIES[i % len(LIA_FAMILIES)], ["x"], outside, "unknown", row_id=i)
        for i in range(FLOOR_MIN_ROWS)
    ]
    passed += expect(len(lia_floor_violations(useless)) == 3, "all-unknown run passed the floors")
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
        description="Cross-check word-smt and wordc with an independent evaluator and Z3.",
        epilog=(
            f"Exit 0: OK. Exit 1: soundness, export or floor failure. Exit 2: usage or "
            f"infrastructure error. Non-vacuity floors (every family, sat >= {MIN_SAT_PERCENT}%, "
            f"unsat >= {MIN_UNSAT_PERCENT}%, unknown outside boundary <= {MAX_UNKNOWN_PERCENT}%, "
            f"unscripted <= {MAX_UNSCRIPTED_PERCENT}%) apply to QF_LIA from {FLOOR_MIN_ROWS} queries. "
            f"Every fifth query uses wordc. From {10 * len(THEORIES)} queries each extended family must have both verdicts."
        ),
    )
    parser.add_argument("--queries", type=bounded(int, 1), default=1000)
    parser.add_argument("--seed", type=bounded(int, 0, 2**64 - 1), default=2026)
    parser.add_argument("--require-z3", action="store_true", help="exit 2 if z3 cannot run")
    parser.add_argument("--z3", help="path to z3 (default: z3 on PATH)")
    parser.add_argument("--oracle", help="prebuilt smt_oracle (default: build smt_oracle and wordc with hstn)")
    parser.add_argument("--wordc", help="WORD verifier (default: $WORDC or sibling of smt_oracle)")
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
    oracle = Path(args.oracle) if args.oracle else build_oracle()
    rows = load_rows(run_oracle(oracle, args.seed, args.queries, args.verbose), args.queries)
    directory = oracle.parent
    wordc = Path(args.wordc or os.environ.get("WORDC") or directory / "wordc").resolve()
    verify_theories(rows, wordc, args.jobs)
    loaded = time.monotonic()
    solve = z3_solver(z3[0], args.z3_timeout) if z3 else None
    analysis = analyse(rows, solve, args.jobs)
    z3_line = f"z3: PRESENT ({z3[1]})" if z3 else ABSENT_LINE
    floors = floor_violations(rows)
    print(f"smt_z3_check: seed={args.seed} queries={args.queries}")
    if any(row["family"] in THEORIES for row in rows):
        print(f"wordc: {wordc} (verify --no-cache)")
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
    if z3_is_unreliable(analysis, rows):
        raise InfraError(
            f"z3 left more than {MAX_UNDECIDED_PERCENT}% of all or QF_LIA queries undecided"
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
