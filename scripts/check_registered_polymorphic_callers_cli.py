#!/usr/bin/env python3
"""Replay generated polymorphic target lists in installed and declaration contexts on PostgreSQL 16.15.

Parse and Describe expose the target descriptor independently of first
use. Compare the same calls against a registry alone, a definition with a
caller, and for PL/pgSQL an invocation with the real validator snapshot.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_polymorphic_target_callers import reports, snapshot, status
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_targets_cli import plan
from check_polymorphic_search_path_cli import assurance, typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import observe

PRIOR = "209c1ff26b2021b6921767f36056276ab8496a666ac4f36f70c682c567d260c6"
INPUTS = "103ac215beb10c7fed315b504d43ab45bb6f9d664efbc9493ecada0ed321eb08"
SYNTAX = "414b681c4529508f634f4cf018ba3e27fe4cd0c2781fd592eb6b3a548bf641c7"
NATIVE = "d917e2737e1520a07721842b91fd3ae8c9eed109f2a853b8db70bca4e871920d"
BEFORE = "66bdd6540b673099bdf04f8df93f10776f267e186023ea2383bf9244e0753338"
RETAINED = "4405dee986f9790d92afd12d982a9c8939495e08a9e01a7b3f5a4b18cdb27210"
OTHER = "CREATE FUNCTION public.peer_fn(i integer) RETURNS integer LANGUAGE sql AS 'SELECT i'"
BODIES = (
    ("plus", "anyelement", "anyelement", "x + 3"),
    ("pair", "anyelement", "anyarray", "ARRAY[x + 3, x + 7]"),
    ("scalar", "anyelement", "anyelement", "x"),
    ("first", "anyarray", "anyelement", "x[1]"),
    ("array", "anyarray", "anyarray", "x"),
)


def variants(language, shape, array):
    # Give argument types independently of the parser, including positions
    # that must fail before any earlier target invokes its body.
    a = ("ARRAY[17, 3]", "integer[]") if array else ("17", "integer")
    b = ("ARRAY[5.25, 6.5]", "numeric[]") if array else ("5.25", "numeric")
    flag = ("ARRAY[TRUE,FALSE]", "boolean[]") if array else ("TRUE", "boolean")
    unknown, missing = ("NULL", "42804"), ("", "42883")
    null = ("NULL::" + a[1], a[1])
    yield "plain", (a, b)
    yield "repeat", (b, a, b)
    yield "peer", (b, a)
    yield "typed-null", (null, a)
    yield "strict-null", (a, null)
    yield "strict-boolean", (("NULL::" + flag[1], flag[1]), b)
    yield "boolean", (flag, a)
    yield "untyped", (a, unknown)
    yield "unknown-first", (unknown, missing)
    yield "arity-first", (missing, unknown)
    yield "before-body", (flag, unknown)
    if shape in ("plus", "pair"):
        yield "strict-operator", (a, flag)
        yield "jsonb", (("NULL::jsonb", "jsonb"), a)
        if language == "plpgsql":
            overflow = ("2147483647", "integer")
            yield "overflow", (overflow, a)
            yield "before-overflow", (overflow, unknown)
    if array:
        yield "nonarray", (a, ("7", "42883"))
    elif shape == "pair":
        yield "no-array-type", (("ARRAY[1, 2]", "42704"), a)
    elif shape == "scalar":
        yield "array-elements", (("ARRAY[1, 2]", "integer[]"), ("ARRAY[3.5, 4.5]", "numeric[]"))


def cases():
    for language, name in (("sql", "polyf"), ("plpgsql", "f1")):
        for shape, arg, result, expr in BODIES:
            body = "SELECT " + expr if language == "sql" else f"BEGIN RETURN {expr}; END"
            for kind, args in variants(language, shape, arg == "anyarray"):
                strict = " STRICT" if kind.startswith("strict-") else ""
                decl = (f"CREATE FUNCTION {name}(x {arg}) RETURNS {result} LANGUAGE {language}"
                        f"{strict} AS '{body}'")
                items = []
                for i, (value, _) in enumerate(args):
                    prefix = "public." if kind in ("repeat", "peer") and i == 0 else ""
                    alias = ' AS "Dup"' if kind == "repeat" and i < 2 else ""
                    items.append(f"{prefix}{name}({value}){alias}")
                path = ["pg_catalog", "public"] if kind in ("peer", "strict-null") else ["public"]
                yield dict(language=language, name=name, shape=shape, kind=kind, strict=bool(strict),
                           args=args, path=path, definition=decl, caller="SELECT " + ", ".join(items))


def inputs(binary, case):
    definition, caller = case["definition"], case["caller"]
    written = typed(binary, definition)["canonical"]
    printed = typed(binary, caller)["canonical"]
    name = sql_identifier(case["name"])
    installed = written.replace(name, "public." + name, 1)
    require(installed != written, (case, written))
    entries = [OTHER, installed] if case["kind"] == "peer" else [installed]
    schema = dict(tables=[], routineRegistry=dict(searchPath=case["path"], definitions=entries))
    return schema, [(definition, caller), (written, printed)]


def native(db, case, form, caller):
    # Distinguish the creation namespace from the caller's explicit path.
    setup = form.rstrip(";") + "; "
    if case["kind"] == "peer":
        setup += OTHER + "; "
    setup += "SET LOCAL search_path TO " + ", ".join(case["path"])
    planned, result = plan(db, setup, caller), observe(db, setup, caller)
    problem = next((t for _, t in case["args"] if t.isdigit()), None)
    entered = case["shape"] in ("plus", "pair") and case["kind"] in ("boolean", "strict-operator", "jsonb")
    if case["kind"] == "overflow":
        require(result["sqlstate"] == "22003" and len(planned) == 2, (case, planned, result))
        return planned, result
    require(result["sqlstate"] == (problem or ("42883" if entered else "00000")), (case, planned, result))
    if problem:
        require(planned == problem, (case, planned))
    elif entered:
        position = 1 if case["strict"] else 0
        operand = case["args"][position][1]
        require(planned[position][1] == (operand + "[]" if case["shape"] == "pair" else operand)
                and f"{operand} + integer" in result["primary"], (case, planned, result))
    else:
        require(planned == result["fields"] and len(result["rows"]) == 1, (case, planned, result))
    return planned, result


def query_reports(binary, tmp, registry, definition, caller, state):
    stmt, direct, executable = reports(binary, tmp, registry, caller)
    schema = dict(registry, routineNamedCall=caller)
    if state is not None:
        schema["languageRoutineState"] = state
    proc, contract, checked = reports(binary, tmp, schema, definition)
    checks = [direct, executable, contract, checked]
    if state is not None:
        # Without a validator snapshot the two interfaces put the
        # creation and invocation judgments under opposite outer keys.
        del schema["languageRoutineState"]
        tmp.write_text(json.dumps(schema))
        plain = typed(binary, definition, tmp)
        require(plain["ast"] == proc["ast"] and plain["canonical"] == proc["canonical"], definition)
        left, right = [assurance(binary, definition, level, tmp) for level in ("contract", "checked")]
        creation, body = dict(plain["static"]), dict(left)
        declared = body.pop("creationAssurance")
        require(creation.pop("bodyAssurance") == body and creation == declared,
                (definition, caller, plain["static"], left))
        checks.extend([left, right])
    return (stmt["ast"], proc["ast"], stmt["canonical"], proc["canonical"]), checks


def check_targets(case, planned, report):
    bound = not isinstance(planned, str)
    require(report["stage"] == ("bodies" if bound else "arguments"), (case, report))
    for i, ((value, ty), slot) in enumerate(zip(case["args"], report["targets"], strict=True)):
        lookup, call = slot["routineLookup"], slot["namedCall"]
        require(lookup["schema"] == "public" and lookup["name"] == case["name"]
                and lookup["searchPath"] == ["pg_catalog", "public"], (case, slot))
        if case["kind"] == "peer":
            path = slot["concreteInvocation"]
            require(path["candidateCount"] == 1 and path["otherRoutineNames"] == ["peer_fn"]
                    and path["suppliedPath"] == case["path"], (case, slot))
        null = value.startswith("NULL::")
        skip = case["strict"] and null
        if ty.isdigit():
            require(call["sqlstate"] == ty and "selectedCall" not in slot and "strictSkip" not in slot,
                    (case, slot))
        else:
            require(call["stage"] == "bound" and call["inputTypes"] == [ty] and call["nullInputs"] == [null]
                    and call["positions"] == [0] and slot["strictSkip"] == skip, (case, slot))
            if bound:
                col = slot["selectedCall"]
                require([col["name"], col["type"]] == planned[i] and not col["setReturning"], (case, slot, planned))
        if case["language"] == "plpgsql" and bound:
            entry = dict(stage="strict-bypass" if skip else "body-entry")
            if i == 0 and case["kind"] == "overflow":
                entry = dict(stage="body-execution", sqlstate="22003")
            require(slot["plpgsqlTarget"] == entry, (case, slot))
        else:
            require("plpgsqlTarget" not in slot, (case, slot))


def pending(why):
    return dict(status="unsupported", evidence="none", code=why)


def verify(case, observed, checks, *, prior=False):
    planned, result = observed
    left, right, decl, other, *plain = checks
    code = result["sqlstate"]
    # Overflow is an execution error at an already well-typed target.
    success = code in ("00000", "22003")
    expected = ["valid", "checked"] if success else ["invalid", "rejected"]
    valid = ["declarative-derivation", "checker-acceptance"]
    if prior:
        require(status(left) == pending("function_signature") and
                status(right) == dict(status="rejected", evidence="none", code="expanded.rejected"),
                (case, left, right))
    if case["language"] == "plpgsql":
        require([decl["status"], other["status"]] == ["valid", "checked"]
                and [decl["evidence"], other["evidence"]] == valid
                and decl["stage"] == other["stage"] == "plpgsql-creation"
                and decl["outputRoutine"] == other["outputRoutine"]
                and decl["outputRoutine"]["strict"] == case["strict"], (case, decl))
        procedure = decl["outputRoutine"]
        decl, other = decl["bodyAssurance"], other["bodyAssurance"]
        if prior:
            require(all(status(d) == pending("routine_polymorphic_invocation") for d in (decl, other))
                    and all(status(d) == pending("routine_named_call") for d in plain), (case, decl, plain))
            return
        registration = dict(schema="public", name=case["name"], inputOids=procedure["args"],
                            resultOid=procedure["result"], strict=case["strict"], targets=len(case["args"]))
        require(decl["registeredCaller"] == other["registeredCaller"] == registration
                and all(d["stage"] == "plpgsql-body" for d in (decl, other, *plain)), (case, decl))
        for reply, expected_create in zip(plain, ("valid", "checked"), strict=True):
            creation = reply["creationAssurance"]
            cert = creation["registryRegistration"]
            require(creation["status"] == expected_create and cert["candidateCount"] == 1
                    and creation["outputRoutine"] == procedure
                    and cert["callerPath"] == case["path"] and cert["targetCount"] == len(case["args"])
                    and cert["compiled"] and cert["registryCompiled"], (case, creation))
    docs = [decl, other] if prior else [left, right, decl, other, *plain]
    require([d["status"] for d in docs] == expected * (len(docs) // 2), (case, observed, [status(d) for d in docs]))
    for i, doc in enumerate(docs):
        require(doc["externalConditions"] and doc["targetList"] == decl["targetList"]
                and doc["evidence"] == (valid[i % 2] if success else "none")
                and status(doc)["code"] == (None if success else "postgresql." + code), (case, observed, doc))
    check_targets(case, planned, decl["targetList"])
    if not prior and success:
        names = {"integer": "int32", "boolean": "bool"}
        cols = [dict(name=n, type=names.get(t, t), nullable=True) for n, t in planned]
        require(all(d["outputColumns"] == cols and d["outputCollations"] == [None] * len(cols)
                    and d["catalogUnchanged"] for d in (left, right)), (case, planned, left, right))


def competing(binary, db, tmp, state, batch):
    """Two incompatible execution failures cannot certify a unique first error."""
    findings = []
    for case in batch:
        if case["kind"] != "overflow":
            continue
        for args in ("f1(2147483647), f1(TRUE)", "f1(TRUE), f1(2147483647)"):
            registry, forms = inputs(binary, dict(case, caller="SELECT " + args))
            answers = []
            for definition, caller in forms:
                shape = plan(db, definition, caller)
                result = observe(db, definition, caller)
                require(isinstance(shape, list) and result["sqlstate"] in ("22003", "42883"),
                        (definition, caller, shape, result))
                _, docs = query_reports(binary, tmp, registry, definition, caller, state)
                left, right, first, second, *plain = docs
                bodies = [first["bodyAssurance"], second["bodyAssurance"], *plain]
                require(left["status"] == "unsupported" and right["status"] in ("unsupported", "rejected")
                        and all(d["status"] == "unsupported" for d in bodies)
                        and all("targetList" not in d for d in (left, right, *bodies)), (case, caller, docs))
                answers.append((shape, result, [status(d) for d in docs]))
            require(answers[0] == answers[1], (forms, answers))
            findings.append((forms, answers[0]))
    return findings


def run(binary, bins, tmp, prior):
    parser, server = digest(binary), digest(bins / "postgres")
    batch = list(cases())
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    require(len(batch) == len({(c["definition"], c["caller"]) for c in batch}) == 130
            and fingerprint(batch) == INPUTS, ("changed query matrix", fingerprint(batch)))
    syntax, outcomes, checks, before, retained = [], [], [], [], []
    stages, states, standalone, pl, sql = (Counter() for _ in range(5))
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute("SET LOCAL search_path TO public")
        validator = snapshot(db)
        for case in batch:
            registry, forms = inputs(binary, case)
            state = validator if case["language"] == "plpgsql" else None
            results = []
            for definition, caller in forms:
                observed = native(db, case, definition, caller)
                args = tmp, registry, definition, caller, state
                tree, docs = query_reports(binary, *args)
                require(tree[2:] == (forms[1][1], forms[1][0]), (case, tree[2:]))
                verify(case, observed, docs)
                if prior:
                    old, baseline = query_reports(prior, *args)
                    verify(case, observed, baseline, prior=True)
                    require(old == tree, ("changed AST", case))
                    before.append(baseline)
                checks.append(docs)
                if state is None:
                    retained.append(docs[2:])
                results.append((tree, observed, docs[0]["targetList"]))
            require(results[0] == results[1], ("changed round trip", case, results))
            tree, observed, report = results[0]
            syntax.append(tree)
            outcomes.append(observed)
            code = observed[1]["sqlstate"]
            states[code] += 1
            stages[report["stage"]] += 1
            standalone[docs[0]["status"]] += 1
            if state is not None:
                pl[docs[2]["bodyAssurance"]["status"]] += 1
            else:
                sql[docs[2]["status"]] += 1
        controls = competing(binary, db, tmp, validator, batch)
    require(digest(binary) == parser and digest(bins / "postgres") == server and
            (not prior or digest(prior) == PRIOR), "changed executables")
    require(fingerprint(syntax) == SYNTAX and fingerprint(outcomes) == NATIVE
            and fingerprint(retained) == RETAINED and (not prior or fingerprint(before) == BEFORE),
            ("changed syntax, native or previous reports", *map(fingerprint, (syntax, outcomes, retained, before))))
    require(standalone == {"valid": 70, "invalid": 60} and pl == {"valid": 36, "invalid": 31}
            and sql == {"valid": 34, "invalid": 29} and len(controls) == 4, (standalone, pl, sql))
    # Count each pair once for SELECT and once for its definition. The
    # second PL/pgSQL caller environment is a separately reported control.
    return dict(serverVersion=160015, binarySha256=parser, postgresSha256=server, driverSha256=digest(Path(__file__)),
                priorBinarySha256=PRIOR, priorReportsSha256=BEFORE, retainedReportsSha256=RETAINED,
                inputsSha256=INPUTS, syntaxSha256=SYNTAX, nativeSha256=NATIVE, reportsSha256=fingerprint(checks),
                pairs=len(batch), distinctCallers=len({c["caller"] for c in batch}), contexts=2*len(batch),
                standalone=standalone, plpgsqlWithValidator=pl, retainedSqlInvocations=sql,
                resolved=sum(standalone.values()) + sum(pl.values()), retained=sum(sql.values()), deferred=0,
                nativeStates=states, stages=stages, staticallyValidWithExecutionError={"22003": states["22003"]},
                nativeChecks=2*len(batch), describeChecks=2*len(batch), assuranceChecks=sum(map(len, checks)),
                typedChecks=sum(map(len, checks)) // 2,
                separatePlpgsqlWithoutValidator=pl, separateCompetingFailures=len(controls),
                competingFailuresSha256=fingerprint(controls))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args.binary, args.local_bin, Path(folder) / "catalog.json", args.prior_binary)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["pairs"], "polymorphic pairs, standalone", result["standalone"],
          "PL/pgSQL invocations", result["plpgsqlWithValidator"], "SQL invocations", result["retainedSqlInvocations"])
