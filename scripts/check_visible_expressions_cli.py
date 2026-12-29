#!/usr/bin/env python3
"""Replay visible scalar expressions in SELECT targets, WHERE and ORDER BY.

Use the previous checkpoint's ten open examples and the identical routine
registry for every neighbor. Observe PostgreSQL's binding tree without
executing the selected functions. Check both spellings at both CLI tiers.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_variadic_cli import TYPES
from fixed_scalar_overloads import prior_guard

FIXTURE = (Path(__file__).resolve().parents[1] /
           "docs/corpus/typed-coverage-v0.37/2026-12-29-implicit-lookup/next.json")
PREVIOUS = "e38417ef7ed09bd483a169c6bad6528980b47f8effdb98bfa642b337a4349875"
PRIOR = "32af9b40bf77fca04be8bf93684f1c90aeca6fd0fccd247c23082954820e1b44"
SOURCES = "ec4bcaf0cb60ad344f0127f92385f8e408eca6c1b54f7f4cc5689151e8f6a9c6"
SYNTAX = "df1c0924d34c33d36cf3933847100886e1f2f47b2905b1705fe7c968246c6cc3"
PRIOR_REPORTS = "375f9d0d814087d27ce358c21855e3bac450dfcf8e39c43b3cf30bf5747d9e09"
NATIVE = "57b9e829c07fdbed6f6914fdc46a41bb546e1e9ea1355818f993c573e383af38"
RETAINED = {
    "implicit": {"failed-operator", "wrong-kinds", "reverse-kind", "nested-left", "nested-sub", "compare"},
    "publicFirst": {"nested-left", "nested-sub", "compare", "both"},
}


def cases():
    require(digest(FIXTURE) == PREVIOUS, "previous expression controls changed")
    prior = json.loads(FIXTURE.read_bytes())
    require(prior["binarySha256"] == PRIOR and len(prior["controls"]) == 10, "wrong baseline")
    ddl = prior["schema"]["routineRegistry"]["definitions"]
    items = {r["label"]: r["query"] for r in prior["controls"]}
    for key, expr in (
        ("literal", "abs(1) AS a, 2 AS b"),
        ("literal-first", "3 AS a, length(abs(1)) AS b"),
        ("triple", "abs(1) AS a, 3 AS b, lower('x'::text) AS c"),
        ("cast-mixed", "abs(1)::text, lower('x'::text)"),
        ("nest-all", "power(abs(1),length(2)) AS p"),
        ("nest-repeat", "power(abs(1), length(abs(2))) AS p"),
        ("nested-left", "length(abs(1)) + length(2) AS s"),
        ("nested-sub", "length(abs(1)) - length(abs(2)) AS s"),
        ("order-two", "abs(1) AS v, length(2) AS n ORDER BY v DESC NULLS LAST"),
        ("alias-ambiguous", "abs(1) AS v, abs(2) AS v ORDER BY v"),
        ("alias-duplicate", "abs(1) AS v, abs(1) AS v ORDER BY v"),
        ("name-ambiguous", "abs(1), abs(2) ORDER BY abs"),
        ("name-duplicate", "abs(1), abs(1) ORDER BY abs"),
        ("order-expr", "abs(1) AS v ORDER BY length(1) DESC NULLS FIRST"),
        ("filter-test", "abs(1) AS v WHERE length(2) IS NOT NULL"),
        ("filter-eq", "lower('y'::text) AS v WHERE abs(1) = abs(2)"),
        ("where-order", "abs(1) AS v WHERE length(2) IS NOT NULL ORDER BY v DESC NULLS LAST"),
        ("both", "abs(1) AND abs(2) AS b"),
        ("not", "NOT abs(1) OR abs(2) AS b"),
        ("compare", "length(2) > length(1) AS b"),
        ("null-test", "abs(1) IS NOT NULL, abs(2) IS NULL"),
        ("case-test", "CASE WHEN abs(1) THEN length(1) ELSE length(2) END AS n"),
        ("case-eq", "CASE WHEN abs(1)=abs(2) THEN lower('a'::text) ELSE lower('b'::text) END AS s"),
        ("coalesce-three", "COALESCE(abs(1), abs(2), abs(3)) AS c"),
        ("coalesce-text", "COALESCE(lower('X'::text), lower('Y'::text)) AS t"),
        ("coalesce-mixed", "COALESCE(abs(1), 2) AS c"),
        ("case-mixed", "CASE WHEN true THEN abs(1) ELSE 2 END AS c"),
        ("values-name", "abs(s.x) AS v FROM (VALUES (1), (2)) s(x)"),
        ("values-text", "lower(x) AS s FROM (VALUES ('X'), ('Y')) AS t(x)"),
        ("values-pair", "abs(x) AS a, length(y) AS b FROM (VALUES (1,2), (3,4)) AS src(x,y)"),
        ("values-null", "abs(x) AS v FROM (VALUES (1), (NULL)) AS s(x)"),
        ("values-parent", "length(abs(x)) AS n FROM (VALUES (1)) AS s(x)"),
        ("values-mixed", "abs(x) AS v, x AS original FROM (VALUES (1)) AS s(x)"),
        ("reverse-kind", "length(2)+abs(1) AS v"),
        ("cast-error", "abs(1), abs('bad')::text"),
        ("middle-error", "length(1), abs('bad'), abs(2)"),
        ("bad-inner", "power(abs('bad'), 2) AS v"),
        ("bad-filter", "abs(1) AS a WHERE abs('bad')"),
        ("bad-order", "abs(1) AS v ORDER BY abs('bad')"),
        ("bad-and", "abs(1) AND abs('bad') AS b"),
        ("bad-or", "abs(1) OR abs('bad') AS b"),
        ("bad-case", "CASE WHEN abs(1) THEN abs('bad') ELSE abs(2) END AS b"),
        ("text-and", "lower('X'::text) AND abs('bad') AS b"),
        ("text-filter", "abs(1) WHERE lower('X'::text) ORDER BY abs('bad')"),
        ("bad-coalesce", "COALESCE(abs(1), 2, abs('bad')) AS c"),
    ):
        require(key not in items, key)
        items[key] = "SELECT " + expr
    return ddl, items


def postorder(fragment, functions):
    # Each node in pg_node_tree is brace-delimited. The fixtures contain no
    # braces in identifiers. Ignore function nodes inserted for system casts.
    stack, result = [], []
    for oid, mark in re.findall(r"\{FUNCEXPR :funcid ([0-9]+)|([{}])", fragment):
        if mark == "}":
            call = stack.pop()
            if call:
                result.append(call)
        else:
            stack.append(functions.get(int(oid)) if oid else None)
    require(not stack, fragment)
    return result


def inspect_view(db, sql, functions, descriptor):
    require(descriptor, sql)
    with db.transaction(force_rollback=True):
        aliases = ", ".join(f"c{i}" for i in range(len(descriptor)))
        db.execute(f"CREATE TEMP VIEW chosen({aliases}) AS " + sql)
        attributes = db.execute("""
            SELECT a.atttypid, a.atttypmod, c.collname
              FROM pg_catalog.pg_attribute a
              LEFT JOIN pg_catalog.pg_collation c ON c.oid = a.attcollation
             WHERE a.attrelid = 'pg_temp.chosen'::regclass AND a.attnum > 0
             ORDER BY a.attnum""").fetchall()
        tree, = db.execute("""
            SELECT ev_action::text FROM pg_catalog.pg_rewrite
             WHERE ev_class = 'pg_temp.chosen'::regclass AND rulename = '_RETURN'""").fetchone()
    # VALUES subqueries precede the outer join tree and have no calls.
    # PostgreSQL stores WHERE before targets and extra sort targets as junk.
    source, _, targets = tree.rpartition(":targetList ")
    predicate = source.rpartition(":jointree ")[2].partition(" :mergeActionList")[0]
    project, sort = [], []
    for expr, junk in re.findall(r"\{TARGETENTRY :expr (.*?) :resno \d+ .*?:resjunk (true|false)\}", targets):
        (sort if junk == "true" else project).extend(postorder(expr, functions))
    bindings = project + postorder(predicate, functions) + sort
    expected = re.findall(r'\b(?:abs|length|lower|power)"?\(', sql)
    require(len(bindings) == len(expected) > 0, (sql, expected, bindings))
    columns = []
    for (name, oid), (typ, mod, coll) in zip(descriptor, attributes, strict=True):
        require(typ == oid and mod == -1, (sql, descriptor, attributes))
        columns.append((name, oid, coll))
    return bindings, columns


def probe(key, state):
    # A rejected expression has no rewrite tree. Project the arguments
    # PostgreSQL had to bind up to the failure, using a valid bare string
    # when checking which overload won before a conversion error.
    if state == "22P02":
        if key in {"failed-argument", "bad-inner"}:
            return "abs('1')"
        if key == "middle-error":
            return "length(1), abs('1')"
        return "abs(1), abs('1')"
    if state == "42702":
        return "abs(1), abs(2)"
    if state == "42804":
        if key == "text-and":
            return "lower('X'::text)"
        if key == "text-filter":
            return "abs(1), lower('X'::text)"
        return "abs(1), abs(1)" if key == "filter" else "abs(1)"
    require(state == "42883", (key, state))
    return {"failed-operator": "abs(1), abs(1), abs(2)", "wrong-kinds": "abs(1), length(2)",
            "reverse-kind": "length(2), abs(1)"}[key]


def native(db, path, items):
    declarations = db.execute("""
        SELECT n.nspname, p.proname, p.oid, p.proargtypes::oid[], p.prorettype
          FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_namespace n ON n.oid = p.pronamespace
         WHERE n.nspname IN ('pg_catalog', 'public') AND p.prokind = 'f'
           AND p.proname IN ('abs', 'length', 'lower', 'power')""").fetchall()
    functions = {oid: dict(schema=ns, name=name, kind="function", inputs=[TYPES[t] for t in inputs],
                           stockOid=oid if ns == "pg_catalog" else None, result=TYPES[result],
                           variadicNotation=False, searchPath=path)
                 for ns, name, oid, inputs, result in declarations if all(t in TYPES for t in inputs)}
    observations = {}
    for key, sql in items.items():
        with db.transaction(force_rollback=True):
            state, descriptor = describe(db, sql)
        if state == "00000":
            bindings, columns = inspect_view(db, sql, functions, descriptor)
        else:
            require(not descriptor, (sql, descriptor))
            witness = "SELECT " + probe(key, state)
            with db.transaction(force_rollback=True):
                ok, operands = describe(db, witness)
            require(ok == "00000", (key, witness, ok))
            bindings, _ = inspect_view(db, witness, functions, operands)
            columns = []
        observations[key] = state, bindings, columns
    return observations


def replay(binary, snapshot, schema, items):
    rows = typed(binary, snapshot, list(items.values()), schema)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "expression syntax drift")
    rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
    reports, canonical = [], {}
    for (key, sql), a, b in zip(items.items(), rows, rendered, strict=True):
        canonical[key] = a["canonical"]
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), (key, sql))
        for row, text in ((a, sql), (b, canonical[key])):
            contract = direct(binary, snapshot, text, "contract")
            checked = direct(binary, snapshot, text, "checked")
            require(row["static"] == contract, (key, text, row["static"], contract))
            reports.append((row["static"], contract, checked))
        require(reports[-1] == reports[-2], ("assurance round trip", key, sql))
    return canonical, reports


def verify(key, observed, contract, checked):
    state, bindings, columns = observed
    require(contract.get("profile") == PROFILE and contract["externalConditions"]
            and contract["assurance"] == "declarative" and contract.get("visibleRoutines") == bindings
            and all(k not in contract for k in ("visibleRoutine", "visibleAmbiguity", "visibleMissing")),
            (key, observed, contract))
    if state == "00000":
        names = {16: "bool", 23: "int32", 25: "text", 701: "double precision"}
        # DESCRIBE determines result labels and OIDs. Nullability is a
        # separate Lean guarantee for literals, null tests and COALESCE.
        nonnull = {"literal": {1}, "literal-first": {0}, "triple": {1}, "null-test": {0, 1},
                   "coalesce-mixed": {0}, "values-mixed": {1}}.get(key, set())
        outputs = [dict(name=n, type=names[t], nullable=i not in nonnull)
                   for i, (n, t, _) in enumerate(columns)]
        require(contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
                and contract["typePrecision"] == "exact" and "diagnostic" not in contract
                and contract["catalogUnchanged"] and contract["outputColumns"] == outputs
                and contract["outputCollations"] == [c for _, _, c in columns], (key, outputs, contract))
        expected = dict(contract, assurance="executable", status="checked",
                        evidence="checker-acceptance", typePrecision="family")
    else:
        require(state in {"42883", "42804", "22P02", "42702"} and contract["status"] == "invalid"
                and contract["evidence"] == "none" and contract["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in contract and "outputCollations" not in contract, (key, state, contract))
        expected = dict(contract, assurance="executable", status="rejected")
    require(checked == expected, (key, checked, expected))


def run(binary, bins, snapshot, previous=None):
    start, (ddl, items) = digest(binary), cases()
    require(not previous or digest(previous) == PRIOR, "unexpected predecessor")
    require(len(items) == len(set(items.values())) == 55 and fingerprint([ddl, items]) == SOURCES,
            "query or application declarations changed")
    observations, before, reports, profiles = {}, {}, {}, {}
    states, transitions = Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "PostgreSQL 16.15 required")
        for definition in ddl:
            db.execute(definition)
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), (mode, path))
            schema = dict(tables=[], routineRegistry=dict(searchPath=search, definitions=ddl))
            canonical, current = replay(binary, snapshot, schema, items)
            reports[mode] = current
            observed = observations[mode] = native(db, path, items)
            require(native(db, path, canonical) == observed, (mode, "native canonical drift"))
            if mode == "publicFirst":
                fixture = json.loads(FIXTURE.read_bytes())
                require(schema == fixture["schema"], "saved path or declarations changed")
                for r in fixture["controls"]:
                    key = r["label"]
                    state, _, columns = observed[key]
                    pg = dict(sqlstate=state, columns=[[n, t] for n, t, _ in columns])
                    require(canonical[key] == r["canonical"] and pg == r["postgresql"]
                            and r["contract"] == prior_guard("select", {})[0], (key, r, pg))
            before[mode] = []
            changes = Counter()
            for i, (key, observation) in enumerate(observed.items()):
                state, _, _ = observation
                _, contract, checked = current[2*i]
                verify(key, observation, contract, checked)
                retained = key in RETAINED[mode]
                # Pin the predecessor's full reports for every retained
                # case and both spellings of the earlier signature guard.
                before[mode].extend(current[2*i:2*i+2] if retained else [prior_guard("select", {})] * 2)
                changes[("retained/" if retained else "resolved/") + state] += 1
                states[state] += 1
            if previous:
                require(replay(previous, snapshot, schema, items) == (canonical, before[mode]),
                        (mode, "predecessor differs"))
            transitions.update(changes)
            profiles[mode] = dict(searchPath=path, transitions=changes, queries=observed)
    require(fingerprint(before) == PRIOR_REPORTS and fingerprint(observations) == NATIVE,
            ("prior or PostgreSQL drift", fingerprint(before), fingerprint(observations)))
    require(transitions == {"retained/00000": 10, "resolved/00000": 63, "resolved/42883": 3,
                            "resolved/42702": 4, "resolved/42804": 13, "resolved/22P02": 17}, transitions)
    require(digest(binary) == start and (not previous or digest(previous) == PRIOR), "parser changed")
    total = sum(states.values())
    retained = transitions["retained/00000"]
    return dict(programs=len(items), contexts=total, priorDeferred=total - retained, retained=retained,
                resolvedValid=states["00000"] - retained, resolvedInvalid=total - states["00000"],
                profiles=profiles, states=states, transitions=transitions,
                nativeChecks=2 * total, typedChecks=2 * total, assuranceChecks=4 * total,
                fixtureSha256=PREVIOUS, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                priorBinarySha256=PRIOR, priorReportsSha256=PRIOR_REPORTS, reportsSha256=fingerprint(reports),
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), nativeSha256=NATIVE,
                binarySha256=start, driverSha256=digest(Path(__file__)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json", opts.prior_binary)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "visible expression contexts", result["transitions"])
