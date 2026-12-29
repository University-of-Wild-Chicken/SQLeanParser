#!/usr/bin/env python3
"""Check nested visible calls at query, routine body and DO stages.

PostgreSQL analyzes SQL functions and procedures at creation with body
checks on. PL/pgSQL prepares the expression on the first invocation. A
conversion failure must be reported even in a branch that cannot execute.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from array_json_overloads import typed_report
from check_array_dimensions_cli import programs
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_range_literal_bodies_cli import native as native_body
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_variadic_cli import TYPES
from fixed_scalar_overloads import prior_guard

PRIOR = "32af9b40bf77fca04be8bf93684f1c90aeca6fd0fccd247c23082954820e1b44"
SOURCES = "0af9c02822b4ee09b126887bd047ade1d041cd9def26f6fc00c8451fc9454d6d"
SYNTAX = "24f53af2c046ff1165d27ff3122af074dcbd13f02b11c80ef8215ed41b9d19c9"
PRIOR_REPORTS = {
    "implicit": "547462ac44bcbc57e85b1cea634f9dc35c0b187536cbd521377f9bae76cdfc2f",
    "publicFirst": "f3416e74c986a3c3bc9c5a0968aa9ac5bb3bd3fefcdc18991ca0cf7953d05c9b",
}
NATIVE = {
    "implicit": "73a0d517a0196dfade6852b06e8bdffe5387a6e66a3427f5d40a35d682a88965",
    "publicFirst": "f69eba3f2a72ea2cf57714f045d4ccbf290921d6e6b90c9d09cc7ddff8994e13",
}


def definitions():
    return [
        f"CREATE FUNCTION public.{head} RETURNS {result} LANGUAGE SQL AS $$SELECT {literal}$$"
        for head, result, literal in (
            ("abs(integer)", "boolean", "true"),
            ("length(integer)", "integer", "21"),
            ("power(boolean,integer)", "double precision", "2::double precision"),
            ("lower(text)", "text", "'ok'::text"),
        )
    ]


def cases():
    for group, target, expr in (
        ("nested", "double precision", "power(abs(1), 2)"),
        ("twoInputs", "double precision", "power(abs(1), length(2))"),
        ("coalesce", "integer", "COALESCE(length(1), length(2))"),
        ("case", "integer", "CASE WHEN true THEN length(1) ELSE length(2) END"),
        ("cast", "text", "COALESCE(abs(1)::text, abs(2)::text)"),
        ("mixed", "integer", "abs(1) + length(2)"),
        ("first", "double precision", "abs('bad') + abs(2)"),
        ("last", "double precision", "length(2) + abs('bad')"),
        ("positiveFirst", "double precision", "abs('1') + length(2)"),
        ("positiveLast", "double precision", "length(2) + abs('1')"),
        ("coalesceText", "text", "COALESCE(lower('A'::text), lower('B'::text))"),
        ("caseText", "text", "CASE WHEN true THEN lower('A'::text) ELSE lower('B'::text) END"),
        ("caseFailed", "integer", "CASE WHEN true THEN length(1) ELSE abs('bad') END"),
        ("coalesceFailed", "integer", "COALESCE(length(1), abs('bad'))"),
    ):
        for kind, sql in programs(target, expr):
            yield group, kind, sql
        function = f"CREATE FUNCTION f() RETURNS {target} LANGUAGE SQL BEGIN ATOMIC"
        yield group, "sql-atomic-function", f"{function} SELECT {expr}; END"
        yield group, "sql-atomic-return", f"{function} RETURN {expr}; END"


def query(db, path, group, sql):
    with db.transaction(force_rollback=True):
        state, fields = describe(db, sql)
    if state != "00000":
        require(not fields and state in ("42883", "22P02"), (path, sql, state, fields))
        return state, [], []
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW chosen AS " + sql)
        db.execute("SET LOCAL search_path TO pg_catalog")
        (oid, mod, coll), = db.execute("""
            SELECT a.atttypid, a.atttypmod, c.collname
              FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation
             WHERE a.attrelid='pg_temp.chosen'::regclass AND a.attnum=1 AND a.attname='v'""").fetchall()
        decls = db.execute("""
            SELECT n.nspname, p.proname, p.oid, p.proargtypes::oid[], p.prorettype
              FROM pg_rewrite r
             CROSS JOIN LATERAL regexp_matches(r.ev_action::text, ':funcid ([0-9]+)', 'g')
                   WITH ORDINALITY AS f(id, pos)
              JOIN pg_proc p ON p.oid=f.id[1]::oid
              JOIN pg_namespace n ON n.oid=p.pronamespace
             WHERE r.ev_class='pg_temp.chosen'::regclass AND r.rulename='_RETURN'
               AND p.prokind='f' AND p.proname IN ('abs','length','lower','power')
             ORDER BY f.pos""").fetchall()
    require(fields == [("v", oid)] and mod == -1, (sql, fields, oid, mod))
    # Trees in pg_rewrite list power first. The certificate lists its
    # argument bindings in source order before the enclosing call.
    if group in ("nested", "twoInputs"):
        names = ["power", "abs"] + (["length"] if group == "twoInputs" else [])
        require([d[1] for d in decls] == names, (sql, decls))
        decls.append(decls.pop(0))
    require(len(decls) == (3 if group == "twoInputs" else 2), (sql, decls))
    bindings = [dict(schema=ns, name=name, kind="function", inputs=[TYPES[i] for i in args],
                     result=TYPES[result], stockOid=proc if ns == "pg_catalog" else None,
                     searchPath=path, variadicNotation=False)
                for ns, name, proc, args, result in decls]
    return state, bindings, [("v", "int32" if oid == 23 else TYPES[oid], coll)]


def native(db, path, items):
    evidence, queries = [], {}
    for group, kind, sql in items:
        if kind == "select":
            queries[group] = query(db, path, group, sql)
            evidence.append(queries[group])
        else:
            state = queries[group][0]
            result = native_body(db, kind, sql)
            expected = (state, None)
            if kind.startswith("plpgsql") or (kind.startswith("sql") and state == "00000"):
                expected = "00000", state
            require(result == expected, (path, sql, expected, result))
            evidence.append(result)
    return evidence, queries


def bindings(group, queries):
    # Rejected queries cannot be stored as views. The two arguments of
    # power in twoInputs are the same operands as the rejected addition.
    # The good bare strings have the same input types as the bad ones.
    state, calls, _ = queries[group]
    if state == "00000":
        return calls
    if state == "42883":
        require(group == "mixed", (group, state))
        return queries["twoInputs"][1][:2]
    require(state == "22P02" and group in ("first", "last", "caseFailed", "coalesceFailed"), (group, state))
    if group == "first":
        return queries["positiveFirst"][1][:1]
    return queries["positiveLast"][1]


def verify(kind, group, queries, row, contract, checked):
    state, _, columns = queries[group]
    expected_calls = bindings(group, queries)
    sql = row["source"]
    require(contract["profile"] == PROFILE and contract["assurance"] == "declarative"
            and contract["externalConditions"] and contract.get("visibleRoutines") == expected_calls
            and not {"visibleRoutine", "visibleAmbiguity", "visibleMissing"}.intersection(contract),
            (sql, expected_calls, contract))
    if state == "00000":
        outputs = columns if kind == "select" else []
        require(contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
                and contract["typePrecision"] == "exact" and "diagnostic" not in contract
                and contract["outputColumns"] == [dict(name=n, type=t, nullable=True) for n, t, _ in outputs]
                and contract["outputCollations"] == [c for _, _, c in outputs], (sql, outputs, contract))
        if kind == "select":
            require(contract["catalogUnchanged"], (sql, contract))
        expected = dict(contract, assurance="executable", status="checked",
                        evidence="checker-acceptance", typePrecision="family")
    else:
        require(contract["status"] == "invalid" and contract["evidence"] == "none"
                and contract["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in contract and "outputCollations" not in contract,
                (sql, state, contract))
        expected = dict(contract, assurance="executable", status="rejected")
    if kind != "select":
        stage = "plpgsql-inline" if kind == "do" else "plpgsql-body" if kind.startswith("plpgsql") else "sql-body"
        require(contract["stage"] == stage, (sql, stage, contract))
    if kind.startswith("plpgsql"):
        creation = contract["creationAssurance"]
        require(creation["stage"] == "plpgsql-creation" and creation["assurance"] == "declarative"
                and creation["evidence"] == "none", (sql, creation))
        expected["creationAssurance"] = dict(creation, assurance="executable")
    require(checked == expected, (sql, checked, expected))
    typed_report(kind, "resolved", row, contract)


def replay_prior(binary, snapshot, schema, items, mode):
    rows = typed(binary, snapshot, [sql for _, _, sql in items], schema)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior expression syntax changed")
    rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
    reports = []
    for (_, _, sql), a, b in zip(items, rows, rendered, strict=True):
        require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                and b["source"] == a["canonical"].removesuffix(";"), (mode, sql))
        for text, row in ((sql, a), (a["canonical"], b)):
            reports.append((row["static"], direct(binary, snapshot, text, "contract"),
                            direct(binary, snapshot, text, "checked")))
    require(fingerprint(reports) == PRIOR_REPORTS[mode], (mode, "prior replay changed"))


def run(binary, bins, snapshot, prior_binary=None):
    start, items, ddl = digest(binary), list(cases()), definitions()
    if prior_binary:
        require(digest(prior_binary) == PRIOR, "unexpected predecessor")
    require(fingerprint([ddl, items]) == SOURCES and len({s for _, _, s in items}) == len(items) == 140,
            "visible expression programs changed")
    profiles, states, stages, resolved, reports = {}, Counter(), Counter(), Counter(), []
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "need PostgreSQL 16.15 with body validation enabled")
        for definition in ddl:
            db.execute(definition)
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), (mode, path))
            schema = dict(tables=[], routineRegistry=dict(searchPath=search, definitions=ddl))
            if prior_binary:
                replay_prior(prior_binary, snapshot, schema, items, mode)
            rows = typed(binary, snapshot, [sql for _, _, sql in items], schema)
            require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "expression syntax drift")
            rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
            canonical = [(g, k, r["canonical"]) for (g, k, _), r in zip(items, rows, strict=True)]
            observations, queries = native(db, path, items)
            require(native(db, path, canonical) == (observations, queries)
                    and fingerprint(observations) == NATIVE[mode], (mode, fingerprint(observations)))
            prior, transitions = [], Counter()
            for (group, kind, sql), a, b in zip(items, rows, rendered, strict=True):
                require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                        and b["source"] == a["canonical"].removesuffix(";"), (mode, sql))
                state = queries[group][0]
                states[state] += 1
                stages[kind + "/" + state] += 1
                retained = group in ("positiveFirst", "positiveLast") or (group == "mixed" and mode == "implicit")
                transitions[("retained/" if retained else "resolved/") + state] += 1
                if not retained:
                    resolved[kind + "/" + state] += 1
                pair = []
                for text, row in ((sql, a), (a["canonical"], b)):
                    contract = direct(binary, snapshot, text, "contract")
                    checked = direct(binary, snapshot, text, "checked")
                    verify(kind, group, queries, row, contract, checked)
                    evidence = row["static"], contract, checked
                    reports.append(evidence)
                    # Keep the full prior reports of the controls, including
                    # PL/pgSQL creation and each spelling's DO compilation.
                    prior.append(evidence if retained else prior_guard(kind, row["static"]))
                    pair.append((contract, checked))
                require(pair[0] == pair[1], ("expression assurance round trip", mode, sql, pair))
            require(fingerprint(prior) == PRIOR_REPORTS[mode], (mode, "previous reports changed"))
            profiles[mode] = dict(searchPath=path, nativeSha256=NATIVE[mode], queries=queries,
                                  priorReportsSha256=PRIOR_REPORTS[mode], transitions=transitions)
    require(states == {"00000": 190, "22P02": 80, "42883": 10} and len(stages) == 30, states)
    for kind in {k for _, k, _ in items}:
        require([resolved[kind + "/" + state] for state in ("00000", "22P02", "42883")] == [14, 8, 1],
                (kind, resolved))
    require(start == digest(binary) and (not prior_binary or digest(prior_binary) == PRIOR),
            "binary changed during comparison")
    total, newly = sum(states.values()), sum(resolved.values())
    invalid = states["22P02"] + states["42883"]
    return dict(contexts=total, programs=len(items), states=states, stages=stages, profiles=profiles,
                resolvedValid=newly - invalid, resolvedInvalid=invalid, priorDeferred=newly,
                retainedValid=total - newly, resolvedStages=resolved, nativeChecks=2 * total, typedChecks=2 * total,
                assuranceChecks=4 * total, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                reportsSha256=fingerprint(reports), priorBinarySha256=PRIOR, binarySha256=start,
                driverSha256=digest(Path(__file__)), serverVersion=160015, postgresSha256=digest(bins / "postgres"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path, help="Reproduce the baseline reports with the previous binary")
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json", opts.prior_binary)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "visible expression contexts,", result["resolvedValid"], "new valid,",
          result["resolvedInvalid"], "new invalid,", result["retainedValid"], "retained")
