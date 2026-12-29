#!/usr/bin/env python3
"""Check visible routine composition in PostgreSQL 16.15.

Compare the ordered function declarations, result descriptors and operator
errors under two routine search paths. SQL, PL/pgSQL and DO wrap the same
single expressions that are inspected in standalone SELECTs.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from array_json_overloads import typed_report
from check_array_dimensions_cli import programs
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_range_literal_bodies_cli import native as native_body
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_variadic_cli import TYPES
from fixed_scalar_overloads import prior_guard

PRIOR = "3ec204d9054d1cbd398f3e326848f0555267494b641f798584058b6377368083"
PRIOR_REPORTS = "e993ae9e7e6da1fe474a53553d502cec00a83ae6b9c19afabfb368cad2dd814a"
SOURCES = "d33e0e4f76432d3273c0dd8ad1b36073516c2ca664c5b0e6309c03f572de9329"
SYNTAX = "8b0e6e623b8996a48864b947bdf4eca6cb894581b271cc92f19abae55d24e4e9"
NATIVE = {
    "implicit": "9fb8f5b50367611ebc9ad5b0f982939684573cf07a86c4959c40f8005dbcd610",
    "publicFirst": "eda3c9391878977700cfcabefd8d076a7337075718f39f2c012ad3d9064f90b2",
}


def definitions():
    return [
        "CREATE FUNCTION public.abs(integer) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$",
        "CREATE FUNCTION public.length(boolean) RETURNS integer LANGUAGE SQL AS $$SELECT 20$$",
        "CREATE FUNCTION public.length(integer) RETURNS integer LANGUAGE SQL AS $$SELECT 21$$",
        "CREATE FUNCTION public.lower(text) RETURNS text LANGUAGE SQL AS $$SELECT 'ok'::text$$",
    ]


def cases():
    for group, projection in (
        ("repeatedLabel", "abs(1), abs(2)"),
        ("valuesLabel", "abs(1) FROM (VALUES (1)) AS s(n)"),
        ("nestedLabel", "length(abs(1))"),
        ("mixed", "abs(1) AS a, length(2) AS b"),
        ("triple", "length(2) AS a, abs(1) AS b, lower('Z'::text) AS c"),
        ("duplicate", "abs(1) AS a, abs(1) AS b"),
        ("bigint", "abs(1::bigint) AS a, length(2) AS b"),
        ("marked", "abs(VARIADIC 1) AS a, length(2) AS b"),
        ("values", "abs(1) AS v FROM (VALUES (1)) AS s(n)"),
        ("valuesText", "lower('Z'::text) AS v FROM (VALUES (1)) AS s(n)"),
    ):
        yield group, "select", "SELECT " + projection
    for group, value in (
        ("nested", "length(abs(1))"),
        ("sum", "length(1) + length(true)"),
        ("pathSum", "abs(1) + abs(2)"),
    ):
        for kind, sql in programs("integer", value):
            yield group, kind, sql


def query(db, path, group, sql):
    # DESCRIBE observes the real labels even for duplicate column names.
    # Give the temporary view its own unique aliases for that case.
    with db.transaction(force_rollback=True):
        state, descriptor = describe(db, sql)
    if state != "00000":
        require(group == "pathSum" and path[0] == "public" and state == "42883" and not descriptor,
                (path, group, sql, state, descriptor))
        # PostgreSQL cannot store the rejected operator in a view. Its
        # operands are identical to the two unaliased abs calls above.
        return state, [], []
    require(group != "pathSum" or path[0] == "pg_catalog", (path, group, sql))
    with db.transaction(force_rollback=True):
        aliases = ", ".join(f"c{i}" for i in range(len(descriptor)))
        db.execute(f"CREATE TEMP VIEW chosen({aliases}) AS " + sql)
        attributes = db.execute("""
            SELECT a.atttypid, a.atttypmod, c.collname
              FROM pg_catalog.pg_attribute a
              LEFT JOIN pg_catalog.pg_collation c ON c.oid = a.attcollation
             WHERE a.attrelid = 'pg_temp.chosen'::regclass AND a.attnum > 0
             ORDER BY a.attnum""").fetchall()
        declarations = db.execute("""
            SELECT n.nspname, p.proname, p.oid, p.proargtypes::oid[], p.prorettype
              FROM pg_catalog.pg_rewrite r
             CROSS JOIN LATERAL regexp_matches(r.ev_action::text, ':funcid ([0-9]+)', 'g')
                   WITH ORDINALITY AS f(id, pos)
              JOIN pg_catalog.pg_proc p ON p.oid = f.id[1]::oid
              JOIN pg_catalog.pg_namespace n ON n.oid = p.pronamespace
             WHERE r.ev_class = 'pg_temp.chosen'::regclass AND r.rulename = '_RETURN'
               AND p.prokind = 'f' AND p.proname IN ('abs', 'length', 'lower')
             ORDER BY f.pos""").fetchall()
    columns = []
    for (label, oid), (typ, mod, coll) in zip(descriptor, attributes, strict=True):
        require(oid == typ and mod == -1, (sql, descriptor, attributes))
        columns.append((label, {16: "bool", 20: "bigint", 23: "int32", 25: "text"}[typ], coll))
    # pg_rewrite records each outer call before its arguments. These two
    # queries have exactly one nested pair, so reverse just those pairs.
    if group in ("nested", "nestedLabel"):
        require([r[1] for r in declarations] == ["length", "abs"], (sql, declarations))
        declarations.reverse()
    bindings = [dict(schema=ns, name=name, kind="function", inputs=[TYPES[t] for t in inputs],
                     stockOid=oid if ns == "pg_catalog" else None, result=TYPES[result],
                     variadicNotation=group == "marked" and index == 0, searchPath=path)
                for index, (ns, name, oid, inputs, result) in enumerate(declarations)]
    arity = 1 if group.startswith("values") else 3 if group == "triple" else 2
    require(len(bindings) == arity, (sql, bindings))
    return state, bindings, columns


def native(db, path, items):
    evidence, queries = [], {}
    for group, kind, sql in items:
        if kind == "select":
            state, bindings, columns = query(db, path, group, sql)
            if state == "42883":
                _, bindings, operands = queries["repeatedLabel"]
                require(operands == [("abs", "bool", None)] * 2, operands)
            queries[group] = state, bindings, columns
            evidence.append(queries[group])
        else:
            state = queries[group][0]
            result = native_body(db, kind, sql)
            expected = (state, None)
            if kind.startswith("plpgsql") or (kind.startswith("sql") and state == "00000"):
                expected = "00000", state
            require(result == expected, (path, kind, sql, expected, result))
            evidence.append(result)
    return evidence, queries


def verify(kind, observed, row, contract, checked):
    state, bindings, columns = observed
    sql = row["source"]
    require(contract["profile"] == PROFILE and contract["externalConditions"]
            and contract["assurance"] == "declarative" and contract.get("visibleRoutines") == bindings
            and "visibleRoutine" not in contract and "visibleAmbiguity" not in contract, (sql, bindings, contract))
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
        require(state == "42883" and contract["status"] == "invalid" and contract["evidence"] == "none"
                and contract["diagnostic"]["code"] == "postgresql.42883"
                and "outputColumns" not in contract and "outputCollations" not in contract, (sql, contract))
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


def run(binary, bins, snapshot):
    start, items, ddl = digest(binary), list(cases()), definitions()
    require(fingerprint([ddl, items]) == SOURCES, "compound overload programs changed")
    profiles, states, stages, reports = {}, Counter(), Counter(), []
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
            rows = typed(binary, snapshot, [sql for _, _, sql in items], schema)
            require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "compound syntax drift")
            rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
            canonical = [(g, k, r["canonical"]) for (g, k, _), r in zip(items, rows, strict=True)]
            observations, queries = native(db, path, items)
            require(native(db, path, canonical) == (observations, queries)
                    and fingerprint(observations) == NATIVE[mode], (mode, fingerprint(observations)))
            prior = []
            for (group, kind, sql), a, b in zip(items, rows, rendered, strict=True):
                require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                        and b["source"] == a["canonical"].removesuffix(";"), (mode, sql))
                state = queries[group][0]
                states[state] += 1
                stages[kind + "/" + state] += 1
                pair = []
                for text, row in ((sql, a), (a["canonical"], b)):
                    contract = direct(binary, snapshot, text, "contract")
                    checked = direct(binary, snapshot, text, "checked")
                    verify(kind, queries[group], row, contract, checked)
                    reports.append((row["static"], contract, checked))
                    prior.append(prior_guard(kind, row["static"]))
                    pair.append((contract, checked))
                require(pair[0] == pair[1], ("compound assurance round trip", mode, sql, pair))
            require(fingerprint(prior) == PRIOR_REPORTS, (mode, "prior overload reports changed"))
            profiles[mode] = dict(searchPath=path, nativeSha256=NATIVE[mode], queries=queries,
                                  priorReportsSha256=PRIOR_REPORTS)
    require(states == {"00000": 60, "42883": 8} and len(stages) == 16, (states, stages))
    require(start == digest(binary), "binary changed during comparison")
    total = sum(states.values())
    return dict(contexts=total, programs=len(items), states=states, stages=stages, profiles=profiles,
                resolvedValid=states["00000"], resolvedInvalid=states["42883"], priorDeferred=total,
                nativeChecks=2 * total, typedChecks=2 * total, assuranceChecks=4 * total, sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, reportsSha256=fingerprint(reports), priorBinarySha256=PRIOR,
                binarySha256=start, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(bins / "postgres"))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        result = run(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "compound visible contexts", result["resolvedValid"], "valid,",
          result["resolvedInvalid"], "invalid")
