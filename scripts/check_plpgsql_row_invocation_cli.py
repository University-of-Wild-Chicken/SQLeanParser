#!/usr/bin/env python3
"""Replay compact PL/pgSQL row invocations on an isolated PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import initial, local_cluster
from check_initial_definitions_cli import typed as explicit
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_plpgsql_row_calls_cli import FUNCTIONS, OPERATIONS, STREAMS
from check_plpgsql_row_entry_cli import PIN, TARGETS, registration, sources
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require


def fixture(key):
    """Independent DDL and call inputs, never read back from a parser answer."""
    target, rule, many, _ = TARGETS[key]
    line = key[1]
    operation = OPERATIONS.get(rule) or STREAMS[line]
    fields = {
        "row-construction": [("x", "integer"), ("y", "varchar")],
        "scalar-mismatch": [("x", "integer"), ("y", "varchar")],
        "table-scan": [("x", "integer")],
        "variable-conflict": [("q1", "bigint"), ("q2", "bigint")],
        "select-into": [("rngfuncid", "integer")],
        "series-map": [("t", "text"), ("i", "integer"), ("b", "boolean")],
        "sequence": [("x", "integer"), ("y", "bigint")],
    }[operation]
    args = {185: [0], 2876: [0], 237: [1, 1]}.get(line, [])
    env = dict(tables=[], routineInvocationArguments=args, plpgsqlCompositeTypes=[
        dict(name=target, schema="public", exposeUnqualified=True,
             columns=[dict(name=n, type=t) for n, t in fields])])
    if line == 237:
        env["plpgsqlRowSource"] = dict(sequence="rngfunc_rescan_seq2", lookup="absent")
    if line == 2876:
        env["plpgsqlRowSource"] = dict(function="fipshash", candidates=[], calls=[])
    read = target if operation in ("table-scan", "variable-conflict", "select-into") else None
    return dict(operation=operation, routine=FUNCTIONS[line], returnsSet=many,
                relationRead=read, environment=env)


def native(db, text, spec, alternate=False):
    env = spec["environment"]
    desc, = env["plpgsqlCompositeTypes"]
    target = desc["name"]
    fields = desc["columns"]
    table = alternate and spec["relationRead"]
    if alternate and spec["operation"] == "row-construction":
        fields = [fields[0], dict(name="y", type="text")]
    with db.transaction(force_rollback=True):
        ddl = "CREATE TABLE public.{} ({})" if table else "CREATE TYPE public.{} AS ({})"
        columns = sql.SQL(", ").join(
            sql.SQL("{} {}").format(sql.Identifier(c["name"]), sql.SQL(c["type"])) for c in fields)
        db.execute(sql.SQL(ddl).format(sql.Identifier(target), columns))
        kind, = db.execute("SELECT relkind FROM pg_class WHERE oid=%s::regclass", (target,)).fetchone()
        require(kind == ("r" if table else "c"), (target, kind))
        if alternate and spec["operation"] == "series-map":
            db.execute("CREATE FUNCTION fipshash(text) RETURNS text LANGUAGE sql AS 'SELECT $1'")
        if alternate and spec["operation"] == "sequence":
            db.execute("CREATE SEQUENCE rngfunc_rescan_seq2")
        require(db.execute(text, prepare=True).statusmessage == "CREATE FUNCTION", text)
        args = env["routineInvocationArguments"]
        call = sql.SQL("SELECT * FROM public.{}({})").format(
            sql.Identifier(spec["routine"]), sql.SQL(",").join(sql.SQL("%s::integer") for _ in args))
        try:
            result = db.execute(call, args or None).fetchall()
            return dict(sqlstate="00000", rows=[list(row) for row in result])
        except psycopg.Error as exc:
            if not alternate:
                functions = {"42809": {"validate_relation_kind"}, "42P01": {"regclassin"},
                             "42883": {"ParseFuncOrColumn"},
                             "42804": {"build_attrmap_by_position", "exec_stmt_return"}}
                require(exc.diag.source_function in functions.get(exc.sqlstate, ()),
                        (text, exc.sqlstate, exc.diag.source_function))
            return dict(sqlstate=exc.sqlstate)


def alternate_state(line, spec):
    if line == 3110:
        return "42804"
    if line == 3881:
        return "42702"
    if spec["operation"] in ("table-scan", "select-into", "variable-conflict", "sequence", "series-map"):
        return "00000"
    return None


def replay(db, pair, key):
    spec = fixture(key)
    target = spec["environment"]["plpgsqlCompositeTypes"][0]["name"]
    alternative = alternate_state(key[1], spec)
    seen = []
    for text in pair:
        fresh = registration(db, text, target)
        outcome = native(db, text, spec)
        control = None
        if alternative:
            control = native(db, text, spec, alternate=True)
            require(control["sqlstate"] == alternative != outcome["sqlstate"], (key, control, outcome))
        seen.append(dict(stockCreate=fresh, body=outcome, alternate=control))
    require(seen[0] == seen[1], (key, seen))
    return dict(source=key[0], line=key[1], sqlSha256=digest(pair[0].encode()),
                canonicalSha256=digest(pair[1].encode()), fixture=spec,
                sourceObservation=seen[0], canonicalObservation=seen[1])


NATIVE = "ae8ec0e374ebf02a880b90f457f6a55dff44b94c2fa573b4b65483d0123e0c0e"


def compare(args, path, pair, record, pinned=True):
    from plpgsql_body_context import symbolic_body
    spec = record["fixture"]
    state = record["sourceObservation"]["body"]["sqlstate"]
    expected = dict(spec, **record["sourceObservation"]["body"])
    results = []
    for text in pair:
        model, canonical = explicit(args.binary, text, path)
        require(canonical == pair[1], (pair, canonical))
        for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
            answer = assurance(args.binary, text, tier, path)
            create = answer.pop("creationAssurance")
            if tier == "contract":
                require(dict(create, bodyAssurance=answer) == model, (text, answer, create, model))
            context = answer["bodyContext"]
            require(context["site"] == "row" and context["kind"] == "row-result" and
                    encoded(context["facts"]) == encoded(expected) and
                    answer["status"] == (good if state == "00000" else bad) and
                    answer["stage"] == "plpgsql-body" and answer["externalConditions"] and
                    answer.get("diagnostic", {}).get("code") == (None if state == "00000" else "postgresql." + state),
                    (text, expected, answer))
            prior = symbolic_body(answer)
            require(prior["status"] == "unsupported" and prior["diagnostic"]["code"] == "routine_plpgsql_arguments"
                    and prior["staticContract"] == answer["staticContract"] and
                    prior["staticContract"]["type"] == spec["environment"]["plpgsqlCompositeTypes"][0]["name"],
                    (text, prior))
            if pinned:
                # Independent compact CREATE uses a domain. Two declarations
                # reference %ROWTYPE and must still be refused in that setup.
                blocked = record["line"] in (185, 1502)
                require(create["status"] == (bad if blocked else good) and
                        create.get("diagnostic", {}).get("code") == ("postgresql.42P01" if blocked else None)
                        and create["plpgsqlSignatureAction"]["stockDiagnostic"] == "postgresql.42704",
                        (text, create))
            if args.baseline:
                old = assurance(args.baseline, text, tier, path)
                require(old == dict(prior, creationAssurance=create), (text, old, prior, create))
        results.append(model)
    require(results[0] == results[1], (pair, results))


# Change both routine and result names. One case also changes the payload,
# the other changes both names in the unqualified conflict projection.
def renamed(binary):
    cases = [
        (("plpgsql.sql", 3110), "other_pair", "pair_result",
         "CREATE FUNCTION other_pair() RETURNS pair_result LANGUAGE plpgsql AS "
         "$$BEGIN RETURN (9, 'λ'::varchar); END;$$;"),
        (("plpgsql.sql", 3881), "other_conflict", "other_result",
         "CREATE FUNCTION other_conflict() RETURNS SETOF other_result LANGUAGE plpgsql AS "
         "$$DECLARE item record; left_key bigint := 7; BEGIN "
         "FOR item IN SELECT left_key,right_key FROM other_result LOOP RETURN NEXT item; END LOOP; END;$$;"),
    ]
    result = []
    for key, routine, target, text in cases:
        original = typed(binary, text)
        pair = (text, original["canonical"])
        require(typed(binary, pair[1])["ast"] == original["ast"], pair)
        spec = fixture(key)
        spec["routine"] = routine
        typ, = spec["environment"]["plpgsqlCompositeTypes"]
        typ["name"] = target
        if spec["relationRead"]:
            spec["relationRead"] = target
            typ["columns"] = [dict(name=n, type="bigint") for n in ("left_key", "right_key")]
        result.append((pair, spec))
    return result


CONTROLS = "962b640ef9f07fa75b6b3bd7d63d76bc0843474e51e80b933841bcd1c9acc51d"


def exclusions(args, path, pairs):
    for key, old, new in [
        (("plpgsql.sql", 2876), "fipshash", "lower"),
        (("plpgsql.sql", 2876), "fipshash", "record_type"),
        (("rangefuncs.sql", 237), "rngfunc_rescan_seq2", "pg_class"),
        (("rangefuncs.sql", 237), "rngfunc_rescan_seq2", "rngfunc_rescan_t"),
    ]:
        for text in pairs[key]:
            mutated = text.replace(old, new)
            require(text != mutated, text)
            body = assurance(args.binary, mutated, "contract", path)
            require("bodyContext" not in body and body["status"] == "unsupported"
                    and body["staticContract"]["kind"] == "row-result", (mutated, body))
    # Any explicit row source, even a malformed one, takes precedence.
    path.write_text('{"tables":[],"plpgsqlRowSource":{}}')
    for key in TARGETS:
        body = assurance(args.binary, pairs[key][0], "contract", path)
        require("bodyContext" not in body and body["status"] == "unsupported", (key, body))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres"] + ([args.baseline] if args.baseline else [])
    hashes = [digest(p.read_bytes()) for p in files]
    pairs = sources(args.binary)
    controls = renamed(args.binary)
    require(fingerprint(list(pairs.items())) == PIN and fingerprint(controls) == CONTROLS,
            "changed native invocation inputs")
    with local_cluster(args.local_bin) as db:
        initial(db)
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "validator disabled")
        rows = [replay(db, pairs[key], key) for key in TARGETS]
        require(digest(encoded(rows)) == NATIVE, ("changed native replay", rows))
        others = []
        for pair, spec in controls:
            outcomes = [native(db, text, spec) for text in pair]
            require(outcomes[0] == outcomes[1], (pair, outcomes))
            others.append((pair, dict(fixture=spec, sourceObservation=dict(body=outcomes[0]))))
        initial(db)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "empty.json"
        path.write_text('{"tables":[]}')
        for key, record in zip(TARGETS, rows, strict=True):
            compare(args, path, pairs[key], record)
        for pair, record in others:
            compare(args, path, pair, record, pinned=False)
        exclusions(args, path, pairs)
    require([digest(p.read_bytes()) for p in files] == hashes, "changed invocation binaries")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "overwriting inputs")
        report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], serverVersion=160015,
                      pairsSha256=PIN, nativeSha256=NATIVE, rows=rows)
        if args.baseline:
            report["baselineSha256"] = hashes[2]
        args.report_json.write_bytes(encoded(report) + b"\n")
    counts = Counter(r["sourceObservation"]["body"]["sqlstate"] for r in rows)
    print("Standalone PL/pgSQL row results from 18 pairs, 11 alternate contexts and 2 renamed pairs", dict(counts))


if __name__ == "__main__":
    main()
