#!/usr/bin/env python3
"""Check PG16.15 database-qualified ranges and guarded SQL definitions in PL/pgSQL.

Only frozen, reviewed pairs are sent to a private temporary PG instance.
Range checks use Parse/Describe. The four public, no-argument test functions
run only inside forced rollback, with every nested definition under IF FALSE.
"""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


PLAN = """CREATE FUNCTION public.plan_check() RETURNS void LANGUAGE plpgsql AS $outer$
                DECLARE my_schema pg_catalog.text := pg_catalog.quote_ident(pg_catalog.current_schema());
                        old_path pg_catalog.text := pg_catalog.current_setting('search_path');
                BEGIN
                  PERFORM pg_catalog.set_config('search_path','pg_catalog, pg_temp',true);
                  IF false THEN
                    CREATE FUNCTION public.entry(text) RETURNS json LANGUAGE SQL AS 'SELECT NULL::json';
                    CREATE CAST (text AS json) WITH FUNCTION public.entry(text);
                  END IF;
                  PERFORM pg_catalog.set_config('search_path',old_path,true);
                END $outer$"""
ALT = (PLAN.replace("plan_check", "path_checker").replace("my_schema", "my_ns")
       .replace("old_path", "saved").replace("public.entry", "public.new_fn"))
PLAIN = ("CREATE FUNCTION public.no_changes() RETURNS void LANGUAGE plpgsql AS $$ BEGIN IF false THEN "
         "CREATE FUNCTION public.new_fn(integer) RETURNS integer LANGUAGE SQL AS 'SELECT $1'; END IF; END $$")
DIRECT = ("CREATE FUNCTION public.safe_return() RETURNS void LANGUAGE plpgsql AS $$ BEGIN IF false THEN "
          "CREATE FUNCTION public.new_fn() RETURNS integer LANGUAGE SQL RETURN 3; END IF; END $$")
# Outer name, skipped routine, saved path locals.
BODIES = {
    PLAN: ("plan_check", "entry", ["my_schema", "old_path"]),
    ALT: ("path_checker", "new_fn", ["my_ns", "saved"]),
    PLAIN: ("no_changes", "new_fn", []),
    DIRECT: ("safe_return", "new_fn", []),
}
RANGES = {
    "TABLE postgres.r_drop.child": ("postgres", "r_drop", "child", "42P01"),
    "SELECT a.i FROM postgres.public.missing AS a(i)": ("postgres", "public", "missing", "42P01"),
    'TABLE postgres."missing.schema"."name.with.dots"': ("postgres", "missing.schema", "name.with.dots", "42P01"),
    "TABLE absent.pg_catalog.pg_class": ("absent", "pg_catalog", "pg_class", "0A000"),
    "TABLE ONLY postgres.r_drop.child": ("postgres", "r_drop", "child", "42P01"),
    'TABLE "Postgres".public.missing': ("Postgres", "public", "missing", "0A000"),
    "SELECT oid, nspname FROM postgres.pg_catalog.pg_namespace": ("postgres", "pg_catalog", "pg_namespace", "00000"),
    "TABLE postgres.pg_catalog.pg_namespace": ("postgres", "pg_catalog", "pg_namespace", "00000"),
}
GUARDS = [PLAN.replace("IF false", "IF true"), PLAN.replace(",old_path,", ",my_schema,")]
PIN = "9fd8f1e0dcbbc09dc8c8c3bcc408888d3c98d16f7fb6221051bc9be3cb71462d"


def item(binary, text, schema=None):
    opts = ["--schema", schema] if schema else []
    p = subprocess.run([binary, "--postgres-typed", *opts], input=text, text=True, timeout=30,
                       check=True, capture_output=True)
    row, = json.loads(p.stdout)["statements"]
    return row


def describe(conn, text):
    from psycopg import pq
    handle = conn.pgconn
    r = handle.prepare(b"", text.encode())
    if r.status == pq.ExecStatus.FATAL_ERROR:
        return r.error_field(pq.DiagnosticField.SQLSTATE).decode(), []
    require(r.status == pq.ExecStatus.COMMAND_OK, r.error_message)
    desc = handle.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK, desc.error_message)
    return "00000", [(desc.fname(i).decode(), desc.ftype(i)) for i in range(desc.nfields)]


def state(conn):
    return conn.execute("""SELECT current_setting('search_path'),
      (SELECT coalesce(array_agg(proname::text ORDER BY proname),'{}'::text[]) FROM pg_proc
       WHERE pronamespace='public'::regnamespace),
      (SELECT count(*) FROM pg_cast)""").fetchone()


def call(conn, text, name):
    from psycopg import sql
    prior = state(conn)
    require(prior == ('"$user", public', [], 229), prior)
    with conn.transaction(force_rollback=True):
        conn.execute(text)
        expected = (prior[0], [name], prior[2])
        require(state(conn) == expected, ("registered", name, state(conn)))
        res = conn.execute(sql.SQL("SELECT public.{}()").format(sql.Identifier(name)))
        require(res.description[0].type_code == 2278 and res.fetchone() == ('',), ("void", name))
        require(state(conn) == expected, ("unchanged", name, state(conn)))
    require(state(conn) == prior, ("rolled back", name, state(conn)))
    return "00000", prior


def validate_query(source, ast, result, observed, checked):
    db, schema, name, code = RANGES[source]
    rel = ast["query"]["query"]["body"]["select"]["source"]
    if "ONLY" in source:
        require(rel["modifier"]["inheritance"]["only"] is True, rel)
        rel = rel["base"]
    base = rel["base"]
    require((rel["modifier"]["database"]["name"], base["schema"], base["name"]) == (db, schema, name), rel)
    require(observed[0] == code and any("current database is postgres" in s for s in result["externalConditions"]),
            (source, observed, result))
    if code != "00000":
        require(result["status"] == ("rejected" if checked else "invalid") and
                result["diagnostic"]["code"] == "postgresql." + code, result)
    else:
        oid = {"oid": 26, "name": 19, "aclitem[]": 1034}
        require(result["status"] == ("checked" if checked else "valid") and
                [(c["name"], oid[c["type"]]) for c in result["outputColumns"]] == observed[1], result)


def validate_body(source, ast, result, checked, compact=False):
    name, inner, names = BODIES[source]
    program = ast["routine"]["definition"]["body"]["plpgsql"]["block"]
    branch = program["body"]["next"] if names else program
    require(branch["constructor"] == "branch" and branch["condition"]["value"]["bool"]["value"] is False, branch)
    nested = branch["yes"]["command"]["sqlRoutine"]
    require(nested["header"]["name"] == inner and nested["header"]["schema"] == "public", nested)
    if source == DIRECT:
        require("directReturn" in nested["body"], nested)
    else:
        command, = nested["body"]["quoted"]["commands"]
        value = command["ordinary"]["cmd"]["query"]["value"]["body"]["select"]["items"][0]["expr"]
        if names:
            require(value["constructor"] == "cast" and value["target"]["name"] == "json", value)
            cast = branch["yes"]["next"]["command"]["conversion"]["command"]["createCast"]
            require(cast["method"]["function"]["identity"]["path"] == ["public", inner], cast)
    registration = result.get("creationAssurance", result)
    body = result.get("bodyAssurance", result)
    require(registration["status"] == body["status"] == ("checked" if checked else "valid") and
            registration["stage"] == "plpgsql-creation" and body["stage"] == "plpgsql-body", result)
    if compact:
        effect = registration["staticContract"]["effect"]
        require(effect["kind"] == "insertRoutine" and effect["language"] == "plpgsql" and
                effect["checkFunctionBodies"] and effect["registration"] ==
                dict(args=[], kind="f", name=name, result=2278, schema="public", set=False), effect)
    else:
        require(registration["outputRoutine"]["name"] == name, registration)
    flow = body["entryFlow"]
    expected = [{"kind": "sql-routine", "name": inner, "schema": "public", "argumentCount": int(source != DIRECT),
                 "form": "return" if source == DIRECT else "quoted"}]
    if names:
        expected.append({"kind": "cast"})
    require(flow["rule"] == "constant-false-ddl" and flow["stage"] == "first-use" and
            flow["conditionValue"] is False and flow["skippedUtilities"] == expected and
            flow["executedDefinitions"] == 0 and flow["localNames"] == names and
            flow["restoresSearchPath"] is bool(names), flow)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = (args.binary, args.local_bin / "postgres")
    hashes = [digest(p.read_bytes()) for p in inputs]
    cases = [PLAN, *RANGES, ALT, PLAIN, DIRECT]
    rows = [(source, item(args.binary, source)) for source in cases]
    pairs = [(source, row["canonical"]) for source, row in rows]
    require(digest(encoded(pairs)) == PIN, "changed reviewed source/rendered pairs")
    observations = []
    with local_cluster(args.local_bin) as conn:
        for source, canonical in pairs:
            a, b = [call(conn, text, BODIES[source][0]) if source in BODIES else describe(conn, text)
                    for text in (source, canonical)]
            require(a == b, (source, a, b))
            observations.append(a)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        supplied = Path(tmp) / "variables.json"
        supplied.write_text('{"tables":[],"rawModeVariables":["v"]}')
        for (source, row), obs in zip(rows, observations, strict=True):
            for text in (source, row["canonical"]):
                again = item(args.binary, text)
                require(row["ast"] == again["ast"] and row["canonical"] == again["canonical"], text)
                for tier in ("typed", "contract", "checked"):
                    if tier == "typed":
                        result = again["static"]
                        explicit = item(args.binary, text, empty)["static"]
                    else:
                        result = assurance(args.binary, text, tier)
                        explicit = assurance(args.binary, text, tier, empty)
                    if source in BODIES:
                        validate_body(source, row["ast"], result, tier == "checked")
                    else:
                        validate_query(source, row["ast"], result, obs, tier == "checked")
                    binding = explicit.get("bodyAssurance", explicit)
                    if source in RANGES and RANGES[source][1] != "pg_catalog":
                        code = RANGES[source][-1]
                        require(binding["status"] == ("rejected" if tier == "checked" else "invalid")
                                and binding["controlPrincipal"] == dict(rule="database-range", sqlstate=code)
                                and binding["diagnostic"]["code"] == "postgresql." + code
                                and binding["priorDiagnostic"]["code"] == "database_reference"
                                and binding["externalConditions"] and "outputColumns" not in binding,
                                (source, explicit))
                    elif source in RANGES:
                        code = RANGES[source][-1]
                        expected = (dict(rule="catalog-descriptor", sqlstate=None) if code == "00000"
                                    else dict(rule="database-lookup", sqlstate=code))
                        require(binding["contextQuery"] == expected and binding["externalConditions"] and
                                binding["priorDiagnostic"]["code"] == "system_catalog_snapshot" and
                                binding["status"] == result["status"], (source, binding))
                        if code == "00000":
                            require(binding["catalogUnchanged"] and binding["outputColumns"] == result["outputColumns"]
                                    and binding["outputCollations"] == result["outputCollations"], (source, binding))
                        else:
                            require(binding["diagnostic"]["code"] == "postgresql." + code and
                                    "outputColumns" not in binding, (source, binding))
                    else:
                        validate_body(source, row["ast"], explicit, tier == "checked", compact=True)
                        require(binding["entryFlow"] == result.get("bodyAssurance", result)["entryFlow"],
                                (text, tier, binding))
                        rich = (item(args.binary, text, supplied)["static"] if tier == "typed" else
                                assurance(args.binary, text, tier, supplied))
                        pending = rich.get("bodyAssurance", rich)
                        require(pending["status"] == "unsupported" and "entryFlow" not in pending,
                                (source, rich))
    # These controls are never executed.
    for source in GUARDS:
        for text in (source, item(args.binary, source)["canonical"]):
            creation = item(args.binary, text)["static"]
            for body in (creation["bodyAssurance"], assurance(args.binary, text, "contract"),
                         assurance(args.binary, text, "checked")):
                require(creation["status"] == "valid" and body["status"] == "unsupported" and
                        "entryFlow" not in body, (text, body))
    require(hashes == [digest(p.read_bytes()) for p in inputs], "binary changed")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "report overwrites input")
        data = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                "reviewedSha256": PIN, "pairs": pairs, "observations": observations}
        args.report_json.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(RANGES)} database-qualified query pairs and {len(BODIES)} guarded PL function pairs "
          f"on PostgreSQL 16.15, plus {len(GUARDS)} deferral controls")


if __name__ == "__main__":
    main()
