#!/usr/bin/env python3
"""Replay PostgreSQL cast and transform object identities against the actual catalogs."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_conversion_cli import PROFILE, normalized, snapshot
from check_create_schema_cli import native
from check_pg_expression_forms_cli import cli
from check_postgresql_cli import ROOT, connection, run, sql_literal


TYPES = [
    "int2", "int4", "int8", "_int4", "text", "bool", "internal", "uuid", "numeric",
    "bit", "varchar", "timestamp", "interval", "float4", "float8", "shade", "_shade", "witness_1",
]
FUNCTIONS = ["conv", "ambiguous", "masked", "only_proc", "authorization", "witness_1"]
SETUP = """
CREATE SCHEMA app;
CREATE TYPE app.shade AS ENUM ('blue','red');
CREATE TABLE app.sample(s app.shade);
CREATE FUNCTION app.conv(app.shade) RETURNS text LANGUAGE sql AS $$SELECT 'app'::text$$;
CREATE FUNCTION public.conv(app.shade) RETURNS text LANGUAGE sql AS $$SELECT 'public'::text$$;
CREATE PROCEDURE app.conv(integer) LANGUAGE sql AS $$SELECT 1$$;
CREATE PROCEDURE app.masked(app.shade) LANGUAGE sql AS $$SELECT 1$$;
CREATE FUNCTION public.masked(app.shade) RETURNS text LANGUAGE sql AS $$SELECT 'masked'::text$$;
CREATE PROCEDURE app.only_proc(app.shade) LANGUAGE sql AS $$SELECT 1$$;
CREATE FUNCTION app.ambiguous(app.shade) RETURNS text LANGUAGE sql AS $$SELECT 'a'::text$$;
CREATE FUNCTION app.ambiguous(integer) RETURNS text LANGUAGE sql AS $$SELECT 'i'::text$$;
"""
CAST = "CREATE CAST (app.shade AS text) WITH FUNCTION "
# Distinct output-only arguments are ignored by pg_proc.proargtypes.
CASES = [
    (CAST + "conv", "00000"),
    (CAST + "public.conv", "00000"),
    (CAST + "app.conv(OUT ignored app.missing, IN arg app.shade)", "00000"),
    (CAST + "app.conv(VARIADIC x app.shade)", "00000"),
    (CAST + "app.conv(app.sample.s%TYPE)", "00000"),
    (CAST + "app.conv(sample.s%TYPE)", "00000"),
    (CAST + "postgres.app.conv(postgres.app.shade)", "00000"),
    (CAST + "postgres.app.conv(postgres.app.sample.s%TYPE)", "00000"),
    ("CREATE CAST (SETOF app.shade AS text) WITH FUNCTION app.conv(x SETOF app.shade)", "00000"),
    ("CREATE CAST (app.shade ARRAY[3] AS integer) WITH INOUT", "00000"),
    ("CREATE CAST (numeric(12,2) AS uuid) WITH INOUT", "00000"),
    ("CREATE CAST (varchar(0) AS uuid) WITH INOUT", "22023"),
    ("CREATE CAST (numeric(5+1) AS uuid) WITH INOUT", "42601"),
    (CAST + "app.conv(IN ignored app.shade(2))", "42601"),
    ("CREATE TRANSFORM FOR app.shade LANGUAGE plpgsql (FROM SQL WITH FUNCTION authorization)", "42883"),
    ("CREATE TRANSFORM FOR app.shade LANGUAGE plpgsql (TO SQL WITH FUNCTION app.ambiguous)", "42725"),
    ("CREATE TRANSFORM FOR app.shade(7) LANGUAGE plpgsql (TO SQL WITH FUNCTION authorization)", "42601"),
    (CAST + "app.ambiguous", "42725"),
    (CAST + "masked", "42883"),
    (CAST + "masked(app.shade)", "42809"),
    (CAST + "app.only_proc", "42883"),
    (CAST + "app.only_proc(app.shade)", "42809"),
    (CAST + "app.ambiguous(int, text)", "42883"),
    (CAST + "app.conv(OUT ignored app.shade)", "42883"),
    (CAST + "other_database.app.conv(app.shade)", "0A000"),
    (CAST + "app.conv(other_database.app.shade)", "0A000"),
]


def render(binary, sql):
    proc = subprocess.run([binary, "--postgres"], input=sql, text=True, capture_output=True, timeout=20)
    assert proc.returncode == 0 and not proc.stderr, (sql, proc.stderr)
    return proc.stdout.strip()


def check_form(binary, file, sql, state):
    status = "valid" if state == "00000" else "invalid"
    result = cli(binary, ["--assurance", "contract", "--schema", str(file)], sql, 0 if status == "valid" else 1)
    assert (result["profile"], result["status"]) == (PROFILE, status), (sql, result)
    if status == "invalid":
        assert result["diagnostic"]["code"] == "postgresql." + state, (sql, result, state)
    else:
        assert result["evidence"] == "declarative-derivation"
    return result


def replay_refutations(workdir, schema, observations):
    cases_file = schema.with_name("identity-refutations.json")
    cases_file.write_text(json.dumps(observations))
    code = """import Tests.Conversions
#eval show IO Nat from do
  let some schema ← IO.getEnv "SQLEAN_CONVERSION_SCHEMA" | throw (IO.userError "missing schema")
  let some cases ← IO.getEnv "SQLEAN_CONVERSION_CASES" | throw (IO.userError "missing cases")
  SQLean.Tests.checkConversionIdentityRefutations schema cases
"""
    env = {**os.environ, "SQLEAN_CONVERSION_SCHEMA": str(schema), "SQLEAN_CONVERSION_CASES": str(cases_file)}
    replay = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True, capture_output=True,
                            cwd=workdir, env=env, timeout=90)
    assert replay.returncode == 0 and replay.stdout.strip() == str(len(observations)), (replay.stdout, replay.stderr)


def generated(binary, file, pg, workdir, initial):
    rows = [row for row in json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text())
            if row["grammar_family"] in {"CreateCastStmt", "CreateTransformStmt", "DropCastStmt", "DropTransformStmt"}]
    assert Counter(r["grammar_family"] for r in rows) == {name: 50 for name in ("CreateCastStmt", "CreateTransformStmt", "DropCastStmt", "DropTransformStmt")}
    sources = [(r["id"], sql) for r in rows for sql in (r["sql"], render(binary, r["sql"]))]
    # Raising a private sentinel after a success rolls back that individual DDL.
    observe = """
    CREATE FUNCTION pg_temp.catalog_image() RETURNS jsonb LANGUAGE sql AS $$
      SELECT jsonb_build_array((SELECT jsonb_agg(to_jsonb(c) ORDER BY oid) FROM pg_cast c),
                                (SELECT jsonb_agg(to_jsonb(t) ORDER BY oid) FROM pg_transform t))
    $$;
    CREATE FUNCTION pg_temp.try_conversion(q text) RETURNS text LANGUAGE plpgsql AS $$
    DECLARE initial jsonb := pg_temp.catalog_image();
    BEGIN
      EXECUTE q;
      IF pg_temp.catalog_image() IS DISTINCT FROM initial THEN RETURN 'changed'; END IF;
      RAISE EXCEPTION USING ERRCODE='ZX001';
    EXCEPTION WHEN SQLSTATE 'ZX001' THEN RETURN '00000'; WHEN OTHERS THEN RETURN SQLSTATE;
    END $$;
    """
    statements = ["SELECT pg_temp.try_conversion(" + sql_literal(sql) + ");" for _, sql in sources]
    records = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"],
                  input="SET search_path=pg_catalog,app,public;\n" + observe + "\n".join(statements)).stdout.splitlines()
    histogram = Counter()
    for (case, sql), native_state in zip(sources, records, strict=True):
        report = check_form(binary, file, sql, native_state)
        if native_state == "00000":
            assert normalized(report["outputConversionState"]) == normalized(initial), (case, sql)
        histogram[native_state] += 1
        if native_state == "42601":
            assert case == "grammar-CreateTransformStmt-033", (case, sql)
    assert histogram == {"42601": 2, "42704": 216, "42883": 92, "42P17": 4, "00000": 46, "2BP01": 40}, histogram
    replay_refutations(workdir, file, [(sql, state) for (_, sql), state in zip(sources, records, strict=True) if state != "00000"])
    return len(sources)


def real_state(pg):
    state = snapshot(pg, None, type_names=TYPES, routine_names=FUNCTIONS)
    metadata = native(pg, """SET search_path=pg_catalog,app,public;
      SELECT json_build_object('database',current_database(),'anchors',json_build_array(json_build_object(
          'schema',n.nspname,'relation',r.relname,'column',a.attname,'typeOid',a.atttypid::bigint,
          'visible',pg_table_is_visible(r.oid))))
      FROM pg_class r JOIN pg_namespace n ON n.oid=r.relnamespace JOIN pg_attribute a ON a.attrelid=r.oid
      WHERE r.oid='app.sample'::regclass AND a.attname='s' AND NOT a.attisdropped""")
    state["identityScope"] = json.loads(metadata)
    return state


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--lean-root", type=Path, default=ROOT)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, connection(args) as pg:
        native(pg, SETUP)
        state = real_state(pg)
        file = Path(tmp) / "schema.json"
        file.write_text(json.dumps({"tables": [], "conversionState": state}))
        count = generated(args.binary, file, pg, args.lean_root, state)
        state = real_state(pg)
        file.write_text(json.dumps({"tables": [], "conversionState": state}))
        authored_errors = []
        for original, sqlstate in CASES:
            for sql in (original, render(args.binary, original)):
                report = check_form(args.binary, file, sql, sqlstate)
                native(pg, "SET search_path=pg_catalog,app,public; " + sql,
                       None if sqlstate == "00000" else sqlstate)
                if sqlstate != "00000":
                    authored_errors.append((sql, sqlstate))
                else:
                    after = real_state(pg)
                    assert normalized(report["outputConversionState"]) == normalized(after), (sql, after, report)
                    row = next(c for c in after["casts"] if c not in state["casts"])
                    target = next(t for t in state["types"] if t["oid"] == row["target"])
                    source = next(t for t in state["types"] if t["oid"] == row["source"])
                    # Names here come exclusively from our authored fixture and PostgreSQL's pg_type rows.
                    native(pg, f'DROP CAST ("{source["schema"]}"."{source["name"]}" AS "{target["schema"]}"."{target["name"]}")')
                count += 1
        replay_refutations(args.lean_root, file, authored_errors)
        bare = dict(state)
        del bare["identityScope"]
        file.write_text(json.dumps({"tables": [], "conversionState": bare}))
        for sql in (CAST + "app.conv(app.sample.s%TYPE)", CAST + "postgres.app.conv(app.shade)"):
            assert cli(args.binary, ["--assurance", "contract", "--schema", str(file)], sql, 3)["status"] == "unsupported"
    print(f"PASS: {count} source/canonical cast and transform identities, 200 fixed generated inputs, "
          "exact SQLSTATEs, stored catalog/dependency transitions and two incomplete-snapshot boundaries.")


if __name__ == "__main__":
    main()
