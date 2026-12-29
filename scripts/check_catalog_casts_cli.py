#!/usr/bin/env python3
"""Check nominal and bit cast identity, nullability, input failures and PostgreSQL typmods."""
import argparse
from dataclasses import dataclass
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_postgresql_cli import connection, run, sql_literal
from check_postgresql_grammar_cli import require, strict_json


DEFAULT = ("pg_catalog", "app", "alt")
ENUM = {"searchPath": DEFAULT, "enums": [
    {"schema": "app", "name": "state", "labels": ["ready", "done"]},
    {"schema": "alt", "name": "state", "labels": ["other", "ready"]},
    {"schema": "alt", "name": "bool", "labels": ["off"]},
    {"schema": "alt", "name": "int4", "labels": ["1"]},
    {"schema": "alt", "name": "regclass", "labels": ["shadow"]}],
    "relations": [{"schema": "app", "name": "river_job_id_seq"}],
    "otherTypes": [{"schema": "blocker", "name": "state"}]}


@dataclass(frozen=True)
class Case:
    sql: str
    status: str = "valid"
    state: str = "00000"
    # Expected pg_namespace, pg_type.typname, pg_attribute.atttypmod
    descriptor: str = ""
    null: bool = False
    params: str = ""
    bound: str = ""
    call_state: str = "00000"
    path: tuple = DEFAULT
    bit: bool = False


def cases():
    source = ROOT / "fixtures/external_postgresql/sources/river/riverdriver/riverpgxv5/internal/dbsqlc/river_job.sql.go"
    sql = source.read_text()
    regclass = re.search(r"'[/][*] TEMPLATE: schema [*]/river_job_id_seq'::regclass", sql).group(0)
    bit_cast = re.search(r"(?i)nullif\(unique_states::integer, 0\)::bit\(8\)", sql)
    require(bit_cast is not None, "pinned River bit-cast fragment changed")
    return [
        Case("SELECT 'ready'::state AS result", descriptor="app|state|-1"),
        Case("SELECT 'off'::bool AS result", descriptor="alt|bool|-1", path=("alt","pg_catalog","app")),
        Case("SELECT '1'::int4 AS result", descriptor="alt|int4|-1", path=("alt","pg_catalog","app")),
        Case("SELECT 'missing'::bool AS result", "invalid", "22P02", path=("alt","pg_catalog","app")),
        Case("SELECT ARRAY['1']::int4 ARRAY[3] AS result", descriptor="alt|_int4|-1", path=("alt","pg_catalog","app")),
        Case("SELECT 'other'::state AS result", descriptor="alt|state|-1", path=("alt","pg_catalog","app")),
        Case('SELECT NULL::"app"."state" AS result', descriptor="app|state|-1", null=True),
        Case("SELECT ARRAY['ready',NULL]::state[] AS result", descriptor="app|_state|-1"),
        Case("SELECT $1::state AS result", descriptor="app|state|-1", null=True, params="text", bound="'ready'"),
        Case("SELECT $1::state[] AS result", descriptor="app|_state|-1", params="text[]", bound="ARRAY['ready']"),
        Case("SELECT $1::state AS result", descriptor="app|state|-1", params="text", bound="'typo'", call_state="22P02"),
        Case("SELECT 'typo'::state AS result", "invalid", "22P02"),
        Case("SELECT NULL::missing_type AS result", "unsupported", "42704"),
        Case("SELECT NULL::state AS result", "unsupported", path=("blocker","app","pg_catalog")),
        Case("SELECT 'river_job_id_seq'::regclass AS result", descriptor="pg_catalog|regclass|-1"),
        Case("SELECT 'app.river_job_id_seq'::pg_catalog.regclass AS result", descriptor="pg_catalog|regclass|-1"),
        Case("SELECT 'shadow'::regclass AS result", descriptor="alt|regclass|-1", path=("alt","pg_catalog","app")),
        Case("SELECT $1::regclass AS result", descriptor="pg_catalog|regclass|-1", params="text", bound="'missing_rel'", call_state="42P01"),
        Case("SELECT 'missing_rel'::regclass AS result", "unsupported", "42P01"),
        Case("SELECT '4294900000'::regclass AS result", "unsupported"),
        Case("SELECT " + regclass + " AS result", "invalid", "42602"),
        Case("SELECT 6::bit AS result", descriptor="pg_catalog|bit|1", bit=True),
        Case("SELECT 6::bit(8) AS result", descriptor="pg_catalog|bit|8", bit=True),
        Case("SELECT NULL::varbit AS result", descriptor="pg_catalog|varbit|-1", null=True, bit=True),
        Case("SELECT NULL::bit varying(12) AS result", descriptor="pg_catalog|varbit|12", null=True, bit=True),
        Case("SELECT NULLIF($1,0)::bit(8) AS result", descriptor="pg_catalog|bit|8", params="int", bound="0", null=True, bit=True),
        Case("SELECT " + bit_cast.group(0) + " AS result FROM bits_input",
             descriptor="pg_catalog|bit|8", null=True, bit=True),
        Case("SELECT 'XFF'::bit(8) AS result", descriptor="pg_catalog|bit|8", bit=True),
        Case("SELECT '12'::varbit(8) AS result", "invalid", "22P02", bit=True),
        Case("SELECT '12'::bit(8) AS result", "invalid", "22P02", bit=True),
        Case("SELECT 3::smallint::bit(8) AS result", "invalid", "42846", bit=True),
        Case("SELECT 3::varbit(8) AS result", "invalid", "42846", bit=True),
        Case("SELECT $1::bit(8) AS result", descriptor="pg_catalog|bit|8", params="bigint", bound="-1", bit=True),
        Case("SELECT NULL::bit(0) AS result", "invalid", "22023", bit=True),
        Case("SELECT NULL::bit(83886081) AS result", "invalid", "22023", bit=True),
    ]


def static(row, sql, path):
    params = row.params + ("?" if row.params and row.null and not row.bit else "")
    args = ["--assurance","contract","--schema",str(path)]
    if params:
        args.extend(["--param-types",params])
    proc = invoke(args, stdin=sql)
    if row.status == "parse-error":
        require(proc.returncode == 1 and not proc.stdout and proc.stderr.startswith("parse error:"), (sql,proc.stderr))
        return
    obj = strict_json(proc.stdout)
    require(proc.returncode == EXIT_CODES[row.status] and obj["status"] == row.status, (sql,obj))
    profile = ("sqlean-pg16-type-modifiers-v0.1" if row.bit and row.state == "22023" else
               "sqlean-basic-select-v0.37" if row.bit else "sqlean-pg16-catalog-cast-v0.1")
    require(obj["profile"] == profile, (sql,obj))
    if profile == "sqlean-pg16-type-modifiers-v0.1":
        require(obj["diagnostic"]["code"] == "postgresql."+row.state, (sql,obj))
    if row.status == "valid":
        [col] = obj["outputColumns"]
        require(col["name"] == "result" and col["nullable"] == row.null and obj["outputCollations"] == [None], (sql,obj))
        ns, name, typmod = row.descriptor.split("|")
        if row.bit:
            expected = ("bit" if name == "bit" else "bit varying") + (f"({typmod})" if typmod != "-1" else "")
            require(col["type"] == expected, (sql,col))
        else:
            require(col["typeIdentity"] == {"name":name.lstrip("_"), "schema":ns, "array":name.startswith("_")}, (sql,col))


def native(psql, forms):
    commands = ["BEGIN;", "SET LOCAL statement_timeout='5s';", "CREATE SCHEMA app; CREATE SCHEMA alt; CREATE SCHEMA blocker;",
                "CREATE TYPE app.state AS ENUM ('ready','done'); CREATE TYPE alt.state AS ENUM ('other','ready');",
                "CREATE TYPE alt.bool AS ENUM ('off'); CREATE TYPE alt.int4 AS ENUM ('1');",
                "CREATE TYPE alt.regclass AS ENUM ('shadow'); CREATE DOMAIN blocker.state AS integer;",
                "CREATE SEQUENCE app.river_job_id_seq; CREATE TABLE app.bits_input(unique_states integer);",
                "CREATE FUNCTION pg_temp.try_sql(q text) RETURNS text LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; RETURN '00000'; "
                "EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$;"]
    expected = []
    for i,(row,sql) in enumerate(forms):
        probe = f"cast_check_{i}"
        commands.append("SET LOCAL search_path=" + ",".join(row.path) + ";")
        sig = f"({row.params})" if row.params else ""
        commands.append("SELECT pg_temp.try_sql(" + sql_literal(f"PREPARE {probe}{sig} AS {sql}") + ");")
        expected.append(row.state)
        if row.status == "valid":
            args = f"({row.bound})" if row.params else ""
            commands.append("SELECT pg_temp.try_sql(" + sql_literal(f"EXECUTE {probe}{args}") + ");")
            expected.append(row.call_state)
            # Use a typed NULL to retain the prepared input type for view metadata,
            # including the cases whose chosen runtime value fails conversion.
            body = sql.replace("$1",f"(NULL::{row.params})") if row.params else sql
            commands.append("CREATE TEMP VIEW " + probe + " AS " + body.rstrip(";") + ";")
            commands.append("SELECT n.nspname,t.typname,a.atttypmod FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid "
                            "JOIN pg_namespace n ON n.oid=t.typnamespace WHERE a.attrelid="
                            + sql_literal("pg_temp."+probe)+"::pg_catalog.regclass AND a.attnum=1;")
            expected.append(row.descriptor)
    for typ in ("bit", "varbit"):
        for operator, truth in (("=", "f"), ("<>", "t"), ("<", "t"), ("<=", "t"), (">", "f"), (">=", "f")):
            exprs = [f"'0'::{typ} {operator} ANY(ARRAY['1'::{typ}])",
                     f"ROW('0'::{typ},1) {operator} ROW('1'::{typ},1)"]
            sql = "SELECT " + ", ".join(exprs)
            report = strict_json(invoke(["--assurance", "contract"], stdin=sql).stdout)
            require(report["status"] == "valid" and [c["type"] for c in report["outputColumns"]] == ["bool", "bool"],
                    (sql, report))
            commands.append(sql + ";")
            expected.append(truth + "|" + truth)
    commands += ["SELECT 6::bit, 6::bit(8), (-1)::bit(8), NULLIF(0,0)::bit(8) IS NULL;", "ROLLBACK;"]
    expected += ["0|00000110|11111111|t"]
    got = run([*psql,"-XqAt","-v","ON_ERROR_STOP=1"],input="\n".join(commands)).stdout.splitlines()
    require(got == expected, f"native cast mismatch: {[(a,b) for a,b in zip(got,expected) if a!=b][:5]}")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    rows=cases()
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"schema.json"
        forms=[]
        for row in rows:
            path.write_text(json.dumps({"tables":[{"name":"bits_input","columns":[{"name":"unique_states","type":"int"}]}],
                                        "typeCatalog":{**ENUM,"searchPath":row.path}}))
            spellings=[row.sql]
            if row.status!="parse-error":
                canonical=invoke(["--postgres"],stdin=row.sql)
                require(canonical.returncode==0, (row,canonical.stderr))
                spellings.append(canonical.stdout.strip())
            for sql in spellings:
                static(row,sql,path)
                forms.append((row,sql))
        for schema in [{"tables":[]}, {"tables":[],"typeCatalog":{**ENUM, "enums":ENUM["enums"]*2}}]:
            path.write_text(json.dumps(schema))
            obj=strict_json(invoke(["--assurance","contract","--schema",str(path)],stdin=rows[0].sql).stdout)
            require(obj["status"] == "invalid", obj)
            if "typeCatalog" not in schema:
                require(obj["diagnostic"]["code"] == "postgresql.42704" and obj["externalConditions"]
                        and obj["expressionResolution"]["name"] == "state", obj)
            else:
                require("expressionResolution" not in obj, obj)
    with connection(args) as psql:
        version=int(run([*psql,"-XAtc","SHOW server_version_num"]).stdout.strip())
        require(160000<=version<170000, version)
        native(psql,forms)
    print(f"PASS: {len(rows)} casts, {len(forms)} source/canonical PREPARE outcomes and "
          f"{sum(r.status=='valid' for r,_ in forms)} execution/descriptor comparisons on PostgreSQL {version}")


if __name__=="__main__":
    main()
