#!/usr/bin/env python3
"""Check complete system-view shapes, SQL domain identity and PostgreSQL protocol descriptions."""
import argparse
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from application_system_catalog import system_view_metadata
from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_postgresql_cli import connection, run
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-information-schema-v0.1"
WIRE = {
    "sql_identifier": ("name", "name"),
    "yes_or_no": ("varchar(3)", "character varying(3)"),
    "cardinal_number": ("int32", "integer"),
    "character_data": ("varchar", "character varying"),
}


@dataclass(frozen=True)
class Field:
    name: str
    wire: str
    display: str
    sql: str
    coll: str | None
    nullable: bool


def domain(name, typ):
    wire, display = WIRE[typ]
    return Field(
        name, wire, display, "information_schema." + typ, None if typ == "cardinal_number" else "C", True
    )


def source(provider, key):
    file = ROOT / "fixtures/external_postgresql" / (provider + ".jsonl")
    matches = [
        r["sql"] for l in file.read_text().splitlines() if (r := json.loads(l))["id"].endswith(":" + key)
    ]
    require(len(matches) == 1, key)
    return matches[0]


@dataclass(frozen=True)
class Case:
    sql: str
    fields: list
    params: str = ""
    args: str = ""
    rows: tuple | None = None


def cases(metadata):
    tests = [
        Case(
            source("temporal", "listTablesQuery"),
            [domain("table_name", "sql_identifier")],
            rows=("systemview_probe",),
        ),
        Case(
            source("river", "schemaGetExpired"),
            [Field("schema_name", "text", "text", "text", "C", True)],
            "text?,name?",
            "'app_probe%','z'",
            ("app_probe",),
        ),
        Case(
            source("river", "columnExists"),
            [Field("exists", "bool", "boolean", "boolean", None, False)],
            "text?,text?",
            "'systemview_probe','n'",
            ("t",),
        ),
        Case(
            "SELECT c.column_name AS item, c.ordinal_position, c.is_nullable, c.column_default, "
            "c.column_name::text AS display FROM information_schema.columns c "
            "WHERE c.table_name='systemview_probe' AND c.column_name='n'",
            [
                domain("item", "sql_identifier"),
                domain("ordinal_position", "cardinal_number"),
                domain("is_nullable", "yes_or_no"),
                domain("column_default", "character_data"),
                Field("display", "text", "text", "text", "C", True),
            ],
            rows=("n|1|YES||n",),
        ),
    ]
    for view in metadata["views"]:
        tests.append(
            Case(
                "SELECT s.* FROM information_schema." + view["name"] + " AS s",
                [domain(col["name"], col["type"]) for col in view["columns"]],
            )
        )
    return tests


def check(sql, path, params="", status="valid", depth=1024):
    args = ["--assurance", "contract", "--schema", str(path), "--max-depth", str(depth)]
    if params:
        args += ["--param-types", params]
    result = invoke(args, stdin=sql)
    require(result.returncode == EXIT_CODES[status] and result.stdout and not result.stderr, (sql, result))
    doc = strict_json(result.stdout)
    require((doc["profile"], doc["status"]) == (PROFILE, status), (sql, doc))
    if status != "valid":
        require(doc["evidence"] == "none" and "sqlOutputTypes" not in doc and "outputColumns" not in doc, doc)
    return doc


def static(case, path):
    doc = check(case.sql, path, case.params)
    require(
        doc["evidence"] == "declarative-derivation"
        and doc["catalogUnchanged"] is True
        and doc["typePrecision"] == "exact"
        and doc["outputColumns"]
        == [{"name": f.name, "type": f.wire, "nullable": f.nullable} for f in case.fields]
        and doc["outputCollations"] == [f.coll for f in case.fields]
        and doc["sqlOutputTypes"] == [f.sql for f in case.fields],
        (case.sql, doc),
    )
    canon = invoke(["--postgres"], stdin=case.sql)
    require(canon.returncode == 0 and canon.stdout, case.sql)
    rendered = canon.stdout.strip().removesuffix(";")
    require(check(rendered, path, case.params) == doc, rendered)
    return [case.sql, rendered]


def native(psql, cases_and_forms):
    cmds = ["BEGIN;", "CREATE TABLE public.systemview_probe(n integer);", "CREATE SCHEMA app_probe;"]
    expected = []
    for i, (case, forms) in enumerate(cases_and_forms):
        for form in forms:
            sql = form.strip().removesuffix(";")
            cmds += ["\\echo system-view-" + str(i)]
            expected.append("system-view-" + str(i))
            params = "(" + case.params.replace("?", "") + ")" if case.params else ""
            cmd = "EXECUTE sys_q" + ("(" + case.args + ")" if case.args else "")
            cmds += ["PREPARE sys_q" + params + " AS\n" + sql + ";", cmd, "\\gdesc"]
            expected.extend(f.name + "|" + f.display for f in case.fields)
            if case.rows is not None:
                cmds.append(cmd + ";")
                expected.extend(case.rows)
            cmds.append("DEALLOCATE sys_q;")
            if not case.params:
                names = ",".join(f"c{j}" for j in range(len(case.fields)))
                cmds += [
                    "CREATE TEMP VIEW sys_observe(" + names + ") AS\n" + sql + ";",
                    "SELECT format_type(a.atttypid,a.atttypmod),coalesce(c.collname,'-') "
                    "FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation "
                    "WHERE a.attrelid='sys_observe'::regclass AND a.attnum>0 ORDER BY a.attnum;",
                    "DROP VIEW sys_observe;",
                ]
                expected.extend(f.sql + "|" + (f.coll or "-") for f in case.fields)
    cmds.append("ROLLBACK;")
    actual = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(cmds)).stdout.splitlines()
    for i, want in enumerate(expected):
        if actual[i : i + 1] != [want]:
            tag = next(x for x in reversed(expected[: i + 1]) if x.startswith("system-view-"))
            raise AssertionError((tag, want, actual[i : i + 1]))
    require(len(actual) == len(expected), "extra native output")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    with TemporaryDirectory() as tmp, connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, version)
        meta = system_view_metadata(psql)
        require(
            [(v["name"], len(v["columns"])) for v in meta["views"]]
            == [("columns", 44), ("schemata", 7), ("tables", 12)],
            meta,
        )
        install = lambda m: {"tables": [], "informationSchema": m}
        path = Path(tmp) / "information_schema.json"
        path.write_text(json.dumps(install(meta)))
        rows = [(c, static(c, path)) for c in cases(meta)]
        native(psql, rows)
        check("SELECT ordinal_position+1 FROM information_schema.columns", path, status="unsupported")
        check(rows[0][0].sql, path, status="inconclusive", depth=0)
        for edit in [
            "missing_attribute",
            "wrong_domain",
            "domain_constraint",
            "unexpected_column",
            "collation",
            "view_order",
            "domain_typmod",
        ]:
            altered = deepcopy(meta)
            first = altered["views"][0]["columns"]
            if edit == "missing_attribute":
                first.pop()
            elif edit == "wrong_domain":
                first[0]["type"] = "character_data"
            elif edit == "domain_constraint":
                altered["domains"][0]["constraints"] = []
            elif edit == "unexpected_column":
                first.append(first[0])
            elif edit == "collation":
                first[0]["collation"] = "pg_catalog.default"
            elif edit == "view_order":
                altered["views"].reverse()
            elif edit == "domain_typmod":
                altered["domains"][-1]["baseTypmod"] = -1
            path.write_text(json.dumps(install(altered)))
            doc = check(rows[0][0].sql, path, status="unsupported")
            require(doc["diagnostic"]["code"] == "system_view_snapshot", doc)
        clash = install(meta)
        clash["tables"] = [{"schema":"information_schema","name":"tables","columns":[{"name":"fake","type":"int"}]}]
        path.write_text(json.dumps(clash))
        check(rows[0][0].sql,path,status="unsupported")
        path.write_text('{"tables":[]}')
        check(rows[0][0].sql, path, status="unsupported")
    print(
        f"PASS: all 63 information_schema attributes, four domains, three unmodified application queries; "
        f"{sum(len(forms) for _,forms in rows)} native wire descriptions and 9 snapshot boundaries on PostgreSQL {version}"
    )


if __name__ == "__main__":
    main()
