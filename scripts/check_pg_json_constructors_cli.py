#!/usr/bin/env python3
"""Check PostgreSQL SQL/JSON array and object constructors against native stored descriptors."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from check_pg_expression_forms_cli import cli
from check_pg_xml_constructors_cli import OBSERVE
from check_postgresql_cli import ROOT, connection, run, sql_literal


def native_cases():
    # Only these cases need runtime data beyond the typed-NULL matrix.
    return [
        ("json_object()", "{}", "00000"), ("json_array()", "[]", "00000"),
        ("json_object('key' VALUE 1)", '{"key" : 1}', "00000"),
        ("json_object('a':1,'b':'no' NULL ON NULL WITHOUT UNIQUE KEYS RETURNING jsonb)", '{"a": 1, "b": "no"}', "00000"),
        ("json_object('a':NULL ABSENT ON NULL)", "{}","00000"),
        ("json_object(NULL:1)", None, "22004"),
        ("json_object(array[1]:1)", None, "22023"),
        ("json_object('a':1,'a':2 WITH UNIQUE)", None, "22030"),
        ("json_object('p':'[1]' FORMAT JSON)", '{"p" : [1]}', "00000"),
        ("json_array('bad' FORMAT JSON)", None, "22P02"),
        ("json_array(1,NULL,TRUE)", "[1, true]", "00000"),
        ("json_array(1,NULL NULL ON NULL)", "[1, null]", "00000"),
        ("json_array('é', '雪' ABSENT ON NULL RETURNING jsonb)", '["é", "雪"]', "00000"),
        ("json_array(123 RETURNING varchar(3))", "[12", "00000"),
        ("json_array('s' COLLATE \"POSIX\" RETURNING name)", '["s"]', "00000"),
        ("json_array('4' COLLATE \"POSIX\" FORMAT JSON RETURNING name)", "[4]", "00000"),
        ("json_array('4' COLLATE \"POSIX\" FORMAT JSON, '2' COLLATE \"C\" FORMAT JSON RETURNING text)", "[4, 2]", "00000"),
        ("json_object('k' COLLATE \"POSIX\" : '4' COLLATE \"C\" FORMAT JSON RETURNING text)", '{"k" : 4}', "00000"),
        ("json_array(NULL::json, NULL::jsonb)", "[]", "00000"),
        ("json_object(NULL::jsonb:1)", None, "22023"),
        ("json_array(1 RETURNING bytea FORMAT JSON ENCODING UTF8)", "\\x5b315d", "00000"),
    ]


def matrix():
    probes = []
    for typ in (None, "text", "char(5)", "name", 'pg_catalog."char"', "bytea", "json", "jsonb",
                "int", "boolean", "int[]", "pg_catalog.pg_node_tree"):
        value = "NULL" if typ is None else "NULL::" + typ
        for fmt in ("", " FORMAT JSON", " FORMAT JSON ENCODING UTF8"):
            for target in ("", " RETURNING text", " RETURNING name", " RETURNING integer"):
                for name in ("json_array", "json_object"):
                    prefix = "'key' : " if name == "json_object" else ""
                    probes.append(f"{name}({prefix}{value}{fmt}{target})")
    for x in ["utf16","utf32","unknownencoding"]:
        for t in ["text", "bytea", "json"]:
            probes += [f"json_array(NULL::{t} FORMAT JSON ENCODING {x})", f"json_array(1 RETURNING {t} FORMAT JSON ENCODING {x})"]
    assert len(probes) == len(set(probes)) == 306
    return probes


def pinned_view(binary, pg):
    with (ROOT / "fixtures/statement_families/concrete.jsonl").open() as data:
        definitions = {r["id"].rsplit("-",1)[1]:r["sql"] for r in map(json.loads,data)
                       if r["id"] in {"statement-family:postgres:src/test/regress/sql/sqljson.sql:statement-107",
                                      "statement-family:postgres:src/test/regress/sql/sqljson.sql:statement-110"}}
    assert set(definitions) == {"107","110"}
    for index,source in definitions.items():
        name,expected = ("json_object",{"foo":1,"bar":"baz"}) if index == "107" else ("json_array",[1,2])
        view = name + "_view"
        canonical = subprocess.run([str(binary), "--postgres"], input=source, check=True, capture_output=True, text=True).stdout
        for sql in (source, canonical):
            report = cli(binary, ["--assurance", "contract"], sql, 0)
            assert report["status"] == "valid" and report["outputViews"] == [{"name":view,"schema":"public"}], report
            columns = report["viewColumns"]
            actual = run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input="BEGIN; "+sql.strip().rstrip(";")+"; "
                         "SELECT attname,format_type(atttypid,atttypmod),attnotnull,attcollation FROM pg_attribute "
                         f"WHERE attrelid='{view}'::regclass AND attnum>0; SELECT * FROM {view}; ROLLBACK;").stdout.splitlines()
            assert actual[0] == name+"|json|f|0" and json.loads(actual[1]) == expected, actual
            assert columns == [dict(name=name, type="json", nullable=True, collation=None)], columns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    expected = {sql:(state,value) for sql,value,state in native_cases()}
    probes = [*matrix(), *expected]
    forms, records = [], []
    for expr in probes:
        source = "SELECT " + expr
        rendered = cli(args.binary, ["--render-assurance", "postgres"], source, 0)["sql"]
        for sql in (source, rendered):
            result = subprocess.run([str(args.binary), "--assurance", "contract", sql], text=True, capture_output=True, timeout=20)
            report = json.loads(result.stdout)
            assert (report["status"], result.returncode) in (("valid",0),("invalid",1)), (sql, report)
            forms.append(sql)
            records.append((expr,sql,report))
    with connection(args) as pg:
        pinned_view(args.binary, pg)
        bad_encodings = ["SELECT json_object(RETURNING text FORMAT JSON ENCODING invalid_encoding)",
                         "SELECT json_array(RETURNING text FORMAT JSON ENCODING invalid_encoding)",
                         "SELECT json_array(no_column RETURNING missing_type FORMAT JSON ENCODING bad) FROM missing_relation"]
        for source in bad_encodings:
            canonical = subprocess.run([args.binary, "--postgres"], input=source, check=True, capture_output=True, text=True).stdout
            for sql in (source, canonical):
                rows = run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=OBSERVE + "SELECT pg_temp.observe(" + sql_literal(sql) + ");").stdout.splitlines()
                assert json.loads(rows[-1]) == ["22023"], (sql,rows)
                for tier, status in (("contract","invalid"),("checked","rejected")):
                    result = cli(args.binary, ["--assurance", tier], sql, 1)
                    assert (result["status"],result["diagnostic"]["code"],result["productionId"]) == (status,"postgresql.22023",2285), (sql,result)

        statements = [OBSERVE] + ["SELECT pg_temp.observe(" + sql_literal(s) + ");" for s in forms]
        output = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"],input="\n".join(statements)).stdout.splitlines()
    assert len(output) == len(records)
    counts = Counter()
    for (expr,sql,report), line in zip(records,output):
        obs = json.loads(line)
        counts[report["status"]] += 1
        if report["status"] == "invalid":
            assert report["diagnostic"]["code"] == "postgresql." + obs[0] and len(obs) == 1, (sql,report,obs)
            continue
        assert report["evidence"] == "declarative-derivation" and obs[0] == "00000", (sql, report, obs)
        _,label,typ,collation,state,value = obs
        field = report["outputColumns"][0]
        typ = typ.replace("character varying", "varchar").replace("character(", "char(")
        assert field == dict(name=label,type=typ,nullable=False) and report["outputCollations"] == [collation], (sql,report,obs)
        if expr in expected:
            assert (state,value) == expected[expr], (sql,expected[expr],obs)
    print(f"PASS: {len(probes)} SQL/JSON queries, {len(output)} original/canonical comparisons "
          f"({dict(counts)}), {len(expected)} authored execution outcomes, and both stored JSON object/array view definitions.")


if __name__ == "__main__":
    main()
