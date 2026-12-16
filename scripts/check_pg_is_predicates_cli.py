#!/usr/bin/env python3
"""Replay PostgreSQL XML document, Unicode normalization and SQL/JSON type predicates."""
import argparse
from dataclasses import dataclass
import json
import subprocess
from pathlib import Path
import unicodedata

from check_postgresql_cli import ROOT, connection, run, sql_literal
from check_pg_expression_forms_cli import cli


@dataclass(frozen=True)
class Case:
    sql: str
    status: str = "valid"
    value: str | None = None
    label: str = "?column?"
    nullable: bool = False
    prepare: str = "00000"
    document_prepare: str | None = None
    execution: str = "00000"


def valid(sql, result, **options):
    return Case("SELECT " + sql, value=None if result is None else str(result).lower(), **options)


def cases():
    result = []
    data = [
        ("'1'", "SCALAR", False), ("'null'", "SCALAR", False),
        ("'{}'", "OBJECT", False), ("'[1,2]'", "ARRAY", False),
        ("'{bad'", None, False), ("'{\"a\":1,\"a\":2}'", "OBJECT", True),
        ("""'[{"a":1,"a":2}]'""", "ARRAY", True),
        ("""'{"a":1,"a":2}'::jsonb""", "OBJECT", False),
    ]
    for index, (subject, actual, duplicates) in enumerate(data):
        for kind in ("", "VALUE", "ARRAY", "OBJECT", "SCALAR"):
            for negated in (False, True):
                clause = ["", " WITH UNIQUE", " WITH UNIQUE KEYS", " WITHOUT UNIQUE", " WITHOUT UNIQUE KEYS"][
                    (index + len(kind) + int(negated)) % 5]
                matches = actual is not None and kind in ("", "VALUE", actual)
                matches &= not (duplicates and clause.startswith(" WITH UNIQUE"))
                result.append(valid(subject + (" IS NOT JSON" if negated else " IS JSON") +
                                    (" " + kind if kind else "") + clause, bool(matches) != negated))
    for text in ("é", "e\u0301", "ﬀ"):
        for form in ("", "NFC", "NFD", "NFKC", "NFKD"):
            for negated in (False, True):
                expression = sql_literal(text) + (" IS NOT " if negated else " IS ") + (form + " " if form else "") + "NORMALIZED"
                result.append(valid(expression, unicodedata.is_normalized(form or "NFC", text) != negated,
                                    label="?column?" if negated else "is_normalized"))
    result.extend([
        valid("NULL IS JSON OBJECT WITH UNIQUE KEYS", None, nullable=True),
        valid("CAST(NULL AS pg_catalog.xml) IS DOCUMENT", None, nullable=True),
        valid("NULL IS NOT DOCUMENT", None, nullable=True),
        valid("'<tag9/>' IS DOCUMENT", True), valid("'<a/>' IS NOT DOCUMENT", False),
        valid("""'<?xml version="1.1" standalone="yes"?><root/>' IS DOCUMENT""", True),
        valid("""'<?xml version="1.0" encoding="UTF-8"?><root/>' IS DOCUMENT""", True),
        valid("'<!DOCTYPE a><a/>' IS DOCUMENT", True),
        valid("""'<x name="A &amp; B" id="1"><y/></x>' IS DOCUMENT""", True),
        valid("""'<p:x xmlns:p="http://example.test"><p:y/><z/></p:x>' IS DOCUMENT""", True),
        valid("""'<r xmlns="relative"/>' IS DOCUMENT""", True),
        valid("'<r><!-- a --><![CDATA[<&>]]><?item contents?></r>' IS DOCUMENT", True),
        Case("""SELECT '<p:x xmlns:p="http://example.test"><p:y/><z/></x>' IS DOCUMENT""",
             "invalid", prepare="2200N", document_prepare="2200M"),
        Case("""SELECT '<p:x xmlns:p="a" xmlns:p="b"/>' IS DOCUMENT""",
             "invalid", prepare="2200N", document_prepare="2200M"),
        Case("""SELECT '<x name="a" name="b"/>' IS DOCUMENT""", "invalid",
             prepare="2200N", document_prepare="2200M"),
        Case("SELECT '<r>&unknown;</r>' IS DOCUMENT", "invalid",
             prepare="2200N", document_prepare="2200M"),
        valid("'<x/>'::pg_catalog.xml IS DOCUMENT IS TRUE", True),
        valid("NULL::varchar(6) IS NORMALIZED", None, label="is_normalized", nullable=True),
        valid("NULL::pg_catalog.pg_node_tree IS NFD NORMALIZED", None, label="is_normalized", nullable=True),
        valid("TRUE BETWEEN NULL IS NOT DOCUMENT AND FALSE", False, nullable=True),
        valid("TRUE BETWEEN NULL IS DOCUMENT AND TRUE", None, nullable=True),
        valid("'[]'::bytea IS JSON ARRAY", True), valid("'no'::name IS JSON", False),
        valid("NULL::pg_catalog.\"char\" IS NFC NORMALIZED", None, label="is_normalized", nullable=True),
        Case("SELECT '\\xff'::bytea IS JSON", execution="22021"),
        Case("SELECT 'content' IS DOCUMENT", "valid", "false", document_prepare="2200M"),
        Case("SELECT '<unclosed' IS DOCUMENT", "invalid", prepare="2200N", document_prepare="2200M"),
    ])
    for expr, state in [
        ("1 IS NOT JSON", "42804"), ("TRUE IS JSON OBJECT WITHOUT UNIQUE", "42804"),
        ("NULL::pg_catalog.xml IS JSON ARRAY", "42804"), ("NULL::pg_catalog.\"char\" IS JSON", "42804"),
        ("NULL::pg_catalog.pg_node_tree IS JSON", "42804"), ("NULL::date IS JSON", "42804"),
        ("NULL::int[] IS JSON", "42804"), ("1 IS NORMALIZED", "42883"), ("NULL::json IS NOT NFC NORMALIZED", "42883"),
        ("NULL::bytea IS NFD NORMALIZED", "42883"), ("'x'::text IS DOCUMENT", "42804"),
        ("1 IS NOT DOCUMENT", "42804"), ("NULL::jsonb IS DOCUMENT", "42804"),
    ]:
        result.append(Case("SELECT " + expr, "invalid", prepare=state))
    return result


OBSERVE = """
CREATE FUNCTION pg_temp.observe(q text) RETURNS text LANGUAGE plpgsql AS $body$
DECLARE label text; typ text; value text; state text := '00000';
BEGIN
  EXECUTE 'PREPARE observed AS ' || q;
  EXECUTE 'CREATE TEMP VIEW description AS ' || q;
  SELECT attname, atttypid::regtype::text INTO STRICT label,typ FROM pg_catalog.pg_attribute
    WHERE attrelid='pg_temp.description'::regclass AND attnum=1;
  DROP VIEW description;
  BEGIN EXECUTE 'EXECUTE observed' INTO value; EXCEPTION WHEN OTHERS THEN state := SQLSTATE; END;
  DEALLOCATE observed;
  RETURN json_build_array('00000',label,typ,state,value)::text;
EXCEPTION WHEN OTHERS THEN RETURN json_build_array(SQLSTATE)::text;
END $body$;
"""


def check_pinned_view(binary, pg):
    source_id = "statement-family:postgres:src/test/regress/sql/sqljson.sql:statement-146"
    with (ROOT / "fixtures/statement_families/concrete.jsonl").open() as fixture:
        sources = [r["sql"] for r in map(json.loads, fixture) if r["id"] == source_id]
    assert len(sources) == 1
    source = sources[0]
    rendered = subprocess.run([str(binary), "--postgres"], input=source, text=True,
                              capture_output=True, check=True, timeout=20).stdout.strip()
    for sql in (source, rendered):
        report = cli(binary, ["--assurance", "contract"], sql, 0)
        assert report["status"] == "valid" and report["evidence"] == "declarative-derivation", report
        assert report["outputViews"] == [{"name": "is_json_view", "schema": "public"}], report
        script = "BEGIN; " + sql.rstrip(";") + "; " + """
            SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod),
                'nullable',NOT attnotnull,'collation',NULL) ORDER BY attnum)
            FROM pg_attribute WHERE attrelid='public.is_json_view'::regclass AND attnum>0;
            SELECT json_agg(row_to_json(v)) FROM public.is_json_view AS v; ROLLBACK;
        """
        lines = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=script).stdout.splitlines()
        assert json.loads(lines[0]) == report["viewColumns"], (sql, lines, report)
        assert json.loads(lines[1]) == [{"any": True, "scalar": True, "array": False, "object": True}] * 3, lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    records = cases()
    assert len({c.sql for c in records}) == len(records)
    compiled = []
    for case in records:
        rendered = cli(args.binary, ["--render-assurance", "postgres"], case.sql, 0)["sql"]
        for sql in (case.sql, rendered):
            # The bootstrap setting is CONTENT. A DOCUMENT session is tested independently below.
            code = {"valid": 0, "invalid": 1}[case.status]
            output = cli(args.binary, ["--assurance", "contract"], sql, code)
            assert output["status"] == case.status, (sql, output)
            if case.status == "valid":
                assert output["evidence"] == "declarative-derivation", (sql, output)
                assert output["outputColumns"] == [dict(name=case.label, type="bool", nullable=case.nullable)], (sql, output)
            if case.status == "invalid":
                assert output["diagnostic"]["code"] == "postgresql." + case.prepare, (sql, output)
            compiled.append((case, sql))
    with connection(args) as pg:
        version = int(run([*pg, "-XAtc", "SHOW server_version_num"]).stdout)
        assert 160000 <= version < 170000
        check_pinned_view(args.binary, pg)
        for setting in ("CONTENT", "DOCUMENT"):
            script = OBSERVE + f"SET xmloption TO {setting};\n" + "\n".join(
                "SELECT pg_temp.observe(" + sql_literal(sql) + ");" for _, sql in compiled)
            observed = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=script).stdout.splitlines()
            assert len(observed) == len(compiled)
            for (case, sql), raw in zip(compiled, observed):
                state = case.document_prepare if setting == "DOCUMENT" and case.document_prepare else case.prepare
                expected = [state] if state != "00000" else [state, case.label, "boolean", case.execution, case.value]
                assert json.loads(raw) == expected, (setting, sql, expected, raw)
    print(f"PASS PG{version}: {len(records)} query cases, {len(compiled) * 2} original/canonical "
          "result, descriptor or SQLSTATE comparisons under both xmloption settings; pinned is_json_view metadata and rows.")


if __name__ == "__main__":
    main()
