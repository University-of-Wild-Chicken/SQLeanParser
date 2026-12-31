#!/usr/bin/env python3
"""Check typed SQL/XML construction and PostgreSQL regression-view descriptors on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_postgresql_cli import ROOT, connection, run, sql_literal
from check_pg_expression_forms_cli import cli


# Each record specifies the result label, SQL type/typmod, nullability, native text
# value, and (for successful analysis) any error deferred to execution.
VALID = [
    ("xmlexists('/a' passing '<a/>')", "xmlexists", "bool", "boolean", False, "true", "00000"),
    ("xmlexists('/b' passing by value xmlparse(document '<a/>') by ref)", "xmlexists", "bool", "boolean", False, "false", "00000"),
    ("xmlexists(null passing by ref '<a/>' by value)", "xmlexists", "bool", "boolean", True, None, "00000"),
    ("xmlexists('/d' passing null by ref)", "xmlexists", "bool", "boolean", True, None, "00000"),
    ("xmlparse(content 42)", "xmlparse", "xml", "xml", False, "42", "00000"),
    ("xmlparse(content null)", "xmlparse", "xml", "xml", True, None, "00000"),
    ("xmlparse(document '<' strip whitespace)", "xmlparse", "xml", "xml", False, None, "2200M"),
    ("xmlparse(document '<d/>' preserve whitespace)", "xmlparse", "xml", "xml", False, "<d/>", "00000"),
    ("xmlserialize(document '<d><a>42</a></d>' as varchar no indent)", "xmlserialize", "varchar", "character varying", False, "<d><a>42</a></d>", "00000"),
    ("xmlserialize(content '<d/>' as char(2))", "xmlserialize", "char(2)", "character(2)", False, None, "22001"),
    ("xmlserialize(content xmlparse(content 'xy') as char(3))", "xmlserialize", "char(3)", "character(3)", False, "xy", "00000"),
    ("xmlserialize(content '<e/>' as name)", "xmlserialize", "name", "name", False, "<e/>", "00000"),
    ("xmlserialize(content null::pg_catalog.xml as text indent)", "xmlserialize", "text", "text", True, None, "00000"),
    ("xmlelement(name e)", "xmlelement", "xml", "xml", False, "<e/>", "00000"),
    ("xmlelement(name e, null)", "xmlelement", "xml", "xml", False, "<e/>", "00000"),
    ("xmlelement(name e,xmlattributes(1 as a,'&' as b),null,'<')", "xmlelement", "xml", "xml", False, '<e a="1" b="&amp;">&lt;</e>', "00000"),
    ("xmlforest(1 as a,2 as a)", "xmlforest", "xml", "xml", False, "<a>1</a><a>2</a>", "00000"),
    ("xmlforest(null as a,null as b)", "xmlforest", "xml", "xml", True, None, "00000"),
    ("xmlpi(name \"bad name\")", "xmlpi", "xml", "xml", False, "<?bad_x0020_name?>", "00000"),
    ("xmlpi(name xml)", "xmlpi", "xml", "xml", False, None, "42601"),
    ("xmlpi(name t,2)", "xmlpi", "xml", "xml", False, "<?t 2?>", "00000"),
    ("xmlpi(name t,null)", "xmlpi", "xml", "xml", True, None, "00000"),
    ("xmlroot('<e/>',version no value, standalone yes)", "xmlroot", "xml", "xml", False, '<?xml version="1.0" standalone="yes"?><e/>', "00000"),
    ("xmlroot(null,version '1.0', standalone no value)", "xmlroot", "xml", "xml", True, None, "00000"),
    ("xmlconcat('<e/>',null)", "xmlconcat", "xml", "xml", False, "<e/>", "00000"),
    ("xmlconcat(null,null)", "xmlconcat", "xml", "xml", True, None, "00000"),
    ("xmlparse(content 'plain text') IS DOCUMENT", "?column?", "bool", "boolean", False, "false", "00000"),
]
INVALID = [
    ("xmlexists(1 passing null)", "42883"), ("xmlexists('/a' passing true)", "42883"),
    ("xmlserialize(content 1 as text)", "42804"), ("xmlserialize(document true as bytea)", "42804"),
    ("xmlserialize(content '<e/>' as int)", "42846"), ("xmlserialize(content '<e/>' as bytea)", "42846"),
    ("xmlconcat('value'::text)", "42804"), ("xmlroot(123, version no value)", "42804"),
    ("xmlforest(1)", "42601"), ("xmlelement(name e,xmlattributes(1))", "42601"),
    ("xmlelement(name e,xmlattributes(1 as x,2 as x))", "42601"),
]
VIEW_IDS = {135, 136, 137, 143}
TABLES = [{"name": "emp", "columns": [{"name": "name", "type": "text"}, {"name": "age", "type": "int"},
                                        {"name": "salary", "type": "int"}]}]
OBSERVE = """
CREATE FUNCTION pg_temp.observe(q text) RETURNS text LANGUAGE plpgsql AS $x$
DECLARE a record; val text; state text:='00000';
BEGIN
  EXECUTE 'CREATE TEMP VIEW probe AS ' || q;
  SELECT attname, format_type(atttypid,atttypmod) AS type,
         (SELECT collname FROM pg_collation WHERE oid=attcollation) AS collation INTO STRICT a
    FROM pg_attribute WHERE attrelid='pg_temp.probe'::regclass AND attnum=1;
  BEGIN EXECUTE 'SELECT * FROM probe' INTO val; EXCEPTION WHEN OTHERS THEN state:=SQLSTATE; END;
  DROP VIEW probe;
  RETURN json_build_array('00000',a.attname,a.type,a.collation,state,val)::text;
EXCEPTION WHEN OTHERS THEN RETURN json_build_array(SQLSTATE)::text;
END $x$;
"""


def check_views(binary, pg):
    records = []
    with (ROOT / "fixtures/statement_families/concrete.jsonl").open() as data:
        for row in map(json.loads, data):
            if row["grammar_family"] == "ViewStmt" and "/xml.sql:statement-" in row["id"]:
                n = int(row["id"].rsplit("-", 1)[1])
                if n in VIEW_IDS:
                    records.append((n, row["sql"]))
    assert {n for n, _ in records} == VIEW_IDS
    with tempfile.TemporaryDirectory() as directory:
        schema = Path(directory) / "catalog.json"
        schema.write_text(json.dumps({"tables": TABLES}))
        for n, source in records:
            canonical = subprocess.run([str(binary), "--postgres"], input=source, capture_output=True,
                                       text=True, timeout=20, check=True).stdout
            for sql in (source, canonical):
                report = cli(binary, ["--assurance", "contract", "--schema", str(schema)], sql, 0)
                assert report["status"] == "valid" and report["evidence"] == "declarative-derivation", (sql, report)
                name = report["outputViews"][0]["name"]
                assert name.isalnum()
                setup = "CREATE TABLE emp(name text, age int, salary int); INSERT INTO emp VALUES ('Ana',30,60);"
                observed = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="BEGIN; " + setup + sql.strip().rstrip(";") + "; " +
                               "SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod),"
                               "'nullable',NOT attnotnull, 'collation',nullif(attcollation,0)::regcollation::text) ORDER BY attnum) "
                               f"FROM pg_attribute WHERE attrelid='{name}'::regclass AND attnum>0; SELECT * FROM {name}; ROLLBACK;").stdout.splitlines()
                native = json.loads(observed[0])
                for col in native:
                    if col["collation"] == '"default"':
                        col["collation"] = "default"
                    if col["type"] == "character varying":
                        col["type"] = "varchar"
                assert native == report["viewColumns"], (n, native, report["viewColumns"])
                expected = {135:'<element _x003A_one:="1" two="deuce">content&amp;</element>',
                            136:"<employee><name>Ana</name><age>30</age><pay>60</pay></employee>",
                            137:"<abc>x</abc>", 143:"<foo><bar>42</bar></foo>"}
                assert observed[1:] == [expected[n]], (n, observed)


def check_supplied_xml(binary, empty, populated, sql, tier, row):
    # An explicit empty inventory can discharge stock scalar, cast and
    # type obligations. A nonempty inventory cannot assume those bindings.
    if tier == "contract":
        held = cli(binary, ["--assurance", tier, "--schema", str(populated)], sql, 3)
        assert held["status"] == "unsupported" and held["evidence"] == "none", (sql, held)
        assert held["diagnostic"]["code"] in {"pg_scalar_operands", "cast_type", "type_catalog_missing"}, held
    bad = len(row) == 1
    report = cli(binary, ["--assurance", tier, "--schema", str(empty)], sql, int(bad))
    assert any("XML" in c and "CONTENT" in c for c in report["externalConditions"]), (sql, report)
    if row[0].startswith("xmlconcat("):
        plan = report["scalarOperands"]
        assert report["profile"] == "sqlean-basic-select-v0.37" and plan["rule"] == "xml-input", report
        assert plan["sqlstate"] == ("2200N" if bad else None), report
        assert plan["fields"] == report.get("outputColumns", []), report
        assert plan["collations"] == report.get("outputCollations", []), report
    if bad:
        assert report["status"] == ("invalid" if tier == "contract" else "rejected"), report
        assert report["diagnostic"]["code"] == "postgresql.2200N" and report["evidence"] == "none", report
        assert not {"outputColumns", "outputCollations"} & report.keys(), report
    else:
        _, label, typ, _, coll, _, _ = row
        # Cast analysis conservatively marks cursor calls nullable. The
        # absent portal fails only at execution in the native replay.
        nullable = label in {"cursor_to_xml", "cursor_to_xmlschema"}
        assert report["outputColumns"] == [dict(name=label, type=typ, nullable=nullable)], report
        assert report["outputCollations"] == [coll] and report["catalogUnchanged"], report
        expected = (("valid", "declarative-derivation", "exact") if tier == "contract" else
                    ("checked", "checker-acceptance", "family"))
        assert (report["status"], report["evidence"], report["typePrecision"]) == expected, report
    return report


def check_initial_xml(binary, pg):
    profile = "sqlean-pg16-initial-xml-v0.1"
    concat = "xmlconcat('abc', 'def')"
    content = [
        (concat, "xmlconcat", "xml", "xml", None, "00000", "abcdef"),
        ("xmlserialize(content 'x<a/>y' as text)", "xmlserialize", "text", "text", "default", "00000", "x<a/>y"),
        ("xmlserialize(document 'plain' as text)", "xmlserialize", "text", "text", "default", "2200L", None),
        ("xml '<a/><b/>' IS DOCUMENT", "?column?", "bool", "boolean", None, "00000", "false"),
        ("xmlroot(xml '<foo/>',version no value)", "xmlroot", "xml", "xml", None, "00000", "<foo/>"),
        ("xml '<!--p--><?a b?><!DOCTYPE x><x/>'", "xml", "xml", "xml", None,
         "00000", "<!--p--><?a b?><!DOCTYPE x><x/>"),
        ("xml '<!-- <!DOCTYPE x> -->'", "xml", "xml", "xml", None, "00000", "<!-- <!DOCTYPE x> -->"),
        ("xpath_exists('//foo', '<foo/>'::xml)", "xpath_exists", "bool", "boolean", None, "00000", "true"),
        ("cursor_to_xml('missing'::refcursor, 3, false, true, '')", "cursor_to_xml", "xml", "xml",
         None, "34000", None),
        ("cursor_to_xmlschema('missing'::refcursor, false, false, '')", "cursor_to_xmlschema", "xml", "xml",
         None, "34000", None),
    ]
    invalid = ["xmlconcat('a','<a></b>')", "'<>' IS NOT DOCUMENT", "xml '<!DOCTYPE x><x/><x/>'",
               "xml '<a/><!DOCTYPE x><x/>'"]
    probes = []
    with tempfile.TemporaryDirectory() as directory:
        schema = Path(directory) / "catalog.json"
        schema.write_text('{"tables":[]}')
        populated = Path(directory) / "populated.json"
        populated.write_text(json.dumps({"tables": TABLES}))
        for row in content + [(sql,) for sql in invalid]:
            query = "SELECT " + row[0]
            canonical = cli(binary, ["--render-assurance", "postgres"], query, 0)["sql"]
            supplied = {}
            for sql in (query, canonical):
                for tier in ("contract", "checked"):
                    current = check_supplied_xml(binary, schema, populated, sql, tier, row)
                    assert supplied.setdefault(tier, current) == current, (sql, tier, current)
                    result = cli(binary, ["--assurance", tier], sql, int(len(row) == 1))
                    assert result["profile"] == profile, (sql, result)
                    assert any("xmloption=CONTENT" in c for c in result["externalConditions"]), result
                    if len(row) == 1:
                        assert result["diagnostic"]["code"] == "postgresql.2200N", result
                        expected = ["2200N"]
                    else:
                        _, label, typ, display, coll, state, value = row
                        assert result["outputColumns"] == [dict(name=label, type=typ, nullable=False)], result
                        assert result["outputCollations"] == [coll], result
                        expected = ["00000", label, display, coll, state, value]
                probes.append((sql, expected))
    batch = "SET xmloption TO CONTENT; " + OBSERVE + "\n".join(
        "SELECT pg_temp.observe(" + sql_literal(sql) + ");" for sql, _ in probes)
    # The text nodes accepted by XMLCONCAT in CONTENT mode are not documents.
    batch += "\nSET xmloption TO DOCUMENT; SELECT pg_temp.observe(" + sql_literal("SELECT " + concat) + ");"
    responses = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=batch).stdout.splitlines()
    assert json.loads(responses[-1]) == ["2200M"], responses[-1]
    for (sql, expected), line in zip(probes, responses[:-1], strict=True):
        assert json.loads(line) == expected, (sql, expected, line)
    return len(probes)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    p.add_argument("--local-bin", required=True)
    args = p.parse_args()
    probes = []
    for good, rows in ((True, VALID), (False, INVALID)):
        for row in rows:
            source = "SELECT " + row[0]
            canonical = cli(args.binary, ["--render-assurance", "postgres"], source, 0)["sql"]
            for sql in (source, canonical):
                report = cli(args.binary, ["--assurance", "contract"], sql, int(not good))
                if good:
                    _, label, typ, display, nullable, val, state = row
                    assert report["evidence"] == "declarative-derivation", (sql, report)
                    assert report["outputColumns"] == [dict(name=label, type=typ, nullable=nullable)], (sql, report)
                    expected = ["00000", label, display, report["outputCollations"][0], state, val]
                else:
                    assert report["diagnostic"]["code"] == "postgresql." + row[1], (sql, report)
                    expected = [row[1]]
                probes.append((sql, expected))
    with connection(args) as pg:
        check_views(args.binary, pg)
        initial = check_initial_xml(args.binary, pg)
        for opt in ("content", "document"):
            query = "SET xmloption TO " + opt + "; " + OBSERVE + "\n".join(
                "SELECT pg_temp.observe(" + sql_literal(sql) + ");" for sql, _ in probes)
            native = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=query).stdout.splitlines()
            assert len(native) == len(probes)
            for (sql, expected), line in zip(probes, native):
                assert json.loads(line) == expected, (sql, opt, expected, line)
    print(f"PASS: {len(VALID)} valid and {len(INVALID)} invalid PostgreSQL XML queries, "
          f"{2*len(probes)} source/canonical comparisons across both XML settings, "
          f"{initial} initial XML observations, {len(VIEW_IDS)} unchanged upstream view definitions, attributes and data.")


if __name__ == "__main__":
    main()
