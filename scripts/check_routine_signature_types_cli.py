#!/usr/bin/env python3
"""Check written routine type names, stored OIDs, temporal defaults and indexed MERGE targets on PG16."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
import textwrap
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import invoke
from check_create_schema_cli import canonical, native
from check_initial_routine_options_cli import fingerprint
from check_initial_sql_definitions_cli import STOCK_CONDITIONS_SHA
from check_postgresql_cli import ROOT, connection
from check_routine_defaults_cli import check
from check_vendored_postgresql_cli import source_spans, vendored_sources


def fixtures():
    rows = [json.loads(line) for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    functions = [r["sql"] for r in rows if r["grammar_family"] == "CreateFunctionStmt"]
    return (next(s for s in functions if "current_date" in s and "dfunc(" in s),
            next(s for s in functions if "merge_sf_test()" in s))


def routine_sources(pg):
    """Every fixed CREATE FUNCTION input gets an independent PostgreSQL outcome."""
    originals = [json.loads(line) for line in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    generated = json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    catalog = """SELECT coalesce(json_agg(json_build_array(proname,prokind,proargtypes::text,
        proallargtypes,proargmodes,proargnames,prorettype,proretset,pronargdefaults,provolatile,proisstrict,
        prosecdef,proparallel,proleakproof,procost,prorows,prolang) ORDER BY proname),'[]')
        FROM pg_proc WHERE pronamespace='public'::regnamespace"""
    def outcome(sql):
        proc = subprocess.run([*pg,"-XAtq","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose","-c",
                               "BEGIN;"+sql.rstrip().rstrip(";")+";"+catalog+";ROLLBACK"],
                              text=True,capture_output=True,timeout=30)
        if proc.returncode:
            match = re.search(r"ERROR:  ([0-9A-Z]{5}):",proc.stderr)
            assert match, (sql,proc.stderr)
            return match.group(1),None
        return "created",json.loads(proc.stdout)
    for inputs, bad_count in [(originals,0),(generated,2)]:
        cases = [r for r in inputs if r["grammar_family"]=="CreateFunctionStmt"]
        assert len(cases)==50
        results=Counter()
        rejected=0
        for row in cases:
            source=row["sql"]
            expected=outcome(source)
            results[expected[0]]+=1
            if inputs is generated and " . * " in source:
                assert invoke(["--postgres"],stdin=source).returncode!=0 and expected[0]=="42601", row
                rejected+=1
            else:
                printed=canonical(source)
                assert canonical(printed)==printed, row["id"]
                assert outcome(printed)==expected, (row["id"],source,printed,expected)
        assert rejected==bad_count
        print(f"{len(cases)} CREATE FUNCTION inputs, {len(cases)-rejected} typed, native outcomes {dict(results)}")


def signature_cases(pg, date_function):
    for sql, declaration, oids, invocation, result in [
        ("CREATE FUNCTION f(x int[5][2]) RETURNS int ARRAY RETURN x",
         "f(int[])", "1007|1007", "f(ARRAY[10,20])", "{10,20}"),
        ("CREATE FUNCTION f(a varchar(3)) RETURNS varchar(2) RETURN a",
         "f(varchar)", "1043|1043", "f('long text')", "long text"),
        ("CREATE FUNCTION AUTHORIZATION(a numeric(6,2)) RETURNS numeric(3) LANGUAGE sql AS 'SELECT a'",
         '"authorization"(numeric)', "1700|1700", '"authorization"(1234.567)', "1234.567"),
        ("CREATE FUNCTION f() RETURNS TABLE(a int ARRAY[2]) LANGUAGE sql AS 'SELECT ARRAY[2,4]'",
         "f()", "0|1007", "f()", "{2,4}"),
        ("CREATE FUNCTION f(x char(2)) RETURNS char RETURN x",
         "f(bpchar)", "1042|1042", "f('abcdef'::pg_catalog.bpchar)", "abcdef"),
        ("CREATE FUNCTION f(x bpchar) RETURNS bpchar LANGUAGE plpgsql AS 'BEGIN RETURN x; END'",
         "f(bpchar)", "1042|1042", "f('abcdef'::pg_catalog.bpchar)", "abcdef"),
        ("CREATE FUNCTION f(x bit(1)) RETURNS bit(2) RETURN x",
         "f(bit)", "1560|1560", "f(B'10101')", "10101"),
        ("CREATE FUNCTION f(x char(4) ARRAY[1]) RETURNS bpchar[] RETURN x",
         "f(bpchar[])", "1014|1014", "f(ARRAY['abcdef'::pg_catalog.bpchar])", "{abcdef}"),
        (date_function, "dfunc(varchar,numeric,date)", "1043|2249",
         "(SELECT c = current_date FROM dfunc('abc',42))", "t"),
    ]:
        for form in (sql, canonical(sql)):
            check(form, "valid")
            prefix = "BEGIN;" + form.rstrip(";") + ";"
            assert native(pg, prefix + "SELECT coalesce(proargtypes[0],0),prorettype FROM pg_proc "
                          + "WHERE oid='" + declaration + "'::regprocedure;ROLLBACK") == oids, form
            assert native(pg, prefix + "SELECT " + invocation + ";ROLLBACK") == result, form
    for sql in ["CREATE FUNCTION f(x SETOF int) RETURNS int RETURN x",
                "CREATE FUNCTION f() RETURNS TABLE(x SETOF int) LANGUAGE sql AS 'SELECT 1'"]:
        for form in (sql, canonical(sql)):
            doc = check(form, "invalid")
            assert doc["diagnostic"]["code"] == "postgresql.42P13", doc
            native(pg, form, "42P13")


def registered_array_call(pg, path):
    proc = "CREATE PROCEDURE public.array_arg(x INT ARRAY[6]) LANGUAGE plpgsql AS 'BEGIN PERFORM x[1]; END'"
    path.write_text(json.dumps({"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":[proc]}}))
    for source in (proc, canonical(proc)):
        check(source, "valid")
        for call in ("CALL array_arg(ARRAY[42,43])", "CALL array_arg(ARRAY[]::int[])"):
            doc = check(call, "valid", path)
            assert doc["profile"] == "sqlean-pg16-procedure-call-v0.1", doc
            native(pg, "BEGIN;" + source.rstrip(";") + ";" + call + ";ROLLBACK")
    column_proc = proc.replace("INT ARRAY[6]", "missing_table.id%TYPE")
    path.write_text(json.dumps({"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":[column_proc]}}))
    check("CALL array_arg(ARRAY[42])","unsupported",path)


def temporal_cases(pg):
    for keyword, name, oid, mod in [
        ("CURRENT_DATE","current_date",1082,-1), ("CURRENT_TIME","current_time",1266,-1),
        ("CURRENT_TIME(3)","current_time",1266,3), ("CURRENT_TIMESTAMP(123)","current_timestamp",1184,6),
        ("LOCALTIME(0)","localtime",1083,0), ("LOCALTIMESTAMP(6)","localtimestamp",1114,6),
    ]:
        src = "SELECT " + keyword
        for sql in (src, canonical(src)):
            col, = check(sql, "valid")["outputColumns"]
            sql_types = {1082:"date",1266:"time",1184:"timestamp",1083:"time",1114:"timestamp"}
            base = sql_types[oid] + (f"({mod})" if mod >= 0 else "")
            expected = base + (" with time zone" if oid in (1266,1184) else "")
            assert (col["name"], col["type"], col["nullable"]) == (name, expected, False), col
            descriptor = native(pg, "BEGIN; CREATE TEMP VIEW v AS " + sql.rstrip(";") +
                                ";SELECT attname,atttypid,atttypmod FROM pg_attribute "
                                "WHERE attrelid='pg_temp.v'::regclass AND attnum=1;ROLLBACK")
            assert descriptor == f"{name}|{oid}|{mod}", descriptor


def merge_cases(pg, path, definition):
    tables = [("sf_target",[("id","int"),("data","text"),("filling","int[]")]),
              ("rule_merge1",[("a","int"),("b","text")])]
    path.write_text(json.dumps({"tables":[dict(name=name,
        columns=[dict(name=k,type=v,nullable=True) for k,v in cols]) for name,cols in tables]}))
    native(pg, "CREATE TABLE sf_target(id int,data text,filling int[]);CREATE TABLE rule_merge1(a int,b text)")
    for form in (definition,canonical(definition)):
        check(form,"valid",path)
        start = "BEGIN;" + form.rstrip(";") + ";"
        # -1 reaches the final, indexed INSERT. 201 reaches the indexed UPDATE.
        rows = ("INSERT INTO sf_target VALUES(201,'x',NULL);INSERT INTO rule_merge1 VALUES(-1,NULL),(201,'v');"
                "SELECT merge_sf_test();SELECT id,coalesce(filling[1],filling[201]) FROM sf_target ORDER BY id;ROLLBACK")
        assert native(pg,start + rows).strip() == "-1|-1\n201|201", form
    base = "MERGE INTO sf_target t USING rule_merge1 s ON t.id=s.a "
    for after, setup, expected in [
        ("WHEN MATCHED THEN UPDATE SET filling[s.a:s.a+1]=ARRAY[7,8]",
         "INSERT INTO sf_target VALUES(1,'x',ARRAY[0,0]);", "{7,8}"),
        ("WHEN NOT MATCHED THEN INSERT (id,filling[s.a]) VALUES (s.a,9)", "", "{9}"),
    ]:
        stmt = base + after
        for form in (stmt, canonical(stmt)):
            check(form,"valid",path)
            assert native(pg, "BEGIN;" + setup + "INSERT INTO rule_merge1 VALUES(1,'x');" + form.rstrip(";")
                          + ";SELECT filling FROM sf_target;ROLLBACK") == expected, form
    for after,code in [("WHEN MATCHED THEN UPDATE SET filling[1]=DEFAULT","0A000"),
                       ("WHEN NOT MATCHED THEN INSERT (filling[1]) VALUES (DEFAULT)","0A000")]:
        for form in (base+after,canonical(base+after)):
            check(form,"invalid",path)
            native(pg,form,code)


def initial_types(pg):
    """Compare each PG16.15 stock type inventory, including arrays and system rows."""
    inventory = (ROOT / "SQLean/InitialCatalog/Types.lean").read_text()
    for namespace, field in [("pg_catalog", "catalogNames"), ("information_schema", "informationSchemaNames")]:
        data = re.search(rf"def {field} : List String :=\s*(\[[^\]]*\])", inventory)
        assert data, field
        actual = native(pg, f"""SELECT typname FROM pg_type
            WHERE typnamespace='{namespace}'::regnamespace ORDER BY typname::text COLLATE "C" """).splitlines()
        assert actual == json.loads(data.group(1)), namespace
    assert native(pg, "SELECT count(*) FROM pg_type WHERE typnamespace IN "
                  "('public'::regnamespace,'pg_toast'::regnamespace)") == "0"


def initial_routines(pg, write):
    """Verify the exact name inventory and the special nextval(regclass) binding."""
    names = native(pg, """SELECT DISTINCT proname::text COLLATE "C" FROM pg_proc
        WHERE pronamespace='pg_catalog'::regnamespace ORDER BY 1""").splitlines()
    assert len(names) == 2694 and all(re.fullmatch(r"[a-zA-Z0-9_]+", n) for n in names)
    assert native(pg, "SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace") == "0"
    assert native(pg, "SELECT oid,proargtypes FROM pg_proc WHERE proname='nextval'") == "1574|2205"
    assert native(pg, "SELECT current_user") == "sqlean_test"
    for field, sql in [
        ("roleNames", "SELECT rolname FROM pg_roles"),
        ("textSearch", "SELECT cfgname FROM pg_ts_config WHERE cfgnamespace='pg_catalog'::regnamespace"),
    ]:
        inventory = (ROOT / "SQLean/InitialCatalog/Settings.lean").read_text()
        values = re.search(rf"def {field} : List String :=\s*(\[.*?\])", inventory, re.S)
        assert values and json.loads(values.group(1)) == sorted(native(pg, sql).splitlines())
    target = ROOT / "SQLean/InitialCatalog/Routines.lean"
    sections = [
        "/-! Distinct pg_proc names in pg_catalog on a fresh PostgreSQL 16.15 cluster.\n"
        "Checked in C collation order by check_routine_signature_types_cli.py.\n"
        "A present spelling supplies no evidence for any specific overload. -/\nnamespace SQLean.InitialCatalog"
    ]
    chunks = []
    for i in range(0, len(names), 180):
        label = f"pgRoutines{i // 180}"
        chunks.append(label)
        fields = textwrap.fill(json.dumps(names[i:i+180]), 100, initial_indent="  ", subsequent_indent="   ")
        sections.append(f"private def {label} : List String :=\n{fields}")
    combined = textwrap.fill(" ++ ".join(chunks), 96, initial_indent="  ", subsequent_indent="    ")
    sections += ["def routineNames : List String :=\n" + combined, "end SQLean.InitialCatalog\n"]
    rendered = "\n\n".join(sections)
    if write:
        target.write_text(rendered)
    assert rendered == target.read_text(), target


def prior_body_cases():
    """Retrieve the exact previously unsupported bodies, including the server-side dblink expansion."""
    index = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-15-catalog/definition-replay.tsv"
    assert hashlib.sha256(index.read_bytes()).hexdigest() == "336c3caaf286ff64479abf885d958c6642a0fe50d25ed99063459064f91630b0"
    reasons = {"function_signature", "call_environment", "table_function_descriptor",
               "routine_return", "routine.default_operand", "routine_property", "record_value"}
    rows = [r for r in csv.DictReader(index.read_text().splitlines(), delimiter="\t")
            if r["language"] == "sql" and r["emptyCatalogStatus"] == "unsupported"
            and r["emptyCatalogDiagnostic"] in reasons]
    assert len(rows) == 30
    # This psql input contains a variable. The separate source replay captures
    # the expanded statement. Check its server-side digest here as well.
    expanded = ("CREATE FUNCTION set_pgservicefile(text) RETURNS void LANGUAGE SQL\n"
                "    AS 'SELECT setenv(''PGSERVICEFILE'', ''/fixture/dblink/'' || $1)';")
    return source_cases(rows, [("contrib/dblink/sql/dblink.sql", expanded)])


def source_cases(rows, expansions=()):
    paths = {r["source"] for r in rows}
    statements = {(upstream, hashlib.sha256(sql.encode()).hexdigest()): sql for upstream, sql in expansions}
    for upstream, path, _ in vendored_sources():
        if upstream in paths:
            source = path.read_text()
            for kind, start, end in source_spans(source):
                if kind == "sql":
                    statement = source[start:end]
                    statements[upstream, hashlib.sha256(statement.encode()).hexdigest()] = statement
    return [(r, statements[r["source"], r["serverSqlSha256"]]) for r in rows]


def body_cases(pg, schema):
    states = Counter()
    invoked = {
        ("rangefuncs", 745): ("SELECT * FROM rngfuncbar()", "1|2.1", None),
        ("rangefuncs", 750): ("SELECT * FROM rngfuncbar()", "", "42804"),
        ("rangefuncs", 755): ("SELECT * FROM rngfuncbar()", "", "42804"),
        ("guc", 229): ("SELECT report_guc('work_mem')", "1MB", None),
        ("rules", 1214): ("SELECT func_with_set_params()", "1", None),
    }
    for row, source in prior_body_cases():
        code = row["sourceSqlstate"]
        assert row["canonicalSqlstate"] == code
        rendered = canonical(source)
        assert hashlib.sha256(rendered.encode()).hexdigest() == row["canonicalSha256"], source
        key = (Path(row["source"]).stem, int(row["line"]))
        for sql in (source, rendered):
            pre = "BEGIN;" + sql.rstrip(";") + ";"
            # Check definition acceptance separately from a later descriptor error.
            native(pg, pre + "ROLLBACK", code if code != "00000" else None)
            if code == "00000":
                query, expected, error = invoked[key]
                assert native(pg, pre + query + ";ROLLBACK", error) == expected
            else:
                error = code
            doc = check(sql, "invalid" if error else "valid")
            if error:
                assert doc["diagnostic"]["code"] == "postgresql." + error, (sql, doc)
        states[code] += 1
    assert states == {"42883": 13, "42P13": 2, "42704": 2, "42P01": 2,
                      "3F000": 1, "22023": 4, "0A000": 1, "00000": 5}, states
    # A tables-only catalog uses stock function, relation and setting lookups.
    schema.write_text('{"tables":[]}')
    for sql, code, rule, prior in [
        ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT absent()'",
         "42883", "projection", "function_signature"),
        ("CREATE FUNCTION f() RETURNS int LANGUAGE sql RETURN nextval('absent')",
         "42P01", "regclass-input", "function_signature"),
        ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1' SET role=absent",
         "22023", "setting", "routine_property"),
    ]:
        for form in (sql, canonical(sql)):
            native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK", code)
            doc = check(form, "invalid", schema)
            lookup = doc["bodyLookup"]
            assert doc["diagnostic"]["code"] == "postgresql." + code and doc["externalConditions"], doc
            assert doc["stage"] == lookup["stage"] == "sql-creation" and lookup["rule"] == rule, doc
            assert lookup["priorDiagnostic"]["code"] == prior, doc
    # The PostgreSQL argument limit is checked before resolving the callee.
    for size, code in ((100, "42883"), (101, "54023")):
        args = ",".join(["a"] * size)
        sql = f"CREATE FUNCTION f(a int) RETURNS int LANGUAGE sql AS $$SELECT absent({args})$$"
        for form in (sql, canonical(sql)):
            native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK", code)
            assert check(form, "invalid")["diagnostic"]["code"] == "postgresql." + code
            if size == 101:
                assert check(form, "invalid", schema)["diagnostic"]["code"] == "postgresql." + code
    # ParseFuncOrColumn sees already transformed argument expressions.
    # A missing binding or invalid literal precedes the arity error.
    for last, state, binding in [
        ("missing", "42703", "column_binding"), ("$2", "42P02", "parameter_binding"),
        ("'bad'::int", "22P02", "postgresql.22P02"), ("1/0", "54023", "postgresql.54023"),
    ]:
        args = "a," * 100 + last
        source = f"CREATE FUNCTION f(a int) RETURNS int LANGUAGE sql AS $$SELECT absent({args})$$"
        for form in (source, canonical(source)):
            native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK", state)
            assert check(form, "invalid", schema)["diagnostic"]["code"] == binding
    # A call to the function being installed, a successful type coercion or
    # an existing regclass must not be refuted by the negative lookup rules.
    for sql in ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT f()'",
                "CREATE FUNCTION f() RETURNS int LANGUAGE sql AS $$SELECT int4('1')$$",
                "CREATE FUNCTION f() RETURNS int LANGUAGE sql RETURN nextval('pg_class')",
                "CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1' SET role=sqlean_test",
                "CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1' SET default_text_search_config=english"):
        for form in (sql, canonical(sql)):
            native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK")
            doc = json.loads(invoke(["--assurance", "contract"], stdin=form).stdout)
            if " SET " in sql:
                assert doc["status"] == "valid" and doc["stage"] == "sql-body", (form, doc)
            else:
                assert doc["status"] in {"valid", "unsupported"}, (form, doc)
    print(f"Matched 30 SQL body definitions on both spellings and five separate invocations, {dict(states)}")


def previous_signatures():
    """Extract the fixed source spans independently of the current checker."""
    index = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-15-bodies/definition-replay.tsv"
    assert hashlib.sha256(index.read_bytes()).hexdigest() == "8498488aa4783888ad608d8b127c335c14d60a131d2c9af3bb8df310dedcb30d"
    rows = [r for r in csv.DictReader(index.read_text().splitlines(), delimiter="\t")
            if r["language"] == "sql" and r["emptyCatalogDiagnostic"] == "routine_signature"]
    assert len(rows) == 73
    return source_cases(rows)


def stock_composite_input(sql, schema):
    """Only the empty snapshot licenses projection to the stock row descriptors."""
    fresh = check(sql, "valid")
    richer = schema.with_name("custom-session.json")
    richer.write_text('{"tables":[],"rawModeVariables":["x"]}')
    abstract = check(sql, "unsupported", richer)
    assert abstract["diagnostic"]["code"] == "routine_signature"
    assert "snapshotObligation" not in abstract and "compositeInputs" not in abstract
    projected = check(sql, "valid", schema)
    conditions = fresh["externalConditions"]
    extra = projected["externalConditions"][len(conditions):]
    assert fingerprint(extra) == STOCK_CONDITIONS_SHA, (sql, extra)
    assert projected == dict(fresh, snapshotObligation=abstract["diagnostic"],
                             externalConditions=conditions + extra), (sql, projected)
    return fresh


def initial_lookup(pg, cases, schema):
    states = Counter()
    for row, source in cases:
        code = row["sourceSqlstate"]
        rendered = canonical(source)
        assert hashlib.sha256(rendered.encode()).hexdigest() == row["canonicalSha256"], source
        assert row["canonicalSqlstate"] == code
        for sql in (source, rendered):
            item, = json.loads(invoke(["--postgres-typed"], stdin=sql).stdout)["statements"]
            doc = item["static"]
            diagnostic = "relation_binding" if code == "42P01" else "postgresql." + code
            assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == diagnostic, (sql, doc)
            native(pg, "BEGIN;" + sql.rstrip(";") + "; ROLLBACK", code)
        states[code] += 1
    assert states == {"42704": 64, "3F000": 3, "42P01": 4, "42P13": 2}, states
    schema.write_text('{"tables":[]}')
    # A fresh database has neither the proposed domain nor its array.
    # The same signatures work once the domain exists.
    richer = schema.with_name("custom-session.json")
    richer.write_text('{"tables":[],"rawModeVariables":["x"]}')
    for sql in ("CREATE FUNCTION f(x int) RETURNS public.absent LANGUAGE SQL AS 'SELECT x'",
                "CREATE FUNCTION f(x absent[]) RETURNS int LANGUAGE SQL AS 'SELECT 1'"):
        for form in (sql, canonical(sql)):
            doc = check(form, "invalid", schema)
            assert doc["diagnostic"]["code"] == "postgresql.42704" and doc["externalConditions"]
            assert doc["priorDiagnostic"]["code"] == "routine_signature"
            check(form, "unsupported", richer)
            native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK", "42704")
            native(pg, "BEGIN; CREATE DOMAIN public.absent AS int;" + form.rstrip(";") + ";ROLLBACK")
    # Creating the application namespace and the proposed integer domain
    # discharges this signature, while a fresh cluster still lacks the schema.
    from check_sql_signature_actions_cli import inspect as inspect_signature
    sql = "CREATE FUNCTION absent.f(x absent.user_type) RETURNS int LANGUAGE SQL AS 'SELECT 1'"
    for form in (sql, canonical(sql)):
        doc = check(form, "valid", schema)
        action = inspect_signature(None, doc)
        assert action["schema"] == "absent" and action["types"] == [
            dict(schema="absent", name="user_type", layout=dict(kind="domain", baseOid=23, constraints=[]))]
        claim = doc["signatureAssurance"]["staticContract"]
        assert claim["freshRegistration"]["sqlstate"] == "3F000"
        native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK", "3F000")
        native(pg, "BEGIN; CREATE SCHEMA absent; CREATE DOMAIN absent.user_type AS integer; "
               "SET LOCAL search_path=public, absent;" + form.rstrip(";") + ";ROLLBACK")
    # Stock system and information_schema row types cannot be called missing.
    for kind in ("pg_database", "pg_catalog.pg_language", "information_schema.tables"):
        sql = f"CREATE FUNCTION f(x {kind}) RETURNS int LANGUAGE SQL AS 'SELECT 1'"
        for form in (sql, canonical(sql)):
            doc = stock_composite_input(form, schema)
            assert doc["compositeInputs"][0]["name"] == kind.split(".")[-1]
            native(pg, "BEGIN;" + form.rstrip(";") + "; ROLLBACK")
    print(f"Matched 73 initial SQL signature decisions on each spelling, {dict(states)}")


def composite_results(pg, cases, schema):
    """Reuse unmodified upstream functions with a supplied row context."""
    setup = """
    CREATE TYPE public.hobbies_r AS (person text, activity text);
    CREATE TABLE rngfunc (rngfuncid integer, f2 text);
    INSERT INTO rngfunc VALUES (1,'red');
    CREATE TABLE rngfunc2 (rngfuncid integer, f2 text);
    INSERT INTO rngfunc2 VALUES (1,'blue');
    CREATE TABLE users (userid integer, username text);
    INSERT INTO users VALUES (2,'Lin');
    CREATE TABLE foo (id integer, label text);
    INSERT INTO foo VALUES (3,'six');
    CREATE TYPE foo_t AS (i integer, l text);
    CREATE TABLE persons (id integer, display text);
    INSERT INTO persons VALUES (4,'Kai');
    CREATE TYPE person_type AS (person_number integer, nickname text);
    CREATE TABLE rls_t (id integer, label text);
    INSERT INTO rls_t VALUES (5,'eight');
    """
    native(pg, setup)

    def descriptor(name):
        columns = json.loads(native(pg, f"""
            SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod))
                            ORDER BY attnum) FROM pg_attribute
            WHERE attrelid='public.{name}'::regclass AND attnum>0 AND NOT attisdropped"""))
        return {"schema": "public", "name": name, "exposeUnqualified": True, "columns": columns}

    tables = [descriptor(n) for n in ("rngfunc", "rngfunc2", "users", "foo", "persons", "rls_t")]
    composites = [descriptor(n) for n in ("hobbies_r", "foo_t", "person_type")]
    schema.write_text(json.dumps({"tables": tables, "plpgsqlCompositeTypes": composites}))
    original = {(Path(row["source"]).stem, int(row["line"])): src for row, src in cases}
    checks = [
        ("misc", 139, "hobby_construct('Jo','golf')", "hobbies_r", "Jo|golf"),
        ("misc", 144, "hobby_construct_named('Lee','art')", "hobbies_r", "Lee|art"),
        ("rangefuncs", 6, "rngfunct(1)", "rngfunc2", "1|blue"),
        ("rangefuncs", 124, "getrngfunc4(1)", "rngfunc", "1|red"),
        ("rangefuncs", 135, "getrngfunc5(1)", "rngfunc", "1|red"),
        ("rangefuncs", 659, "get_first_user()", "users", "2|Lin"),
        ("rangefuncs", 666, "get_users()", "users", "2|Lin"),
        ("returning", 142, "foo_f()", "foo", "3|six"),
        ("returning", 151, "foo_f()", "foo_t", "3|six"),
        ("typed_table", 9, "get_all_persons()", "person_type", "4|Kai"),
        ("rowsecurity", 2228, "rls_f()", "rls_t", "5|eight"),
    ]
    for stem, line, call, target, expected in checks:
        source = original[stem, line]
        fields = descriptor(target)["columns"]
        for sql in (source, canonical(source)):
            doc = check(sql, "valid", schema)
            columns = [(c["name"], c["type"]) for c in doc["routineOutputColumns"]]
            assert columns == [(c["name"], {"integer": "int32"}.get(c["type"], c["type"])) for c in fields]
            result = native(pg, "BEGIN;" + sql.rstrip(";") + "; SELECT * FROM " + call + "; ROLLBACK")
            assert result == expected, (sql, result)
    for source in ("CREATE FUNCTION wrong() RETURNS foo_t LANGUAGE SQL AS 'SELECT true, 2'",
                   "CREATE FUNCTION wrong() RETURNS foo_t LANGUAGE SQL AS 'SELECT 1'"):
        for sql in (source, canonical(source)):
            assert check(sql, "invalid", schema)["diagnostic"]["code"] == "postgresql.42P13"
            native(pg, "BEGIN;" + sql.rstrip(";") + "; ROLLBACK", "42P13")
    print(f"Matched {len(checks)} upstream quoted SQL functions returning named rows on each spelling")


def stock_rows(pg):
    """Check all registered tuple types against the independent live inventories."""
    rows = json.loads(native(pg, """SELECT json_agg(json_build_array(n.nspname,c.relname,c.reltype,
               (SELECT json_agg(attname ORDER BY attnum) FROM pg_attribute
                WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped))
               ORDER BY n.nspname::text COLLATE "C",c.relname::text COLLATE "C")
            FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
            WHERE n.nspname IN ('pg_catalog','information_schema') AND c.reltype<>0"""))
    assert Counter(r[0] for r in rows) == {"pg_catalog": 140, "information_schema": 69}
    assert all(re.fullmatch(r"[a-z_][a-z_0-9]*", r[1]) for r in rows)
    forms = [f'CREATE FUNCTION sqlean_row_arg(x "{ns}"."{name}") RETURNS int LANGUAGE sql AS $$SELECT 1$$;'
             for ns, name, _, _ in rows]
    for spelling in ("source", "canonical"):
        docs = json.loads(invoke(["--postgres-typed"], stdin="\n".join(forms)).stdout)["statements"]
        assert len(docs) == len(rows)
        for (ns, name, _, fields), doc, text in zip(rows, docs, forms):
            assert doc["static"]["status"] == "valid", (text, doc)
            assert doc["static"]["compositeInputs"] == [
                dict(position=1, argument="x", schema=ns, name=name, fields=fields)], (text, doc)
            if spelling == "canonical":
                assert text == doc["canonical"]
        actual = native(pg, "BEGIN;" + "".join(forms) +
                        "SELECT proargtypes[0],prorettype FROM pg_proc WHERE proname='sqlean_row_arg' "
                        "AND pronamespace='public'::regnamespace ORDER BY 1;ROLLBACK")
        assert actual.splitlines() == [f"{oid}|23" for oid in sorted(int(r[2]) for r in rows)]
        forms = [doc["canonical"] for doc in docs]
    print("Matched all 209 stock relation argument types, field orders and stored OIDs on each spelling")


def composite_inputs(pg, schema):
    """Composite SQL arguments bind by identity, input position and live attribute."""
    schema.write_text('{"tables":[]}')
    stock = [
        ("CREATE FUNCTION f(x pg_database) RETURNS int LANGUAGE sql AS 'SELECT x.encoding'",
         "f(d) = d.encoding FROM pg_database d WHERE datname=current_database()", "pg_database"),
        ("CREATE FUNCTION f(x pg_catalog.pg_language) RETURNS boolean LANGUAGE sql AS 'SELECT ($1).lanpltrusted'",
         "f(p) = p.lanpltrusted FROM pg_language p WHERE lanname='sql'", "pg_language"),
        ("CREATE FUNCTION f(x pg_class) RETURNS text LANGUAGE sql AS 'SELECT (x).relname'",
         "f(c) = c.relname::text FROM pg_class c WHERE oid='pg_type'::regclass", "pg_class"),
    ]
    for source, call, kind in stock:
        for sql in (source, canonical(source)):
            doc = stock_composite_input(sql, schema)
            row, = doc["compositeInputs"]
            assert row["name"] == kind and row["schema"] == "pg_catalog" and row["position"] == 1
            assert native(pg, "BEGIN;" + sql.rstrip(";") + ";SELECT " + call + ";ROLLBACK") == "t"
    pair = dict(name="input_pair", schema="public", exposeUnqualified=True,
                columns=[dict(name="i", type="int"), dict(name="s", type="text")])
    table = dict(name="input_table", schema="public", exposeUnqualified=True,
                 columns=[dict(name="a", type="int", nullable=False)])
    schema.write_text(json.dumps(dict(tables=[table], plpgsqlCompositeTypes=[pair])))
    setup = ("BEGIN;CREATE TYPE input_pair AS (i integer,s text);"
             "CREATE TABLE input_table(a integer NOT NULL);")
    for source, call, expected, inputs in [
        ("CREATE FUNCTION f(x input_pair, b int) RETURNS int LANGUAGE sql AS 'SELECT x.i + b'",
         "f(ROW(7,'a')::input_pair,5)", "12", [(1, "input_pair")]),
        ("CREATE FUNCTION f(a int, public.input_pair) RETURNS int LANGUAGE sql AS 'SELECT ($2).i + $1'",
         "f(5,ROW(7,'a')::input_pair)", "12", [(2, "input_pair")]),
        ("CREATE FUNCTION f(x input_pair, y input_table) RETURNS bigint LANGUAGE sql RETURN (x).i + y.a",
         "f(ROW(2,'a')::input_pair, ROW(3)::input_table)", "5", [(1, "input_pair"), (2, "input_table")]),
        ("CREATE FUNCTION f(x input_table) RETURNS boolean LANGUAGE sql AS 'SELECT x.a IS NULL'",
         "f(ROW(NULL)::input_table)", "t", [(1, "input_table")]),
        ("CREATE FUNCTION f(x input_pair) RETURNS SETOF text LANGUAGE sql AS $$SELECT x.s || '!'$$",
         "f(ROW(1,'Hi')::input_pair)", "Hi!", [(1, "input_pair")]),
        ("CREATE FUNCTION f(x input_pair) RETURNS text LANGUAGE sql BEGIN ATOMIC RETURN x.i; END",
         "f(ROW(1,'a')::input_pair)", "1", [(1, "input_pair")]),
    ]:
        for sql in (source, canonical(source)):
            prefix = setup + sql.rstrip(";") + ";"
            assert native(pg, prefix + "SELECT " + call + ";ROLLBACK") == expected, sql
            doc = check(sql, "valid", schema)
            bound = [(i["position"], i["name"]) for i in doc["compositeInputs"]]
            assert bound == inputs and all(i["schema"] == "public" for i in doc["compositeInputs"])
    # Whole-row identity returns preserve the actual registered input type.
    # SQL visibility and type qualification are resolved before the comparison.
    for source, call, expected, identity, position, stock_case in [
        ("CREATE FUNCTION f(x public.input_pair) RETURNS input_pair LANGUAGE sql AS 'SELECT x'",
         "f(ROW(2,'ok')::input_pair)", "2|ok", "input_pair", 1, False),
        ("CREATE FUNCTION f(int, input_pair) RETURNS SETOF public.input_pair LANGUAGE sql AS 'SELECT $2'",
         "f(3,ROW(2,'ok')::input_pair)", "2|ok", "input_pair", 2, False),
        ("CREATE FUNCTION f(x input_pair) RETURNS public.input_pair LANGUAGE sql RETURN x",
         "f(ROW(2,'ok')::input_pair)", "2|ok", "input_pair", 1, False),
        ("CREATE FUNCTION f(x input_table) RETURNS input_table LANGUAGE sql BEGIN ATOMIC RETURN $1; END",
         "f(ROW(3)::input_table)", "3", "input_table", 1, False),
        ("CREATE FUNCTION f(x pg_database) RETURNS pg_catalog.pg_database LANGUAGE sql AS 'SELECT x'",
         "f((SELECT d FROM pg_database d WHERE datname=current_database()))",
         "t", "pg_database", 1, True),
        ("CREATE FUNCTION f(x information_schema.tables) RETURNS information_schema.tables LANGUAGE sql AS 'SELECT x'",
         "f((SELECT t FROM information_schema.tables t WHERE table_schema='pg_catalog' AND table_name='pg_database'))",
         "pg_database", "tables", 1, True),
    ]:
        for sql in (source, canonical(source)):
            prefix = ("BEGIN;" if stock_case else setup) + sql.rstrip(";") + ";"
            query = "SELECT * FROM " + call
            if identity == "pg_database":
                query = "SELECT (" + call + ").datname = current_database()"
            if identity == "tables":
                query = "SELECT (" + call + ").table_name"
            assert native(pg, prefix + query + ";ROLLBACK") == expected, sql
            doc = check(sql, "valid", None if stock_case else schema)
            actual = doc["compositeResult"]
            assert (actual["name"], actual["inputPosition"]) == (identity, position)
            row, = doc["compositeInputs"]
            assert actual["schema"] == row["schema"] and actual["fields"] == row["fields"]
    for source in ("CREATE FUNCTION f(x input_pair) RETURNS int LANGUAGE sql AS 'SELECT x.s'",
                   "CREATE FUNCTION f(x input_table) RETURNS boolean LANGUAGE sql RETURN x.a"):
        for sql in (source, canonical(source)):
            native(pg, setup + sql.rstrip(";") + ";ROLLBACK", "42P13")
            doc = check(sql, "invalid", schema)
            assert doc["diagnostic"]["code"] == "postgresql.42P13"
    # A row inventory alone does not determine extra functions or casts.
    # Each unchanged declaration has two different native outcomes.
    for source, extra, state, result in [
        ("CREATE FUNCTION f(x input_pair) RETURNS text LANGUAGE sql AS 'SELECT x.unknown_field'",
         "CREATE FUNCTION unknown_field(input_pair) RETURNS text LANGUAGE sql AS 'SELECT ($1).s';",
         "42P01", "ok"),
        ("CREATE FUNCTION f(x input_pair) RETURNS text LANGUAGE sql AS 'SELECT custom_label(x)'",
         "CREATE FUNCTION custom_label(input_pair) RETURNS text LANGUAGE sql AS 'SELECT ($1).s';",
         "42883", "ok"),
        ("CREATE FUNCTION f(x input_pair) RETURNS int LANGUAGE sql AS 'SELECT x'",
         "CREATE FUNCTION input_value(input_pair) RETURNS int LANGUAGE sql AS 'SELECT ($1).i';"
         "CREATE CAST (input_pair AS int) WITH FUNCTION input_value(input_pair) AS ASSIGNMENT;",
         "42P13", "3"),
    ]:
        for sql in (source, canonical(source)):
            native(pg, setup + sql.rstrip(";") + ";ROLLBACK", state)
            assert native(pg, setup + extra + sql.rstrip(";") +
                          ";SELECT f(ROW(3,'ok')::input_pair);ROLLBACK") == result
            check(sql, "unsupported", schema)
    # Same fields do not prove a nominal cast between different named types.
    schema.write_text(json.dumps(dict(tables=[], plpgsqlCompositeTypes=[pair, dict(pair, name="same_pair")])))
    distinct = "CREATE FUNCTION f(x input_pair) RETURNS same_pair LANGUAGE sql AS 'SELECT x'"
    for sql in (distinct, canonical(distinct)):
        prefix = setup + "CREATE TYPE same_pair AS (i integer,s text);"
        native(pg, prefix + sql.rstrip(";") + ";ROLLBACK", "42P13")
        cast = "CREATE CAST (input_pair AS same_pair) WITH INOUT AS ASSIGNMENT;"
        assert native(pg, prefix + cast + sql.rstrip(";") +
                      ";SELECT * FROM f(ROW(3,'ok')::input_pair);ROLLBACK") == "3|ok"
        check(sql, "unsupported", schema)
    pair["exposeUnqualified"] = False
    schema.write_text(json.dumps(dict(tables=[], plpgsqlCompositeTypes=[pair])))
    for source in ("CREATE FUNCTION f(x input_pair) RETURNS int LANGUAGE sql AS 'SELECT x.i'",
                   "CREATE FUNCTION f(x missing.input_pair) RETURNS int LANGUAGE sql AS 'SELECT x.i'"):
        for sql in (source, canonical(source)):
            check(sql, "unsupported", schema)


def composite_assignments(pg, schema):
    """A definition may have valid assignment casts and still fail when invoked."""
    for target, expression, expected, invocation_error in [
        ("integer", "5.5::numeric", "6|1", None),
        ("text", "true", "true|1", None),
        ("text[]", "ARRAY[1,2]", "{1,2}|1", None),
        ("integer", "2147483648::bigint", None, "22003"),
        ("varchar(3)", "'abcdef'::text", None, "22001"),
    ]:
        schema.write_text(json.dumps(dict(tables=[], plpgsqlCompositeTypes=[dict(
            name="output_pair", schema="public", exposeUnqualified=True,
            columns=[dict(name="a", type=target), dict(name="b", type="int")])])))
        source = f"CREATE FUNCTION f() RETURNS output_pair LANGUAGE sql AS $$SELECT {expression},1$$"
        for sql in (source, canonical(source)):
            prefix = f"BEGIN;CREATE TYPE output_pair AS (a {target}, b int);" + sql.rstrip(";") + ";"
            native(pg, prefix + "ROLLBACK")
            if invocation_error:
                native(pg, prefix + "SELECT * FROM f();ROLLBACK", invocation_error)
            else:
                assert native(pg, prefix + "SELECT * FROM f();ROLLBACK") == expected, sql
            doc = check(sql, "valid", schema)
            assert [c["name"] for c in doc["routineOutputColumns"]] == ["a", "b"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--write-routine-names", action="store_true")
    args = parser.parse_args()
    date_function, merge = fixtures()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        initial_types(pg)
        initial_routines(pg, args.write_routine_names)
        body_cases(pg, Path(tmp) / "open.json")
        cases = previous_signatures()
        initial_lookup(pg, cases, Path(tmp) / "empty.json")
        stock_rows(pg)
        composite_inputs(pg, Path(tmp) / "empty.json")
        composite_assignments(pg, Path(tmp) / "pair.json")
        routine_sources(pg)
        signature_cases(pg,date_function)
        temporal_cases(pg)
        registered_array_call(pg,Path(tmp)/"stored.json")
        merge_cases(pg,Path(tmp)/"catalog.json",merge)
        composite_results(pg, cases, Path(tmp) / "rows.json")
    print("PostgreSQL 16 matched routine type OIDs and calls, six temporal descriptors, "
          "and element and slice MERGE writes including the original multi-branch SQL function")


if __name__ == "__main__":
    main()
