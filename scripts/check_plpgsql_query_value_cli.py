#!/usr/bin/env python3
"""Compare implicit SELECT tails in PL/pgSQL assignment and IF expressions with PostgreSQL 16."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXE, invoke
from check_plpgsql_body_corpus import SOURCE, SOURCE_SHA256, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def body_report(path, sql, status, reason):
    """The typed script retains separate creation and invocation reports."""
    from check_plpgsql_creation_actions_cli import check_registration
    direct = report(path, sql, status, reason)
    result = invoke(["--postgres-typed", "--schema", str(path)], stdin=sql)
    assert result.returncode == 0 and not result.stderr, (sql, result.stderr)
    item, = json.loads(result.stdout)["statements"]
    creation = item["static"]
    body = creation.pop("bodyAssurance")
    assert creation == direct.pop("creationAssurance") and body == direct, (sql, body, direct)
    check_registration(EXE, path, sql, creation)
    assert body["stage"] == "plpgsql-body" and body.get("diagnostic", {}).get("code") == reason, (sql, body)


def entry_controls(pg, path):
    """Keep CREATE, handler scope, and first execution diagnostics separate."""
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text('{"tables":[]}')
    tested = 0

    def upstream(file, line):
        # Start at the DO or CREATE itself. A preceding psql \gset in
        # mvcc.sql terminates the previous statement without a semicolon.
        lines = SOURCE.with_name(file + ".sql").read_text().splitlines(keepends=True)
        _, start, sql = next(statements("".join(lines[line-1:])))
        assert start == 1, (file, line)
        return sql

    for file, line, expected in [
        ("brin", 292, "42P01"), ("brin_bloom", 211, "42P01"),
        ("brin_multi", 244, "42P01"), ("mvcc", 24, "42P01"),
        ("arrays", 306, None), ("name", 56, None),
    ]:
        sql = upstream(file, line)
        for form in (sql, canonical(sql)):
            report(path, form, "invalid" if expected else "valid", "relation_binding" if expected else None)
            native(pg, "BEGIN;" + form + ";ROLLBACK", expected)
            tested += 1

    for file, line, call, state in [
        ("merge", 752, "merge_func(1,1)", "42P01"),
        ("plpgsql", 2291, "multi_datum_use(1)", "42P01"),
        ("transactions", 358, "inverse(1)", "42P01"),
        ("plpgsql", 3343, "raise_test()", "0Z002"),
        ("plpgsql", 3403, "stacked_diagnostics_test()", "0Z002"),
        ("plpgsql", 2175, "missing_return_expr()", "2F005"),
        ("plpgsql", 3571, "rttest()", "42601"),
    ]:
        sql = upstream(file, line)
        for form in (sql, canonical(sql)):
            reason = "relation_binding" if state == "42P01" else "postgresql." + state
            body = report(path, form, "invalid", reason)
            assert body["stage"] == "plpgsql-body"
            check_registration(EXE, path, form, body["creationAssurance"])
            native(pg, "BEGIN;" + form + ";ROLLBACK")
            native(pg, "BEGIN;" + form + ";SELECT " + call + ";ROLLBACK", state)
            tested += 1

    for args, typ, code, call, result in [
        ("a integer[]", "int", "RETURN array_position(a, 11, 2);", "f(ARRAY[11,10,11])", "3"),
        ("a boolean[]", "int", "RETURN pg_catalog.array_position(a, NULL);",
         "f(ARRAY[false,NULL,true])", "2"),
        ("a text", "text[]", "RETURN parse_ident(a, false);", "f('Abc.DEF()')", "{abc,def}"),
        ("x int", "bool", "RETURN EXISTS(SELECT 1 WHERE x > 1);", "f(1),f(2)", "f|t"),
    ]:
        sql = function(args, typ, "BEGIN " + code + " END")
        for form in (sql, canonical(sql)):
            report(path, form)
            actual = native(pg, "BEGIN;" + form + ";SELECT " + call + ";ROLLBACK")
            assert actual == result, (form, actual, result)
            tested += 1

    # The application snapshot excludes built-in sources. Resolve the
    # visible catalog table and grouping operator independently for PERFORM.
    facts = json.loads(native(pg, """SELECT json_build_object(
      'schema',n.nspname,'table',c.relname,'oid',c.oid::bigint,
      'visible',pg_table_is_visible(c.oid),'readable',has_column_privilege(c.oid,a.attnum,'SELECT'),
      'attribute',a.attname,'number',a.attnum,'typeOid',a.atttypid::bigint,
      'countOid','pg_catalog.count()'::regprocedure::oid::bigint,
      'equalityOid','pg_catalog.=("char","char")'::regoperator::oid::bigint)
      FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_attribute a ON a.attrelid=c.oid
      WHERE c.oid='pg_catalog.pg_class'::regclass AND a.attname='relkind'"""))
    # A fault in the expression precedes scalar fallthrough.
    for code, expected in [
        ("PERFORM count(*) FROM pg_class GROUP BY relkind;", None),
        ("PERFORM 2147483647+1;", "22003"),
        ("PERFORM 1/0;", "22012"),
        ("PERFORM 65536*65536;", "22003"),
        ("PERFORM 6/2;", "2F005"),
    ]:
        sql = function("", "int", "BEGIN " + code + " END")
        for form in (sql, canonical(sql)):
            if expected is None:
                report(path, form, "unsupported", "plpgsql_query_shape")
                fresh = json.loads(invoke(["--assurance", "contract"], stdin=form).stdout)
                assert fresh["status"] == "invalid" and fresh["diagnostic"]["code"] == "postgresql.2F005"
                assert fresh["creationAssurance"]["status"] == "valid" and fresh["catalogCount"] == facts
                supplied = {"tables": [], "plpgsqlCatalogCount": facts}
                path.write_text(json.dumps(supplied))
                body_report(path, form, "invalid", "postgresql.2F005")
                evidence = report(path, form, "invalid", "postgresql.2F005")
                assert evidence["performCompleted"] is True and evidence["catalogCount"] == facts
                for key, other in [("visible", False), ("typeOid", 23), ("oid", 1247), ("readable", False)]:
                    path.write_text(json.dumps({**supplied, "plpgsqlCatalogCount": {**facts, key: other}}))
                    report(path, form, "unsupported", "plpgsql_query_shape")
                path.write_text('{"tables":[]}')
            else:
                body_report(path, form, "invalid", "postgresql." + expected)
            native(pg, "BEGIN;" + form + ";ROLLBACK")
            native(pg, "BEGIN;" + form + ";SELECT f();ROLLBACK", expected or "2F005")
            tested += 1

    # Restore each relation and check the independent invocation.
    for file, line, table, cols, values, call, result in [
        ("merge", 752, "target", ["tid", "balance"], "1,12", "merge_func(1,1)", "1"),
        ("plpgsql", 2291, "tenk1", ["unique1"], "2", "multi_datum_use(1)", "t"),
        ("transactions", 358, "revalidate_bug", ["x"], "1", "inverse(1)", "1"),
    ]:
        sql = upstream(file, line)
        path.write_text(json.dumps({"tables": [{
            "name": table, "schema": "public", "exposeUnqualified": True,
            "columns": [{"name": col, "type": "integer", "nullable": True} for col in cols]}]}))
        defs = ",".join(col + " integer" for col in cols)
        setup = f"BEGIN;CREATE TABLE {table}({defs});INSERT INTO {table} VALUES ({values});"
        for form in (sql, canonical(sql)):
            body_report(path, form, "valid", None)
            actual = native(pg, setup + form + ";SELECT " + call + ";ROLLBACK")
            assert actual == result, (form, actual, result)
            tested += 1
    return tested


def grouped_controls(pg, path):
    """A named argument and its positional spelling share one input datum."""
    path.write_text(json.dumps({"tables": [{
        "name": "target", "schema": "public", "exposeUnqualified": True,
        "columns": [{"name": col, "type": "integer", "nullable": True} for col in ("tid", "balance")]}]}))
    setup = "BEGIN;CREATE TABLE target(tid integer,balance integer);INSERT INTO target VALUES (2,12),(2,12);"
    tested = 0

    def compare(args, projected, grouped, call, result, status="valid", code=None, state=None,
                *, declarations="", directive="", source="target", predicate="tid>0"):
        nonlocal tested
        body = (directive + "DECLARE x int; y int; " + declarations +
                "BEGIN SELECT INTO x,y " + projected + " FROM " + source + " WHERE " + predicate +
                " GROUP BY " + grouped + "; RETURN x+y; END")
        ddl = function(args, "integer", body)
        for sql in (ddl, canonical(ddl)):
            body_report(path, sql, status, code)
            native(pg, setup + sql + ";ROLLBACK")
            actual = native(pg, setup + sql + ";SELECT " + call + ";ROLLBACK", state)
            if state is None:
                assert actual == result, (sql, call, actual, result)
            tested += 1

    compare("p int", "tid+p, tid+$1", "tid+p", "f(4)", "12")
    compare("p int", "tid+f.p, tid+p", "tid+$1", "f(4)", "12")
    compare("p int", "tid*p, tid-$1", "tid-p, tid*$1", "f(4)", "6")
    compare("p int", "tid, tid+$1", "tid+p, tid", "f(4)", "8")
    compare("balance int", "tid+balance, tid+$1", "tid+balance", "f(4)", None,
            "invalid", "postgresql.42702", "42702")
    compare("balance int", "tid+balance, tid+$1", "tid+balance", "f(4)", "12",
            directive="#variable_conflict use_variable ")
    compare("p int", "tid+p, tid+$2", "tid+p", "f(4)", None, "invalid", "postgresql.42P02", "42P02")
    # Equal argument types do not imply a shared datum. The declarations
    # below register and fail when invoked.
    compare("p int, q int", "tid+p, tid+q", "tid+p", "f(4,4)", None,
            "invalid", "postgresql.42803", "42803")
    compare("p int", "tid+p, tid+$1", "tid+p", "f(4)", None,
            "invalid", "postgresql.42803", "42803", declarations="p int := 4; ")
    compare("p int", "tid+p, tid+$1", "tid+p", "f(4)", None,
            "invalid", "postgresql.42803", "42803", declarations='"$1" int := 4; ')
    compare("p int", "tid+p, tid+$1", "1", "f(4)", "12")
    compare("p int", "tid+p, tid+$1", "2", "f(4)", "12")
    compare("p int", "tid+p AS g, tid+$1", "g", "f(4)", "12")
    compare("p int", "tid+q, tid+$1", "tid+p", "f(4)", "12", declarations="q ALIAS FOR p; ")
    compare("p int", "a.tid+p, a.tid+$1", "a.tid+p", "f(4)", "12",
            source="target a JOIN target b ON a.balance=b.balance", predicate="a.tid>0")
    compare("p int, q int", "tid+p, tid+q", "1", "f(1,1)", None,
            "invalid", "postgresql.42803", "42803")
    compare("p int, q int", "tid+p, tid+q AS g", "g", "f(1,1)", None,
            "invalid", "postgresql.42803", "42803")
    # An actual input column wins over the same target alias in GROUP BY.
    compare("p int", "tid AS balance, balance", "balance, tid", "f(4)", "14")
    return tested


def merge_controls(pg, path):
    """Resolve source aliases and lexical parameters at each MERGE phase."""
    path.write_text(json.dumps({"tables": [{
        "name": "target", "schema": "public", "exposeUnqualified": True,
        "columns": [{"name": col, "type": "integer", "nullable": True} for col in ("tid", "balance")]}]}))
    setup = "BEGIN;CREATE TABLE target(tid integer,balance integer);INSERT INTO target VALUES (1,12);"
    fetch = ";SELECT array_agg(ROW(tid,balance) ORDER BY tid)::text FROM target;ROLLBACK"
    tested = 0

    def compare(args, stmt, call, result, status="valid", reason=None, state=None):
        nonlocal tested
        body = "DECLARE n int; BEGIN " + stmt + "; GET DIAGNOSTICS n := ROW_COUNT; RETURN n; END"
        ddl = function(args, "integer", body)
        for sql in (ddl, canonical(ddl)):
            body_report(path, sql, status, reason)
            native(pg, setup + sql + ";ROLLBACK")
            out = native(pg, setup + sql + ";SELECT " + call + fetch, state)
            if state is None:
                assert out == result, (sql, call, out, result)
            tested += 1

    source = "MERGE INTO target t USING (SELECT p AS sid) s ON s.sid=t.tid "
    statement = (source + "WHEN MATCHED AND t.balance > amount THEN UPDATE SET balance=t.balance-$2 "
                 "WHEN MATCHED THEN DELETE WHEN NOT MATCHED AND amount > 0 THEN "
                 "INSERT (tid,balance) VALUES (s.sid,amount)")
    for args, result in [
        ("1,2", '1\n{"(1,10)"}'), ("1,15", "1"), ("2,5", '1\n{"(1,12)","(2,5)"}'),
        ("2,-1", '0\n{"(1,12)"}'),
    ]:
        compare("p int, amount int", statement, "f(" + args + ")", result)
    # The target is hidden in NOT MATCHED, so bare balance resolves
    # to the parameter. In MATCHED it conflicts with the target column.
    compare("p int, balance int", source + "WHEN NOT MATCHED THEN INSERT (tid,balance) VALUES (s.sid,balance)",
            "f(2,7)", '1\n{"(1,12)","(2,7)"}')
    compare("p int, balance int", source + "WHEN MATCHED THEN UPDATE SET balance=balance",
            "f(1,7)", None, "invalid", "postgresql.42702", "42702")
    compare("p int, balance int", source.replace("s.sid=t.tid", "t.tid=false") +
            "WHEN MATCHED THEN UPDATE SET balance=balance",
            "f(1,7)", None, "invalid", "operator_signature", "42883")
    compare("p int, balance int", source + "WHEN MATCHED AND t.balance THEN UPDATE SET balance=balance",
            "f(1,7)", None, "invalid", "predicate_type", "42804")
    compare("p int, balance int", source +
            "WHEN MATCHED AND t.balance>0 THEN UPDATE SET balance=t.balance+false "
            "WHEN MATCHED THEN UPDATE SET balance=balance",
            "f(1,7)", None, "invalid", "operator_signature", "42883")
    compare("p int, balance int", source + "WHEN MATCHED THEN DELETE WHEN MATCHED AND balance>0 THEN DELETE",
            "f(1,7)", None, "invalid", "unreachable_when", "42601")
    compare("p int", source + "WHEN MATCHED AND t.balance THEN DELETE",
            "f(1)", None, "invalid", "predicate_type", "42804")
    # This exception belongs to MERGE ON. WHEN retains Boolean coercion.
    compare("p int", source.replace("s.sid=t.tid", "t.balance") + "WHEN MATCHED THEN DO NOTHING",
            "f(1)", '0\n{"(1,12)"}')
    compare("p int, amount int",
            "MERGE INTO target t USING (VALUES ($1)) AS s(sid) ON t.tid = s.sid AND $2>0 "
            "WHEN MATCHED THEN UPDATE SET balance=f.amount",
            "f(1,5)", '1\n{"(1,5)"}')
    compare("p int", "MERGE INTO target t USING (SELECT $2 AS sid) s ON t.tid=s.sid WHEN MATCHED THEN DELETE",
            "f(1)", None, "invalid", "postgresql.42P02", "42P02")
    compare("p int", "MERGE INTO target t USING (SELECT p AS sid FROM target) s "
            "ON t.tid=s.sid WHEN MATCHED THEN DELETE", "f(1)", "1")
    compare("balance int", "MERGE INTO target t USING (SELECT balance AS sid FROM target) s "
            "ON t.tid=s.sid WHEN MATCHED THEN DELETE", "f(1)", None, "invalid", "postgresql.42702", "42702")
    compare("p int", "MERGE INTO target t USING (SELECT p AS sid FROM target GROUP BY tid) s "
            "ON t.tid=s.sid WHEN MATCHED THEN DELETE", "f(1)", "1")
    return tested


def slot_and_values_controls(pg, path):
    """Compare SPI slots, VALUES constructors and int8 diagnostics at first use."""
    path.write_text('{"tables":[]}')
    tested = 0

    def compare(sql, query, expected, status="valid", diagnostic=None, state=None, *, typed=False):
        nonlocal tested
        for ddl in (sql, canonical(sql)):
            if typed:
                body_report(path, ddl, status, diagnostic)
            else:
                report(path, ddl, status, diagnostic)
            native(pg, "BEGIN;" + ddl + ";ROLLBACK")
            result = native(pg, "BEGIN;" + ddl + ";" + query + ";ROLLBACK", state)
            if state is None:
                assert result == expected, (sql, query, result, expected)
            tested += 1

    # Character and bit parameter OIDs do not imply a width of one. Preserve
    # their full width through a variable declaration, a row and dynamic USING.
    for typ, arg, expected in [
        ("bpchar", "'abc'::bpchar", "abc"), ("bit", "B'101'", "101"),
        ("bpchar[]", "ARRAY['abc'::bpchar]", "{abc}"), ("bit[]", "ARRAY[B'101']", "{101}"),
    ]:
        for body in ("BEGIN RETURN QUERY SELECT $1; END",
                     "BEGIN RETURN QUERY EXECUTE 'SELECT $1' USING $1; END",
                     "DECLARE z x%TYPE := x; BEGIN RETURN QUERY SELECT z; END",
                     "BEGIN RETURN QUERY SELECT k FROM (VALUES ($1)) a(k); END",
                     "BEGIN RETURN QUERY VALUES (x); END"):
            compare(function("x " + typ, "SETOF " + typ, body), "SELECT f(" + arg + ")", expected)

    def values(sql):
        return function("n integer", "SETOF integer", "BEGIN RETURN QUERY " + sql + "; END")

    for expr, expected in [
        ("VALUES ($1), (n+1)", "5\n6"),
        ("SELECT * FROM (VALUES ($1), (n+1)) f(a)", "5\n6"),
        ("SELECT a FROM (VALUES (n), (n+1)) v(a) WHERE a < n + 1", "5"),
        ("VALUES (n), (n+1) LIMIT n", "5\n6"),
        ("VALUES (n+1), (n) OFFSET 1", "5"),
        ("SELECT t.n FROM (VALUES (n+1)) AS t(n)", "6"),
        ("EXECUTE 'VALUES ($1), ($1+1)' USING n", "5\n6"),
    ]:
        compare(values(expr), "SELECT f(5)", expected)
    loop = function("n int", "integer", "DECLARE s int := 0; k int; BEGIN "
                    "FOR k IN VALUES (n), (n+1) LOOP s := s+k; END LOOP; RETURN s; END")
    compare(loop, "SELECT f(5)", "11")
    compare(values("SELECT n FROM (VALUES ($1+1)) AS t(n)"), "SELECT f(5)", None,
            "invalid", "postgresql.42702", "42702")
    compare(values("VALUES (n+1), (n) ORDER BY 1"), "SELECT f(5)", "5\n6", typed=True)
    compare(values("VALUES (n), ($1+1) ORDER BY column1 DESC LIMIT n"), "SELECT f(5)", "6\n5", typed=True)
    compare(values("VALUES (n), ($1+1) ORDER BY 2"), "SELECT f(5)", None,
            "invalid", "order_position", "42P10", typed=True)
    compare(values("VALUES (n), ($1+1) ORDER BY n"), "SELECT * FROM f(5) ORDER BY 1", "5\n6", typed=True)
    compare(values("VALUES (n), ($1+1) ORDER BY n, column1 DESC"), "SELECT f(5)", "6\n5", typed=True)
    compare(values("VALUES (n), ($2)"), "SELECT f(5)", None, "invalid", "postgresql.42P02", "42P02")
    compare(values("VALUES (n), ('bad')"), "SELECT f(5)", None, "invalid", "postgresql.22P02", "22P02")

    for typ in ("smallint", "integer", "bigint"):
        for n in (4, 32768):
            body = (f"DECLARE rc {typ}; BEGIN PERFORM i FROM generate_series(1,{n}) i; "
                    "GET DIAGNOSTICS rc = ROW_COUNT; RETURN rc; END")
            overflow = typ == "smallint" and n > 32767
            compare(function("", typ, body), "SELECT f()", str(n), state="22003" if overflow else None)

    # These declarations register without table metadata. Their invocations
    # resolve a SQL relation through PL variable bindings at first use.
    original = {line: sql for _, line, sql in statements(SOURCE.read_text())}
    for line, call in (
        (307, "tg_hub_adjustslots('hub'::bpchar, 2, 1)"),
        (307, "tg_hub_adjustslots('hub'::bpchar, 0, 3)"),
        (699, "tg_backlink_set('PS.a'::bpchar, 'p'::bpchar)"),
        (755, "tg_backlink_unset('PS.a'::bpchar, 'p'::bpchar)"),
        (857, "tg_slotlink_set('PS.a'::bpchar, 'p'::bpchar)"),
        (943, "tg_slotlink_unset('PS.a'::bpchar, 'p'::bpchar)"),
        (1009, "pslot_backlink_view('out'::bpchar)"),
        (1054, "pslot_slotlink_view('out'::bpchar)"),
    ):
        compare(original[line], "SELECT " + call, None, "invalid", "relation_binding", "42P01")
    compare(original[3539], "SELECT rttest()", "10\n20\n10\n20")
    # With HSlot supplied the same variable participates in both INSERT and DELETE.
    columns = [("slotname", "text"), ("hubname", "char(8)"), ("slotno", "integer"), ("slotlink", "text")]
    path.write_text(json.dumps({"tables": [
        {"schema": "public", "name": "hslot", "exposeUnqualified": True,
         "columns": [{"name": key, "type": typ, "nullable": True} for key, typ in columns]}]}))
    for ddl in (original[307], canonical(original[307])):
        report(path, ddl)
        setup = "BEGIN;CREATE TABLE hslot(" + ",".join(key + " " + typ for key, typ in columns) + ");"
        summary = "SELECT array_agg(slotno ORDER BY slotno) FROM hslot WHERE hubname='hub';"
        result = native(pg, setup + ddl + ";SELECT tg_hub_adjustslots('hub'::bpchar,0,3);" + summary +
                        "SELECT tg_hub_adjustslots('hub'::bpchar,3,1);" + summary + "ROLLBACK")
        assert result == "0\n{1,2,3}\n0\n{1}", (ddl, result)
        tested += 1

    # The final bpchar case also declares two %ROWTYPE variables.
    # Distinguish their registration failure from the missing WSlot read.
    fields = {"system": ["name", "comment"], "iface": ["slotname", "sysname", "ifname"]}
    setup = "".join(f"CREATE TABLE {name}(" + ",".join(c + " text" for c in cols) + ");"
                    for name, cols in fields.items())
    supplied = {"tables": [
        {"schema": "public", "name": name, "exposeUnqualified": True,
         "columns": [{"name": c, "type": "text", "nullable": True} for c in cols]}
        for name, cols in fields.items()]}
    for ddl in (original[1090], canonical(original[1090])):
        path.write_text('{"tables":[]}')
        report(path, ddl, "invalid", "relation_binding")
        native(pg, "BEGIN;" + ddl + ";ROLLBACK", "42P01")
        path.write_text(json.dumps(supplied))
        report(path, ddl, "invalid", "relation_binding")
        native(pg, "BEGIN;" + setup + ddl + ";ROLLBACK")
        native(pg, "BEGIN;" + setup + ddl + ";SELECT wslot_slotlink_view('out'::bpchar);ROLLBACK", "42P01")
        tested += 1
    return tested


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args=parser.parse_args()
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == SOURCE_SHA256
    sources={i:sql for i,_,sql in statements(SOURCE.read_text())}
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg,"SHOW server_version_num"))//10000==16
        path=Path(folder)/"catalog.json"
        checked = entry_controls(pg, path) + slot_and_values_controls(pg, path)
        checked += merge_controls(pg, path) + grouped_controls(pg, path)
        def table(name,cols):
            return {"name":name,"schema":"public","exposeUnqualified":True,"columns":[
                {"name":n,"type":t,"nullable":True} for n,t in cols]}
        tables=[table("room",[("roomno","int")]),table("wslot",[("roomno","int")])]
        native(pg,"CREATE TABLE room(roomno int); CREATE TABLE wslot(roomno int); INSERT INTO room VALUES(2),(4)")
        path.write_text(json.dumps({"tables":tables}))
        scalar=function("n int","int","DECLARE x int; BEGIN x := roomno FROM room ORDER BY roomno LIMIT n;RETURN x;END")
        qualified=function("n int","int","<<outer_block>> DECLARE x int; BEGIN outer_block.x := roomno FROM room "
                           "WHERE roomno=n; RETURN x; END outer_block")
        branch=function("n int","int","BEGIN IF roomno>2 FROM room WHERE roomno=n THEN RETURN 1; "
                        "ELSIF count(*)=0 FROM room WHERE roomno=n THEN RETURN 2; ELSE RETURN 3; END IF; END")
        for source,call,expected in [
            (scalar,"f(0) IS NULL,f(1)","t|2"),
            (qualified,"f(2),f(7) IS NULL","2|t"),
            (branch,"f(2),f(4),f(9)","3|1|2")]:
            for ddl in (source,canonical(source)):
                report(path,ddl)
                assert native(pg,"BEGIN;"+ddl+"; SELECT "+call+";ROLLBACK") == expected
        for ddl in (scalar, canonical(scalar)):
            native(pg,"BEGIN;"+ddl+"; SELECT f(2)","21000")
        many=function("","int","BEGIN IF roomno>1 FROM room THEN RETURN 1; ELSE RETURN 0; END IF; END")
        for ddl in (many,canonical(many)):
            report(path,ddl)
            native(pg,"BEGIN;"+ddl+"; SELECT f()","21000")
        path.write_text(json.dumps({"tables":tables,"triggerInvocation":{
            "schema":"public","table":"wslot","operation":"insert","timing":"before","rowLevel":True}}))
        for ddl in (sources[26],canonical(sources[26])):
            assert report(path,ddl)["triggerInvocationChecked"]
            setup="BEGIN;"+ddl+"; CREATE TRIGGER validate_room BEFORE INSERT ON wslot FOR EACH ROW EXECUTE FUNCTION tg_wslot_biu();"
            assert native(pg,setup+"INSERT INTO wslot VALUES(4) RETURNING roomno;ROLLBACK")=="4"
            native(pg,setup+"INSERT INTO wslot VALUES(3)","P0001")
        native(pg,"CREATE TABLE pslot(slotname text, slotlink text);CREATE TABLE hub(name text,comment text);"
                  "CREATE TABLE hslot(slotname text,hubname text,slotno int);"
                  "INSERT INTO pslot VALUES('out','HS.a');INSERT INTO hub VALUES('h','line');"
                  "INSERT INTO hslot VALUES('HS.a','h',8)")
        for ddl in (sources[91],canonical(sources[91])):
            assert native(pg,"BEGIN;"+ddl+";SELECT pslot_slotlink_view('out'::bpchar);ROLLBACK")=="line slot 8"
    print(f"Checked {checked} original/canonical SPI, grouped projections, MERGE, VALUES and diagnostics cases. PL query values matched zero/one/multiple rows, original IF trigger firings and the original FROM-assignment routine")


if __name__ == "__main__":
    main()
