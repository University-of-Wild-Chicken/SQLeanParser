#!/usr/bin/env python3
"""Run SQL routine MERGE, writable WITH and utility cases on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    opts=parser.parse_args()
    def fn(atomic,body,params=""):
        header=f"CREATE FUNCTION f({params}) RETURNS int LANGUAGE sql "
        return header+("BEGIN ATOMIC "+body+" END" if atomic else "AS $$"+body+"$$")
    merge=("MERGE INTO dest AS t USING incoming AS s ON t.id=s.id WHEN MATCHED THEN UPDATE SET val=s.val "
           "WHEN NOT MATCHED THEN INSERT (id,val) VALUES (s.id,s.val);")
    change="WITH changed AS (UPDATE dest SET val=val+$1 WHERE id=1 RETURNING val) SELECT val FROM changed;"
    transfer="WITH moved AS (DELETE FROM dest WHERE id=1 RETURNING id,val) INSERT INTO incoming SELECT * FROM moved;"
    with connection(opts) as pg,tempfile.TemporaryDirectory() as temp:
        version=int(native(pg,"SHOW server_version_num"))
        assert version//10000==16
        path=Path(temp)/"tables.json"
        fields=[{"name":"id","type":"int","nullable":False},{"name":"val","type":"int","nullable":False}]
        path.write_text(json.dumps({"tables":[{"name":n,"schema":"public","exposeUnqualified":True,"columns":fields} for n in ["dest","incoming"]]}))
        native(pg,"CREATE TABLE dest(id int NOT NULL,val int NOT NULL); CREATE TABLE incoming (LIKE dest INCLUDING ALL)")
        def reset():
            native(pg,"DROP FUNCTION IF EXISTS f(); DROP FUNCTION IF EXISTS f(int); DROP TABLE IF EXISTS fresh; TRUNCATE dest,incoming; INSERT INTO dest VALUES (1,3); INSERT INTO incoming VALUES (1,6),(2,9)")
        for atomic in (True,False):
            for sql,call,value,check,after in [
                (fn(atomic,merge+" SELECT val FROM dest WHERE id=2;"),"SELECT f()","9","SELECT string_agg(val::text,',' ORDER BY id) FROM dest","6,9"),
                (fn(atomic,change,"int"),"SELECT f(4)","7","SELECT val FROM dest","7"),
                (fn(atomic,transfer+" SELECT val FROM incoming WHERE val=3;"),"SELECT f()","3","SELECT count(*) FROM dest","0"),
            ]:
                for form in (sql,canonical(sql)):
                    reset();report(path,form);native(pg,form)
                    assert native(pg,"SELECT prosqlbody IS NOT NULL FROM pg_proc WHERE proname='f' AND pronamespace='public'::regnamespace")==("t" if atomic else "f")
                    assert (got:=native(pg,call))==value,(sql,got)
                    assert (got:=native(pg,check))==after,(sql,got)
        # Utility statements inside an unquoted body are raw statements.
        # The raw actions run first, then the signature, then body analysis.
        for sql, state in [
            ("CREATE FUNCTION f() BEGIN ATOMIC CREATE SCHEMA nested; END", "42P13"),
            ("CREATE FUNCTION f() BEGIN ATOMIC CREATE ASSERTION bad CHECK (TRUE); END", "0A000"),
            ("CREATE FUNCTION f() BEGIN ATOMIC ALTER PUBLICATION pub ADD CURRENT_SCHEMA; END", "42601"),
            (fn(True, "CREATE SCHEMA nested; RETURN 1;"), "0A000"),
            (fn(True, "CREATE FUNCTION nested() RETURNS int BEGIN ATOMIC RETURN 1; END; RETURN 2;"), "0A000"),
            (fn(True, "CREATE FUNCTION nested() RETURNS int LANGUAGE sql AS 'SELECT 1;'; RETURN 2;"), "0A000"),
            ("CREATE PROCEDURE nested() BEGIN ATOMIC COMMENT ON TABLE absent IS 'a;b'; END", "0A000"),
        ]:
            for form in (sql, canonical(sql)):
                report(path, form, "invalid", "postgresql." + state)
                native(pg, form, state)
        for cmd in ["CREATE TABLE fresh(x int)","ALTER TABLE dest ADD COLUMN extra int","DROP TABLE dest","EXPLAIN SELECT id FROM dest",
                    "TRUNCATE ONLY dest RESTART IDENTITY","LOCK TABLE ONLY dest IN SHARE MODE","SET client_min_messages TO warning",
                    "SHOW client_min_messages","RESET client_min_messages","NOTIFY demo, 'a;b'",
                    "DECLARE c CURSOR FOR SELECT 1","ANALYZE dest","GRANT regress_a TO regress_b"]:
            reset();sql=fn(True,cmd+"; SELECT 1;")
            for form in (sql,canonical(sql)):
                report(path,form,"invalid","postgresql.0A000");native(pg,form,"0A000")
        for atomic in (True, False):
            for command, state in [("EXPLAIN SELECT missing FROM dest", "42703"),
                                   ("EXPLAIN DELETE FROM absent", "42P01"),
                                   ("CREATE TEMP TABLE fresh AS SELECT missing FROM dest", "42703"),
                                   ("CREATE MATERIALIZED VIEW fresh AS SELECT id FROM absent", "42P01")]:
                sql = fn(atomic, command + "; SELECT 1;")
                for form in (sql, canonical(sql)):
                    reset()
                    report(path, form, "invalid")
                    native(pg, form, state)
        for command, status, state in [("ANALYZE", "valid", None), ("ANALYZE (VERBOSE false)", "valid", None),
                                       ("VACUUM (BOGUS true) dest", "invalid", "42601")]:
            sql = fn(False, command + "; SELECT 1;")
            for form in (sql, canonical(sql)):
                reset()
                report(path, form, status, "postgresql." + state if state else None)
                native(pg, form)
                if state:
                    native(pg, "SELECT f()", state)
                else:
                    assert native(pg, "SELECT f()") == "1"
        sql = fn(False, "VACUUM dest; SELECT 1;")
        for form in (sql, canonical(sql)):
            reset()
            report(path, form, "invalid", "postgresql.25001")
            native(pg, form)
            native(pg, "SELECT f()", "25001")
        for atomic in (True,False):
            reset();sql=fn(atomic,merge.replace("s.val ","missing ")+" SELECT 1;")
            for form in (sql,canonical(sql)):
                report(path,form,"invalid");native(pg,form,"42703")
        # Routine arguments are visible in MERGE expressions only after
        # checking input columns and whole-row aliases in the clause's scope.
        args = [
            ("SET val=s.val","SET val=n","n",1,13),
            ("SET val=s.val","SET val=f.val+s.val","val",1,19),
            ("SET val=s.val","SET val=-n","n",1,-13),
            ("t.id=s.id","t.id=s.id AND s.val<n","n",1,6),
            ("WHEN MATCHED","WHEN MATCHED AND t.val<n","n",1,6),
            ("WHEN NOT MATCHED","WHEN NOT MATCHED AND s.val<n","n",2,9),
            ("VALUES (s.id,s.val)","VALUES (s.id,n)","n",2,13),
            ("VALUES (s.id,s.val)","VALUES (s.id,val)","val",2,9),
            ("VALUES (s.id,s.val)","VALUES (s.id,f.val)","val",2,13),
            ("SET val=s.val","SET val=n::integer + $1","n",1,26),
            ("SET val=s.val","SET val=t.val+n","n",1,16),
        ]
        for atomic, prefix in [(True, ""), (False, ""), (False, "EXPLAIN ANALYZE ")]:
            for src, replacement, arg, key, expected in args:
                statement = prefix + merge.replace(src, replacement)
                lookup = "SELECT val FROM dest WHERE id=1;" if key == 1 and arg != "val" else (
                    f"SELECT dest.val FROM dest WHERE dest.id={key};")
                sql = fn(atomic, statement + " " + lookup, arg + " int")
                for form in (sql, canonical(sql)):
                    reset()
                    report(path, form)
                    native(pg, form)
                    assert native(pg, "SELECT f(13)") == str(expected), form
                    assert native(pg, f"SELECT val FROM dest WHERE id={key}") == str(expected), form
        sql=fn(True,merge+" RETURN $1;","int")
        for form in (sql,canonical(sql)):
            reset();report(path,form);native(pg,form);assert native(pg,"SELECT f(8)")=="8"
        for body,params,call,value,after in [
            ("DECLARE local_cursor CURSOR FOR SELECT id FROM dest; SELECT val FROM dest;", "", "f()", "3", "3"),
            ("DECLARE local_cursor CURSOR WITH HOLD FOR SELECT $1; SELECT $1;", "int", "f(9)", "9", "3"),
            ("EXPLAIN SELECT id FROM dest; SELECT val FROM dest;", "", "f()", "3", "3"),
            ("EXPLAIN (FORMAT JSON) SELECT n; SELECT n;", "n int", "f(8)", "8", "3"),
            ("EXPLAIN UPDATE dest SET val=$1; SELECT val FROM dest;", "int", "f(9)", "3", "3"),
            ("EXPLAIN ANALYZE UPDATE dest SET val=n; SELECT val FROM dest;", "n int", "f(9)", "9", "9"),
            ("EXPLAIN ANALYZE INSERT INTO dest VALUES(4,7); SELECT val FROM dest WHERE id=4;", "", "f()", "7", "3,7"),
            ("EXPLAIN DELETE FROM dest; SELECT val FROM dest;", "", "f()", "3", "3"),
            ("EXPLAIN ANALYZE " + merge + " SELECT val FROM dest WHERE id=2;", "", "f()", "9", "6,9"),
            ("EXPLAIN ANALYZE " + change + " SELECT val FROM dest;", "int", "f(6)", "9", "9"),
            ("EXPLAIN DECLARE c CURSOR FOR SELECT id FROM dest; SELECT 8;", "", "f()", "8", "3"),
            ("EXPLAIN REFRESH MATERIALIZED VIEW missing; SELECT 5;", "", "f()", "5", "3"),
        ]:
            sql=fn(False,body,params)
            for form in (sql,canonical(sql)):
                reset();report(path,form);native(pg,form)
                assert native(pg,"SELECT "+call)==value
                assert native(pg,"SELECT string_agg(val::text,',' ORDER BY id) FROM dest")==after
        for body,code in [("EXPLAIN SELECT id FROM dest","42P13"),("EXPLAIN SELECT missing FROM dest; SELECT 1","42703")]:
            sql=fn(False,body)
            for form in (sql,canonical(sql)):
                reset();report(path,form,"invalid");native(pg,form,code)
        for options,state in [("FORMAT nope","22023"),("TIMING","22023"),("COSTS 2","42601")]:
            sql=fn(False,"EXPLAIN ("+options+") SELECT 1; SELECT 2;")
            for form in (sql,canonical(sql)):
                reset();report(path,form,"invalid","postgresql."+state);native(pg,form)
                native(pg,"SELECT f()",state)
        sql=fn(True,"EXPLAIN ANALYZE DELETE FROM dest; SELECT 3;")
        for form in (sql,canonical(sql)):
            reset();report(path,form,"invalid","postgresql.0A000");native(pg,form,"0A000")
        sql=fn(False,"NOTIFY sample, 'café;hi'; SELECT 3;")
        for form in (sql,canonical(sql)):
            reset();report(path,form);native(pg,form)
            result=subprocess.run([*pg,"-X","-At","-v","ON_ERROR_STOP=1","-c","LISTEN sample","-c","SELECT f()","-c","SELECT 1"],capture_output=True,text=True,check=True)
            assert 'Asynchronous notification "sample" with payload "café;hi" received' in result.stdout,(result.stdout,result.stderr)
        # The entire query sequence binds before execution. Only the
        # deferred utility steps see preceding catalog transitions.
        for body, value, fresh in [
            ("CREATE TABLE fresh(x int); SELECT 1;", "1", True),
            ("CREATE TABLE IF NOT EXISTS dest(x int); SELECT val FROM dest;", "3", False),
            ("CREATE TABLE fresh(x int); SELECT val FROM dest; CREATE TABLE IF NOT EXISTS fresh(y int); SELECT 2;", "2", True),
            ("SELECT id FROM dest; CREATE TABLE fresh(x int NOT NULL, y text); SELECT val FROM dest;", "3", True),
        ]:
            sql = fn(False, body)
            for form in (sql, canonical(sql)):
                reset()
                doc = report(path, form)
                assert any("before table changes" in c for c in doc["externalConditions"]), doc
                native(pg, form)
                assert native(pg, "SELECT f()") == value
                assert native(pg, "SELECT to_regclass('fresh') IS NOT NULL") == ("t" if fresh else "f")
                if fresh:
                    assert native(pg, "SELECT 'fresh'::regclass::text") == "fresh"
                    assert native(pg, "SELECT attname FROM pg_attribute WHERE attrelid='fresh'::regclass AND attnum=1") == "x"
                    native(pg, "SELECT f()", "42P07")
        for body, state, code in [
            ("CREATE TABLE fresh(x int); SELECT x FROM fresh;", "42P01", "relation_binding"),
            ("CREATE TABLE dest(x int); SELECT missing FROM dest;", "42703", "column_binding"),
            ("CREATE TABLE fresh(x int);", "42P13", "routine_result_arity"),
            ("SELECT 1; CREATE TABLE fresh(x int);", "42P13", "routine_result_arity"),
        ]:
            sql = fn(False, body)
            for form in (sql, canonical(sql)):
                reset()
                report(path, form, "invalid", code)
                native(pg, form, state)
        for body, state in [
            ("CREATE TABLE dest(x int); SELECT 1;", "42P07"),
            ("CREATE TABLE fresh(x int, x int); SELECT 1;", "42701"),
            ("CREATE TABLE fresh(x int); CREATE TABLE fresh(y int); SELECT 1;", "42P07"),
        ]:
            sql = fn(False, body)
            for form in (sql, canonical(sql)):
                reset()
                report(path, form, "invalid", "postgresql." + state)
                native(pg, form)
                native(pg, "SELECT f()", state)
                assert native(pg, "SELECT to_regclass('fresh') IS NULL") == "t"
        # Commands that depend on an earlier table transition must use its
        # successor at invocation. A scalar final projection needs no table.
        for body, state, after in [
            ("CREATE TABLE fresh(x int); ALTER TABLE fresh ADD COLUMN y text;", None, "x,y"),
            ("CREATE TABLE fresh(x int); ALTER TABLE fresh RENAME COLUMN x TO z;", None, "z"),
            ("CREATE TABLE fresh(x int); ALTER TABLE fresh RENAME TO scratch;", None, ""),
            ("CREATE TABLE fresh(x int); DROP TABLE fresh;", None, ""),
            ("DROP TABLE IF EXISTS fresh; CREATE TABLE fresh(y int);", None, "y"),
            ("ALTER TABLE dest RENAME TO fresh; ALTER TABLE fresh DROP COLUMN val;", None, "id"),
            ("ALTER TABLE dest RENAME TO fresh; ALTER TABLE fresh ADD COLUMN IF NOT EXISTS id int;", None, "id,val"),
            ("ALTER TABLE dest RENAME TO fresh; ALTER TABLE fresh ADD COLUMN flag boolean DEFAULT true;", None, "id,val,flag"),
            ("DROP TABLE dest; DROP TABLE IF EXISTS dest;", None, ""),
            ("CREATE TABLE fresh(x int); ALTER TABLE fresh ADD COLUMN x text;", "42701", ""),
            ("CREATE TABLE fresh(x int); DROP TABLE fresh; ALTER TABLE fresh ADD y text;", "42P01", ""),
            ("ALTER TABLE dest DROP COLUMN nonexistent;", "42703", ""),
            ("ALTER TABLE dest RENAME COLUMN val TO id;", "42701", ""),
            ("ALTER TABLE dest RENAME TO incoming;", "42P07", ""),
            ("DROP TABLE fresh;", "42P01", ""),
            ("DROP TABLE dest; DROP TABLE dest;", "42P01", ""),
        ]:
            sql = fn(False, body + " SELECT $1;", "int")
            for form in (sql, canonical(sql)):
                reset()
                report(path, form, "invalid" if state else "valid", "postgresql." + state if state else None)
                prefix = "BEGIN; " + form.rstrip(";") + "; "
                native(pg, prefix + "ROLLBACK")
                call = prefix + "SELECT f(17);"
                if state:
                    native(pg, call, state)
                else:
                    fields = (" SELECT string_agg(attname,',' ORDER BY attnum) FROM pg_attribute"
                              " WHERE attrelid=to_regclass('fresh') AND attnum>0 AND NOT attisdropped;")
                    observed = native(pg, call + fields + "ROLLBACK")
                    assert observed == ("17\n" + after).strip(), (form,observed)
                assert native(pg, "SELECT count(*) FROM dest") == "1"
    print(f"Passed original/canonical SQL routine commands on PostgreSQL {version}: MERGE argument binding, writable WITH side effects, deferred table transitions, stored versus quoted bodies, ten unquoted utility exclusions, two failed bindings, explicit RETURN, notification delivery, and EXPLAIN child analysis, invocation and row changes.")


if __name__=="__main__":
    main()
