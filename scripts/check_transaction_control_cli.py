#!/usr/bin/env python3
"""Check table lock grants/conflicts and retroactive constraint timing on PostgreSQL 16."""
import argparse
import copy
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection
from check_procedure_call_cli import canonical, native

MODES = {"accessShare":"ACCESS SHARE", "rowShare":"ROW SHARE", "rowExclusive":"ROW EXCLUSIVE",
         "shareUpdateExclusive":"SHARE UPDATE EXCLUSIVE", "share":"SHARE", "shareRowExclusive":"SHARE ROW EXCLUSIVE",
         "exclusive":"EXCLUSIVE", "accessExclusive":"ACCESS EXCLUSIVE"}


def ident(schema, name):
    return {"schema": schema, "name": name}


def check(path, state, sql, status="valid", code=None, tier="contract"):
    tables = [{**t["id"], "columns":[{"name":"id","type":"int"}]} for t in state["relations"]]
    path.write_text(json.dumps({"tables":tables, "transactionControl":state}))
    res = invoke(["--assurance",tier,"--schema",str(path)], stdin=sql)
    doc = json.loads(res.stdout)
    assert (res.returncode,doc["status"],doc["profile"]) == (EXIT_CODES[status],status,"sqlean-pg16-transaction-control-v0.1"), (sql,doc)
    if code:
        assert doc["diagnostic"]["code"] == code, (sql,doc)
    if status in ("valid","checked"):
        assert doc["outputColumns"] == [] and doc["catalogUnchanged"]
    return doc


def outcome(psql, sql):
    p = subprocess.run([*psql, "-XAtq", "-v","ON_ERROR_STOP=1", "-v","VERBOSITY=verbose"], input=sql,
                       text=True, capture_output=True, timeout=10)
    if p.returncode:
        m = re.search(r"ERROR:\s+([A-Z0-9]{5}):", p.stderr)
        assert m, (sql,p.stdout,p.stderr)
        return m.group(1)
    return None


def fixture():
    objs = [ident("public","locks"),ident("public","parent"),ident("near","c1"),ident("near","c2"),ident("far","c3")]
    def rule(table, name, kind, deferrable):
        return {"table":table,"name":name,"kind":kind,"deferrable":deferrable,"initiallyDeferred":False,
                "deferred":False,"pending":False}
    return {"database":"postgres","transaction":"active","schemas":["public","near","far"],"searchPath":["near","far","public"],"unusableSchemas":[],
            "relations":[{"id":t,"held":[],"others":[],"privileges":["update"]} for t in objs],
            "otherRelations":[{"id":ident("public","serial_obj"),"kind":"sequence"},
                              {"id":ident("near","locks_view"),"kind":"view"},
                              {"id":ident("public","parent_pkey"),"kind":"index"}],
            "constraints":[*(rule(t,"fk","foreignKey",True) for t in objs[2:]),
                           rule(objs[1],"parent_pkey","primaryKey",False), rule(objs[2],"positive","check",False)]}


def matrices(psql, path, baseline):
    # Put a real granted lock in a second live backend. Each NOWAIT request
    # runs in its own transaction and can fail without disturbing the holder.
    conflict_count = 0
    for held, held_sql in MODES.items():
        peer = subprocess.Popen([*psql,"-XAtq","-v","ON_ERROR_STOP=1"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True)
        try:
            peer.stdin.write(f"BEGIN; LOCK public.locks IN {held_sql} MODE; SELECT 'held';\n")
            peer.stdin.flush()
            assert peer.stdout.readline().strip() == "held"
            registered = copy.deepcopy(baseline)
            registered["relations"][0]["others"] = [held]
            for requested in MODES.values():
                statement = f"LOCK TABLE ONLY (public.locks) IN {requested} MODE NOWAIT"
                actual = outcome(psql, "BEGIN;" + statement + ";ROLLBACK;")
                if actual is None:
                    check(path,registered,statement)
                else:
                    assert actual == "55P03", (held_sql,statement,actual)
                    check(path,registered,statement,"invalid","postgresql.55P03")
                    conflict_count += 1
            if held == "accessExclusive":
                blocked = "LOCK public.locks IN ACCESS SHARE MODE"
                check(path,registered,blocked,"unsupported","lock_wait")
                native(psql,"SET lock_timeout='100ms'; BEGIN;" + blocked,"55P03")
        finally:
            peer.communicate("ROLLBACK;\n", timeout=10)
        assert peer.returncode == 0
    assert conflict_count == 38, conflict_count
    denied = 0
    for grants in ([],["select"],["insert"],["update"],["delete"],["truncate"]):
        native(psql, "REVOKE ALL ON public.locks FROM locker;" +
               (f"GRANT {grants[0]} ON public.locks TO locker;" if grants else ""))
        registered = copy.deepcopy(baseline)
        registered["relations"][0]["privileges"] = grants
        for mode in MODES.values():
            sql = f"LOCK public.locks IN {mode} MODE"
            actual = outcome(psql,"SET ROLE locker; BEGIN;" + sql + ";ROLLBACK;")
            if actual is None:
                check(path,registered,sql)
            else:
                assert actual == "42501", (grants,sql,actual)
                check(path,registered,sql,"invalid","postgresql.42501")
                denied += 1
    assert denied == 20, denied


def check_fixtures():
    count = {"LockStmt":0,"ConstraintsSetStmt":0}
    for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines():
        row = json.loads(line)
        family = row["grammar_family"]
        if family not in count:
            continue
        sql = row["sql"]
        assert sql == row["raw_sql"] and invoke(["--assurance","syntax"], stdin=sql).returncode == 0, sql
        assert invoke(["--assurance","syntax"], stdin=canonical(sql)).returncode == 0, sql
        count[family] += 1
    assert count == {"LockStmt":40, "ConstraintsSetStmt":7}, count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    state = fixture()
    with connection(args) as psql, tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "state.json"
        assert int(native(psql,"SHOW server_version_num")) // 10000 == 16
        native(psql, """CREATE SCHEMA near; CREATE SCHEMA far; CREATE TABLE public.locks(id int);
          CREATE SEQUENCE public.serial_obj; CREATE VIEW near.locks_view AS SELECT * FROM public.locks;
          CREATE TABLE public.parent(id integer PRIMARY KEY); CREATE ROLE locker;""")
        for table in ("near.c1","near.c2","far.c3"):
            native(psql,f"CREATE TABLE {table}(id integer CONSTRAINT fk REFERENCES public.parent(id) DEFERRABLE INITIALLY IMMEDIATE);")
        native(psql,"ALTER TABLE near.c1 ADD CONSTRAINT positive CHECK (id > 0);")
        base = "SET search_path=near,far,public; BEGIN;"
        matrices(psql,path,state)
        lock = "LOCK TABLE ONLY (postgres.public.locks), public.locks * IN ROW SHARE MODE NOWAIT"
        for sql in (lock,canonical(lock)):
            doc = check(path,state,sql)
            assert doc["outputTransactionControl"]["relations"][0]["held"] == ["rowShare"]
            check(path,state,sql,"checked",tier="checked")
            actual = native(psql,"BEGIN READ ONLY;" + sql + "; SELECT mode FROM pg_locks WHERE pid=pg_backend_pid() AND relation='public.locks'::regclass; ROLLBACK;")
            assert actual == "RowShareLock", (sql,actual)
        for sql in ("SET CONSTRAINTS fk DEFERRED", "SET CONSTRAINTS postgres.near.fk, near.fk DEFERRED",
                    "SET CONSTRAINTS ALL DEFERRED", "SET CONSTRAINTS positive IMMEDIATE"):
            for spelling in (sql,canonical(sql)):
                doc = check(path,state,spelling)
                check(path,state,spelling,"checked",tier="checked")
                selected = [c["table"]["name"] for c in doc["outputTransactionControl"]["constraints"] if c["deferred"]]
                expected = (["c1","c2","c3"] if "ALL" in sql else ["c1","c2"]) if "DEFERRED" in sql else []
                assert selected == expected, (sql,selected)
                if expected:
                    before_fix = "".join(f"INSERT INTO {schema}.{t} VALUES (777);" for schema,t in
                                         (("near","c1"),("near","c2"),("far","c3")) if t in expected)
                    assert native(psql,base + spelling + ";" + before_fix + "INSERT INTO public.parent VALUES (777); SET CONSTRAINTS ALL IMMEDIATE; ROLLBACK;") == ""
                    if "c3" not in expected:
                        native(psql,base + spelling + "; INSERT INTO far.c3 VALUES (777);","23503")
                else:
                    native(psql,base + spelling + "; ROLLBACK;")
        deferred = check(path,state,"SET CONSTRAINTS near.fk DEFERRED")["outputTransactionControl"]
        deferred["constraints"][0]["pending"] = True
        check(path,deferred,"SET CONSTRAINTS fk IMMEDIATE","unsupported","pending_constraint_events")
        native(psql,base+"SET CONSTRAINTS fk DEFERRED; INSERT INTO near.c1 VALUES (777); SET CONSTRAINTS fk IMMEDIATE;","23503")
        native(psql,base+"SET CONSTRAINTS fk DEFERRED; INSERT INTO near.c1 VALUES (777); INSERT INTO public.parent VALUES(777); SET CONSTRAINTS fk IMMEDIATE; ROLLBACK;")
        idle = {**state,"transaction":"idle"}
        outside = check(path,idle,"SET CONSTRAINTS positive IMMEDIATE")
        assert outside["outputTransactionControl"] == idle and outside["warnings"] == ["SET CONSTRAINTS can only be used in transaction blocks"]
        warn = subprocess.run([*psql,"-XAtq","-v","VERBOSITY=verbose","-c","SET CONSTRAINTS near.positive IMMEDIATE"],
                              text=True,capture_output=True,check=True)
        assert "25P01" in warn.stderr
        for sql,ctx,prefix,err in [
            ("LOCK public.locks",idle,"","25P01"),("LOCK missing",state,base,"42P01"),
            ("LOCK nostore.public.locks",state,base,"0A000"), ("LOCK nope.locks",state,base,"3F000"),
            ("LOCK public.serial_obj",state,base,"42809"), ("LOCK public.parent_pkey",state,base,"42809"),
            ("SET CONSTRAINTS no_such IMMEDIATE",state,base,"42704"),("SET CONSTRAINTS near.positive DEFERRED",state,base,"42809"),
            ("SET CONSTRAINTS nope.fk DEFERRED",state,base,"3F000"), ("SET CONSTRAINTS wrong.near.fk IMMEDIATE",state,base,"0A000"),
            ("SET CONSTRAINTS no_such IMMEDIATE",idle,"","42704"),
        ]:
            check(path,ctx,sql,"invalid","postgresql."+err)
            native(psql,prefix+sql,err)
        no_usage = {**state,"unusableSchemas":["near","far"],"searchPath":["public"]}
        for sql in ["LOCK near.c1 IN ACCESS SHARE MODE", "SET CONSTRAINTS near.fk IMMEDIATE"]:
            check(path,no_usage,sql,"invalid","postgresql.42501")
            native(psql,"SET ROLE locker; BEGIN;" + sql,"42501")
        failed = {**state,"transaction":"failed"}
        for sql in ["LOCK public.locks","SET CONSTRAINTS ALL IMMEDIATE"]:
            check(path,failed,sql,"invalid","postgresql.25P02")
            native(psql,"BEGIN;\n\\set ON_ERROR_STOP off\nSELECT 1/0;\n\\set ON_ERROR_STOP on\n"+sql,"25P02")
        check(path,state,"LOCK near.locks_view","unsupported","lock_expansion")
        native(psql,base+"LOCK near.locks_view;ROLLBACK;")
    check_fixtures()
    print("Passed 64 real lock-conflict and 48 table-ACL comparisons, original/canonical grants and constraint "
          "timing, duplicate-name search-path and retroactive checks, SQLSTATE and warning controls, "
          "and all 47 pinned LOCK TABLE / SET CONSTRAINTS original/canonical syntax pairs.")


if __name__ == "__main__":
    main()
