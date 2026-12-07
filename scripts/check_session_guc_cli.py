#!/usr/bin/env python3
"""Compare PG16 session-setting descriptors and immediate/commit/rollback images on actual connections."""
import argparse
import csv
from copy import deepcopy
import io
import json
from pathlib import Path
import subprocess
import tempfile

from check_assurance_cli import EXIT_CODES, ROOT
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import run_batch


def psql(pg, sql, args=("-XqAt",)):
    return subprocess.run([*pg, *args], input="LOAD 'plpgsql';\n" + sql + "\n", text=True, capture_output=True, timeout=30)


def show_rows(stdout):
    rows = list(csv.reader(io.StringIO(stdout)))
    if rows and len(rows[0]) == 1:
        # psql emits one empty text column as an empty CSV record.
        return [rows[0], *[r or [""] for r in rows[1:]]]
    return rows


def observed(pg, sql):
    proc = psql(pg, sql)
    assert proc.returncode == 0 and "ERROR:" not in proc.stderr, (sql, proc.stderr)
    return proc.stdout.rstrip("\n")


def value(text):
    return {"display": text, "overridden": False}


def seed(pg):
    observed(pg, "CREATE ROLE settings_reader; CREATE ROLE settings_member; CREATE ROLE settings_grantee; GRANT SET ON PARAMETER session_replication_role TO settings_grantee; GRANT settings_member TO settings_reader;")
    visible = observed(pg, "SET ROLE settings_reader;\nSELECT json_agg(name) FROM pg_settings;")
    readable = set(json.loads(visible))
    rows = json.loads(observed(pg, """SELECT json_agg(row_to_json(r) ORDER BY name) FROM
        (SELECT name, context, vartype, min_val, max_val, unit, enumvals, short_desc,
        current_setting(name) AS display FROM pg_settings) AS r;"""))
    entries = []
    for r in rows:
        name = r["name"]
        n = name.lower()
        def integer(k):
            raw = r[k] or ""
            return int(raw) if raw.lstrip("-").isdigit() else 0
        entries.append(dict(name=name, context=r["context"], vartype=r["vartype"], min=integer("min_val"),
            max=integer("max_val"), unit=r["unit"] or "", enums=r["enumvals"] or [],
            listInput=n in ("search_path", "datestyle"), listQuote=n == "search_path",
            showAll=True, resetAll=n not in ("role", "session_authorization","transaction_deferrable","transaction_read_only","transaction_isolation"),
            readRestricted=name not in readable, description=r["short_desc"],
            current=value(r["display"]), onCommit=value(r["display"]), onRollback=value(r["display"]), reset=value(r["display"])))
    known = {e["name"] for e in entries}
    for name, context, vartype in [("role","user","string"),("session_authorization","user","string"),("is_superuser","internal","bool")]:
        if name not in known:
            v = observed(pg, "SHOW " + name + ";")
            entries.append(dict(name=name, context=context, vartype=vartype, min=0,max=0,unit="",enums=[],
                listInput=False,listQuote=False,showAll=False,resetAll=False,readRestricted=False,description=None,
                current=value(v),onCommit=value(v),onRollback=value(v),reset=value(v)))
    roles = json.loads(observed(pg, """SELECT json_agg(json_build_object('name',r.rolname,'superuser',r.rolsuper,
        'readAllSettings',pg_has_role(r.oid,'pg_read_all_settings','USAGE'),
        'parameterGrants',(SELECT coalesce(json_agg(name),'[]') FROM pg_settings WHERE context='superuser' AND has_parameter_privilege(r.oid,name,'SET')),
        'catalogTextSearch',(SELECT coalesce(json_agg(cfgname),'[]') FROM pg_ts_config WHERE cfgnamespace='pg_catalog'::regnamespace AND has_schema_privilege(r.oid,cfgnamespace,'USAGE')),
        'settable',(SELECT json_agg(q.rolname) FROM pg_roles q WHERE pg_has_role(r.oid,q.oid,'SET')))) FROM pg_roles r;"""))
    kw = json.loads(observed(pg, "SELECT json_agg(word) FROM pg_get_keywords() WHERE catcode <> 'U';"))
    return dict(phase="idle",snapshotTaken=False,recovery=False,authenticated=observed(pg,"SELECT session_user;"),
                roles=roles,entries=entries,allSettings=True,closedNames=["userland.a","transaction_timeout","no_relation_setting","unknown.guc","custom.my_guc","sepgsql.debug_audit","custom.bad-guc","special.weird name","custom.my.qualified.guc","plpgsql.extra_foo_warnings"],reservedPrefixes=["plpgsql"],
                quoteKeywords=kw,timeZones=["UTC","Europe/London","America/Chicago"])


def report(exe, path, state, sql, tier="contract", status="valid"):
    path.write_text(json.dumps({"tables": [], "sessionSettings": state}))
    result = subprocess.run([exe, "--assurance", tier, "--schema", str(path)],input=sql,text=True,capture_output=True,timeout=30)
    data = json.loads(result.stdout)
    assert (result.returncode, data["status"], data["profile"]) == (EXIT_CODES[status],status,"sqlean-pg16-session-settings-v0.1"), (sql,data.get("diagnostic"),data["status"],result.stderr)
    return data


def canon(exe, sql):
    p = subprocess.run([exe, "--postgres"],input=sql,text=True,capture_output=True,timeout=30)
    assert p.returncode == 0, (sql,p.stderr)
    return p.stdout.strip().rstrip(";")


def pick(state, name):
    return next(e for e in state["entries"] if e["name"].lower() == name.lower())


def check_chain(pg, exe, path, initial, commands, canonical=False, active=False):
    state = deepcopy(initial)
    state["phase"] = "active" if active else "idle"
    prefix = "BEGIN;\n" if active else ""
    for sql, affected in commands:
        if canonical:
            sql = canon(exe, sql)
        out = report(exe,path,state,sql)
        state = out["outputSessionSettings"]
        previous = prefix
        if out["commandTag"] == "SHOW":
            result = psql(pg,previous+sql+";",("-Xq","--csv"))
            actual = show_rows(result.stdout)
            assert actual[0] == [c["name"] for c in out["outputColumns"]], (sql,actual[0],out["outputColumns"])
            assert actual[1:] == out["resultRows"], (sql,[(a,b) for a,b in zip(actual[1:],out["resultRows"]) if a!=b][:3])
            assert not out["warnings"], sql
            continue
        prefix += sql + ";\n"
        assert out["resultRows"] == [] and out["outputColumns"] == [], sql
        probe = psql(pg, prefix)
        control = psql(pg, previous)
        expected = [w.removeprefix("WARNING:  ") for w in probe.stderr.splitlines()[len(control.stderr.splitlines()):]]
        assert out["warnings"] == expected, (sql,out["warnings"],expected)
        for key in affected.split():
            e = pick(state,key)
            for image,post in ([("current",""),("onCommit","COMMIT;\n"),("onRollback","ROLLBACK;\n")] if active else [("current","")]):
                actual = observed(pg,prefix + post + "SELECT current_setting('" + key + "');")
                assert e[image]["display"] == actual, (sql,key,image,e[image],actual)
    return state


def check_originals(pg, exe, path, state):
    counts = {"valid":0,"invalid":0}
    rows = (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()
    for row in map(json.loads,rows):
        if row["grammar_family"] not in ("VariableSetStmt","VariableResetStmt","VariableShowStmt"):
            continue
        sql = row["sql"].strip().rstrip(";")
        native = psql(pg,"\\set VERBOSITY verbose\n"+sql+";\n\\echo :SQLSTATE")
        code = native.stdout.splitlines()[-1]
        status = "valid" if code == "00000" else "invalid"
        out = report(exe,path,state,sql,status=status)
        counts[status] += 1
        if status == "invalid":
            assert out["diagnostic"]["code"] == "postgresql."+code,(sql,code,out["diagnostic"])
        elif out["commandTag"] == "SHOW":
            result = show_rows(psql(pg,sql+";",("-Xq","--csv")).stdout)
            assert result[0] == [c["name"] for c in out["outputColumns"]] and result[1:] == out["resultRows"], (sql,result,out["resultRows"])
        else:
            after = out["outputSessionSettings"]
            old = {e["name"]:e["current"] for e in state["entries"]}
            changed = [e["name"] for e in after["entries"] if old.get(e["name"]) != e["current"]]
            if changed:
                names = ",".join("'"+n.replace("'","''")+"'" for n in changed)
                actual = json.loads(observed(pg,sql+";\nSELECT json_agg(current_setting(n) ORDER BY ord) FROM "
                    "unnest(ARRAY["+names+"]) WITH ORDINALITY AS x(n,ord);"))
                assert actual == [pick(after,n)["current"]["display"] for n in changed],(sql,actual)
    print(f"PASS: {counts['valid']} valid and {counts['invalid']} SQLSTATE rejections across all 122 upstream setting statements")


def verify_corpus(exe):
    families = {"VariableSetStmt","VariableResetStmt","VariableShowStmt"}
    originals = [r for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
                 if r["grammar_family"] in families]
    candidates = [r for r in map(json.loads,(ROOT/"fixtures/postgresql_grammar/production_witnesses.jsonl").read_text().splitlines())
                  if r["mode"] == "default" and r["sql"].upper().startswith(("SET ","SHOW ","RESET "))]
    generated = [r for r,t in zip(candidates,run_batch(candidates)) if families.intersection(t.get("statementFamilies",[]))]
    assert (len(originals),len(generated)) == (122,46)
    for row in originals+generated:
        normalized = canon(exe,row["sql"])
        assert canon(exe,normalized) == normalized,row["sql"]
    print("PASS: 122 concrete and 46 production-generated SET/RESET/SHOW canonical round trips")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--local-bin")
    p.add_argument("--psql")
    p.add_argument("--dsn")
    p.add_argument("--sqlean", type=Path, default=ROOT/".lake/build/bin/sqlean")
    a = p.parse_args()
    with connection(a) as pg, tempfile.TemporaryDirectory(prefix="sqlean-setting-") as tmp:
        exe = str(a.sqlean.resolve())
        verify_corpus(exe)
        path = Path(tmp)/"schema.json"
        assert observed(pg,"SHOW server_version_num;").startswith("16")
        state = seed(pg)
        check_originals(pg,exe,path,state)
        generic = [
            ("SHOW ALL",""),("SHOW TIME ZONE",""),("SET search_path TO public, \"Mixed Case\", 'user'","search_path"),
            ("SET SCHEMA 'Case,name'","search_path"),("SET search_path FROM CURRENT","search_path"),
            ("RESET search_path","search_path"),("SET work_mem TO '2MB'","work_mem"),("SHOW sort_mem",""),("SET sort_mem = 512","work_mem"),("SET LOCAL work_mem TO 512","work_mem"),
            ("SET DateStyle TO German, MDY","datestyle"),("SET DateStyle TO SQL, DMY","datestyle"),("SHOW DateStyle",""),
            ("SET TIME ZONE -8","timezone"),("SET TIME ZONE 10.5","timezone"),("SET TIME ZONE INTERVAL '-02:30' HOUR TO MINUTE","timezone"),
            ("SET TIME ZONE INTERVAL '4' MINUTE","timezone"),("SET TIME ZONE LOCAL","timezone"),
            ("SET client_min_messages TO debug","client_min_messages"),("SET constraint_exclusion TO yes","constraint_exclusion"),("SET default_text_search_config = simple","default_text_search_config"),("SET plpgsql.check_asserts TO off","plpgsql.check_asserts"),("SET XML OPTION DOCUMENT","xmloption"),("SET NAMES 'UTF8'","client_encoding"),
            ("SET userland.a = 42","userland.a"),("SET userland.a FROM CURRENT","userland.a"),("SHOW userland.a",""),
            ("RESET userland.a","userland.a"),("SET SESSION CHARACTERISTICS AS TRANSACTION READ ONLY","default_transaction_read_only transaction_read_only"),
            ("RESET default_transaction_read_only","default_transaction_read_only transaction_read_only"),
            ("SET ROLE settings_reader","role is_superuser"),("SHOW SESSION AUTHORIZATION",""),("SHOW ALL",""),
            ("SET SESSION AUTHORIZATION settings_member","role session_authorization is_superuser"),
            ("RESET SESSION AUTHORIZATION","role session_authorization is_superuser"),
            ("RESET ALL","work_mem datestyle xmloption search_path"),("SHOW work_mem","")]
        transaction = [
            ("SET TRANSACTION ISOLATION LEVEL REPEATABLE READ, READ ONLY","transaction_isolation transaction_read_only"),
            ("SET work_mem TO '3MB'","work_mem"),("SET LOCAL work_mem TO '4MB'","work_mem"),("SHOW work_mem",""),
            ("RESET work_mem","work_mem"),("SET LOCAL SESSION CHARACTERISTICS AS TRANSACTION READ ONLY","default_transaction_read_only transaction_read_only")]
        for render in [False,True]:
            check_chain(pg,exe,path,state,generic,render)
            check_chain(pg,exe,path,state,transaction,render,True)
        negatives = [
            ("SET work_mem TO 1","22023"),("SET work_mem TO 8, 9","22023"),("SET enable_hashjoin TO 'o'","22023"),
            ("SET XMLoption TO missing","22023"),("SET CATALOG 'postgres'","0A000"),
            ("SET TIME ZONE INTERVAL '3' DAY","42601"),("SET ROLE no_such_role","22023"),
            ("SET transaction_timeout = 1","42704"),("SHOW no_relation_setting","42704"),
            ("RESET transaction_read_only","0A000"),("RESET TRANSACTION ISOLATION LEVEL","0A000"),("SET unknown.guc = 1,2","22023"),("SET server_version TO '16'","55P02"),("SET TRANSACTION SNAPSHOT 'bad'","0A000")]
        for sql, code in negatives:
            for spelling in (sql,canon(exe,sql)):
                r = report(exe,path,state,spelling,status="invalid")
                assert r["diagnostic"]["code"] == "postgresql."+code,(sql,r)
                native=psql(pg,"\\set VERBOSITY verbose\n"+spelling+";")
                assert "ERROR:  "+code+":" in native.stderr, (sql,native.stderr)
        check_chain(pg,exe,path,state,[("SET ROLE settings_grantee","role is_superuser"),("SET session_replication_role TO replica","session_replication_role")])
        active_state = {**state,"phase":"active","snapshotTaken":True}
        for sql in ["SET TRANSACTION ISOLATION LEVEL SERIALIZABLE","SET TRANSACTION NOT DEFERRABLE","SET TRANSACTION SNAPSHOT 'bad'"]:
            r=report(exe,path,active_state,sql,status="invalid")
            assert r["diagnostic"]["code"] == "postgresql.25001", (sql,r)
            native=psql(pg,"\\set VERBOSITY verbose\nBEGIN;\nSELECT 1;\n"+sql+";")
            assert "ERROR:  25001:" in native.stderr,(sql,native.stderr)
        role = check_chain(pg,exe,path,state,[("SET SESSION AUTHORIZATION settings_reader","role session_authorization is_superuser")])
        for sql,code in [("SET ROLE sqlean_test","42501"),("SET session_replication_role TO replica","42501"),
                         ("SHOW data_directory","42501")]:
            if not a.local_bin and sql == "SET ROLE sqlean_test":
                continue
            r=report(exe,path,role,sql,status="invalid")
            assert r["diagnostic"]["code"] == "postgresql."+code, (sql,r)
            # Authenticate as the unprivileged role for genuine PostgreSQL permission checks.
            native=psql(pg,"\\set VERBOSITY verbose\nSET SESSION AUTHORIZATION settings_reader;\n"+sql+";")
            assert "ERROR:  "+code+":" in native.stderr,(sql,native.stderr)
        report(exe,path,state,"SHOW work_mem","checked","checked")
        report(exe,path,state,"SET timezone_abbreviations TO 'Default'",status="unsupported")
        partial={**state,"allSettings":False}
        for sql in ("SHOW ALL","RESET ALL","SHOW absent"):
            report(exe,path,partial,sql,status="unsupported")
        print(f"PASS: {2*(len(generic)+len(transaction)+len(negatives))+8} PostgreSQL setting source/canonical calls, including SHOW ALL, privilege failures and commit/rollback images")


if __name__ == "__main__":
    main()
