#!/usr/bin/env python3
"""Compare typed trigger definitions with pg_trigger, pg_constraint, privileges and actual firing."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection
from check_postgresql_raw_actions_cli import compile_oracle, oracle

PROFILE = "sqlean-pg16-create-trigger-v0.1"
PATH = "SET search_path=app,pg_catalog,public;"
SETUP = """CREATE SCHEMA app; SET search_path=app,pg_catalog,public; CREATE ROLE reader;
 GRANT USAGE ON SCHEMA app TO reader;
 CREATE TABLE t(id integer,obsolete int,v int,g int GENERATED ALWAYS AS (v*2) STORED);
 ALTER TABLE t DROP COLUMN obsolete;
 CREATE TABLE other(id int); CREATE VIEW vw AS SELECT id FROM t;
 CREATE TABLE audit(line text);
 CREATE FUNCTION record_change() RETURNS trigger LANGUAGE plpgsql AS $$
 BEGIN INSERT INTO app.audit VALUES (TG_NAME||':'||TG_OP||':'||TG_LEVEL);
 IF TG_OP='DELETE' THEN RETURN OLD; ELSE RETURN NEW; END IF; END $$;
 CREATE FUNCTION count_changes() RETURNS trigger LANGUAGE plpgsql AS $$
 BEGIN INSERT INTO app.audit SELECT TG_NAME||':'||count(*) FROM changed; RETURN NULL; END $$;
 CREATE FUNCTION "authorization"() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RETURN NEW; END $$;
 CREATE FUNCTION denied() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RETURN NEW; END $$;
 REVOKE ALL ON FUNCTION denied() FROM PUBLIC;
 GRANT TRIGGER ON other TO reader"""
TARGETS = """SELECT json_agg(json_build_object('schema',n.nspname,'name',c.relname,'kind',c.relkind,
 'privilege',has_table_privilege(c.oid,'TRIGGER'),'systemProtected',false,'child',c.relispartition,
 'hasPartitions',EXISTS(SELECT 1 FROM pg_inherits WHERE inhparent=c.oid),'attributes',
 (SELECT json_agg(CASE WHEN a.attisdropped THEN NULL ELSE a.attname END ORDER BY a.attnum)
  FROM pg_attribute a WHERE a.attrelid=c.oid AND a.attnum>0),
 'generated',array(SELECT a.attname FROM pg_attribute a WHERE a.attrelid=c.oid AND a.attgenerated<>''),
 'constraints',array(SELECT conname FROM pg_constraint WHERE conrelid=c.oid ORDER BY conname)) ORDER BY c.relname)
 FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
 WHERE n.nspname='app' AND c.relname IN ('t','vw','other')"""
FUNCS = """SELECT json_agg(json_build_object('oid',p.oid::bigint,'schema',n.nspname,'name',p.proname,'kind',p.prokind,
 'args',array(SELECT a::bigint FROM unnest(p.proargtypes) a),'result',p.prorettype::bigint,'setResult',p.proretset,
 'volatility',p.provolatile,'owned',pg_has_role(p.proowner,'USAGE'),'executable',has_function_privilege(p.oid,'EXECUTE'),
 'pinned',p.oid < 12000) ORDER BY p.oid) FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
 WHERE (n.nspname='app' AND p.proname IN ('record_change','count_changes','denied','authorization')) OR p.oid='version()'::regprocedure"""
TRIGGERS = """SELECT coalesce(json_agg(json_build_object('schema','app','relation',c.relname,'name',t.tgname,
 'internal',t.tgisinternal,'clone',t.tgparentid<>0,'constraint',t.tgconstraint<>0) ORDER BY c.relname,t.tgname),'[]')
 FROM pg_trigger t JOIN pg_class c ON c.oid=t.tgrelid WHERE c.relnamespace='app'::regnamespace"""
DESCRIPTORS = """SELECT coalesce(json_agg(json_build_object('relation',c.relname,'name',t.tgname,'schema','app',
 'handler',t.tgfoid::bigint,'mask',t.tgtype,'attributes',t.tgattr::smallint[],'argumentHex',encode(t.tgargs,'hex'),
 'nargs',t.tgnargs,'oldTable',t.tgoldtable,'newTable',t.tgnewtable,'constraint',t.tgconstraint<>0,
 'fromRelation',CASE WHEN rel.oid IS NULL THEN NULL ELSE json_build_array(n.nspname,rel.relname) END,
 'deferrable',t.tgdeferrable,'initiallyDeferred',t.tginitdeferred,'hasCondition',t.tgqual IS NOT NULL,
 'oid',t.oid::bigint,'origin',t.tgenabled,'constraintEntry',CASE WHEN con.oid IS NULL THEN NULL
 ELSE json_build_array(con.contype,con.conname,con.condeferrable,con.condeferred,con.conrelid=t.tgrelid,
 con.confrelid=0) END) ORDER BY c.relname,t.tgname),'[]') FROM pg_trigger t
 JOIN pg_class c ON c.oid=t.tgrelid LEFT JOIN pg_class rel ON rel.oid=t.tgconstrrelid
 LEFT JOIN pg_namespace n ON rel.relnamespace=n.oid LEFT JOIN pg_constraint con ON con.oid=t.tgconstraint
 WHERE c.relnamespace='app'::regnamespace"""
CASES = [
    ("CREATE TRIGGER auth BEFORE INSERT ON other EXECUTE FUNCTION AUTHORIZATION(,1.25,SELECT)",None),
    ("CREATE CONSTRAINT TRIGGER ca AFTER INSERT ON other FOR EACH ROW EXECUTE FUNCTION AUTHORIZATION(,1.25)",None),
    ("CREATE TRIGGER capture BEFORE UPDATE OF v,id ON t FOR ROW WHEN (old.id <> new.id) EXECUTE PROCEDURE record_change('α',27,ident)", None),
    ("CREATE TRIGGER capture AFTER DELETE ON t EXECUTE FUNCTION record_change()", "42710"),
    ("CREATE OR REPLACE TRIGGER capture AFTER UPDATE ON app.t FOR ROW WHEN (OLD.* IS DISTINCT FROM NEW.*) EXECUTE FUNCTION app.record_change()", None),
    ("CREATE CONSTRAINT TRIGGER constraint_t AFTER UPDATE ON t FROM other DEFERRABLE INITIALLY DEFERRED FOR EACH ROW EXECUTE FUNCTION record_change()",None),
    ("CREATE OR REPLACE TRIGGER constraint_t AFTER UPDATE ON t FOR EACH ROW EXECUTE FUNCTION record_change()","42710"),
    ("CREATE TRIGGER inserted AFTER INSERT ON t REFERENCING NEW TABLE AS changed FOR STATEMENT EXECUTE FUNCTION count_changes()",None),
    ("CREATE TRIGGER changes AFTER UPDATE ON other REFERENCING OLD TABLE AS x NEW TABLE AS y EXECUTE FUNCTION record_change()",None),
    ("CREATE TRIGGER vd INSTEAD OF DELETE ON vw FOR EACH ROW EXECUTE FUNCTION record_change()",None),
    ("CREATE TRIGGER multi BEFORE INSERT OR DELETE OR UPDATE OF id ON other FOR EACH ROW EXECUTE FUNCTION record_change()",None),
    ("CREATE TRIGGER rw AFTER DELETE ON other FOR ROW WHEN (OLD.* IS NOT NULL) EXECUTE FUNCTION record_change()",None),
    ("CREATE TRIGGER nulls AFTER UPDATE ON t FOR EACH ROW WHEN (NEW.* IS NOT DISTINCT FROM OLD.*) EXECUTE FUNCTION record_change()",None),
    ("CREATE TRIGGER stmt AFTER TRUNCATE ON t WHEN (1 = 1) EXECUTE FUNCTION record_change()",None),
    ("CREATE TRIGGER bad BEFORE INSERT ON t FOR EACH ROW WHEN (old.id = 1) EXECUTE FUNCTION record_change()","42P17"),
    ("CREATE TRIGGER bad AFTER UPDATE ON t WHEN (new.id = 1) EXECUTE FUNCTION record_change()","42P17"),
    ("CREATE TRIGGER bad BEFORE UPDATE ON t FOR ROW WHEN (new.g = 1) EXECUTE FUNCTION record_change()","42P17"),
    ("CREATE TRIGGER bad BEFORE UPDATE ON t FOR ROW WHEN (NEW.* IS NOT NULL) EXECUTE FUNCTION record_change()","42P17"),
    ("CREATE TRIGGER bad AFTER UPDATE OF v,v ON t EXECUTE FUNCTION record_change()","42701"),
    ("CREATE TRIGGER bad AFTER UPDATE OF obsolete ON t EXECUTE FUNCTION record_change()","42703"),
    ("CREATE TRIGGER bad BEFORE TRUNCATE ON t FOR ROW EXECUTE FUNCTION record_change()","0A000"),
    ("CREATE TRIGGER bad INSTEAD OF UPDATE ON t FOR EACH ROW EXECUTE FUNCTION record_change()","42809"),
    ("CREATE TRIGGER bad AFTER UPDATE ON vw FOR ROW EXECUTE FUNCTION record_change()","42809"),
    ("CREATE TRIGGER bad INSTEAD OF INSERT ON vw EXECUTE FUNCTION record_change()","0A000"),
    ("CREATE TRIGGER bad AFTER INSERT OR DELETE ON t REFERENCING NEW TABLE AS x EXECUTE FUNCTION record_change()","0A000"),
    ("CREATE TRIGGER bad BEFORE DELETE ON t REFERENCING OLD TABLE AS x EXECUTE FUNCTION record_change()","42P17"),
    ("CREATE TRIGGER bad AFTER DELETE ON t REFERENCING NEW TABLE AS x EXECUTE FUNCTION record_change()","42P17"),
    ("CREATE TRIGGER bad AFTER UPDATE ON t REFERENCING OLD TABLE AS x NEW TABLE AS x EXECUTE FUNCTION record_change()","42P17"),
    ("CREATE TRIGGER bad AFTER UPDATE ON t REFERENCING NEW ROW AS x EXECUTE FUNCTION record_change()","0A000"),
    ("CREATE TRIGGER bad AFTER UPDATE ON t EXECUTE FUNCTION missing()","42883"),
    ("CREATE TRIGGER bad AFTER UPDATE ON t EXECUTE FUNCTION version()","42P17"),
    ("CREATE TRIGGER bad AFTER UPDATE OR UPDATE OF v ON t EXECUTE FUNCTION record_change()","42601"),
    ("CREATE CONSTRAINT TRIGGER bad AFTER UPDATE ON t NOT DEFERRABLE INITIALLY DEFERRED FOR EACH ROW EXECUTE FUNCTION record_change()","42601"),
    ("CREATE OR REPLACE CONSTRAINT TRIGGER bad AFTER UPDATE ON t FOR EACH ROW EXECUTE FUNCTION record_change()","0A000"),
    ("CREATE CONSTRAINT TRIGGER bad AFTER UPDATE ON t NOT VALID FOR EACH ROW EXECUTE FUNCTION record_change()","0A000"),
]
LIMITED = [
    ("CREATE TRIGGER denied AFTER INSERT ON t EXECUTE FUNCTION record_change()","42501"),
    ("CREATE TRIGGER denied AFTER INSERT ON other EXECUTE FUNCTION denied()","42501"),
    ("CREATE CONSTRAINT TRIGGER denied AFTER INSERT ON other FROM t FOR EACH ROW EXECUTE FUNCTION record_change()","42501"),
    ("CREATE TRIGGER allowed AFTER INSERT ON other EXECUTE FUNCTION record_change()",None),
]


def run(psql, path, render):
    native(psql, SETUP)
    for limited, sql, error in [(False,*c) for c in CASES]+[(True,*c) for c in LIMITED]:
        prefix = PATH + ("SET ROLE reader;" if limited else "")
        def snapshot(query):
            return json.loads(native(psql,prefix+query))
        targets = snapshot(TARGETS)
        functions = snapshot(FUNCS)
        state = dict(database=native(psql,"SELECT current_database()"),searchPath=["app","pg_catalog","public"],
                     usableSchemas=["app","pg_catalog","public"],targets=targets,functions=functions,
                     closedFunctions=["missing"]+[f["name"] for f in functions],triggers=snapshot(TRIGGERS))
        tables = [{**{k:t[k] for k in ("schema","name")}, "columns":[{"name":n,"type":"integer"}
                  for n in t["attributes"] if n is not None]} for t in targets]
        path.write_text(json.dumps({"tables":tables,"triggerState":state}))
        prior = snapshot(DESCRIPTORS)
        cmd = render(sql)
        proc = invoke(["--assurance","contract","--schema",str(path)],stdin=cmd)
        assert proc.stdout,(sql,proc.stderr)
        report = json.loads(proc.stdout)
        status = "invalid" if error else "valid"
        assert (report["status"],report["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]), (sql,report)
        if error:
            assert report["diagnostic"]["code"]=="postgresql."+error,(sql,report)
        native(psql,prefix+cmd,error)
        actual = snapshot(DESCRIPTORS)
        if error:
            assert actual==prior,sql
            continue
        d = report["triggerDescriptor"].copy()
        key = lambda r:(r["relation"],r["name"])
        row = next(r.copy() for r in actual if key(r)==key(d))
        old = next((r for r in prior if key(r)==key(d)),None)
        assert d.pop("replaced")==bool(old)
        assert row.pop("origin")=="O"
        oid = row.pop("oid")
        assert old is None or old["oid"]==oid
        args = d.pop("arguments")
        assert row.pop("nargs")==len(args) and row.pop("argumentHex")==b"".join(s.encode()+b"\0" for s in args).hex()
        con = row.pop("constraintEntry")
        assert con==(["t",d["name"],d["deferrable"],d["initiallyDeferred"],True,True] if d["constraint"] else None),(sql,con)
        assert row==d,(sql,row,d)
        assert [r for r in actual if key(r)!=key(d)]==[r for r in prior if key(r)!=key(d)]
    native(psql,PATH+"INSERT INTO t(id,v) VALUES (1,10),(2,20); UPDATE t SET v=11 WHERE id=1; UPDATE t SET v=v WHERE id=2")
    assert json.loads(native(psql,PATH+"SELECT json_agg(line ORDER BY line) FROM audit"))==[
        "capture:UPDATE:ROW","constraint_t:UPDATE:ROW","constraint_t:UPDATE:ROW","inserted:2","nulls:UPDATE:ROW"]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    cases=[r["sql"] for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
           if r["grammar_family"]=="CreateTrigStmt"]
    generated = json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    cases.extend(r["sql"] for r in generated if r["grammar_family"] == "CreateTrigStmt")
    assert len(cases)==100
    with TemporaryDirectory() as directory, connection(args) as pg:
        library = compile_oracle(Path(args.local_bin).resolve(), Path(directory))
        _, states = oracle(pg, library, cases)
        assert sum(states[sql] == "00000" for sql in cases) == 92
        emitted = {}
        for sql in cases:
            proc = invoke(["--postgres"], stdin=sql)
            if proc.returncode:
                assert states[sql] != "00000" and proc.returncode == 1 and "parse error:" in proc.stderr, sql
            else:
                rendered = proc.stdout.strip()
                assert canonical(rendered)==rendered,sql
                emitted[sql] = rendered
        _, canonical_states = oracle(pg, library, list(dict.fromkeys(emitted.values())))
        assert all(states[sql] == canonical_states[text] for sql,text in emitted.items())
    for render in (lambda s:s,canonical):
        with connection(args) as psql, TemporaryDirectory() as d:
            run(psql,Path(d)/"state.json",render)
    print(f"PASS: {len(cases)} pinned trigger declarations compared with raw_parser; {2*(len(CASES)+len(LIMITED))} "
          "native trigger catalog/SQLSTATE comparisons and two actual row, statement and deferred firing sequences")


if __name__=="__main__":
    main()
