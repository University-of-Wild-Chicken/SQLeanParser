#!/usr/bin/env python3
"""Compare PG16 sequence persistence, temporary namespaces and numeric options."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection
from check_sequence_ddl_cli import OWNER, PROFILE, snapshot


def report(sql, ctx, meta, path, expected):
    catalog = path / "catalog.json"
    state = path / "sequence.json"
    catalog.write_text(json.dumps(ctx))
    state.write_text(json.dumps(meta))
    out = invoke(["--assurance","contract","--schema",str(catalog),"--sequence-state",str(state)],stdin=sql)
    result = json.loads(out.stdout)
    assert (out.returncode,result["status"],result["profile"]) == (EXIT_CODES[expected],expected,PROFILE), (sql,result)
    return result


def source_cases(pg):
    originals = [json.loads(l) for l in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    generated = json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    for cohort in [originals,generated]:
        rows = [r for r in cohort if r["grammar_family"] == "CreateSeqStmt"]
        assert len(rows) == 50
        for r in rows:
            src = r["sql"]
            if ". *" in src:
                assert invoke(["--postgres"],stdin=src).returncode != 0, src
                native(pg,src,"42601")
            else:
                rendered = canonical(src)
                assert canonical(rendered) == rendered, r["id"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        native(pg,"CREATE ROLE m_owner;CREATE SCHEMA seq AUTHORIZATION m_owner;CREATE SCHEMA otherseq AUTHORIZATION m_owner;"
                  "SET ROLE m_owner;CREATE TABLE seq.anchor(id int);CREATE TYPE seq.enum_name AS ENUM('one')")
        pre = "SET ROLE m_owner;SET search_path TO seq,otherseq;"
        init = "CREATE TEMP TABLE init_scope(x int);"
        observe = ("SELECT json_build_object('tempNamespace',(SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()),"
                   "'tempPrivilege',has_database_privilege(current_database(),'TEMP'),'path',current_schemas(true))")
        session = json.loads(native(pg,pre+init+observe))
        catalog, seq = snapshot(pg,OWNER)
        ns = session["tempNamespace"]
        assert ns in [n["name"] for n in catalog["schemaState"]["namespaces"]]
        seq.update(tempNamespace=ns,tempPrivilege=session["tempPrivilege"])
        catalog["typeCatalog"]["closedNamespaces"].append(ns)
        catalog["typeCatalog"]["searchPath"] = session["path"]
        assert ns in seq["defaultAclSchemas"], seq
        folder = Path(tmp)
        for prefix, name, options, persistence, namespace, first, step in [
            ("TEMP","fresh","AS smallint START WITH 0x19 INCREMENT 0b10","t",ns,25,2),
            ("GLOBAL TEMPORARY","pg_temp.fresh","CACHE 1_1","t",ns,1,1),
            ("LOCAL TEMP","fresh","START 0o_17","t",ns,15,1),
            ("UNLOGGED","seq.fresh","AS pg_catalog.int4 INCREMENT BY -0b10","u","seq",-1,-2),
        ]:
            src = f"CREATE {prefix} SEQUENCE {name} {options}"
            for form in (src,canonical(src)):
                rep = report(form,catalog,seq,folder,"valid")
                row, = rep["outputSequenceState"]["entries"]
                assert (row["id"],row["persistence"],row["params"]["last"],row["params"]["increment"]) == (
                    {"name":"fresh","schema":namespace},persistence,first,step), row
                sql = pre+"BEGIN;"+init+form.rstrip(";")+";"
                result = native(pg,sql+"SELECT nspname,relpersistence,seqincrement,seqstart,seqcache FROM pg_sequence s "
                                "JOIN pg_class c ON c.oid=s.seqrelid JOIN pg_namespace n ON n.oid=c.relnamespace "
                                "WHERE c.relname='fresh';ROLLBACK")
                assert result == f"{namespace}|{persistence}|{step}|{first}|{row['params']['cache']}", result
                check_skip = f"CREATE {prefix} SEQUENCE IF NOT EXISTS {name} OWNED BY nobody"
                later = report(check_skip,rep["outputCatalog"],rep["outputSequenceState"],folder,"valid")
                assert later["outputSequenceState"] == rep["outputSequenceState"]
                native(pg,sql+check_skip+";ROLLBACK")
        for options,code in [("AS text","22023"),("AS seq.enum_name","22023"),("OWNED BY nobody","42601"),
                             ("SEQUENCE NAME seq.other","42601"),("LOGGED","XX000"),("UNLOGGED","XX000"),
                             ("START 1.2","22P02"),("CACHE 1e1","22P02")]:
            src = "CREATE SEQUENCE fresh "+options
            for form in (src,canonical(src)):
                report(form,catalog,seq,folder,"invalid")
                native(pg,pre+form,code)
        source_cases(pg)
    print("PG16 sequence persistence, temporary namespace, next-value parameters, conditional skips and option errors "
          "matched, with 50 original and 50 generated syntax controls")


if __name__ == "__main__":
    main()
