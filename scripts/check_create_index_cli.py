#!/usr/bin/env python3
"""Compare standalone B-tree index successors with pg_index and pg_opclass on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection, sql_literal
from check_procedure_call_cli import canonical, native

PROFILE = "sqlean-pg16-column-index-v0.1"


def cert(sql, path, status="valid", tier="contract"):
    res = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
    doc = json.loads(res.stdout)
    assert (res.returncode, doc["profile"], doc["status"]) == (EXIT_CODES[status], PROFILE, status), (sql, doc)
    if status in ("valid", "checked"):
        assert doc["outputColumns"] == []
    return doc


def inspect(psql, name):
    sql = f"""
    SELECT json_build_object('name',i.relname,'schema',n.nspname,'table',t.relname,
       'unique',x.indisunique,'nullsNotDistinct',x.indnullsnotdistinct,'method',am.amname,'immediate',x.indimmediate,
       'keys', (SELECT json_agg(json_build_object('column',a.attname,'opclass',op.opcname,'collation',c.collname,
              'descending',(x.indoption[k] & 1)>0,'nullsFirst',(x.indoption[k] & 2)>0) ORDER BY k)
          FROM generate_series(0,x.indnkeyatts-1) k JOIN pg_attribute a ON a.attrelid=t.oid AND a.attnum=x.indkey[k]
          JOIN pg_opclass op ON op.oid=x.indclass[k] LEFT JOIN pg_collation c ON c.oid=x.indcollation[k]),
       'includes', (SELECT coalesce(json_agg(a.attname ORDER BY k),'[]'::json) FROM generate_series(x.indnkeyatts,x.indnatts-1) k
          JOIN pg_attribute a ON a.attrelid=t.oid AND a.attnum=x.indkey[k]))
    FROM pg_index x JOIN pg_class t ON t.oid=x.indrelid JOIN pg_class i ON i.oid=x.indexrelid
    JOIN pg_namespace n ON n.oid=i.relnamespace JOIN pg_am am ON am.oid=i.relam
    WHERE i.relname={sql_literal(name)} AND n.nspname='public' AND am.amname='btree'
      AND x.indisvalid AND x.indisready AND x.indimmediate AND NOT EXISTS
        (SELECT 1 FROM pg_constraint con WHERE con.conindid=i.oid)
    """
    return json.loads(native(psql, sql))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--local-bin", required=True)
    args = p.parse_args()
    with connection(args) as psql, tempfile.TemporaryDirectory() as d:
        assert int(native(psql,"SHOW server_version_num")) // 10000 == 16
        path = Path(d) / "inventory.json"
        table = "long_" + "é"*26
        wide = "value_" + "í"*26
        native(psql, f'CREATE TABLE t(a int NOT NULL,b varchar COLLATE "C",j json); '
              f'CREATE TABLE "{table}"("{wide}" bigint); CREATE VIEW occupied AS SELECT 1;')
        initial = {"tables":[{"schema":"public","exposeUnqualified":True,"name":"t","columns":[{"name":"a","type":"int"},
                    {"name":"b","type":"varchar", "nullable": True},{"name":"j","type":"json", "nullable": True}],
                    "columnCollations":[{"column":"b","collation":"C"}]},
                   {"schema":"public","exposeUnqualified":True,"name":table,"columns":[{"name":wide,"type":"bigint","nullable": True}]}],
                   "indexState":{"indexes":[],"otherRelations":[{"schema":"public","name":"occupied"}]}}
        cases = ["CREATE INDEX ON t(a)", "CREATE INDEX ON t(a)", "CREATE UNIQUE INDEX isolated ON t(a DESC NULLS LAST) INCLUDE (b,j)",
                 'CREATE INDEX collation_test ON ONLY public.t USING btree (b COLLATE "POSIX" pg_catalog.text_ops DESC, a ASC NULLS FIRST)',
                 'CREATE INDEX repeated ON t(a,a) INCLUDE (a,b,b)', 'CREATE UNIQUE INDEX ON t(b) NULLS NOT DISTINCT',
                 f'CREATE INDEX ON "{table}"("{wide}")', 'CREATE INDEX IF NOT EXISTS occupied ON t(a)',
                 'CREATE INDEX IF NOT EXISTS isolated ON t(b)', 'CREATE INDEX flag ON t(a) NULLS NOT DISTINCT']
        def sequence(spell):
            state = initial
            for sql in cases:
                path.write_text(json.dumps(state))
                spelling = spell(sql)
                proof = cert(spelling, path)
                checked = cert(spelling, path, "checked", "checked")
                assert checked["outputCatalog"] == proof["outputCatalog"]
                native(psql, spelling)
                if proof["indexCreated"]:
                    entry = proof["requestedIndex"]
                    assert inspect(psql,entry["name"]) == entry, (sql, entry)
                    assert proof["outputCatalog"]["indexState"]["indexes"] == state["indexState"]["indexes"]+[entry]
                else:
                    assert proof["outputCatalog"]["indexState"] == state["indexState"]
                state = proof["outputCatalog"]
            return state
        original = sequence(lambda s:s)
        for row in original["indexState"]["indexes"]:
            quoted = '"' + row["name"].replace('"','""') + '"'
            native(psql, f"DROP INDEX public.{quoted}")
        assert sequence(canonical) == original
        path.write_text(json.dumps(original))
        assert original["tables"][0]["namedKeys"] == {} and original["tables"][0]["uniqueKeys"] == [["a"],["b"]]
        for sql,state in [("CREATE INDEX isolated ON t(a)","42P07"), ("CREATE INDEX IF NOT EXISTS isolated ON t(missing)","42703"),
                          ("CREATE INDEX IF NOT EXISTS isolated ON t(j)","42704"), ('CREATE INDEX bad ON t(a COLLATE "C")',"42804"),
                          ("CREATE INDEX big ON t("+",".join(["a"]*33)+")","54011")]:
            cert(sql,path,"invalid")
            native(psql,sql,state)
        cert("CREATE INDEX CONCURRENTLY busy ON t(a)",path,"unsupported")
        cert("CREATE INDEX hashkey ON t USING hash(a)",path,"unsupported")
        # Standalone unique indexes support inference, and their names are distinct from constraint names.
        for target,expected in [("(a)","valid"),("ON CONSTRAINT isolated","unsupported")]:
            sql = "INSERT INTO t(a) VALUES (1) ON CONFLICT " + target + " DO NOTHING"
            got = invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
            assert json.loads(got.stdout)["status"] == expected, (sql,got.stdout)
            native(psql, sql, None if expected == "valid" else "42704")
        original["indexState"]["indexes"][0]["immediate"] = False
        path.write_text(json.dumps(original))
        cert("CREATE INDEX unsupported_state ON t(a)", path, "unsupported")
        rows = [json.loads(s) for s in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
        selected = [r for r in rows if r["grammar_family"] == "IndexStmt" and r["sql"].strip() in {
            "CREATE UNIQUE INDEX CONCURRENTLY on tbl (c1, c2) INCLUDE (c3, c4);",
            "CREATE INDEX fooindex ON foo (f1 desc, f2 asc, f3 nulls first, f4 nulls last);",
            "create unique index System_name on System using btree (name text_ops);",
            "create index on only idxpart (a);"}]
        assert len(selected) == 4
        for r in selected:
            assert r["raw_sql"] == r["sql"]
            assert invoke(["--assurance","syntax"],stdin=canonical(r["sql"])).returncode == 0
    print("Passed 10 original/canonical index transitions against pg_index, key/operator-class/collation and INCLUDE "
          "metadata, 5 SQLSTATE controls, standalone unique arbiter cases and 4 unchanged upstream forms.")


if __name__ == "__main__":
    main()
