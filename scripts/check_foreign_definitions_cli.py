#!/usr/bin/env python3
"""Check foreign table definitions, partitions, inheritance, and source-bound refutations."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_create_schema_cli import native
from check_foreign_tables_cli import PREFIX, PROFILE, ROOT as ACTOR, bootstrap, normalize, snapshot
from check_pg_expression_forms_cli import cli
from check_postgresql_cli import ROOT, connection, run, sql_literal


PARENTS = ("parent_heap", "parent_list", "parent_range", "parent_hash", "default_parent", "batch_table")
PARENT_NAMES = "(" + ",".join(map(sql_literal, PARENTS)) + ")"
SETUP = """
CREATE TABLE app.parent_heap(k integer NOT NULL, s text);
CREATE TABLE app.parent_list(k int NOT NULL) PARTITION BY LIST(k);
CREATE TABLE app.parent_range(k int NOT NULL) PARTITION BY RANGE(k);
CREATE TABLE app.parent_hash(k int NOT NULL) PARTITION BY HASH(k);
CREATE TABLE app.default_parent(k int NOT NULL) PARTITION BY RANGE(k);
CREATE TABLE app.batch_table(x int) PARTITION BY HASH(x);
CREATE TABLE origin.batch_table_p0(x int);
INSERT INTO origin.batch_table_p0 VALUES (5),(8);
"""
CASES = [
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_heap DEFAULT SERVER handlerless", "42P17"),
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_hash DEFAULT SERVER handlerless", "42P16"),
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_hash FOR VALUES WITH (MODULUS 0,REMAINDER 0) SERVER handlerless", "42P16"),
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_hash FOR VALUES WITH (MODULUS 2,REMAINDER 2) SERVER handlerless", "42P16"),
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_hash FOR VALUES WITH (MODULUS 2,MODULUS 3) SERVER handlerless", "42710"),
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_hash FOR VALUES WITH (REMAINDER 0) SERVER handlerless", "42601"),
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_list FOR VALUES IN (DEFAULT) SERVER handlerless", "42601"),
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_range FOR VALUES FROM (DEFAULT) TO (DEFAULT) SERVER handlerless", "42601"),
    ("CREATE FOREIGN TABLE f_bad PARTITION OF parent_range FOR VALUES FROM (8) TO (8) SERVER handlerless", "42P17"),
    ("CREATE FOREIGN TABLE f_bad() INHERITS (parent_list) SERVER handlerless", "42809"),
    ("CREATE FOREIGN TABLE f_bad(k integer PRIMARY KEY) SERVER handlerless", "0A000"),
    ("CREATE FOREIGN TABLE f_bad(k integer UNIQUE) SERVER handlerless", "0A000"),
    ("CREATE FOREIGN TABLE f_bad(k integer REFERENCES absent_parent(k)) SERVER handlerless", "0A000"),
    ("CREATE FOREIGN TABLE IF NOT EXISTS parent_heap(LIKE absent_parent) SERVER no_server", "00000"),
    ("CREATE FOREIGN TABLE IF NOT EXISTS parent_heap PARTITION OF absent_parent DEFAULT SERVER no_server", "00000"),
    ("CREATE FOREIGN TABLE inherited(extra boolean) INHERITS (parent_heap) SERVER handlerless", "00000"),
    ("CREATE FOREIGN TABLE p_default PARTITION OF default_parent DEFAULT SERVER handlerless", "00000"),
    ("CREATE FOREIGN TABLE p_list PARTITION OF parent_list FOR VALUES IN (7) SERVER handlerless", "00000"),
    ("CREATE FOREIGN TABLE p_range PARTITION OF parent_range FOR VALUES FROM (MINVALUE) TO (9) SERVER handlerless", "00000"),
    ("CREATE FOREIGN TABLE p_hash PARTITION OF parent_hash FOR VALUES WITH (REMAINDER 1, MODULUS 2) SERVER handlerless", "00000"),
    ("CREATE FOREIGN TABLE p_other PARTITION OF parent_list FOR VALUES IN (2) SERVER handlerless", "unsupported"),
]


def original_hash_partition():
    rows = map(json.loads, (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines())
    return next(r["sql"] for r in rows if r["id"].endswith("postgres_fdw.sql:statement-1610"))


def hierarchy(pg, *, schema="app", names=PARENT_NAMES):
    tables = json.loads(native(pg, PREFIX + f"""
      SELECT json_agg(json_build_object('id',json_build_array(n.nspname,c.relname),
        'owned',pg_has_role(c.relowner,'USAGE'),'method',p.partstrat,'key',a.attname,
        'hasChildren',EXISTS(SELECT FROM pg_inherits WHERE inhparent=c.oid),
        'hasSubclass',c.relhassubclass,
        'simple',c.relpersistence='p' AND c.relkind IN ('r','p') AND NOT c.relispartition AND NOT c.relrowsecurity
             AND NOT c.relhastriggers AND NOT c.relhasrules AND NOT c.relhasindex
             AND NOT EXISTS(SELECT FROM pg_constraint WHERE conrelid=c.oid)
             AND NOT EXISTS(SELECT FROM pg_inherits WHERE inhrelid=c.oid)
             AND NOT EXISTS(SELECT FROM pg_attribute WHERE attrelid=c.oid AND attnum>0
                     AND (attgenerated<>'' OR attidentity<>'' OR atthasdef OR attisdropped))
             AND (p.partrelid IS NULL OR (p.partnatts=1 AND p.partexprs IS NULL AND p.partclass[0] IN
                 (SELECT x.oid FROM pg_opclass x WHERE opcnamespace='pg_catalog'::regnamespace
                    AND opcname='int4_ops' AND opcdefault))) ,
        'columns',(SELECT json_agg(json_build_object('name',a.attname,'notNull',a.attnotnull,
          'type',json_build_object('name',t.typname,'modifier',a.atttypmod,
            'collation',(SELECT collname FROM pg_collation WHERE oid=a.attcollation)),
          'defaultValue',NULL,'options','[]'::json) ORDER BY a.attnum)
          FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
          WHERE a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped)) ORDER BY c.relname)
      FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        LEFT JOIN pg_partitioned_table p ON p.partrelid=c.oid
        LEFT JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum=p.partattrs[0]
      WHERE n.nspname={sql_literal(schema)} AND c.relname IN {names}
      """))
    links = json.loads(native(pg, PREFIX + f"""
      SELECT coalesce(json_agg(json_build_object('child',json_build_array(n.nspname,c.relname),
        'parent',json_build_array(pn.nspname,p.relname),'partitionBound',pg_get_expr(c.relpartbound,c.oid),
        'dependency',(SELECT d.deptype FROM pg_depend d WHERE d.classid='pg_class'::regclass AND d.objid=c.oid
          AND d.refclassid='pg_class'::regclass AND d.refobjid=p.oid AND d.objsubid=0 AND d.refobjsubid=0),
        'localColumns',(SELECT coalesce(json_agg(a.attname ORDER BY a.attnum),'[]'::json) FROM pg_attribute a
             WHERE a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped AND a.attislocal))
        ORDER BY c.relname),'[]'::json)
      FROM pg_inherits i JOIN pg_class c ON c.oid=i.inhrelid JOIN pg_class p ON p.oid=i.inhparent
        JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_namespace pn ON pn.oid=p.relnamespace
      WHERE c.relkind='f' AND pn.nspname={sql_literal(schema)} AND p.relname IN {names}"""))
    return {"parents": tables, "links": links}


def context(pg):
    fdw, tables = snapshot(pg, ACTOR)
    tables["hierarchy"] = hierarchy(pg)
    return {"tables": [], "foreignState": fdw, "foreignTableState": tables}


def sorted_state(s):
    result = normalize(s)
    result["hierarchy"]["links"].sort(key=lambda x: x["child"])
    return result


def render(binary, sql):
    return subprocess.run([binary, "--postgres"], input=sql, text=True, capture_output=True,
                          timeout=20, check=True).stdout.strip()


def check(binary, file, sql, state):
    status = "valid" if state == "00000" else "unsupported" if state == "unsupported" else "invalid"
    report = cli(binary, ["--assurance", "contract", "--schema", str(file)], sql,
                 {"valid": 0, "invalid": 1, "unsupported": 3}[status])
    assert (report["profile"], report["status"]) == (PROFILE, status), (sql, report)
    if status == "invalid":
        assert report["diagnostic"]["code"] == "postgresql." + state, (sql, report)
    return report


def refutations(lean_root, schema_file, cases):
    observations = schema_file.with_name("refutations.json")
    observations.write_text(json.dumps(cases))
    code = """import Tests.ForeignTables
#eval show IO Nat from do
  let some schema ← IO.getEnv "SQLEAN_FOREIGN_SCHEMA" | throw (IO.userError "missing schema")
  let some cases ← IO.getEnv "SQLEAN_FOREIGN_CASES" | throw (IO.userError "missing observations")
  SQLean.Tests.checkForeignDefinitionRefutations schema cases
"""
    env = {**os.environ, "SQLEAN_FOREIGN_SCHEMA": str(schema_file), "SQLEAN_FOREIGN_CASES": str(observations)}
    replay = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True, capture_output=True,
                            cwd=lean_root, env=env, timeout=90)
    assert replay.returncode == 0 and replay.stdout.strip() == str(len(cases)), (replay.stdout, replay.stderr)


def source_definitions(binary, pg):
    """Compare all upstream statements and their canonical AST renderings in rollback scopes."""
    rows = [r for r in map(json.loads, (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines())
            if r["grammar_family"] == "CreateForeignTableStmt"]
    assert len(rows) == 50
    probe = """
      CREATE FUNCTION pg_temp.inspect_foreign(q text) RETURNS jsonb LANGUAGE plpgsql AS $$
      DECLARE observed jsonb;
      BEGIN
        EXECUTE q;
        SELECT coalesce(jsonb_agg(jsonb_build_array(c.oid::regclass::text,ft.ftoptions,sv.srvname,
                 pg_get_expr(c.relpartbound,c.oid),(SELECT jsonb_agg(jsonb_build_array(a.attname,
                 a.atttypid,a.atttypmod,a.attcollation,a.attnotnull,a.attinhcount,a.attislocal,a.attfdwoptions,
                 a.attidentity,a.attgenerated,pg_get_expr(ad.adbin,ad.adrelid)) ORDER BY a.attnum)
                 FROM pg_attribute a LEFT JOIN pg_attrdef ad ON adrelid=a.attrelid AND adnum=a.attnum
                 WHERE a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped),
                 (SELECT jsonb_agg(pg_get_constraintdef(oid) ORDER BY conname) FROM pg_constraint WHERE conrelid=c.oid),
                 (SELECT jsonb_agg(inhparent::regclass::text ORDER BY inhseqno) FROM pg_inherits WHERE inhrelid=c.oid))
                 ORDER BY c.oid::regclass::text),'[]'::jsonb) INTO observed
        FROM pg_class c JOIN pg_foreign_table ft ON ftrelid=c.oid JOIN pg_foreign_server sv ON sv.oid=ftserver;
        RAISE EXCEPTION USING ERRCODE='ZX001';
      EXCEPTION WHEN SQLSTATE 'ZX001' THEN RETURN jsonb_build_array('00000',observed);
                WHEN OTHERS THEN RETURN jsonb_build_array(SQLSTATE);
      END $$;
    """
    sqls = []
    for row in rows:
        original = row["sql"]
        printed = render(binary, original)
        assert render(binary, printed) == printed, row["id"]
        sqls.extend([original, printed])
    samples = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=PREFIX + probe +
                  "\n".join("SELECT pg_temp.inspect_foreign(" + sql_literal(q) + ");" for q in sqls)).stdout.splitlines()
    assert len(samples) == len(sqls)
    outcomes = Counter()
    for row, before, after in zip(rows, samples[::2], samples[1::2], strict=True):
        assert json.loads(before) == json.loads(after), (row["id"], before, after)
        outcomes[json.loads(before)[0]] += 1
    print(f"Checked 50 unchanged foreign definitions and their canonical forms, PG16 outcomes {dict(outcomes)}")
    return len(samples)


def generated(args, file, pg):
    rows = [r for r in json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text())
            if r["grammar_family"] == "CreateForeignTableStmt"]
    assert len(rows) == 50
    sqls = [sql for row in rows for sql in (row["sql"], render(args.binary, row["sql"]))]
    observe = """
    CREATE FUNCTION pg_temp.try_foreign_ddl(q text) RETURNS text LANGUAGE plpgsql AS $$
    BEGIN EXECUTE q; RAISE EXCEPTION USING ERRCODE='ZX001';
    EXCEPTION WHEN SQLSTATE 'ZX001' THEN RETURN '00000'; WHEN OTHERS THEN RETURN SQLSTATE;
    END $$;
    """
    states = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=PREFIX + observe +
                 "\n".join("SELECT pg_temp.try_foreign_ddl(" + sql_literal(sql) + ");" for sql in sqls)).stdout.splitlines()
    cases = list(zip(sqls, states, strict=True))
    for sql, state in cases:
        check(args.binary, file, sql, state)
    assert Counter(states) == {"42P01":48,"42704":24,"42601":22,"0A000":4,"3F000":2}, Counter(states)
    refutations(args.lean_root, file, cases)
    return len(cases)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--lean-root", type=Path, default=ROOT)
    args = parser.parse_args()
    count = 0
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "schema.json"
        for canonical in (False, True):
            with connection(args) as pg:
                bootstrap(pg)
                native(pg, SETUP)
                if not canonical:
                    count += source_definitions(args.binary, pg)
                    file.write_text(json.dumps(context(pg)))
                    count += generated(args, file, pg)
                original_catalog = context(pg)
                authored_errors = []
                for original, state in [*CASES, (original_hash_partition(), "00000")]:
                    before = context(pg)
                    file.write_text(json.dumps(before))
                    sql = render(args.binary, original) if canonical else original
                    result = check(args.binary, file, sql, state)
                    if state == "unsupported":
                        native(pg, PREFIX + "BEGIN;" + sql + ";ROLLBACK")
                    elif state == "00000":
                        native(pg, PREFIX + sql)
                        actual = sorted_state(context(pg)["foreignTableState"])
                        expected = sorted_state(result["outputForeignTableState"])
                        assert actual == expected, (sql, {k:(expected[k],actual[k]) for k in actual if expected[k]!=actual[k]})
                    else:
                        native(pg, PREFIX + sql, state)
                        authored_errors.append((sql,state))
                    count += 1
                # All authored negative cases preceded any successful catalog mutation.
                # Replay with the initial catalog used for their actual DDL checks.
                file.write_text(json.dumps(original_catalog))
                refutations(args.lean_root, file, authored_errors)
                assert native(pg, PREFIX + "SELECT count(*) FROM pg_attribute a JOIN pg_inherits i ON i.inhrelid=a.attrelid "
                              "JOIN pg_class c ON c.oid=a.attrelid WHERE c.relkind='f' AND a.attnum>0 AND "
                              "NOT a.attisdropped AND (a.attinhcount<>(CASE WHEN a.attislocal THEN 0 ELSE 1 END) "
                              "OR i.inhseqno<>1 OR i.inhdetachpending)") == "0"
                assert native(pg, PREFIX + "SELECT pg_get_expr(relpartbound,oid) FROM pg_class WHERE oid='batch_table_p0f'::regclass") == "FOR VALUES WITH (modulus 2, remainder 0)"
    print(f"PASS: {count} source/canonical PostgreSQL foreign-table observations, 100 fixed-case Lean refutations, "
          "exact pg_inherits, pg_attribute, pg_depend and partition bounds, including original postgres_fdw statement 1610.")


if __name__ == "__main__":
    main()
