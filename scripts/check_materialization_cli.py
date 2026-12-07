#!/usr/bin/env python3
"""Replay typed table creation and materialized-view refresh against a private PostgreSQL 16 cluster."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection, sql_identifier

PROFILE = "sqlean-pg16-materialization-v0.1"
OWNER, READER = "mat_owner", "mat_reader"
SOURCE = "SELECT id, code FROM app.seed"
NAMES = ["seed", "shadow", "ct_copy", "storage", "empty", "literal_rows", "arith", "bad", "unavailable", "renamed", "null_rows", "hidden_view"]
PREFIX = "SET search_path=app,later; "
# source, expected assurance, native SQLSTATE, optional setup, optional actor
CASES = [
    ("CREATE TABLE ct_copy (k, note) AS " + SOURCE, "valid", None),
    ("CREATE TABLE app.shadow AS SELECT 1 AS id", "valid", None),
    ("CREATE MATERIALIZED VIEW app.hidden_view AS SELECT * FROM hidden_view", "valid", None),
    ("REFRESH MATERIALIZED VIEW app.hidden_view", "valid", None,
     "UPDATE later.hidden_view SET id=17"),
    ("CREATE TABLE bad AS SELECT 't'::char(2) AS c UNION ALL SELECT 'hi'::char(3) WITH NO DATA", "unsupported", None),
    ("CREATE TABLE bad AS SELECT 1::bit(2) AS b UNION ALL SELECT 1::bit(3) WITH NO DATA", "unsupported", None),
    ("CREATE TABLE empty AS " + SOURCE + " WITH NO DATA", "valid", None),
    ("CREATE TABLE literal_rows (x, label) AS VALUES (1, 'one'), (2, NULL)", "valid", None),
    ("CREATE TABLE ct_copy AS SELECT 1 AS id", "invalid", "42P07"),
    ("CREATE TABLE IF NOT EXISTS ct_copy (x,x) AS SELECT 1 AS id", "valid", None),
    ("CREATE TABLE IF NOT EXISTS ct_copy AS SELECT absent FROM app.seed", "invalid", "42703"),
    ("CREATE TABLE bad (a,b,c) AS " + SOURCE, "invalid", "42601"),
    ("CREATE MATERIALIZED VIEW bad (a,a) AS " + SOURCE, "invalid", "42701"),
    ("CREATE TABLE bad (ctid) AS SELECT 1 AS x", "invalid", "42701"),
    ("CREATE TABLE bad AS SELECT 1 AS id", "invalid", "42501", None, READER),
    ("CREATE TABLE arith AS SELECT 1+2 AS n", "unsupported", None),
    ("CREATE TABLE arith AS SELECT 1+2 AS n WITH NO DATA", "valid", None),
    ("CREATE MATERIALIZED VIEW storage AS " + SOURCE + " WITH NO DATA", "valid", None),
    ("REFRESH MATERIALIZED VIEW CONCURRENTLY storage", "invalid", "0A000"),
    ("REFRESH MATERIALIZED VIEW storage", "valid", None),
    ("REFRESH MATERIALIZED VIEW CONCURRENTLY storage", "invalid", "55000"),
    ("REFRESH MATERIALIZED VIEW CONCURRENTLY storage", "invalid", "55000",
     "CREATE UNIQUE INDEX mat_partial ON app.storage(id) WHERE id>0"),
    ("REFRESH MATERIALIZED VIEW storage", "unsupported", None),
    ("REFRESH MATERIALIZED VIEW CONCURRENTLY storage WITH NO DATA", "invalid", "42601",
     "DROP INDEX app.mat_partial; CREATE UNIQUE INDEX mat_full ON app.storage(id) INCLUDE (code)"),
    ("REFRESH MATERIALIZED VIEW CONCURRENTLY storage", "valid", None,
     "UPDATE app.seed SET code='new' WHERE id=2; INSERT INTO app.seed VALUES(3,NULL)"),
    ("REFRESH MATERIALIZED VIEW CONCURRENTLY storage", "invalid", "23505",
     "INSERT INTO app.seed VALUES (1,'dup')"),
    ("REFRESH MATERIALIZED VIEW storage", "invalid", "23505"),
    ("REFRESH MATERIALIZED VIEW storage WITH NO DATA", "valid", None,
     "DELETE FROM app.seed WHERE code='dup'"),
    ("REFRESH MATERIALIZED VIEW storage WITH DATA", "valid", None),
    ("REFRESH MATERIALIZED VIEW storage", "invalid", "42501", None, READER),
    ("REFRESH MATERIALIZED VIEW ct_copy", "invalid", "0A000"),
    ("REFRESH MATERIALIZED VIEW unavailable", "invalid", "42P01"),
    ("CREATE MATERIALIZED VIEW renamed (k, v) AS " + SOURCE, "valid", None),
    ("REFRESH MATERIALIZED VIEW app.renamed", "valid", None),
    ("CREATE MATERIALIZED VIEW null_rows AS SELECT id, code FROM app.seed", "valid", None),
    ("REFRESH MATERIALIZED VIEW CONCURRENTLY null_rows", "valid", None,
     "CREATE UNIQUE INDEX null_key ON app.null_rows(code); INSERT INTO app.seed VALUES (4,NULL)"),
    ("REFRESH MATERIALIZED VIEW CONCURRENTLY null_rows", "invalid", "23505",
     "DELETE FROM app.seed WHERE id=4; REFRESH MATERIALIZED VIEW app.null_rows; DROP INDEX app.null_key; CREATE UNIQUE INDEX null_key ON app.null_rows(code) NULLS NOT DISTINCT; INSERT INTO app.seed VALUES (4,NULL)",
     OWNER),
]

def rows_query(columns, source):
    values = ", ".join(sql_identifier(c["name"])+"::text" for c in columns)
    return f"SELECT coalesce(json_agg(json_build_array({values})), '[]') FROM {source}"

def oid_name(ns, name):
    return {"schema": ns, "name": name}

def bootstrap(db):
    native(db, """CREATE ROLE mat_owner; CREATE ROLE mat_reader;
        CREATE SCHEMA app AUTHORIZATION mat_owner; CREATE SCHEMA later AUTHORIZATION mat_owner;
        GRANT USAGE ON SCHEMA app,later TO PUBLIC; SET ROLE mat_owner;
        CREATE TABLE app.seed (id INTEGER NOT NULL, code VARCHAR(4) COLLATE "C");
        INSERT INTO app.seed VALUES (1,'ab'),(2,'two');
        CREATE TABLE later.shadow (id INTEGER); CREATE TABLE later.hidden_view (id INTEGER);
        INSERT INTO later.hidden_view VALUES (9); GRANT SELECT ON app.seed TO mat_reader""")

def snapshot(db, actor, aliases):
    def sql(q, as_actor=False):
        return json.loads(native(db, PREFIX+(f"SET ROLE {actor}; " if as_actor else "")+q))
    s = sql("""SELECT json_build_object('actor',current_user,'superuser',r.rolsuper,'ownedRoles',
        ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY rolname),
        'schemas',ARRAY['app','later','pg_catalog'],'usableSchemas',
        ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN ('app','later','pg_catalog') AND has_schema_privilege(oid,'USAGE') ORDER BY 1),
        'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN ('app','later','pg_catalog') AND has_schema_privilege(oid,'CREATE') ORDER BY 1),
        'creationSchema',current_schema,'searchPath',current_schemas(true)) FROM pg_roles r WHERE r.rolname=current_user""",True)
    s["closedNames"] = NAMES
    classes = sql("""SELECT json_agg(json_build_object('oid',c.oid::bigint,'ns',nspname,'n',relname,'kind',relkind,
        'owner',pg_get_userbyid(relowner),'readers',ARRAY(SELECT rolname FROM pg_roles WHERE rolname IN ('mat_owner','mat_reader')
        AND oid<>relowner AND has_table_privilege(oid,c.oid,'SELECT') ORDER BY 1),
        'populated',relispopulated,'visible',pg_table_is_visible(c.oid)) ORDER BY c.oid)
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace WHERE nspname IN ('app','later')""", True)
    s["otherRelations"] = [oid_name(c["ns"],c["n"]) for c in classes if c["kind"] not in ("r","m")]
    s["types"] = sql("""SELECT json_agg(json_build_object('schema',nspname,'name',typname) ORDER BY t.oid)
        FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace WHERE nspname IN ('app','later')""")
    s["stores"] = []
    visible = []
    for c in classes:
        if c["kind"] not in ("r","m"):
            continue
        oid = c["oid"]
        id_ = oid_name(c["ns"], c["n"])
        if c["visible"]:
            visible.append(id_)
        cols = sql(f"""SELECT json_agg(json_build_object('name',attname,'nullable',NOT attnotnull,'type',
            CASE WHEN t.typname='varchar' THEN 'VARCHAR('||(atttypmod-4)||')' ELSE upper(format_type(atttypid,atttypmod)) END,
            'collation',collname) ORDER BY attnum) FROM pg_attribute a JOIN pg_type t ON t.oid=atttypid
            LEFT JOIN pg_collation co ON co.oid=attcollation WHERE attrelid={oid} AND attnum>0 AND NOT attisdropped""")
        indexes = sql(f"""SELECT coalesce(json_agg(json_build_object('unique',indisunique,'immediate',indimmediate,'valid',indisvalid,
            'btree',amname='btree','hasPredicate',indpred IS NOT NULL,'attributes',ARRAY(SELECT unnest(indkey)),'keyCount',indnkeyatts,
            'nullsNotDistinct',indnullsnotdistinct,'simpleEquality',NOT EXISTS(SELECT FROM unnest(indclass) op
                JOIN pg_opclass oc ON oc.oid=op WHERE NOT opcdefault OR opcnamespace<>'pg_catalog'::regnamespace)) ORDER BY indexrelid),'[]')
            FROM pg_index i JOIN pg_class c ON c.oid=indexrelid JOIN pg_am a ON a.oid=c.relam WHERE indrelid={oid}""")
        definition = None
        if c["kind"] == "m":
            definition = native(db, f"SET search_path=pg_catalog; SELECT pg_get_viewdef({oid},true)").rstrip(";")
        s["stores"].append({"id":id_, "owner":c["owner"], "readers":c["readers"], "columns":cols,
            "rows":sql(rows_query(cols, sql_identifier(c["ns"])+"."+sql_identifier(c["n"]))) if c["populated"] else [],
            "definition":definition,"aliases":aliases.get(c["n"], []),"populated":c["populated"],"indexes":indexes})
    return s,visible

def normalize(state):
    for r in state["stores"]:
        r["rows"].sort(key=json.dumps)
    state["stores"].sort(key=lambda r:(r["id"]["schema"],r["id"]["name"]))
    for field in ("types","otherRelations"):
        state[field].sort(key=lambda i:(i["schema"],i["name"]))
    return state

def compare(db, source, predicted, native_state):
    expected,actual=normalize(predicted),normalize(native_state)
    assert len(expected["stores"]) == len(actual["stores"]), source
    for a,b in zip(expected["stores"],actual["stores"]):
        q1,q2 = a.pop("definition"),b.pop("definition")
        assert bool(q1) == bool(q2), (source,q1,q2)
        if q1:
            # Native deparsing expands table references and aliases. Compare both bags independently.
            sql = f"SELECT NOT EXISTS (({q1}) EXCEPT ALL ({q2})) AND NOT EXISTS (({q2}) EXCEPT ALL ({q1}))"
            assert native(db,PREFIX+sql)=="t", (source,q1,q2)
    for key in expected:
        assert expected[key]==actual[key],(source,key,expected[key],actual[key])

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    count = 0
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"catalog.json"
        for pretty in (False,True):
            with connection(args) as db:
                version=int(native(db,"SHOW server_version_num"))
                assert 160000<=version<170000
                bootstrap(db)
                aliases={}
                for case in CASES:
                    source,status,state=case[:3]
                    setup=case[3] if len(case)>3 else None
                    actor=case[4] if len(case)>4 else OWNER
                    if setup:
                        native(db,PREFIX+"SET ROLE mat_owner; "+setup)
                    before,_=snapshot(db,actor,aliases)
                    path.write_text(json.dumps({"tables":[],"materializationState":before}))
                    sql=canonical(source) if pretty else source
                    proc=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
                    assert proc.stdout,(sql,proc.stderr)
                    report=json.loads(proc.stdout)
                    assert (report["profile"],report["status"],proc.returncode)==(PROFILE,status,EXIT_CODES[status]),(sql,report)
                    pre=PREFIX+f"SET ROLE {actor}; "
                    native(db,pre+("BEGIN; " if status=="unsupported" else "")+sql+("; ROLLBACK" if status=="unsupported" else ""),state)
                    if source.startswith("CREATE MATERIALIZED VIEW renamed") and status=="valid":
                        aliases["renamed"]=["k","v"]
                    after,visible=snapshot(db,actor,aliases)
                    if status=="valid":
                        assert sorted_identities(report["visibleRelations"])==sorted_identities(visible),sql
                    compare(db,sql,report.get("outputMaterializationState",before),after)
                    count+=1
    print(f"PASS: {len(CASES)} materialization forms, {count} original/canonical comparisons of rows, visibility, indexes, storage, type modifiers, collations or SQLSTATEs on PostgreSQL {version}")

def sorted_identities(ids):
    return sorted((i["schema"],i["name"]) for i in ids)

if __name__=="__main__":
    main()
