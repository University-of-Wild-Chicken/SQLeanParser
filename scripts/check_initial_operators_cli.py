#!/usr/bin/env python3
"""Compare initial operator-class and family lookups on a fresh PostgreSQL 16.15 cluster."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-operator-classes-v0.1"
NODES = {"AlterOpFamilyStmt": "ALTER OPERATOR FAMILY", "CreateOpClassStmt": "CREATE OPERATOR CLASS",
         "CreateOpFamilyStmt": "CREATE OPERATOR FAMILY", "DropStmt": "DROP OPERATOR (?:FAMILY|CLASS)"}


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def inventory(conn):
    lean = (Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/Operators.lean").read_text()

    def definition(name):
        return lean.split("def " + name + " :", 1)[1].split("\n\n", 1)[0].split(":=", 1)[-1]

    def names(name):
        return re.findall(r'"([^"]+)"', definition(name))

    methods = {m: "i" for m in names("methods")}
    require(dict(conn.execute("SELECT amname,amtype FROM pg_am")) == {**methods, "heap": "t"}, "access methods")
    for catalog, prefix, key in (("pg_opfamily", "opf", "families"), ("pg_opclass", "opc", "classes")):
        expected = {m: re.findall(r'"([^"]+)"', ns)
                    for m, ns in re.findall(r'\| "([^"]+)" =>\s*\[(.*?)\]', definition(key), re.S)}
        actual = dict(conn.execute(f"""
            SELECT amname,array_agg({prefix}name::text ORDER BY {prefix}name COLLATE "C")
            FROM {catalog} JOIN pg_am ON {prefix}method=pg_am.oid GROUP BY amname"""))
        require(expected == actual and methods.keys() == expected.keys(), (key, expected, actual))
        require(conn.execute(f"SELECT DISTINCT {prefix}namespace::regnamespace::text FROM {catalog}").fetchall()
                == [("pg_catalog",)], key)
    types = {name: int(oid) for name, oid in re.findall(r'\("([^"]+)",(\d+)\)', definition("typeOids"))}
    require(types and dict(conn.execute("""
        SELECT typname,oid FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND typname=ANY(%s)
        """, (list(types),))) == types, "wrong input type OIDs")
    defaults = conn.execute("""
        SELECT amname,opcintype FROM pg_opclass c JOIN pg_am a ON a.oid=c.opcmethod
        WHERE c.opcdefault AND amname IN ('btree','hash') AND opcintype=ANY(%s)""", (list(types.values()),))
    require(sorted(defaults.fetchall()) == sorted((m, oid) for m in ("btree", "hash") for oid in types.values()),
            "wrong default operator classes")
    require(names("integerOperators") == [x for x, in conn.execute("""
        SELECT oprname FROM pg_operator WHERE oprleft=23 AND oprright=23 ORDER BY oprname COLLATE "C" """)],
            "wrong integer operators")
    require(conn.execute("""
        SELECT oprresult FROM pg_operator WHERE oprleft=25 AND oprright=25 AND oprname='='
          AND oprnamespace='pg_catalog'::regnamespace""").fetchall() == [(16,)], "wrong text equality")


def objects(conn):
    return conn.execute("""
        SELECT ns.nspname,f.opfname,a.amname,pg_get_userbyid(f.opfowner),
               c.opcname,c.opcintype,c.opckeytype,c.opcdefault,
               c.opcnamespace=f.opfnamespace AND c.opcmethod=f.opfmethod AND c.opcowner=f.opfowner,
               NOT EXISTS (SELECT FROM pg_amop WHERE amopfamily=f.oid)
               AND NOT EXISTS (SELECT FROM pg_amproc WHERE amprocfamily=f.oid)
        FROM pg_opfamily f JOIN pg_am a ON a.oid=f.opfmethod JOIN pg_namespace ns ON ns.oid=f.opfnamespace
        LEFT JOIN pg_opclass c ON c.opcfamily=f.oid WHERE ns.nspname<>'pg_catalog'
    """).fetchall()


def probe(conn, node, text, result, expected):
    """The caller has pinned both spellings. Check each in its own transaction."""
    import psycopg
    sql = text.strip().rstrip(";")
    require(node in NODES and re.match(r"^" + NODES[node].replace(" ", r"\s+") + r"\s", sql, re.I) and
            ";" not in sql and result["profile"] == PROFILE and conn.autocommit and
            conn.info.server_version == 160015 and not objects(conn), "wrong operator command or cluster")
    notices = []
    skipped = False
    stored = None

    def observe(diag):
        if diag.severity_nonlocalized == "NOTICE":
            notices.append(diag.message_primary)

    conn.add_notice_handler(observe)
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(text, prepare=False)
            require(expected == "00000", (text, expected))
            row = result["outputOperatorObject"]
            actual = objects(conn)
            if node == "DropStmt":
                skipped = True
                ns = row["schema"]
                kind = "class" if row["isClass"] else "family"
                name = f'{ns}.{row["name"]}' if ns else row["name"]
                message = (f'schema "{ns}" does not exist, skipping'
                           if ns and ns not in ("public", "pg_catalog", "information_schema", "pg_toast")
                           else f'operator {kind} "{name}" does not exist for access method "{row["method"]}", skipping')
                require(not actual and row["skipped"] and result.get("catalogUnchanged") is True and
                        row["isClass"] == bool(re.match(r"DROP\s+OPERATOR\s+CLASS\b", sql, re.I)) and
                        row["owner"] is row["input"] is row["storage"] is None and
                        notices == [message], (row, actual, notices))
                stored = {"skipped": notices}
            else:
                (schema, family, method, actor, cls, inp, storage, default, same, empty), = actual
                require(empty and not default and not notices and actor == "sqlean_test" and schema == "public" and
                        (cls is None or (same and cls == family and storage == 0)), actual)
                stored = {"name": family, "schema": schema, "method": method, "owner": actor,
                          "input": inp, "storage": storage, "isClass": cls is not None, "skipped": False}
                require(row == stored and row["isClass"] == (node == "CreateOpClassStmt"), (text, stored, row))
    except psycopg.Error as exc:
        require(exc.sqlstate == expected != "00000", (text, exc.sqlstate, expected))
    finally:
        conn.remove_notice_handler(observe)
    require(not objects(conn), "operator definition escaped rollback")
    return {"sqlstate": expected, "skipped": skipped,
            "catalogSha256": digest(json.dumps(stored, sort_keys=True)) if stored is not None else None}


CASES = [
    *(("CreateOpFamilyStmt", "CREATE OPERATOR FAMILY f USING " + method, "00000")
      for method in ("btree", "hash", "brin", "gin", "gist", "spgist")),
    ("CreateOpFamilyStmt", "CREATE OPERATOR FAMILY public.integer_ops USING btree", "00000"),
    ("CreateOpFamilyStmt", "CREATE OPERATOR FAMILY absent.f USING absent_method", "3F000"),
    ("CreateOpFamilyStmt", "CREATE OPERATOR FAMILY f USING absent_method", "42704"),
    ("CreateOpFamilyStmt", "CREATE OPERATOR FAMILY f USING heap", "55000"),
    ("DropStmt", "DROP OPERATOR FAMILY IF EXISTS absent.f USING btree", "00000"),
    ("DropStmt", "DROP OPERATOR FAMILY IF EXISTS public.integer_ops USING btree", "00000"),
    ("DropStmt", "DROP OPERATOR CLASS IF EXISTS int4_ops USING gist", "00000"),
    ("DropStmt", "DROP OPERATOR CLASS IF EXISTS integer_ops USING btree", "00000"),
    ("DropStmt", "DROP OPERATOR FAMILY IF EXISTS int4_ops USING btree", "00000"),
    ("DropStmt", "DROP OPERATOR FAMILY absent.f USING btree", "3F000"),
    ("DropStmt", "DROP OPERATOR FAMILY IF EXISTS absent.f USING absent_method", "42704"),
    ("DropStmt", "DROP OPERATOR CLASS f USING btree", "42704"),
    ("AlterOpFamilyStmt", "ALTER OPERATOR FAMILY f USING btree ADD FUNCTION 1 absent_fn(int)", "42704"),
    ("AlterOpFamilyStmt", "ALTER OPERATOR FAMILY integer_ops USING btree ADD OPERATOR 3 = (int, no_type)", "42704"),
    ("AlterOpFamilyStmt", "ALTER OPERATOR FAMILY integer_ops USING btree ADD FUNCTION 1 absent_fn(int,int)", "42883"),
    ("AlterOpFamilyStmt", "ALTER OPERATOR FAMILY absent.f USING btree DROP FUNCTION 1 (int,int)", "3F000"),
    ("AlterOpFamilyStmt", "ALTER OPERATOR FAMILY absent.f USING absent_method DROP FUNCTION 1 (int,int)", "42704"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c FOR TYPE int USING btree AS STORAGE integer", "00000"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c FOR TYPE uuid USING hash AS STORAGE uuid", "00000"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c FOR TYPE text USING hash AS STORAGE text", "00000"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c FOR TYPE int USING btree AS STORAGE int8", "42P17"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c DEFAULT FOR TYPE int USING btree AS STORAGE int", "42710"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c FOR TYPE absent.t USING hash AS STORAGE int", "3F000"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c FOR TYPE int USING btree FAMILY f AS STORAGE int", "42704"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c FOR TYPE int USING btree AS OPERATOR 1 <, "
                          "FUNCTION 1 no_cmp(int,int)", "42883"),
    ("CreateOpClassStmt", "CREATE OPERATOR CLASS c FOR TYPE int USING hash AS OPERATOR 1 ===", "42883"),
]
# Previous boundaries now have paired positive and negative coverage
# in check_initial_operator_ddl_cli.py, including these three controls.
EXTRA = [
    'CREATE OPERATOR CLASS c FOR TYPE int USING btree AS FUNCTION 1 btint8cmp(bigint,bigint)',
    'CREATE OPERATOR FAMILY pg_temp.f USING brin',
    'ALTER OPERATOR FAMILY integer_ops USING hash DROP FUNCTION 1 (int)',
]
REVIEWED = "af75a3bc6c1d8c28022f06e63d3eb6f3aab58a2479acefa6461dc13b5d3edf5d"
COMPACT_PRIOR = "366687e5a2b265cdede4bd0e723f4b288b5f64556b2da8f6e9ce80646a12bc7e"
COMPACT_TREES = "d375f56e44fa7efe9ab2fd93b8057bc0df9c3c6aef9d9a4cbd95b92cdab72b55"
CONDITIONAL = {*range(13), 15, 16, 17, *range(21, 28), 29, 31}


def typed(binary, text, path=None):
    args = [binary, "--postgres-typed"] + (["--schema", path] if path else [])
    answer = subprocess.run(args, input=text, text=True, capture_output=True, check=True, timeout=30)
    row, = json.loads(answer.stdout)["statements"]
    return row["static"], row["canonical"]


def main():
    import psycopg
    import check_family_transitions_cli as families
    from check_initial_standalone_operators_cli import LOOKUPS, confirm
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = [(node, q, typed(args.binary, q)[1], code) for node, q, code in CASES]
    require(digest(json.dumps(pairs)) == REVIEWED, "changed operator controls or rendering")
    with connection(args) as pg, TemporaryDirectory() as tmp:
        explicit = Path(tmp) / "empty.json"
        explicit.write_text('{"tables":[]}')
        # A preexisting class, a supplied family, and public.=== respectively
        # turn three missing-object errors into successful operations.
        prepared = families.conditional_cases(args, explicit, [r[1:] for r in pairs], CONDITIONAL,
                                              COMPACT_TREES, {17: "00000", 29: "00000", 31: "00000"})
        prior = []
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True) as conn:
            inventory(conn)
            for i, (node, source, canonical, code) in enumerate(pairs):
                results = []
                for text in (source, canonical):
                    contract, _ = typed(args.binary, text)
                    compact = typed(args.binary, text, explicit)[0]
                    if i in LOOKUPS:
                        compact = confirm(compact, contract)
                    elif i == 18:
                        # A missing family is checked before the support function.
                        old = families.previous(compact)
                        require(code == "42704" and compact["status"] == "invalid" and
                                compact["diagnostic"]["code"] == "postgresql." + code and
                                compact["initialOpClass"] == dict(stage="family", object=["f"],
                                    method="btree", inputOid=None, priorDiagnostic=old["diagnostic"]),
                                ("missing family", text, compact))
                        compact = old
                    elif i in prepared:
                        native = prepared[i]
                        families.inspect(compact, native)
                        state = native["state"]
                        require(compact["externalConditions"] and compact["status"] ==
                                ("valid" if state == "00000" else "invalid") and
                                compact.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql." + state,
                                ("conditional family", text, state))
                        compact = families.previous(compact)
                    require(compact["status"] == "unsupported", text)
                    prior.append(compact)
                    require((code == "00000" and contract["status"] == "valid") or
                            (code != "00000" and contract["status"] == "invalid" and
                             contract["diagnostic"]["code"] == "postgresql." + code), (text, contract))
                    results.append(probe(conn, node, text, contract, code))
                require(results[0] == results[1], (source, results))
        require(prior[::2] == prior[1::2] and families.digest(prior[::2]) == COMPACT_PRIOR,
                "historical class and family prerequisites changed")
    for text, code in zip(EXTRA, ["00000", "00000", "2BP01"], strict=True):
        _, rendered = typed(args.binary, text)
        for form in (text, rendered):
            command, _ = typed(args.binary, form)
            require(command["status"] == ("valid" if code == "00000" else "invalid") and
                    (code == "00000" or command["diagnostic"]["code"] == "postgresql." + code), text)
    print(f"PostgreSQL 16.15 matched operator inventory, {len(CASES)} paired commands and {len(EXTRA)} additional decisions.")


if __name__ == "__main__":
    main()
