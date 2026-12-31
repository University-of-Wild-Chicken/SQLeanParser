#!/usr/bin/env python3
"""Check CREATE INDEX name projections, successor reuse and named-class admission."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance
from check_supplied_indexes_cli import COLUMN, INSPECT, PROFILE, initialize, simple


INDEX = "zz_fresh_idx"
DDL = f"CREATE INDEX {INDEX} ON tenk1 USING "
STEPS = [
    ("partial", "btree (unique1) WHERE unique1 > 0", True, True),
    ("physical", "hash (stringu1 name_ops) WITH (fillfactor=10)", True, True),
    ("plain-btree", "btree (unique1)", True, False),
    ("plain", "hash (unique1 int4_ops)", True, False),
    ("unprojected", "hash (stringu1 name_ops) WITH (fillfactor=10)", False, True),
]
ADMISSIONS = [
    ("unique1", True, "00000"),
    ("unique1 pg_catalog.int4_ops", True, "00000"),
    ("unique1 public.test_hash_ops", True, "00000"),
    ("stringu1 name_ops", False, "00000"),
    ("unique1 DESC", False, "0A000"),
    ("unique1 name_ops", False, "42804"),
]
# The projection is deliberately finite. Index names are relations, not
# composite types. An unprojected spelling must not expand closedNames.
def projection(db, tables, closed):
    terms = sorted([t["name"] for t in tables] + ([INDEX] if closed else []))
    namespaces = [n for n, in db.execute("SELECT nspname FROM pg_namespace ORDER BY 1")]
    names = dict(database=db.info.dbname, namespaces=namespaces, usableSchemas=namespaces,
                 closedNames=terms, btreeClasses=[])
    for field, table, col in [("relations", "pg_class", "relname"), ("types", "pg_type", "typname"),
                              ("routines", "pg_proc", "proname"), ("collations", "pg_collation", "collname")]:
        names[field] = [n for n, in db.execute(
            f"SELECT DISTINCT {col} FROM {table} WHERE {col}=ANY(%s) ORDER BY 1", (terms,))]
    return names


def lookup(db):
    methods = [n for n, in db.execute("SELECT amname FROM pg_am WHERE amtype='i' ORDER BY 1")]
    classes = [dict(schema=ns, name=n, method=m, handler=h, visible=v, isDefault=d)
               for ns, n, m, h, v, d in db.execute("""
        SELECT ns.nspname,op.opcname,am.amname,am.amhandler::regproc::text,
               pg_opclass_is_visible(op.oid),op.opcdefault
        FROM pg_opclass op JOIN pg_namespace ns ON ns.oid=op.opcnamespace
        JOIN pg_am am ON am.oid=op.opcmethod
        WHERE op.opcintype='int4'::regtype AND am.amname='hash' ORDER BY 1,2""")]
    require(len(classes) == 2, classes)
    return dict(methods=methods, intClasses=classes, ordinaryPermanent=True, authorized=True, allowConcurrent=False)


def reports(binary, path, state, q):
    path.write_text(json.dumps(state))
    a, = typed(binary, path, [q])
    b, = typed(binary, path, [a["canonical"]])
    require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and a["static"] == b["static"], q)
    current = [[assurance(binary, text, tier, path) for tier in ("contract", "checked")]
               for text in (q, a["canonical"])]
    require(current[0] == current[1] and a["static"] == current[0][0], q)
    result, checked = current[0]
    expected = dict(result, assurance="executable")
    if result["status"] == "valid":
        expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    elif result["status"] == "invalid":
        expected.update(status="rejected")
    require(checked == expected, (q, checked, result))
    return result


def execute(db, q):
    import psycopg
    try:
        with db.transaction():
            db.execute(q)
        entry, _, _ = db.execute(INSPECT.format(name="%s"), (INDEX,)).fetchone()
        return "00000", entry
    except psycopg.Error as error:
        return error.sqlstate, None


def successor(db, binary, path, fresh, closed, has_lookup, key):
    state = dict(fresh, storedNames=projection(db, fresh["tables"], closed))
    if has_lookup:
        state["indexLookup"] = lookup(db)
    original = DDL + key
    skip = original.replace("CREATE INDEX ", "CREATE INDEX IF NOT EXISTS ")
    steps = []
    with db.transaction(force_rollback=True):
        for i, q in enumerate((original, skip, original)):
            result = reports(binary, path, state, q)
            code, entry = execute(db, q)
            ordinary = key == "btree (unique1)"
            require(result["profile"] == (COLUMN if ordinary else PROFILE), (q, result))
            if i == 2:
                require(code == "42P07" and result["status"] == "invalid" and
                        result["diagnostic"]["code"] == ("index_duplicate" if ordinary else "postgresql.42P07")
                        and "outputCatalog" not in result,
                        (q, result))
            else:
                expected_entry = simple(entry, fresh) if ordinary else entry
                require(code == "00000" and result["status"] == "valid" and result["requestedIndex"] == expected_entry
                        and result["indexCreated"] == (i == 0) and result["catalogUnchanged"] == (i == 1), (q, result))
                after = result["outputCatalog"]
                expected = projection(db, fresh["tables"], closed)
                require(after["storedNames"] == expected, ("stale name projection", q, after["storedNames"], expected))
                relation = dict(schema="public", name=INDEX)
                expected_state = (dict(indexes=[expected_entry], otherRelations=[]) if ordinary else
                                  dict(indexes=[], otherRelations=[relation]))
                require(after["indexState"] == expected_state
                        and after["indexLayout"] == state["indexLayout"]
                        and after.get("indexLookup") == state.get("indexLookup"), (q, after))
                if i == 1:
                    require(after == state, ("IF NOT EXISTS changed successor", q))
                state = after
            steps.append([q, code, result])
    return steps


def named(db, binary, path, fresh):
    state = dict(fresh, storedNames=projection(db, fresh["tables"], True), indexLookup=lookup(db))
    steps = []
    for key, admitted, expected in ADMISSIONS:
        q = DDL + "hash (" + key + ")"
        result = reports(binary, path, state, q)
        with db.transaction(force_rollback=True):
            code, entry = execute(db, q)
        require(code == expected and "outputCatalog" not in result and result["profile"] == COLUMN, (q, result))
        if admitted:
            require(result["indexAdmission"] == "named-int4-definition" and result["wouldCreate"]
                    and result["requestedIndex"] == simple(entry, fresh), (q, result))
        else:
            require(result["status"] == "unsupported" and result["diagnostic"]["code"] == "index_lookup"
                    and result["evidence"] == "none", (q, result))
        steps.append([q, code, result])
    return steps


def shadowed(db, binary, path, fresh):
    """A public integer class can hide the stock name class on the search path."""
    steps = []
    with db.transaction(force_rollback=True):
        db.execute("""CREATE OPERATOR CLASS public.name_ops FOR TYPE int4 USING hash AS
            OPERATOR 1 = (int4,int4), FUNCTION 1 pg_catalog.hashint4(int4)""")
        for first, second in [("public", "pg_catalog"), ("pg_catalog", "public")]:
            db.execute(f"SET LOCAL search_path={first},{second}")
            facts = lookup(db)
            public, = [c for c in facts["intClasses"] if c["schema"] == "public"]
            require(public["visible"] == (first == "public") and public["name"] == "name_ops", public)
            state = dict(fresh, storedNames=projection(db, fresh["tables"], True), indexLookup=facts)
            for key in ("unique1", "stringu1"):
                for ns in ("", "pg_catalog", "public"):
                    op = (ns + "." if ns else "") + "name_ops"
                    q = DDL + f"hash ({key} {op}) WITH (fillfactor=80)"
                    result = reports(binary, path, state, q)
                    selected = ns or first
                    with db.transaction(force_rollback=True):
                        code, entry = execute(db, q)
                        accepts = (selected == "public") == (key == "unique1")
                        require(code == ("00000" if accepts else "42804"), (q, first, code))
                        if accepts:
                            actual, = db.execute("""
                                SELECT n.nspname FROM pg_index i JOIN pg_opclass c ON c.oid=i.indclass[0]
                                JOIN pg_namespace n ON n.oid=c.opcnamespace WHERE i.indexrelid=%s::regclass
                            """, ("public." + INDEX,)).fetchone()
                            require(actual == selected, (q, actual, selected))
                    if selected == "public":
                        require(result["status"] == "unsupported" and result["diagnostic"]["code"] == "index_lookup"
                                and "outputCatalog" not in result, (q, first, result))
                    elif accepts:
                        require(result["status"] == "valid" and result["requestedIndex"] == entry, (q, result))
                    else:
                        require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql.42804",
                                (q, result))
                    steps.append([q, code, result])
    return steps


def unauthorized(db, binary, path, fresh):
    steps = []
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE index_visitor")
        db.execute("SET LOCAL ROLE index_visitor")
        names = projection(db, fresh["tables"], True)
        names["usableSchemas"] = [n for n, in db.execute(
            "SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY 1")]
        facts = dict(lookup(db), authorized=False)
        spaces = [dict(name=n, canCreate=c) for n, c in db.execute(
            "SELECT spcname, has_tablespace_privilege(oid,'CREATE') FROM pg_tablespace ORDER BY oid")]
        state = dict(fresh, storedNames=names, indexLookup=facts,
                     indexLayout=dict(fresh["indexLayout"], spaces=spaces))
        for key in ["btree (unique1)", "btree (unique1) WHERE unique1 > 0",
                    "hash (unique1 int4_ops)", "hash (stringu1 name_ops) WITH (fillfactor=10)"]:
            q = DDL + key
            result = reports(binary, path, state, q)
            code, _ = execute(db, q)
            require(code == "42501" and result["status"] == "unsupported"
                    and result["diagnostic"]["code"] == "index_lookup" and "outputCatalog" not in result,
                    ("nonowner", q, code, result))
            steps.append([q, code, result])
    return steps


def options(db, binary, path, fresh):
    steps = []
    with db.transaction(force_rollback=True):
        code, entry = execute(db, DDL + "btree (unique1)")
        require(code == "00000", "existing relation setup")
        state = dict(fresh, storedNames=projection(db, fresh["tables"], True),
                     indexState=dict(indexes=[simple(entry, fresh)], otherRelations=[]))
        for conditional in (False, True):
            head = DDL.replace("INDEX ", "INDEX IF NOT EXISTS ") if conditional else DDL
            for tail, expected in [
                ("hash (unique1 int4_ops(no_opt=1))", "00000" if conditional else "42P07"),
                ("hash (unique1 name_ops) WITH (fillfactor=80, fillfactor=80)", "22023"),
                ("hash (unique1 name_ops DESC) WITH (fillfactor=80)", "42804"),
                ("hash (unique1 int4_ops DESC) WITH (fillfactor=80)", "0A000"),
            ]:
                q = head + tail
                result = reports(binary, path, state, q)
                code, _ = execute(db, q)
                require(code == expected, (q, code, expected))
                if code == "00000":
                    require(result["status"] == "valid" and not result["indexCreated"] and result["catalogUnchanged"]
                            and result["outputCatalog"]["indexState"] == state["indexState"]
                            and result["outputCatalog"]["storedNames"] == state["storedNames"]
                            and result["requestedIndex"]["keys"][0]["parameters"] == ["no_opt=1"],
                            ("late opclass parameters", q, result))
                else:
                    require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + code
                            and "outputCatalog" not in result and result["evidence"] == "none",
                            ("error precedence", q, result))
                steps.append([q, code, result])
    return steps


def run(args, root):
    require(digest(INPUT) == INPUT_SHA, "changed nine-table schema")
    path = root / "schema.json"
    with local_cluster(args.local_bin) as db:
        fresh = initialize(db, json.loads(INPUT.read_bytes())["schema"])
        rows = shadowed(db, args.binary, path, fresh)
        db.execute("""CREATE OPERATOR CLASS public.test_hash_ops FOR TYPE int4 USING hash AS
            OPERATOR 1 = (int4,int4), FUNCTION 1 pg_catalog.hashint4(int4)""")
        rows.extend(named(db, args.binary, path, fresh))
        rows.extend(unauthorized(db, args.binary, path, fresh))
        rows.extend(options(db, args.binary, path, fresh))
        for _, key, closed, has_lookup in STEPS:
            rows.extend(successor(db, args.binary, path, fresh, closed, has_lookup, key))
    require(Counter(doc["status"] for _, _, doc in rows) == dict(valid=17, invalid=15, unsupported=13), "test counts")
    return dict(contexts=len(rows), directAssuranceChecks=4*len(rows), typedChecks=2*len(rows),
                nativeChecks=len(rows), setupIndexes=1, reportsSha256=fingerprint(rows), binarySha256=digest(args.binary),
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                serverVersion=160015, counts=Counter(doc["status"] for _, _, doc in rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        result = run(args, Path(root))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied index names", result["contexts"], result["counts"])


if __name__ == "__main__":
    main()
