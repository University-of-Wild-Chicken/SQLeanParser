#!/usr/bin/env python3
"""PostgreSQL 16.15 extension authority, descriptions and physical comment addresses."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_extension_placement_cli import base, fixture, paired, snapshot
from check_postgresql_grammar_cli import require


NAMES = ["witness_1", "v", "mv", "idx", "seq", "ft", "app", "mine", "missing", "denied_table"]
SETUP = """
    CREATE ROLE reader;
    CREATE ROLE delegate;
    CREATE SCHEMA witness_1;
    CREATE SCHEMA mine AUTHORIZATION reader;
    CREATE SCHEMA app;
    CREATE TABLE public.witness_1(dead int, witness_1 integer, payload text);
    ALTER TABLE public.witness_1 DROP COLUMN dead;
    CREATE TABLE app.witness_1(witness_1 integer);
    CREATE TABLE app.denied_table(witness_1 integer);
    CREATE TABLE mine.witness_1(witness_1 integer);
    ALTER TABLE mine.witness_1 OWNER TO reader;
    CREATE INDEX idx ON public.witness_1(witness_1);
    CREATE VIEW public.v AS SELECT * FROM public.witness_1;
    CREATE MATERIALIZED VIEW public.mv AS SELECT * FROM public.witness_1;
    CREATE SEQUENCE public.seq;
    CREATE FOREIGN DATA WRAPPER inert NO HANDLER;
    CREATE SERVER empty_server FOREIGN DATA WRAPPER inert;
    CREATE FOREIGN TABLE public.ft(k int) SERVER empty_server;
    COMMENT ON COLUMN public.witness_1.witness_1 IS 'previous';
    COMMENT ON TABLE public.witness_1 IS 'before';
    COMMENT ON SCHEMA mine IS 'old';
    SET search_path=public,mine;
"""


def inventory(db):
    state = snapshot(db)
    state["closedObjects"] = NAMES
    state["objects"] += db.execute("""
      SELECT json_agg(json_build_object(
        'object',json_build_object('catalog','pg_class','oid',c.oid::bigint,'name',c.relname,
          'schema',n.nspname,'owner',pg_get_userbyid(c.relowner),'relkind',c.relkind,
          'columns',coalesce((SELECT json_agg(json_build_object('name',attname,'number',attnum) ORDER BY attnum)
            FROM pg_attribute WHERE attrelid=c.oid AND NOT attisdropped AND attnum>0),'[]')),
        'extension',null,'acl',json_build_array(),'initialAcl',json_build_array()) ORDER BY c.oid)
      FROM pg_class c JOIN pg_namespace n ON c.relnamespace=n.oid
      WHERE c.relname=ANY(%s) AND n.nspname IN ('public','app','mine')
        AND c.relacl IS NULL AND NOT EXISTS (
            SELECT 1 FROM pg_depend WHERE classid='pg_class'::regclass AND objid=c.oid AND deptype='e')
    """, (NAMES,)).fetchone()[0]
    return state


def descriptions(db):
    return {(cl, oid, sub): v for cl, oid, sub, v in db.execute("""
      SELECT classoid::regclass::text,objoid,objsubid,description FROM pg_description
      WHERE classoid IN ('pg_class'::regclass,'pg_namespace'::regclass) AND objoid>=16384
    """)}


def execute(db, text):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            return "00000", inventory(db), descriptions(db)
    except psycopg.Error as e:
        return e.sqlstate, None, None


def members():
    probes = base.probes()
    given = [probes[i]["sql"] for a, b in base.RANGES for i in range(a, b + 1)
             if probes[i]["sql"].startswith("ALTER EXTENSION") and i not in base.EARLY
             and base.family(probes[i]["sql"]) == "catalogObjects"]
    require(len(given) == len(set(given)) == 64, "extension command drift")
    reverse = [q.replace(" ADD ", " DROP ") for q in given if " ADD " in q]
    return list(dict.fromkeys(given + reverse))


def comments():
    probes = base.probes()
    generated = [probes[i]["sql"] for i in [52, *range(2984, 2989), 2996, 2997, 2998, 3000]]
    names = [
        "EXTENSION plpgsql", "EXTENSION witness_1", "EXTENSION missing",
        "TABLE public.witness_1", "TABLE mine.witness_1", "TABLE app.denied_table",
        "TABLE missing.witness_1", "TABLE other_db.public.witness_1", "TABLE missing",
        "COLUMN public.witness_1.witness_1", "COLUMN public.witness_1.payload",
        "COLUMN mine.witness_1.witness_1", "COLUMN public.witness_1.dead", "COLUMN ft.k",
        "VIEW v", "MATERIALIZED VIEW mv", "INDEX idx", "SEQUENCE seq",
        "SCHEMA mine", "SCHEMA missing", "SCHEMA app", "FOREIGN TABLE ft",
    ]
    return list(dict.fromkeys(generated + [f"COMMENT ON {name} IS {v}" for name in names
                                           for v in ("'updated'", "NULL", "''")]))


def success(db, row, before, after, previous, observed, q):
    require(row["commentCatalog"] == "pg_description" and "outputCommentState" not in row
            and row["outputColumns"] == [], (q, row))
    value = row["descriptionChange"]
    if q.startswith("COMMENT ON EXTENSION "):
        require("commentAddress" not in row and row["extensionName"] == q.split()[3]
                and row["outputExtensionState"] == after and row.get("catalogUnchanged", False) == (before == after)
                and next(e["comment"] for e in after["installed"] if e["name"] == row["extensionName"]) == value
                and previous == observed, (q, row))
        return
    addr = row["commentAddress"]
    key = addr["catalog"], addr["oid"], addr["subId"]
    expected = dict(previous)
    if value is None:
        # Even when nothing was previously stored, confirm the physical
        # address of the deletion using a separate nonempty write.
        probe = q.rsplit(" IS ", 1)[0] + " IS 'address probe'"
        code, _, rows = execute(db, probe)
        require(code == "00000" and rows.get(key) == "address probe", (q, key, code))
        expected.pop(key, None)
    else:
        expected[key] = value
    require(before == after and expected == observed and "outputExtensionState" not in row
            and "catalogUnchanged" not in row, (q, addr))


def replay(db, args, path, role, installed, results, controls):
    state, old = inventory(db), descriptions(db)
    schema = dict(tables=[], extensionState=state)
    if installed:
        schema["rawModeVariables"] = []
    texts = comments() + members()
    for i, (q, c, row) in enumerate(paired(args, path, schema, texts)):
        case = role, installed, q, c
        array = installed and role is None and " DOMAIN " in q and " ARRAY" in q
        if installed and role is None and q.startswith("ALTER EXTENSION ") and not array:
            require(row["status"] == "unsupported", (case, row))
            controls.append(case)
            continue
        actual = execute(db, q)
        require(actual == execute(db, c), case)
        code, after, observed = actual
        expected = "unsupported" if args.baseline else ("valid" if code == "00000" else "invalid")
        require(row["status"] == expected, (case, expected, row))
        if expected == "valid":
            success(db, row, state, after, old, observed, q)
        else:
            require(not any(k.startswith("output") for k in row) and "descriptionChange" not in row, case)
            if expected == "invalid" and array:
                require(code == "42809" and row["refutation"] == "object-address"
                        and row["diagnostic"]["code"] == "object_address.array_domain", (case, code, row))
            elif expected == "invalid":
                require(row["refutation"] == "extension-address"
                        and row["diagnostic"]["code"] == "postgresql." + code, (case, code, row))
        if i % 26 == 0:
            for text in (q, c):
                base.checked_report(args.binary, path, text, row)
        results.append([*case, code])
    require(old == descriptions(db) and state == inventory(db), "rollback drift")
    if installed and role is None:
        for edit, text in [
            (dict(schema, unrelated=True), texts[0]),
            (dict(schema, rawModeVariables=[1]), texts[0]),
            (dict(schema, extensionState=dict(state, closedObjects=[])), texts[0]),
            (dict(schema, extensionState=dict(state, installed=state["installed"] * 2)), texts[9]),
            (schema, "COMMENT ON TABLE pg_temp.witness_1 IS NULL"),
            (schema, "COMMENT ON COLUMN witness_1.ctid IS 'new'"),
            (schema, "COMMENT ON DATABASE witness_1 IS NULL"),
            (schema, "COMMENT ON DOMAIN INT IS NULL"),
        ]:
            x, = base.typed(args.binary, path, [text], edit)
            require(x["static"]["status"] == "unsupported", (text, x["static"]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    results, controls = [], []
    with TemporaryDirectory() as tmp, fixture.local(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "extensions.json"
        db.execute(SETUP)
        for installed in (False, True):
            if installed:
                db.execute("CREATE EXTENSION witness_1 SCHEMA witness_1")
            for role in (None, "reader", "delegate"):
                with db.transaction(force_rollback=True):
                    if role == "delegate":
                        db.execute("GRANT reader TO delegate")
                    if role:
                        db.execute(f"SET LOCAL ROLE {role}")
                    replay(db, args, path, role, installed, results, controls)
    counts = dict(sorted(Counter(r[-1] for r in results).items()))
    checksum = base.digest([results, controls])
    require(len(results) == 998 and len(controls) == 100 and counts == {
        "00000": 135, "0A000": 18, "3F000": 36, "42501": 382,
        "42703": 18, "42704": 351, "42809": 38, "42P01": 20,
    } and checksum == "548f04d3ad183a2d3ab529c3a683ce8d6c3b20a8a5864ca0cfbffbdb9bf5369f",
        ("extension address drift", counts, len(controls), checksum))
    print("Extension addresses", len(results), counts, "guards", len(controls), checksum)


if __name__ == "__main__":
    main()
