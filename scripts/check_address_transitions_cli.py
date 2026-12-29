#!/usr/bin/env python3
"""Replay object address, membership and security label changes on private PostgreSQL 16.15 catalogs."""
from contextlib import contextmanager
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_extensions_cli import private_binaries
from check_security_label_cli import build_provider
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_domain_production_pairs_cli import typed
from transition_replay import changed_inputs, direct, execute, replay
from check_operator_transitions_cli import create_aggregate, create_operator, type_name

INDICES = [
    112, 113, 116, 117, 118, 124, 125, 126, 128, 130, 132, 134, 136, 138, 139, 140, 141, 143, 145, 147, 149,
    2540, 2541, 2542, 2543, 2544, 2545, 2546, 2569, 2570, 2572, 2573, 2574, 2575, 2580, 2581, 2582, 2586,
    2587, 2591, 2592, 2593, 2594, 2606, 2607, 2609, 2610, 2611, 2612, 2627, 2628, 2629, 2630, 2631, 2632,
    2638, 2643, 2644, 2645, 2646, 2647, 15247, 15248, 15251, 15272, 15273, 15274, 15275, 15276, 15277,
    15278, 15279, 15280, 15281, 15282, 15283, 15284, 15285, 15286, 15287, 15288, 15289, 15290, 15291, 25272,
    25273, 25274, 25275, 25276, 25277, 25278, 25279, 25280, 25281, 25282, 25283, 25284, 25285, 25286, 25287,
    26040, 26041, 26042, 26043
]

GENERATED = [
    153, 276, 280, 2172, 2173, 2178, 2180, 2199, 2948, 2949, 2950, 2954, 2989, 2990, 2991, 2995, 3002, 3017,
    3018, 3026, 3051, 3084, 3085, 3105
]
ERRORS = {'22023': [15251],
 '42601': [2610],
 '42602': [15273, 15274, 15276, 15277, 15278, 15279, 15282, 15286, 15290],
 '42704': [2628, 2629, 2630, 2631]}
PINS = (
    "47b2bf0dca646972c055947758a748892ed7a76538baefe08dcba05a867a12dc",
    "f1cdf00b458d0cd862e28e0c9a2ff3a23aa4ca9529d598db925c311538c69017",
    "fc9a242b6f23e91199631a77513e24cca5754279290c6a7d279f8de0e386dc4d",
    "887fcacdec75fa11872cfaa924c9f8fd990a0ac01df645d5f95b617a271c2cd2",
)


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    reason = (dict(code="security_label.catalog", message="Supply the loaded providers and object addresses")
              if row["profile"] == "sqlean-pg16-security-label-v0.1" else
              dict(code="object_address.catalog",
                   message="Supply closed object names, OIDs, ownership and current catalog entries"))
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


@contextmanager
def private(bins):
    import psycopg
    from psycopg import sql
    with TemporaryDirectory() as root:
        work = Path(root)
        binaries, _ = private_binaries(bins, work)
        lib = build_provider(bins, work)
        ext = work / "usr/share/postgresql/16/extension"
        # Only these extension identities are needed. Install empty shells in the
        # disposable share directory. Never follow links into the distribution.
        for name in ("test_pg_dump", "hstore_plperl", "witness_1"):
            for suffix, text in ((".control", "default_version='1'\nrelocatable=true\n"), ("--1.sql", "\n")):
                file = ext / (name + suffix)
                if file.is_symlink():
                    file.unlink()
                with file.open("x") as f:
                    f.write(text)
        with local_cluster(binaries) as fresh, psycopg.connect(
                fresh.info.dsn, autocommit=True, prepare_threshold=None) as db:
            db.execute("SET statement_timeout='8s'")
            db.execute(sql.SQL("LOAD {}").format(sql.Literal(str(lib))))
            yield fresh, db


NAMED = {
    "accessMethod": ("pg_am", "amname", "CREATE ACCESS METHOD {} TYPE INDEX HANDLER bthandler"),
    "collation": ("pg_collation", "collname", 'CREATE COLLATION {} FROM "C"'),
    "conversion": ("pg_conversion", "conname",
                   "CREATE CONVERSION {} FOR 'UTF8' TO 'LATIN1' FROM pg_catalog.utf8_to_iso8859_1"),
    "eventTrigger": ("pg_event_trigger", "evtname",
                     "CREATE FUNCTION noop_event() RETURNS event_trigger LANGUAGE plpgsql AS "
                     "'BEGIN END'; CREATE EVENT TRIGGER {} ON ddl_command_start "
                     "WHEN TAG IN ('CREATE VIEW') EXECUTE FUNCTION noop_event()"),
    "fdw": ("pg_foreign_data_wrapper", "fdwname", "CREATE FOREIGN DATA WRAPPER {}"),
    "server": ("pg_foreign_server", "srvname", "CREATE FOREIGN DATA WRAPPER transition_wrapper; "
               "CREATE SERVER {} FOREIGN DATA WRAPPER transition_wrapper"),
    "tsConfig": ("pg_ts_config", "cfgname", "CREATE TEXT SEARCH CONFIGURATION {} (COPY=pg_catalog.english)"),
    "publication": ("pg_publication", "pubname", "CREATE PUBLICATION {}"),
    "subscription": ("pg_subscription", "subname",
                     "CREATE SUBSCRIPTION {} CONNECTION 'dbname=not_used' PUBLICATION pub "
                     "WITH (connect=false,slot_name=NONE)"),
    "role": ("pg_authid", "rolname", "CREATE ROLE {}"),
    "schema": ("pg_namespace", "nspname", "CREATE SCHEMA {}"),
}


def create_routine(db, t):
    if "identity" in t:
        name, ts = t["identity"]["name"], t["identity"]["arguments"]
    else:
        name, ts = t["path"][-1], [a["type"] for a in t["direct"]]
    args = [type_name(item) for item in ts]
    if t["kind"] == "aggregate":
        create_aggregate(db, name, args)
    else:
        arglist = ",".join("variadic anyarray" if a == "anyarray" else a for a in args)
        db.execute(f"CREATE FUNCTION public.{name}({arglist}) RETURNS int LANGUAGE sql AS 'SELECT 1'")
    return name


def install(db, target):
    # All interpolated names and type spellings belong to the pinned ASTs.
    (kind, t), = target.items()
    if kind == "named":
        if t["kind"] == "statistics":
            return None
        cat, col, setup = NAMED[t["kind"]]
        name = t["path"][-1]
        db.execute(setup.format(name))
    elif kind == "largeObject":
        oid, = db.execute("SELECT lo_create(%s::oid)", (int(t["oid"]),)).fetchone()
        return "pg_largeobject", oid, oid
    elif kind == "typeName":
        cat, col, name = "pg_type", "typname", type_name(t["type"])
        db.execute(f"CREATE DOMAIN {name} AS int" if t["domain"] else f"CREATE TYPE {name} AS ENUM ('a')")
    elif kind == "routine":
        cat, col, name = "pg_proc", "proname", create_routine(db, t)
    elif kind == "constraint":
        cat, col, name = "pg_constraint", "conname", t["name"]
        db.execute(f"CREATE DOMAIN {t['parent'][0]} AS int CONSTRAINT {name} CHECK (VALUE>0)")
    elif kind == "operatorGroup":
        name = t["ref"]["name"]
        if t["isClass"]:
            cat, col = "pg_opclass", "opcname"
            db.execute(f"CREATE OPERATOR CLASS {name} FOR TYPE int USING btree AS OPERATOR 1 < (int,int)")
        else:
            cat, col = "pg_opfamily", "opfname"
            db.execute(f"CREATE OPERATOR FAMILY {name} USING btree")
    elif kind == "operator":
        op = t["id"]
        if op["right"] is None:
            return None
        cat, col, name = "pg_operator", "oprname", op["ref"]["name"]
        create_operator(db, name, type_name(op["left"]), type_name(op["right"]))
    elif kind == "cast":
        name = type_name(t["target"])
        db.execute(f"CREATE TYPE {name} AS ENUM ('a'); CREATE CAST (text AS {name}) WITH INOUT")
        cat, col = "pg_cast", "casttarget"
        name, = db.execute("SELECT %s::regtype::oid", (name,)).fetchone()
    else:
        require(kind == "transform", kind)
        # Bind real transform and language OIDs. No Perl interpreter or
        # transform function is executed by these object-address commands.
        db.execute("CREATE EXTENSION hstore; CREATE LANGUAGE plperl HANDLER plpgsql_call_handler; "
                   "CREATE TRANSFORM FOR hstore LANGUAGE plperl "
                   "(FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal))")
        cat, col = "pg_transform", "trftype"
        name, = db.execute("SELECT 'hstore'::regtype::oid").fetchone()
    (oid,), = db.execute(f"SELECT oid FROM {cat} WHERE {col}=%s AND oid>=16384", (name,)).fetchall()
    return cat, oid, 16385 if kind in ("constraint", "cast", "transform") else 16384


def snapshot(db, identity, action, extension):
    if identity is None:
        return dict(descriptions=[], membership=[])
    cat, oid, local = identity
    addr = dict(catalog=cat, oid=local, subId=0)
    key = (cat, oid)
    where = " WHERE classoid=%s::regclass AND objoid=%s"
    shared = cat in ("pg_authid", "pg_subscription")
    if action == "label":
        table = "pg_shseclabel" if shared else "pg_seclabel"
        return [dict(address=addr, provider=p, label=v)
                for p, v in db.execute(f"SELECT provider,label FROM {table}" + where, key)]
    if action == "comment":
        # PG16 stores subscription descriptions per database and labels cluster-wide.
        table = "pg_shdescription" if cat == "pg_authid" else "pg_description"
        values = db.execute(f"SELECT description FROM {table}" + where, key)
        return dict(descriptions=[dict(address=addr, value=v) for v, in values], membership=[])
    membership = db.execute("""
        SELECT extname FROM pg_depend d JOIN pg_extension e ON refobjid=e.oid
        WHERE d.classid=%s::regclass AND d.objid=%s AND d.objsubid=0 AND d.deptype='e'
        AND d.refclassid='pg_extension'::regclass
    """, key).fetchall()
    require(membership in ([], [(extension,)]), membership)
    require(not db.execute("SELECT 1 FROM pg_init_privs WHERE classoid=%s::regclass AND objoid=%s", key).fetchall(),
            (identity, "unexpected initial privileges"))
    return dict(descriptions=[], membership=[dict(address=addr, acl=[], initialAcl=[],
                                                  extension=16384 if membership else None)])


def observe(cluster, ast, query):
    fresh, db = cluster
    with fresh.transaction(force_rollback=True):
        initial = execute(fresh, query)
    if "securityLabel" in ast:
        action, cmd = "label", ast["securityLabel"]["cmd"]
    else:
        (action, cmd), = ast["catalogObject"]["cmd"].items()
    ext = cmd.get("name")
    with db.transaction(force_rollback=True):
        if ext:
            db.execute(f"CREATE EXTENSION {ext}")
        identity = install(db, cmd["target"])
        if action == "comment" and identity:
            db.execute(re.sub(r"(?is)\s+IS\s+('(?:[^']|'')*'|NULL)\s*;?\s*$", " IS 'prior'", query))
        if ext and not cmd["add"]:
            db.execute(re.sub(r"(?i)\bDROP\b", "ADD", query, count=1))
        before = snapshot(db, identity, action, ext)
        state = execute(db, query)
        after = snapshot(db, identity, action, ext)
        address = None if state != "00000" else dict(catalog=identity[0], oid=identity[2], subId=0)
        return dict(fresh=initial, state=state, address=address, before=before, after=after)


def inspect(row, native):
    c = row["addressTransition"]
    require((c["sqlstate"] or "00000") == native["state"], (c, native))
    for k in ("before", "after", "address"):
        require(c[k] == native[k], (k, c[k], native[k]))


def controls(args, cluster, path):
    _, db = cluster
    q = "ALTER EXTENSION witness_1 ADD FUNCTION example_fn(int)"
    with db.transaction(force_rollback=True):
        db.execute("CREATE EXTENSION witness_1")
        require(execute(db, q) == "42883", q)
        db.execute("CREATE FUNCTION example_fn(int) RETURNS int LANGUAGE sql AS 'SELECT 0'")
        require(execute(db, q) == "00000" and execute(db, q) == "55000", q)
    for text in (q, "SECURITY LABEL ON ROLE app_user IS 'classified'"):
        doc, = typed(args.binary, path, [text], dict(tables=[], other=True))
        require("addressTransition" not in doc["static"], doc)

    if args.baseline:
        return
    # Reuse the reported inventory as explicit input. A subscription has
    # database-local comments and cluster-wide labels in PostgreSQL 16.
    query = "COMMENT ON SUBSCRIPTION demo IS 'updated'"
    compact, = typed(args.binary, path, [query], dict(tables=[]))
    t = compact["static"]["addressTransition"]
    live = observe(cluster, compact["ast"], query)
    inspect(compact["static"], live)
    state = dict(inventory=t["inventory"], closedNames=[["pg_subscription", "demo"]],
                 casts=[], transforms=[], loCompatPrivileges=False, **t["before"])
    explicit, = typed(args.binary, path, [query], dict(tables=[], catalogObjects=state))
    result = explicit["static"]
    require(result["status"] == "valid" and result["commentCatalog"] == "pg_description"
            and result["commentAddress"] == live["address"] and "addressTransition" not in result
            and result["outputDescriptions"] == live["after"]["descriptions"], result)
    direct(args.binary, path, [(0, query, explicit["canonical"])], [result])


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls, cluster=private)
