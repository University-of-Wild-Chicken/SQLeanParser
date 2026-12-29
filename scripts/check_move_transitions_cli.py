#!/usr/bin/env python3
"""Check namespace locations and dependency edits in private PostgreSQL 16.15 catalogs."""
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import digest, typed
from check_extensions_cli import private_binaries
from check_postgresql_grammar_cli import require
from check_schema_moves_cli import COLUMNS
from transition_replay import changed_inputs, execute, local_cluster, replay

INDICES = [
    33, 36, 39, 57, 63, 66, 121, 122, 123, 300, 301, 304, 305, 324, 329, 331, 332, 333, 452, 454, 463,
    466, 497, 500, 881, 884, 1628, 2075, 2078, 2101, 2104, 2121, 2124, 25234, 25236, 25293, 25294,
    25332, 25333, 25334, 25918, 25919, 25920, 25921, 25928, 25929
]

GENERATED = [
    28, 29, 169, 170, 174, 175, 176, 177, 178, 180, 181, 182, 183, 186, 187, 188, 189, 190, 199, 4296,
    4297, 4299, 4300, 4301, 4303, 4304, 4305, 4307, 4314, 4315, 4316, 4317, 4318, 4320, 4321, 4322,
    4323, 4325, 4326, 4330, 4331, 4332, 4333, 4334, 4343
]
ERRORS = {"42704": [881, 884], "42501": [1628]}
PINS = (
    "756a24c364fa7641e2c16879345b560a414e8834e69bbb10a4bfad41beebe947",
    "dcbb97e3fef07a855ca5a1f387c9bb6e7f4c7f67a1b3f30ec4bf5203eeaae644",
    "860deb009ff421db544e8601e60ec424deeeaabd00e3af29b3ad717c928e0735",
    "943aeba6a5d5e293e10ae5ff1d680a7c8e4235709c89489da62a79fba2fddf56",
)


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if row["profile"] == "sqlean-pg16-catalog-schema-moves-v0.1":
        reason = dict(code="schema_move.catalog",
                      message="Supply the closed object addresses, namespace columns, permissions and dependencies for this move")
    else:
        reason = dict(code="alter_object.state",
                      message="An object address, namespace and dependency inventory is required")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def generated(i, row):
    """Retain the historical checks of registration inputs separately from the new outcomes."""
    require(i in GENERATED, i)
    error = i in {180, 181, 186, 4320, 4321, 4330}
    move = row["moveTransition"]
    require(row["externalConditions"] and row["status"] == ("invalid" if error else "valid") and
            move["sqlstate"] == ("42704" if error else None) and
            row.get("diagnostic", {}).get("code") == ("postgresql.42704" if error else None) and
            (move["before"] == move["after"]) == (error or 4314 <= i <= 4316 or i >= 4330), (i, row))
    return previous(row)


def protected(q, row):
    """Check the system catalog refusal before comparing earlier ALTER results."""
    require(q == "ALTER TABLE pg_description SET SCHEMA public;" and
            row["externalConditions"] and row["status"] == "invalid" and
            row["diagnostic"]["code"] == "postgresql.42501" and
            row["moveTransition"] == dict(protectedCatalog=True, sqlstate="42501"), (q, row))
    return previous(row)


@contextmanager
def private(bins):
    # Install one relocatable function per extension in a private SHAREDIR.
    # The original distribution and any existing databases remain untouched.
    with TemporaryDirectory() as root:
        work = Path(root)
        binaries, _ = private_binaries(bins, work)
        folder = work / "usr/share/postgresql/16/extension"
        for name in ("test_ext_req_schema1", "test_ext_req_schema2", "test_ext5", "witness_1"):
            for suffix, text in (
                (".control", "default_version='1'\nrelocatable=true\n"),
                ("--1.sql", "CREATE FUNCTION relocation_member() RETURNS int LANGUAGE sql AS 'SELECT 1';\n"),
            ):
                p = folder / (name + suffix)
                if p.is_symlink():
                    p.unlink()
                with p.open("x") as f:
                    f.write(text)
        with local_cluster(binaries) as db:
            require(db.execute("SHOW allow_system_table_mods").fetchone() == ("off",), "system catalog writes")
            yield db


NAMED = {
    "collation": ("pg_collation", "collname", 'CREATE COLLATION {} FROM "C"'),
    "conversion": ("pg_conversion", "conname", "CREATE CONVERSION {} FOR 'LATIN1' TO 'UTF8' FROM iso8859_1_to_utf8"),
    "tsParser": ("pg_ts_parser", "prsname", "CREATE TEXT SEARCH PARSER {} (START=prsd_start, GETTOKEN=prsd_nexttoken,"
                 "END=prsd_end, LEXTYPES=prsd_lextype)"),
    "tsTemplate": ("pg_ts_template", "tmplname", "CREATE TEXT SEARCH TEMPLATE {} (LEXIZE=dsimple_lexize)"),
    "tsDictionary": ("pg_ts_dict", "dictname", "CREATE TEXT SEARCH DICTIONARY {} (TEMPLATE=pg_catalog.simple)"),
    "tsConfig": ("pg_ts_config", "cfgname", "CREATE TEXT SEARCH CONFIGURATION {} (COPY=pg_catalog.simple)"),
}


def parts(ast):
    if "alterObject" in ast:
        cmd = ast["alterObject"]["command"]
        (kind, obj), = cmd["target"].items()
        if kind == "relation":
            return "protected", {}, [], None, None
        routine = obj["identity"]
        return ("routine", dict(kind=obj["kind"], args=routine["arguments"] or []),
                [routine["schema"] or "public", routine["name"]],
                cmd["action"].get("setSchema", {}).get("destination"), cmd["action"].get("extensionDependency"))
    cmd = ast["schemaMove"]["cmd"]
    target = cmd["target"]
    if "typePath" in target:
        k, obj = "type", target["typePath"]
        names = obj["path"]
    else:
        (k, obj), = target["catalog"]["target"].items()
        if k in ("operator", "operatorGroup"):
            ref = obj.get("id", obj)["ref"]
            names = [ref["schema"] or "public", ref["name"]]
        else:
            names = obj["path"]
        if k == "routine":
            obj = dict(kind=obj["kind"], args=[arg["type"] for arg in obj["direct"]])
    return k, obj, (["public"] + names)[-2:], cmd["destination"], None


def identity(db, cat, col, name, local=16384):
    # Only one application object with the indicated name in each test.
    (oid,), = db.execute(f"SELECT oid FROM {cat} WHERE {col}=%s AND oid>=16384", (name,)).fetchall()
    return cat, oid, local


def create_routine(db, obj, target):
    types = []
    for arg in obj["args"]:
        if isinstance(arg["name"], dict):
            name = arg["name"]["named"]
            if name["schema"] in (None, "pg_catalog"):
                require(name["identifier"] in ("int4", "text"), name)
                types.append("pg_catalog." + name["identifier"])
                continue
            full = name["schema"] + "." + name["identifier"]
            if full not in types:
                db.execute(f"CREATE TYPE {full} AS (value int)")
            types.append(full)
        else:
            types.append(arg["name"])
    args = ",".join(types)
    if obj["kind"] == "aggregate":
        step = "int4pl" if types else "int4inc"
        db.execute(f"CREATE AGGREGATE {target}({args or '*'}) (sfunc={step}, stype=int, initcond='0')")
    elif obj["kind"] == "procedure":
        db.execute(f"CREATE PROCEDURE {target}({args}) LANGUAGE sql AS 'SELECT 1'")
    else:
        db.execute(f"CREATE FUNCTION {target}({args}) RETURNS int LANGUAGE sql AS 'SELECT 1'")


def create_type(db, obj, target, name):
    if obj["domain"]:
        db.execute(f"CREATE DOMAIN {target} AS int CONSTRAINT positive CHECK (VALUE>0)")
        satellite = identity(db, "pg_constraint", "conname", "positive", 16387)
    else:
        db.execute(f"CREATE TYPE {target} AS (value int)")
        satellite = identity(db, "pg_class", "relname", name, 16387)
    return [identity(db, "pg_type", "typname", name, 16385),
            identity(db, "pg_type", "typname", "_" + name, 16386), satellite]


def create_operator(db, obj, sc, name):
    left = obj["id"]["left"]["name"]["named"]
    if left["schema"]:
        full = left["schema"] + "." + left["identifier"]
        db.execute(f"CREATE TYPE {full} AS (value int); CREATE FUNCTION cmp({full},{full}) "
                   "RETURNS bool LANGUAGE sql AS 'SELECT false'")
        fn = "cmp"
    else:
        full, fn = "int4", "int4pl"
    db.execute(f"CREATE OPERATOR {sc}.{name} (LEFTARG={full},RIGHTARG={full},FUNCTION={fn})")


def install(db, kind, obj, names):
    # Every identifier here belongs to the reviewed source and AST digests.
    sc, name = names
    target = f'"{sc}"."{name}"'
    if kind == "named":
        if obj["kind"] == "statistics":
            return []
        if obj["kind"] == "extension":
            db.execute(f"CREATE EXTENSION {name} SCHEMA public")
            ext = identity(db, "pg_extension", "extname", name)
            fn = identity(db, "pg_proc", "proname", "relocation_member", 16385)
            require(db.execute("SELECT count(*) FROM pg_depend WHERE refclassid='pg_extension'::regclass "
                               "AND refobjid=%s AND deptype='e' AND classid='pg_proc'::regclass "
                               "AND objid=%s", (ext[1], fn[1])).fetchone() == (1,), (ext, fn))
            return [ext, fn]
        cat, col, ddl = NAMED[obj["kind"]]
        db.execute(ddl.format(target))
    elif kind == "type":
        return create_type(db, obj, target, name)
    elif kind == "routine":
        create_routine(db, obj, target)
        cat, col = "pg_proc", "proname"
    elif kind == "operator":
        create_operator(db, obj, sc, name)
        cat, col = "pg_operator", "oprname"
    else:
        require(kind == "operatorGroup", kind)
        if not db.execute("SELECT oid FROM pg_am WHERE amname=%s", (obj["method"],)).fetchall():
            return []
        method = obj["method"]
        require(method in ("hash", "btree"), obj)
        if obj["isClass"]:
            op = "=" if method == "hash" else "<"
            db.execute(f"CREATE OPERATOR CLASS {target} FOR TYPE integer USING {method} AS OPERATOR 1 {op}")
            cat, col = "pg_opclass", "opcname"
        else:
            db.execute(f"CREATE OPERATOR FAMILY {target} USING {method}")
            cat, col = "pg_opfamily", "opfname"
    return [identity(db, cat, col, name)]


def snapshot(db, addresses, scopes, ext):
    if ext:
        (cat, oid, local), = addresses
        links = db.execute("SELECT extname FROM pg_depend d JOIN pg_extension e ON e.oid=d.refobjid "
                           "WHERE classid=%s::regclass AND objid=%s AND objsubid=0 AND deptype='x' "
                           "AND refclassid='pg_extension'::regclass", (cat, oid))
        return [dict(catalog=cat, oid=local, extensionName=name) for name, in links]
    locations, dependencies = [], []
    for cat, oid, local in addresses:
        addr = dict(catalog=cat, oid=local, subId=0)
        (ns,), = db.execute(f"SELECT {COLUMNS[cat]} FROM {cat} WHERE oid=%s", (oid,)).fetchall()
        locations.append(dict(address=addr, schemaOid=scopes[ns]))
        for dest, in db.execute("SELECT refobjid FROM pg_depend WHERE classid=%s::regclass AND objid=%s "
                                "AND objsubid=0 AND deptype='n' AND refclassid='pg_namespace'::regclass", (cat, oid)):
            dependencies.append(dict(address=addr, schemaOid=scopes[dest]))
    return dict(locations=locations, dependencies=dependencies)


def observe(db, ast, query):
    with db.transaction(force_rollback=True):
        fresh = execute(db, query)
    kind, obj, names, dst, ext = parts(ast)
    if kind == "protected":
        require(fresh == "42501", query)
        return dict(fresh=fresh, state=fresh, protectedCatalog=True)
    with db.transaction(force_rollback=True):
        scopes = {2200: 2200}
        for n in dict.fromkeys([names[0], dst]):
            if n and n != "public":
                db.execute(f'CREATE SCHEMA "{n}"')
                oid, = db.execute("SELECT oid FROM pg_namespace WHERE nspname=%s", (n,)).fetchone()
                scopes[oid] = 16390 if n == names[0] else 16391
        addresses = install(db, kind, obj, names)
        if ext:
            db.execute(f"CREATE EXTENSION {ext['extensionName']} SCHEMA public")
            if ext["remove"]:
                db.execute(query.replace(" NO DEPENDS ", " DEPENDS "))
        before = snapshot(db, addresses, scopes, ext)
        state = execute(db, query)
        after = snapshot(db, addresses, scopes, ext)
        return dict(fresh=fresh, state=state, before=before, after=after)


def inspect(row, native):
    move = row["moveTransition"]
    require((move["sqlstate"] or "00000") == native["state"], (move, native))
    if native.get("protectedCatalog"):
        require(move.get("protectedCatalog"), move)
        return
    for key in ("before", "after"):
        require(move[key] == native[key], (key, move, native))
    if isinstance(native["before"], dict):
        address = native["before"]["locations"][0]["address"] if native["state"] == "00000" else None
        require(move["address"] == address, (address, move))


CASES = [
    ("ALTER PROCEDURE source.foo(int4, int4) SET SCHEMA dst", "00000"),
    ("ALTER ROUTINE source.foo(text) SET SCHEMA dst", "00000"),
    ("ALTER AGGREGATE source.foo(pg_catalog.int4) SET SCHEMA dst", "00000"),
    ("ALTER TYPE source.pair SET SCHEMA source", "00000"),
    ("ALTER OPERATOR FAMILY item USING btree SET SCHEMA dst", "00000"),
    ("ALTER OPERATOR CLASS item USING btree SET SCHEMA dst", "00000"),
    ("ALTER OPERATOR CLASS item USING unknown SET SCHEMA dst", "42704"),
    ("ALTER EXTENSION test_ext5 SET SCHEMA public", "00000"),
    ("ALTER FUNCTION source.foo() DEPENDS ON EXTENSION test_ext5", "00000"),
    ("ALTER FUNCTION source.foo() NO DEPENDS ON EXTENSION test_ext5", "00000"),
    ("ALTER TABLE pg_catalog.pg_description SET SCHEMA absent", "42501"),
]


def controls(args, db, path):
    docs = typed(args.binary, path, [q for q, _ in CASES], dict(tables=[]))
    entries = [(q, doc["canonical"], doc["ast"]) for (q, _), doc in zip(CASES, docs, strict=True)]
    require(digest(entries) == "02b9551a4f9df33baf4e4b1cd8dfdf1684f88f5ba4061e89d0baff184b073416",
            "unreviewed namespace controls")
    rows = [doc["static"] for doc in docs]
    require(digest(rows if args.baseline else [previous(r) for r in rows]) ==
            "32a13be05d8942204d77589e9e19197c2b736eb58d9fbc020d3dd9513b88424b", "prior control drift")
    printed = typed(args.binary, path, [f for _, f, _ in entries], dict(tables=[]))
    require(all((a["ast"], a["static"]) == (b["ast"], b["static"])
                for a, b in zip(docs, printed, strict=True)), "control spellings")
    native = []
    for (q, state), (_, form, ast), row in zip(CASES, entries, rows, strict=True):
        obs = observe(db, ast, q)
        require(obs == observe(db, ast, form) and obs["state"] == state, (q, obs))
        if not args.baseline:
            require(row["externalConditions"] and row["status"] == ("valid" if state == "00000" else "invalid")
                    and row.get("diagnostic", {}).get("code") ==
                    (None if state == "00000" else "postgresql." + state), (q, row))
            inspect(row, obs)
        native.append(obs)
    require(digest(native) == "c5487c64b67fb76ae5e500f378dd2d649325a41a68cbc1edf9d28b3b8758f4ad",
            "native namespace controls")
    q = "ALTER TYPE source.pair SET SCHEMA dst"
    with db.transaction(force_rollback=True):
        require(execute(db, q) == "3F000", q)
        db.execute("CREATE SCHEMA source; CREATE SCHEMA dst; CREATE TYPE source.pair AS (x int); "
                   "CREATE TYPE dst.pair AS ENUM ('occupied')")
        require(execute(db, q) == "42710", "destination collision")
        db.execute("DROP TYPE dst.pair")
        require(execute(db, q) == "00000", "available namespace")
    for env in [dict(tables=[], extra=True), dict(tables=[dict(name="t", columns=[dict(name="x", type="int")])])]:
        doc, = typed(args.binary, path, [q], env)
        require(doc["static"]["status"] == "unsupported" and "moveTransition" not in doc["static"], doc)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls, cluster=private)
