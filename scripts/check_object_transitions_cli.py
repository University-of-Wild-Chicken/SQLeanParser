#!/usr/bin/env python3
"""Compare conditional object transitions to PostgreSQL, retaining addresses across each change."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_rename_cli import OBJECT_QUERIES
from check_select_dependencies_cli import EMPTY, corpus

RENAMES = [
    763, 328, 2127, 755, 38, 295, 296, 28, 29, 303, 297, 35, 30, 58, 59,
    65, 60, 151, 152, 804, 805, 422, 426, 423, 470, 471, 457, 458, 499, 472,
    465, 459, 876, 877, 883, 878, 2096, 2097, 2103, 2098, 2070, 2071, 2077, 2072, 2122,
    2123, 2119, 2120, 2166, 2167, 2176, 2175, 53, 52, 54, 25232, 25233, 747, 748, 749,
    750, 25264, 25967, 25263, 2131, 25270, 25271, 174, 177, 863, 864, 765, 619, 620, 624,
    758, 759, 873, 902, 903, 927, 901, 923,
]
OWNERS = [
    762, 327, 325, 40, 41, 42, 43, 44, 45, 47, 46, 49, 37, 298, 299,
    31, 32, 302, 34, 61, 62, 64, 421, 424, 425, 427, 428, 450, 451, 453,
    468, 494, 455, 460, 495, 496, 461, 462, 469, 456, 498, 464, 879, 880, 882,
    2099, 2100, 2102, 2073, 2074, 2076, 56, 55, 314, 317, 760, 761, 25269, 171, 172,
    849, 848, 847, 852, 857, 859, 867, 173, 855, 429, 322, 330, 766, 764, 25342,
    553, 554, 555, 618, 885, 898, 899,
]
TREES = "9f99e17079fa20a36848efacdb16628c529d3bd70ff4ddcdfd94a96398e0f25c"
PAIRS = "8873421189d1ad8433c55fa8ea2e841b75b36fe7cdeccb094b86ffd934342e8d"
PRIOR = "8d42316c6eba237861facce59c46ef916e7b17c8b8c2b67b5313fb616fbe8f21"
INDICES = RENAMES + OWNERS
MISSING = {"rename.catalog": "Supply the object, role, relation and member catalog",
           "object_owner.catalog": "Supply owner, role privileges, namespace and ACL metadata"}

# A missing pg_statistic_ext entry in this profile has no corresponding
# ordinary table. The control trials supply the missing table and statistics.
NAMED = {
    "statistics": ("pg_statistic_ext", "CREATE STATISTICS {0} ON x,y FROM stx_source"),
    "language": ("pg_language", "CREATE TRUSTED LANGUAGE {0} HANDLER plpgsql_call_handler"),
    "collation": ("pg_collation", 'CREATE COLLATION {0} FROM "C"'),
    "conversion": ("pg_conversion", "CREATE CONVERSION {0} FOR 'LATIN1' TO 'UTF8' FROM iso8859_1_to_utf8"),
    "tsDictionary": ("pg_ts_dict", "CREATE TEXT SEARCH DICTIONARY {0} (TEMPLATE=simple)"),
    "tsConfig": ("pg_ts_config", "CREATE TEXT SEARCH CONFIGURATION {0} (COPY=pg_catalog.simple)"),
    "tsTemplate": ("pg_ts_template", "CREATE TEXT SEARCH TEMPLATE {0} (LEXIZE=dsimple_lexize)"),
    "tsParser": ("pg_ts_parser", "CREATE TEXT SEARCH PARSER {0} (START=prsd_start, GETTOKEN=prsd_nexttoken, "
                 "END=prsd_end, LEXTYPES=prsd_lextype, HEADLINE=prsd_headline)"),
    "schema": ("pg_namespace", "CREATE SCHEMA {0}"),
    "eventTrigger": ("pg_event_trigger", "CREATE EVENT TRIGGER {0} ON ddl_command_end EXECUTE FUNCTION idle_hook()"),
    "fdw": ("pg_foreign_data_wrapper", "CREATE FOREIGN DATA WRAPPER {0}"),
    "server": ("pg_foreign_server", "CREATE SERVER {0} FOREIGN DATA WRAPPER transition_wrapper"),
    "publication": ("pg_publication", "CREATE PUBLICATION {0}"),
    "subscription": ("pg_subscription", "CREATE SUBSCRIPTION {0} CONNECTION 'dbname=postgres' PUBLICATION inert "
                     "WITH (connect=false,slot_name=NONE)"),
}
TYPE = {"text": "text", "int": "int4"}
READ = {q.split("FROM ")[-1].split()[0]: q.rsplit(" WHERE ", 1)[0] for q in OBJECT_QUERIES}


def previous(row):
    field = row["staticContract"]["kind"]
    key = "rename.catalog" if field == "rename-prerequisites" else "object_owner.catalog"
    return dict(assurance="declarative", diagnostic=dict(code=key, message=MISSING[key]),
                evidence="none", profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def target(tree):
    if "objectRename" in tree:
        t = tree["objectRename"]["cmd"]["rename"]["target"]
        return t["catalog"]["target"] if "catalog" in t else t
    return tree["objectOwner"]["cmd"]["target"]


def role(db, tree):
    r = tree.get("objectOwner", {}).get("cmd", {}).get("recipient")
    if isinstance(r, dict):
        n = r["named"]["name"]
        if n != "pg_signal_backend":
            db.execute(sql.SQL("CREATE ROLE {} NOLOGIN").format(sql.Identifier(n)))
        require(db.execute("SELECT NOT rolsuper AND NOT rolcanlogin FROM pg_roles WHERE rolname=%s",
                           (n,)).fetchone() == (True,), n)


def typename(arg):
    n = arg.get("type", arg)["name"]
    return TYPE[n] if isinstance(n, str) else n["named"]["identifier"]


def install(db, t, statistics=False):
    # SQL fragments below are limited to the pinned ASTs and reviewed type signatures.
    if "attached" in t:
        return None
    if "named" in t:
        kind, name = t["named"]["kind"], t["named"]["path"][0]
        catalog, setup = NAMED[kind]
        if kind == "statistics":
            if not statistics:
                require(db.execute("SELECT count(*) FROM pg_statistic_ext").fetchone() == (0,), name)
                return None
            db.execute("CREATE TABLE stx_source(x int, y int)")
        elif kind == "server":
            db.execute("CREATE FOREIGN DATA WRAPPER transition_wrapper")
        elif kind == "eventTrigger":
            db.execute("CREATE FUNCTION idle_hook() RETURNS event_trigger LANGUAGE plpgsql AS $$BEGIN END$$")
        db.execute(sql.SQL(setup).format(sql.Identifier(name)))
        if kind == "eventTrigger":
            db.execute(sql.SQL("ALTER EVENT TRIGGER {} DISABLE").format(sql.Identifier(name)))
        return catalog, name
    if "operatorGroup" in t:
        g = t["operatorGroup"]
        name = g["name"]["name"]
        if g["isClass"]:
            db.execute("CREATE OPERATOR FAMILY transition_family USING hash")
            db.execute(sql.SQL("CREATE OPERATOR CLASS {} FOR TYPE integer USING hash FAMILY transition_family "
                               "AS OPERATOR 1 = (integer,integer)").format(sql.Identifier(name)))
            return "pg_opclass", name
        db.execute(sql.SQL("CREATE OPERATOR FAMILY {} USING hash").format(sql.Identifier(name)))
        return "pg_opfamily", name
    if "routine" in t or "aggregate" in t:
        if "aggregate" in t:
            a = t["aggregate"]["identity"]
            name, sig, kind = a["ref"]["name"], a["direct"], "aggregate"
        else:
            a = t["routine"].get("identity", t["routine"])
            name, sig, kind = a.get("name") or a["names"][0], a["arguments"] or [], t["routine"]["kind"]
        args = tuple(typename(x) for x in sig)
        if kind == "procedure":
            require(args == (), args)
            db.execute(sql.SQL("CREATE PROCEDURE {}() LANGUAGE SQL AS 'SELECT 0'").format(sql.Identifier(name)))
        elif kind == "aggregate":
            setup = {
                ("int2",): "CREATE AGGREGATE {}(int2) (sfunc=int2pl,stype=int2)",
                ("int4",): "CREATE AGGREGATE {}(int4) (sfunc=int4pl,stype=int4)",
                ("float8",): "CREATE AGGREGATE {}(float8 ORDER BY anyelement) (stype=internal, "
                             "sfunc=ordered_set_transition,finalfunc=percentile_disc_final,"
                             "finalfunc_extra=true,finalfunc_modify=read_write)",
                ("any",): 'CREATE AGGREGATE {}(VARIADIC "any" ORDER BY VARIADIC "any") (stype=internal, '
                          'sfunc=ordered_set_transition_multi,finalfunc=rank_final,finalfunc_extra=true,hypothetical)',
            }[args]
            db.execute(sql.SQL(setup).format(sql.Identifier(name)))
        else:
            db.execute(sql.SQL("CREATE FUNCTION {}({}) RETURNS int LANGUAGE SQL AS 'SELECT 0'").format(
                sql.Identifier(name), sql.SQL(",").join(sql.Identifier(x) for x in args)))
        return "pg_proc", name
    if "operator" in t:
        name = t["operator"]["identity"]["ref"]["name"]
        require(name in ("@+@", "@-@"), name)
        db.execute(sql.SQL("CREATE OPERATOR {} (LEFTARG=int,RIGHTARG=int,FUNCTION=int4pl)").format(sql.SQL(name)))
        return "pg_operator", name
    if "largeObject" in t:
        oid = t["largeObject"]["oid"]
        require(db.execute("SELECT lo_create(%s)", (oid,)).fetchone() == (oid,), oid)
        return "pg_largeobject_metadata", str(oid)
    if "typeName" in t:
        name = t["typeName"]["path"][0]
        db.execute(sql.SQL("CREATE DOMAIN {} AS int").format(sql.Identifier(name)))
        return "pg_type", name
    x = t["typeMember"]
    name, old = x["type"][0], x["old"]
    setup = ("CREATE DOMAIN {} AS integer CONSTRAINT {} CHECK (VALUE>0)" if x["domain"]
             else "CREATE TYPE {} AS ({} integer)")
    db.execute(sql.SQL(setup).format(sql.Identifier(name), sql.Identifier(old)))
    return "pg_type", name


def read(db, key, t, address=None):
    if key is None:
        return None, None
    cat, name = key
    query = READ[cat]
    if address is not None:
        rows = db.execute(query + " WHERE o.oid=%s", (address[0],)).fetchall()
    else:
        rows = db.execute("SELECT obj FROM (" + query + ") x WHERE obj->>'name'=%s", (name,)).fetchall()
    if cat == "pg_operator":
        rows = [r for r in rows if r[0]["args"] == [23, 23]]
    require(len(rows) == 1, (cat, name, rows))
    entry = rows[0][0]
    oid, array, member = entry["oid"], entry["arrayOid"], None
    array_name, member_name = None, None
    if cat == "pg_type":
        array_name, = db.execute("SELECT typname FROM pg_type WHERE oid=%s AND typelem=%s", (array, oid)).fetchone()
    if "typeMember" in t:
        if t["typeMember"]["domain"]:
            member, member_name = db.execute("SELECT oid,conname FROM pg_constraint WHERE contypid=%s", (oid,)).fetchone()
        else:
            member, member_name = db.execute("SELECT ARRAY[attrelid::bigint,attnum],attname FROM pg_attribute "
                                              "JOIN pg_type ON attrelid=typrelid WHERE pg_type.oid=%s AND attnum>0",
                                              (oid,)).fetchone()
    addr = (oid, array, member)
    require(address is None or addr == address, (address, addr))
    require(entry["acl"] is None, entry)
    fields = {k: entry[k] for k in ("catalog", "name", "schema", "args", "kind", "method", "owner", "wrapper")}
    if cat in ("pg_ts_parser", "pg_ts_template"):
        fields["owner"] = None
    return addr, dict(fields, arrayName=array_name, memberName=member_name)


def trial(db, query):
    try:
        with db.transaction():
            db.execute(query)
        return "00000"
    except psycopg.Error as ex:
        return ex.sqlstate


def witness(db, query, tree):
    t = target(tree)
    with db.transaction(force_rollback=True):
        untreated = trial(db, query)
    with db.transaction(force_rollback=True):
        role(db, tree)
        key = install(db, t)
        addr, pre = read(db, key, t)
        status = trial(db, query)
        _, post = read(db, key, t, addr)
        require(status == "00000" or pre == post, (pre, post))
        alt = None
        if t.get("named", {}).get("kind") == "statistics":
            install(db, t, statistics=True)
            alt = trial(db, query)
            require(alt == "00000", (query, alt))
        return dict(state=status, initial=untreated, before=pre, after=post, withStatistics=alt)


GENERATED = [
    30, 201, 204, 205, 210, 211, 212, 215, 216, 217, 218, 219, 220, 221, 222,
    388, 395, 397, 4449, 4450, 4451, 4453, 4454, 4455, 4463, 4464, 4466, 4467, 4468, 4469,
    4470, 4471, 4472, 4475, 4490, 4491, 4493, 4494, 4495, 4496, 4497, 4499, 4500, 4501, 4502,
    4503, 4504, 4513, 4514, 4515, 4517, 4518, 4519, 4521, 4522, 4523, 4524, 4525, 4526, 4527,
    4528, 4529, 4530, 4531, 4532, 4533, 4534, 4535, 4536, 4537, 4538,
]
NATIVE = "69e78fc1c0d03e26b9ee5fd45f55a1b332107168228a9a03efce80a888590371"
GEN_NATIVE = "32365123d1e58043386c2e09f923e97ff59382ecd1bd09dd682f602457923df5"
GEN_TREES = "e25b78ae2d0b4f1b6b752eb9a38fec5135770a09b0c4297fbfb378be181b8c1f"
GEN_PAIRS = "70cc30ffbe360bfde17ab7257a3566fac01ced28e3234e8b6d600f8c5e676005"
GEN_PRIOR = "b9d0b44e2310a2abc3233788b7a6ca4db04747025f161741a5066bacf1873168"
ERRORS = {
    "42501": (2127, 755, 25269, 171, 172, 173),
    "42704": (876, 877, 883, 878, 873, 47, 46, 879, 880, 882, 885),
}


def expected(i):
    return next((k for k, ids in ERRORS.items() if i in ids), "00000")


def changed():
    sources = corpus()
    return {sources[i]: ("valid", None) if expected(i) == "00000" else
            ("invalid", "postgresql." + expected(i)) for i in INDICES}


def compare(row, observed, q):
    good = observed["state"] == "00000"
    require(row["status"] == ("valid" if good else "invalid") and row["externalConditions"] and
            code(row) == (None if good else "postgresql." + observed["state"]), (q, row, observed))
    expected_edit = dict(kind="stable-object-address", before=observed["before"], after=observed["after"],
                         sqlstate=None if good else observed["state"])
    require(row["objectTransition"] == expected_edit, (q, row["objectTransition"], expected_edit))


def group(args, db, path, generated):
    if generated:
        from check_postgresql_production_pairs_cli import probes
        indices = GENERATED
        queries = probes() + probes(True)
        sources = [queries[i]["sql"] for i in indices]
        pair_hash, trees, prior, native = GEN_PAIRS, GEN_TREES, GEN_PRIOR, GEN_NATIVE
    else:
        indices = INDICES
        queries = corpus()
        sources = [queries[i] for i in indices]
        pair_hash, trees, prior, native = PAIRS, TREES, PRIOR, NATIVE
    docs = typed(args.binary, path, sources, EMPTY)
    rows = [r["static"] for r in docs]
    pairs = [(i, q, r["canonical"]) for i, q, r in zip(indices, sources, docs, strict=True)]
    require(digest(pairs) == pair_hash and digest([r["ast"] for r in docs]) == trees, "unreviewed ALTER command")
    require(digest(rows if args.baseline else [previous(r) for r in rows]) == prior, "changed prerequisites")
    forms, raw = paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), sources)
    require(rows == raw and forms == [f for _, _, f in pairs], "source or raw mode drift")
    path.write_text(json.dumps(EMPTY))
    direct(args.binary, path, pairs, rows)
    records = []
    for (i, q, form), doc in zip(pairs, docs, strict=True):
        v = witness(db, q, doc["ast"])
        require(v == witness(db, form, doc["ast"]), (i, q, form, v))
        if not generated:
            require(v["state"] == expected(i), (i, v))
        if not args.baseline:
            compare(doc["static"], v, q)
        records.append(dict(index=i, sql=q, canonical=form, static=doc["static"], native=v))
    require(digest([r["native"] for r in records]) == native, "native object transition drift")
    return records


def controls(args, db, path):
    # A concrete collision, overload and role override change the result.
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA address_a; CREATE SCHEMA address_b")
        require(trial(db, "ALTER SCHEMA address_a RENAME TO address_b") == "42P06", "collision")
        db.execute("CREATE FUNCTION address_f(int) RETURNS int RETURN 1; "
                   "CREATE PROCEDURE address_f(text) LANGUAGE SQL AS 'SELECT 1'")
        require(trial(db, "ALTER ROUTINE address_f RENAME TO address_g") == "42725", "overload")
        db.execute("CREATE ROLE super_recipient SUPERUSER NOLOGIN; CREATE FOREIGN DATA WRAPPER address_w")
        require(trial(db, "ALTER FOREIGN DATA WRAPPER address_w OWNER TO super_recipient") == "00000",
                "superuser recipient")
    qs = ["ALTER SCHEMA address_a RENAME TO address_b",
          "ALTER ROUTINE address_f RENAME TO address_g",
          "ALTER FOREIGN DATA WRAPPER address_w OWNER TO super_recipient"]
    for ctx in [dict(EMPTY, currentDatabase="postgres"), dict(EMPTY, objectOwners={}, renameState={})]:
        reports = [r["static"] for r in typed(args.binary, path, qs, ctx)]
        require(all("objectTransition" not in row for row in reports), reports)
    if not args.baseline:
        reports = [r["static"] for r in typed(args.binary, path, qs, EMPTY)]
        require([r["status"] for r in reports] == ["valid", "valid", "invalid"], reports)
        require(code(reports[2]) == "postgresql.42501", reports)
        for q, doc in zip(qs, typed(args.binary, path, qs, EMPTY), strict=True):
            compare(doc["static"], witness(db, q, doc["ast"]), q)
        limits = ["ALTER FUNCTION abs(int) RENAME TO alias_abs",
                  "ALTER SCHEMA public OWNER TO next_user",
                  "ALTER SCHEMA x RENAME TO pg_hidden",
                  "ALTER FUNCTION x(opaque_type) OWNER TO next_user",
                  "ALTER ROLE address_a RENAME TO address_b",
                  "ALTER TYPE x RENAME TO x", "ALTER SCHEMA x OWNER TO pg_fake"]
        require(all("objectTransition" not in r["static"] for r in typed(args.binary, path, limits, EMPTY)),
                "escaped projection")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "context.json"
        rows = group(args, db, path, False)
        generated = group(args, db, path, True)
        controls(args, db, path)
    require(len(changed()) == len(rows) == 165 and len(generated) == 71, "changed sample")
    require(sha256(args.binary.read_bytes()).hexdigest() == binary, "parser changed")
    counts = Counter(r["static"]["status"] for r in rows)
    print("PostgreSQL 16.15 object transitions", counts, "generated", len(generated))
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(baseline=args.baseline, parserSha256=binary, postgres=160015,
            counts=counts, nativeSha256=NATIVE, pairSha256=PAIRS, treeSha256=TREES, records=rows,
            generatedNativeSha256=GEN_NATIVE, generatedPairsSha256=GEN_PAIRS, generatedCount=len(generated)),
            indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
