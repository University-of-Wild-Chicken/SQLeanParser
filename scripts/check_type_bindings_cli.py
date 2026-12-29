#!/usr/bin/env python3
"""Audit conditional type conversions against private PostgreSQL 16.15 catalogs."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, observe
from check_stock_call_inputs_cli import ids
from check_type_projection_cli import EXTENSIONS, install as extensions

PROFILE = "sqlean-pg16-type-bindings-v0.1"
TYPES = ids("""
    15428 15434 15482 15506 15522 15661 15917-15918 15924-15926 15932-15933 16188-16189
    16312 16324 16331-16332 16338-16339 16344-16345 16374 16452 16526-16527 17888 19095-19099
    23596-23601 32591 32614 32628-32634 32673 32757 32780-32785 32855-32857 32888 32907
    34350 34387-34391 34398 34517 34520 34525 36171 36630 36634 36683 36941-36944
""")
CASTS = ids("""
    15794 19942 20865-20868 22212-22213 22694-22695 22699 22701-22702 32667 32670-32672
    32865-32868 34555 35201 35203 36240 36402-36403 36414-36415
""")
RESOLVED = sorted(TYPES + CASTS)
FAILURES = {
    "42704": [16374],
    "22P02": ids("15428 15506 15522 16188-16189 16312 16324 32628 32632-32633 32673"),
    "2200N": ids("23596-23597 23600"),
}
STATES = {i: state for state, group in FAILURES.items() for i in group}
PAIRS = "ff02b4c6e2fc276047627aca5ede198cb4998933047ab44bcbd9ff132b09ffcd"
TREES = "d3729dd4a77e790a1f110b0a7e167887f49209b8d7a21408f59b1dc5383a23d5"
PRIOR = "a4b1b44013adfcc49aa0ac50905da98d27eefd8d5638c0a4e3d87c5444525279"
CURRENT = "c1dc2a7daea22b6f6765adc41d3ff86ed23813a975d150ce0e145b6d9d6b0970"
CURRENT_TYPES = "699a5387f1631e4cdb5979768f82ae1122cd133eb6b3aad5eb88a66e31573dc7"
CURRENT_CASTS = "ca39d805053832da3533233e133af2f25755433c3d3bf57f2431388c11f4a3af"
NATIVE = "5d3a9f1c28c6f26aab5f81aae5099115afe3efcd6800d8934ec957be68d61740"


def outcome(i):
    return ("invalid", "postgresql." + STATES[i]) if i in STATES else ("valid", None)


def changed():
    texts = corpus()
    return {texts[i]: outcome(i) for i in RESOLVED}


def previous(i, row):
    require(i in RESOLVED and row["profile"] == PROFILE and (row["status"], code(row)) == outcome(i), (i, row))
    if i in TYPES:
        profile = "sqlean-pg16-catalog-cast-v0.1"
        diagnostic = dict(code="type_catalog_missing", message="Named casts require a declared type catalog")
    else:
        profile = "sqlean-basic-select-v0.37"
        diagnostic = dict(code="cast_type", message="Cast target is outside the concrete PostgreSQL scalar profile")
    return dict(assurance="declarative", diagnostic=diagnostic, evidence="none", profile=profile, status="unsupported")


def restore(indexed, group):
    """Verify a complete successor slice before reconstructing a historical digest."""
    expected = CURRENT_TYPES if group == TYPES else CURRENT_CASTS
    members = set(group)
    selected = [(i, row) for i, row in indexed if i in members]
    require(group in (TYPES, CASTS) and [i for i, _ in selected] == group and digest(selected) == expected,
            ("type binding slice drift", len(selected), digest(selected)))
    return [(i, previous(i, row) if i in members else row) for i, row in indexed]


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED and digest(indexed) == CURRENT,
            ("type binding report drift", len(indexed), digest(indexed)))
    for group in (TYPES, CASTS):
        restore(indexed, group)


# Only signature resolution is exercised. Inert SQL bodies stand in for
# regression routines that otherwise require optional language handlers.
DDL = """
SET search_path=public,pg_catalog;
CREATE DOMAIN domainvarchar AS varchar(5);
CREATE DOMAIN dia AS integer[];
CREATE TYPE comptype AS (r integer,i integer);
CREATE DOMAIN dcomptype AS comptype CHECK ((VALUE).r > 0);
CREATE DOMAIN dcomptypea AS comptype[];
CREATE DOMAIN dnotnull AS varchar(15) NOT NULL;
CREATE DOMAIN dnull AS varchar(15);
CREATE DOMAIN vchar4 AS varchar(4);
CREATE DOMAIN dinter AS vchar4 CHECK (substring(VALUE,1,1)='x');
CREATE DOMAIN dtop AS dinter CHECK (substring(VALUE,2,1)='1');
CREATE DOMAIN orderedpair AS integer[] CHECK (VALUE[1] < VALUE[2]);
CREATE DOMAIN orderedarray AS integer[] CHECK (VALUE[1] < VALUE[2]);
CREATE DOMAIN inotnull AS integer CHECK (VALUE IS NOT NULL);
CREATE DOMAIN domainint4 AS integer;
CREATE TYPE rainbow AS ENUM ('red','orange','yellow','green','blue','purple');
CREATE DOMAIN rgb AS rainbow CHECK (VALUE IN ('red','green','blue'));
CREATE TYPE bogus AS ENUM ('good');
CREATE TYPE bogon AS ENUM ('good');
CREATE TABLE base (i integer);
CREATE TABLE derived () INHERITS (base);
CREATE TYPE complex AS (r float8,i float8);
CREATE TYPE quad AS (c1 complex,c2 complex);
CREATE TYPE fullname AS (first text,last text);
CREATE DOMAIN nonempty AS text CHECK (VALUE <> '');
CREATE FUNCTION stats_test_func1() RETURNS integer LANGUAGE SQL AS 'SELECT 1';
CREATE FUNCTION stats_test_func2() RETURNS integer LANGUAGE SQL AS 'SELECT 2';
CREATE FUNCTION unreserved_test() RETURNS integer LANGUAGE SQL AS 'SELECT 3';
CREATE FUNCTION test1(hstore) RETURNS integer LANGUAGE SQL AS 'SELECT 0';
CREATE FUNCTION test1none(hstore) RETURNS integer LANGUAGE SQL AS 'SELECT 0';
CREATE FUNCTION test1list(hstore) RETURNS integer LANGUAGE SQL AS 'SELECT 0';
CREATE FUNCTION test1n(hstore) RETURNS integer LANGUAGE SQL AS 'SELECT 0';
CREATE FUNCTION test1arr(hstore[]) RETURNS integer LANGUAGE SQL AS 'SELECT 0';
CREATE FUNCTION echo_me(rainbow) RETURNS text LANGUAGE SQL AS 'SELECT NULL::text';
CREATE ROLE regress_hasprivs;
CREATE ROLE regress_priv_user1;
CREATE ROLE regress_priv_user2;
CREATE ROLE "regress_""quoted";
CREATE DOMAIN mydomain AS integer;
CREATE TYPE mydomainrange AS RANGE (subtype=mydomain);
CREATE TYPE float8range AS RANGE (subtype=float8);
CREATE DOMAIN restrictedrange AS int4range CHECK (upper(value)<10);
CREATE DOMAIN restrictedmultirange AS int4multirange CHECK (upper(value)<10);
CREATE TYPE xy_tuple AS (x int,y int);
CREATE FUNCTION foreach_test(anyarray) RETURNS void LANGUAGE SQL AS 'SELECT';
CREATE TYPE test_ext_type;
SET search_path=pg_catalog,public;
"""


def install(db):
    extensions(db)
    db.execute(DDL)
    return dict(db.execute("SELECT oid,typname FROM pg_type"))


def definitions(db):
    """Read each relevant declaration from the installed catalogs."""
    facts = []
    for name, version in db.execute("SELECT extname,extversion FROM pg_extension"):
        facts.append(dict(kind="extension", name=name, version=version))
    for name, in db.execute("SELECT rolname FROM pg_roles"):
        facts.append(dict(kind="role", name=name))
    for name, in db.execute("SELECT typname FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace"):
        facts.append(dict(kind="builtin", name=name))
    for name, base, mod in db.execute("""
        SELECT t.typname,b.typname,t.typtypmod FROM pg_type t
          JOIN pg_type b ON b.oid=t.typbasetype
         WHERE t.typnamespace='public'::regnamespace AND t.typtype='d'"""):
        facts.append(dict(kind="domain", name=name, base=base, typmod=mod))
    for name, in db.execute("""
        SELECT typname FROM pg_type WHERE typnamespace='public'::regnamespace AND NOT typisdefined"""):
        facts.append(dict(kind="shell", name=name))
    for name, labels in db.execute("""
        SELECT t.typname,array_agg(e.enumlabel::text ORDER BY e.enumsortorder)
          FROM pg_enum e JOIN pg_type t ON e.enumtypid=t.oid
         WHERE t.typnamespace='public'::regnamespace GROUP BY t.typname"""):
        facts.append(dict(kind="enum", name=name, labels=labels))
    for name, attributes in db.execute("""
        SELECT t.typname,array_agg(b.typname::text ORDER BY a.attnum)
          FROM pg_type t JOIN pg_attribute a ON t.typrelid=a.attrelid JOIN pg_type b ON a.atttypid=b.oid
         WHERE t.typnamespace='public'::regnamespace AND a.attnum>0 AND NOT a.attisdropped GROUP BY t.typname"""):
        facts.append(dict(kind="composite", name=name, attributes=attributes))
    for name, parent in db.execute("""
        SELECT c.relname,p.relname FROM pg_inherits i JOIN pg_class c ON c.oid=i.inhrelid
          JOIN pg_class p ON p.oid=i.inhparent WHERE c.relnamespace='public'::regnamespace"""):
        facts.append(dict(kind="inherits", name=name, parent=parent))
    for name, elem, multi, coll in db.execute("""
        SELECT t.typname,b.typname,m.typname,c.collname FROM pg_range r
          JOIN pg_type t ON t.oid=r.rngtypid JOIN pg_type b ON b.oid=r.rngsubtype
          JOIN pg_type m ON m.oid=r.rngmultitypid LEFT JOIN pg_collation c ON c.oid=r.rngcollation
         WHERE t.typnamespace='public'::regnamespace"""):
        facts.append(dict(kind="range", name=name, element=elem, multirange=multi, collation=coll))
    for name, args, result in db.execute("""
        SELECT p.proname,ARRAY(SELECT a.typname::text FROM unnest(p.proargtypes) WITH ORDINALITY o(t,i)
          JOIN pg_type a ON a.oid=o.t ORDER BY o.i), b.typname
          FROM pg_proc p JOIN pg_type b ON b.oid=p.prorettype
         WHERE p.pronamespace='public'::regnamespace AND p.prokind='f' AND NOT p.proretset"""):
        facts.append(dict(kind="routine", name=name, arguments=args, result=result))
    return facts


def native(db, types, sql):
    # Parse and Describe without Bind or Execute. Storing an unexecuted
    # view reveals logical domain OIDs hidden by the wire protocol. View
    # aliases avoid duplicate default labels in multi-column projections.
    state = observe(db, sql)
    if state != "00000":
        return dict(sqlstate=state)
    desc = db.pgconn.describe_prepared(b"")
    cols = [dict(name=desc.fname(i).decode(), pgType=types[desc.ftype(i)], typmod=desc.fmod(i))
            for i in range(desc.nfields)]
    # regrole constants cannot be stored in views. A void column also
    # has no storable relation type. These three concrete result types
    # are noncollatable and admit no domain wrapper in our signatures.
    if all(c["pgType"] in {"bool", "aclitem", "void"} for c in cols):
        return dict(sqlstate=state, columns=[dict(c, type=c["pgType"], collation=None) for c in cols])
    with db.transaction(force_rollback=True):
        names = ",".join(f"v{i}" for i in range(desc.nfields))
        db.execute(f"CREATE TEMP VIEW typed_demo({names}) AS " + sql)
        attrs = db.execute("""
            SELECT t.typname,c.collname
              FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
              LEFT JOIN pg_collation c ON c.oid=a.attcollation
             WHERE a.attrelid='pg_temp.typed_demo'::regclass AND a.attnum>0
             ORDER BY a.attnum""").fetchall()
        for col, (typ, coll) in zip(cols, attrs, strict=True):
            col.update(type=typ, collation=coll)
    return dict(sqlstate=state, columns=cols)


def sql_type(n):
    if n.startswith("_"):
        return n[1:] + "[]"
    return "int32" if n == "int4" else n


def compare(row, actual):
    plan = row["staticContract"]
    state = actual["sqlstate"]
    ok = state == "00000"
    require(row["assurance"] == "declarative" and row["profile"] == PROFILE and
            plan["kind"] == "select-type-bindings" and plan["requires"] and
            plan["conditions"] == row["externalConditions"] and len(plan["conditions"]) == 3 and
            row["status"] == plan["status"] == ("valid" if ok else "invalid") and
            plan["sqlstate"] == (None if ok else state), (row, actual))
    if not ok:
        require(code(row) == "postgresql." + state and row["evidence"] == "none" and
                not {"outputColumns", "catalogUnchanged", "outputCollations"} & row.keys() and
                not plan["descriptor"], row)
        return
    require(row["evidence"] == "declarative-derivation" and row["catalogUnchanged"] and
            row["typePrecision"] == "exact" and "diagnostic" not in row and
            row["outputCollations"] == [c["collation"] for c in actual["columns"]], (row, actual))
    for c, d, result in zip(actual["columns"], plan["descriptor"], row["outputColumns"], strict=True):
        require(d == dict(c, nullable=d["nullable"]) and isinstance(d["nullable"], bool) and
                result == dict(name=c["name"], type=sql_type(c["type"]), nullable=d["nullable"]), (c, d, result))


def replay(args, path, db):
    texts = corpus()
    source = [texts[i] for i in RESOLVED]
    forms, rows = paired(args.binary, path, EMPTY, source)
    pairs = list(zip(RESOLVED, source, forms, strict=True))
    require(len(set(source)) == 108 and len(STATES) == 15 and digest(pairs) == PAIRS,
            ("type binding cohort changed", len(pairs), digest(pairs)))
    trees = [item["ast"] for item in typed(args.binary, path, source, EMPTY)]
    require(digest(trees) == TREES, "type binding AST drift")
    indexed = list(zip(RESOLVED, rows, strict=True))
    prior = rows if args.baseline else [previous(i, row) for i, row in indexed]
    require(digest(prior) == PRIOR, ("prior type binding reports changed", digest(prior)))
    if not args.baseline:
        direct(args.binary, path, pairs, rows)
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), source) == (forms, rows),
            "empty raw variables changed type bindings")
    initial = {}
    for i, sql, form in pairs:
        initial[i] = observe(db, sql)
        require(initial[i] == observe(db, form), ("initial catalog drift", i))
    types = install(db)
    facts = definitions(db)
    records = []
    for (i, sql, form), row in zip(pairs, rows, strict=True):
        result = native(db, types, sql)
        require(result == native(db, types, form) and result["sqlstate"] == STATES.get(i, "00000"),
                (i, sql, result))
        if not args.baseline:
            compare(row, result)
            for need in row["staticContract"]["requires"]:
                require(need in facts, (i, "missing native declaration", need))
        records.append(dict(index=i, sql=sql, canonical=form, initial=initial[i], static=row, native=result))
    observed = digest([(r["index"], r["initial"], r["native"]) for r in records])
    require(observed == NATIVE, ("type binding native drift", observed))
    if not args.baseline:
        verify_changed(indexed)
    controls(args, path, db, types)
    return records


def controls(args, path, db, types):
    cases = [
        ("SELECT 'green'::rainbow AS shade, 'abc'::domainvarchar AS val", "00000"),
        ("SELECT 'purple'::rainbow::rgb", "00000"),
        ("SELECT 'bad'::rainbow", "22P02"),
        ("SELECT '(a,\"b,c\")'::fullname", "00000"),
        ("SELECT '(a,b,c)'::fullname", "22P02"),
        ("SELECT 'bad'::test_ext_type", "42704"),
        ("SELECT '<!DOCTYPE example><example/><extra/>'::xml", "2200N"),
        ("SELECT '9780123456786'::isbn, '1-234-56789-X'::isbn13", "00000"),
        ("SELECT 2::domainint4, NULL::inotnull, ARRAY[2,1]::orderedpair", "00000"),
        ("SELECT '{[3,15)}'::restrictedmultirange @> 10", "00000"),
    ]
    deferred = [
        ("SELECT 'yellow'::public.rainbow", "00000"),
        ("SELECT 'red'::rainbow WHERE TRUE", "00000"),
        ("SELECT '(oops,a)'::missing_type", "42704"),
        ("SELECT '(a,b)'::fullname, nonexistent()", "42883"),
        ("SELECT '{1.0,2.0}'::orderedarray", "22P02"),
        ("SELECT '123456789X'::isbn, '123456780X'::isbn", "22P02"),
        ("SELECT '(\"(1,2)\",\"(3,4)\")'::quad", "00000"),
        ("SELECT '[5,1)'::restrictedrange @> 2", "22000"),
    ]
    sqls = [s for s, _ in cases + deferred]
    forms, rows = paired(args.binary, path, EMPTY, sqls)
    for i, ((sql, state), form, row) in enumerate(zip(cases + deferred, forms, rows, strict=True)):
        require(observe(db, sql) == observe(db, form) == state, (sql, state, observe(db, sql)))
        if i < len(cases):
            actual = native(db, types, sql)
            require(actual == native(db, types, form), (sql, actual))
            if not args.baseline:
                compare(row, actual)
        else:
            require(row.get("profile") != PROFILE, (sql, row))
    for schema in [dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, typeCatalog={}),
                   dict(tables=[dict(name="x", columns=[])])]:
        for r in paired(args.binary, path, schema, sqls)[1]:
            require(r.get("profile") != PROFILE, (schema, r))
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA shadowed")
        db.execute("CREATE TYPE shadowed.rainbow AS ENUM ('bad')")
        db.execute("SET LOCAL search_path=shadowed,pg_catalog,public")
        require(observe(db, cases[2][0]) == observe(db, forms[2]) == "00000", "shadowed enum valid")
        for sql in [cases[0][0], forms[0]]:
            with db.transaction(force_rollback=True):
                require(observe(db, sql) == "22P02", "shadowed enum invalid")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    before = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        records = replay(args, Path(tmp) / "schema.json", db)
    require(before == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during type checks")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=before, baseline=args.baseline, postgres=160015, counts=counts,
                  extensions=EXTENSIONS, pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("108 paired type bindings in two catalogs, 18 controls", dict(counts))


if __name__ == "__main__":
    main()
