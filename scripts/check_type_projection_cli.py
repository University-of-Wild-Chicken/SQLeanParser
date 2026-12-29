#!/usr/bin/env python3
"""Compare single literal casts with PostgreSQL 16.15 Parse and Describe in two catalogs."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, observe
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-type-projection-v0.1"
EXTENSIONS = dict(cube="1.5", hstore="1.8", intarray="1.5", isn="1.2", ltree="1.2", seg="1.4")
# Every first type_catalog_missing diagnostic on an accepted compact SELECT.
REVIEWED = ids("""
    15404 15406-15407 15411-15426 15428 15434 15437 15440-15441 15460 15467-15468 15482-15490 15498-15507
    15522-15535 15538 15542 15544 15547-15553 15556-15559 15581 15583-15585 15587-15592 15617 15623-15624
    15641-15642 15650-15652 15656-15661 15668 15672-15673 15679-15685 15691 15693-15695 15712-15714
    15718-15750 15753-15759 15763-15765 15769-15775 15781 15786 15789-15793 15806-15808 15810-15811
    15813-15820 15852-15865 15872 15905-15907 15917-15942 15945-15948 15952 15955 15987 15992 16021
    16028-16038 16044 16188-16189 16247-16248 16294 16312 16324 16329-16333 16338-16339 16344-16345
    16350-16351 16374 16452 16454-16457 16526-16527 17888 18002 18068-18069 19095-19099 23596-23601
    32582-32584 32586-32603 32613-32623 32625-32626 32628-32643 32658-32662 32673-32678 32693-32694
    32704-32705 32719-32721 32724-32727 32739 32743-32751 32757 32780-32785 32831-32839 32843-32853
    32855-32863 32869-32882 32888 32890 32907 34350 34387-34391 34398 34517 34520 34525 35032-35035 36171
    36630 36634 36683 36941-36944 37283
""")
HELD = set(ids("""
    15428 15434 15482 15506 15522 15661 15917-15918 15924-15926 15932-15933 16188-16189 16312 16324
    16331-16332 16338-16339 16344-16345 16374 16452 16526-16527 17888 18002 19095-19099 23596-23601 32591
    32614 32628-32634 32673 32757 32780-32785 32855-32857 32888 32907 34350 34387-34391 34398 34517 34520
    34525 36171 36630 36634 36683 36941-36944 37283
"""))
RESOLVED = [i for i in REVIEWED if i not in HELD]
FAILURES = {
    "22000": ids("32678 32882"),
    "22003": ids("15558 15811"),
    "22P02": ids("""
        15437 15488-15490 15499-15504 15656-15660 15672 15713-15714 15719 15721-15722 15734 15791-15793
        15919-15923 15927-15931 15934-15939 15952 15987 16021 16032-16038 16044 16329-16330 32615-32616
        32619 32621 32623 32625-32626 32637 32639-32640 32643 32677 32833 32835 32837-32838 32845-32846
        32848 32851-32853 32877 32881
    """),
    "42601": ids("""
        15418 15441 15530 15589 15591-15592 15673 15723 15725 15733 15735-15737 15754-15756 15763-15764
        15775 15806 15948 15955 32583 32721
    """),
    "42846": ids("18068-18069"),
    "54000": ids("15529 15532"),
}
PAIRS = "2a95c187cd638e38728821767be261ce1492b29f9cde8fb64666d7cad060b17e"
TREES = "b57a701a2d94c0bfb0b9f78556fde7fb4bc6f360583b50db909f56599a3238e0"
PRIOR = "23533e77c5a9eb136171868bf4e860029ae0296b303e7b21b2d5bcad10be1bd1"
CURRENT = "5c7671c62aec0fc0fcb93a4ed8552760b8af98e4c9c345cc4253668ac4c78798"
NATIVE = "2120a7200410443510326262892c9aba97f75a6222ed90bf92a1d478f3fbc9ad"
STATES = {i: state for state, group in FAILURES.items() for i in group}


def outcome(i):
    return ("invalid", "postgresql." + STATES[i]) if i in STATES else ("valid", None)


def changed():
    texts = corpus()
    return {texts[i]: outcome(i) for i in RESOLVED}


def previous(i, row):
    require((row["status"], row.get("diagnostic", {}).get("code")) == outcome(i) and
            row["profile"] == PROFILE and i in RESOLVED, (i, row))
    return dict(assurance="declarative",
                diagnostic=dict(code="type_catalog_missing", message="Named casts require a declared type catalog"),
                evidence="none", profile="sqlean-pg16-catalog-cast-v0.1", status="unsupported")


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED and digest(indexed) == CURRENT,
            ("typed cast reports changed", len(indexed), digest(indexed)))
    for i, row in indexed:
        previous(i, row)


def install(db):
    from psycopg.sql import Identifier, SQL
    db.execute("SET search_path=pg_catalog, public")
    for name in EXTENSIONS:
        db.execute(SQL("CREATE EXTENSION {} WITH SCHEMA public").format(Identifier(name)))
    require(dict(db.execute("SELECT extname, extversion FROM pg_extension WHERE extname <> 'plpgsql'")) ==
            EXTENSIONS and db.execute("SELECT isn_weak()").fetchone() == (False,), "extension configuration")
    db.execute('CREATE TYPE public.textrange AS RANGE (subtype=text, collation="C")')
    require(db.execute("""
        SELECT rngsubtype='text'::regtype, rngcollation='pg_catalog."C"'::regcollation,
               rngmultitypid='public.textmultirange'::regtype, rngcanonical=0, opcname='text_ops'
          FROM pg_range JOIN pg_opclass ON pg_opclass.oid=rngsubopc
         WHERE rngtypid='public.textrange'::regtype""").fetchone() == (True,) * 5, "range definition")
    # Use actual type and input-function identities. An extension can
    # install several types whose input procedures do not share its name.
    dbtypes = {}
    for oid, typ, proc, ext, schema, coll in db.execute("""
        SELECT t.oid,t.typname,p.proname,e.extname,n.nspname,t.typcollation
          FROM pg_type t JOIN pg_proc p ON t.typinput=p.oid
          JOIN pg_namespace n ON n.oid=p.pronamespace
          LEFT JOIN pg_depend d ON d.classid='pg_type'::regclass AND d.objid=t.oid
           AND d.refclassid='pg_extension'::regclass AND d.deptype='e'
          LEFT JOIN pg_extension e ON d.refobjid=e.oid
         WHERE t.typnamespace='public'::regnamespace AND t.typelem=0"""):
        require(coll == 0 and schema == ("public" if ext else "pg_catalog"), (typ, proc, ext, schema, coll))
        dbtypes[oid] = dict(type=typ, inputFunction=proc, extension=ext, schema="public")
    return dbtypes


def native(db, types, text):
    state = observe(db, text)
    result = dict(sqlstate=state)
    if state == "00000":
        desc = db.pgconn.describe_prepared(b"")
        require(desc.nfields == 1 and desc.fmod(0) == -1 and desc.ftype(0) in types, text)
        result.update(types[desc.ftype(0)], name=desc.fname(0).decode(), modifier=desc.fmod(0))
    return result


def compare(types, row, actual):
    p = row["staticContract"]
    state = actual["sqlstate"]
    valid = state == "00000"
    require(row["profile"] == PROFILE and row["assurance"] == "declarative" and
            p["kind"] == "select-type-projection" and p["sourceType"] == ("int8" if state == "42846" else "unknown")
            and p["conditions"] == row["externalConditions"] and len(p["conditions"]) == 3 and
            p["status"] == row["status"] == ("valid" if valid else "invalid") and
            p["sqlstate"] == (None if valid else state), row)
    binding = {key: p[key] for key in ("schema", "extension", "type", "inputFunction")}
    require(binding in types.values(), binding)
    if valid:
        require(row["evidence"] == "declarative-derivation" and row["catalogUnchanged"] and
                row["typePrecision"] == "exact" and "diagnostic" not in row and
                dict(binding, name=actual["name"], modifier=-1, sqlstate=state) == actual and
                row["outputColumns"] == [dict(name=actual["name"], type=actual["type"], nullable=False)]
                and row["outputCollations"] == [None], (row, actual))
    else:
        require(row["evidence"] == "none" and not {"outputColumns", "catalogUnchanged", "outputCollations"} & row.keys()
                and row["diagnostic"]["code"] == "postgresql." + state, (row, actual))


def controls(args, path, db, types):
    malformed_cube = "SELECT '1,2,'::cube"
    wrong_digit = "SELECT '9780123456780'::isbn"
    cases = [
        ("SELECT '(),()'::cube AS point", "00000"),
        (malformed_cube, "22P02"),
        ("SELECT '~1(+-)2'::seg", "00000"),
        ("SELECT '2 .. 1'::seg", "22023"),
        ("SELECT '1e700'::seg", "22003"),
        ("SELECT 'a=>b, c=>NULL'::hstore", "00000"),
        ("SELECT 'a=>\"'::hstore", "42601"),
        ("SELECT '1&!(2|3)'::query_int", "00000"),
        ("SELECT 'a-b.c'::ltree", "00000"),
        ("SELECT '" + "z" * 1001 + "'::ltree", "42622"),
        ("SELECT '*{65536}'::lquery", "54000"),
        ("SELECT 'a-b & !c'::ltxtquery", "00000"),
        ("SELECT '9780123456786'::ean13", "00000"),
        ("SELECT '12345679'::issn", "00000"),
        ("SELECT '9771234567003'::issn13", "00000"),
        ("SELECT 'M123456785'::ismn", "00000"),
        ("SELECT '9790123456785'::ismn13", "00000"),
        ("SELECT '0123456789012'::upc", "00000"),
        ("SELECT '9780123456786'::isbn", "00000"),
        ("SELECT '9780123456786'::isbn13", "00000"),
        (wrong_digit, "22P02"),
        ("SELECT 9780123456786::isbn", "42846"),
        ("SELECT '[z,a]'::textrange", "22000"),
        ("SELECT '{[a,c),[b,d)}'::textmultirange", "00000"),
    ]
    skipped = [
        ("SELECT 'foo'::custom_type", "42704"),
        ("SELECT 'a'::public.ltree", "00000"),
        ("SELECT NULL::ltree", "00000"),
        ("SELECT 'a'::ltree WHERE TRUE", "00000"),
        ("SELECT 'a'::ltree, '1'::cube", "00000"),
        ("SELECT '1e500..2'::cube", "22003"),
        ("SELECT 'a=>,q'::hstore", "00000"),
        ("SELECT '!!!!!!!!!!!!!!!!!1'::query_int", "54001"),
        ("SELECT '1e-20'::seg", "00000"),
    ]
    sqls = [s for s, _ in cases + skipped]
    forms, rows = paired(args.binary, path, EMPTY, sqls)
    triples = list(zip(range(len(sqls)), sqls, forms, strict=True))
    for i, sql, form in triples:
        if i < len(cases):
            actual = native(db, types, sql)
            require(actual == native(db, types, form), (sql, actual))
            require(actual["sqlstate"] == cases[i][1], (sql, actual))
            if not args.baseline:
                compare(types, rows[i], actual)
        else:
            expected = skipped[i - len(cases)][1]
            require(observe(db, sql) == observe(db, form) == expected and rows[i]["profile"] != PROFILE, (sql, rows[i]))
    if not args.baseline:
        direct(args.binary, path, triples[:len(cases)], rows[:len(cases)])
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), sqls) == (forms, rows),
            "unexpected empty-variable behavior")
    for schema in [dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, typeCatalog={}),
                   dict(tables=[dict(name="x", columns=[])])]:
        for r in paired(args.binary, path, schema, sqls)[1]:
            require(r.get("profile") != PROFILE, (schema, r))
    # Changing just the ISN check-digit policy permits the same text.
    db.execute("SELECT isn_weak(true)")
    try:
        for text in (wrong_digit, forms[sqls.index(wrong_digit)]):
            require(observe(db, text) == "00000", text)
    finally:
        db.execute("SELECT isn_weak(false)")
    # A shadowing domain accepts the malformed literal. Its existence
    # defeats the required cube binding without removing the extension.
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA shadowed")
        db.execute("CREATE DOMAIN shadowed.cube AS text")
        db.execute("SET LOCAL search_path=shadowed,pg_catalog,public")
        for text in (malformed_cube, forms[sqls.index(malformed_cube)]):
            require(observe(db, text) == "00000", text)


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(REVIEWED, queries, forms, strict=True))
    require((len(REVIEWED), len(RESOLVED), len(STATES)) == (449, 368, 110)
            and set(STATES) <= set(RESOLVED) and digest(pairs) == PAIRS, "type projection cohort drift")
    trees = [x["ast"] for x in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == TREES, "type projection AST drift")
    indexed = list(zip(REVIEWED, rows, strict=True))
    if not args.baseline:
        verify_changed([(i, r) for i, r in indexed if i not in HELD])
        if not args.before_type_bindings:
            import check_type_bindings_cli as bindings
            from check_expression_resolution_cli import restore_expressions
            indexed = restore_expressions(indexed, 2)
            indexed = bindings.restore(indexed, bindings.TYPES)
    prior = [r if args.baseline or i in HELD else previous(i, r) for i, r in indexed]
    require(digest(prior) == PRIOR, ("earlier type projection reports changed", digest(prior)))
    for i, sql, form in pairs:
        if i not in HELD:
            require(observe(db, sql) == observe(db, form) == "42704", ("required type visible too early", i))
    types = install(db)
    records = []
    for (i, sql, form), row, tree in zip(pairs, rows, trees, strict=True):
        if i in HELD:
            continue
        result = native(db, types, sql)
        require(result == native(db, types, form) and result["sqlstate"] == STATES.get(i, "00000"), (i, sql, result))
        if not args.baseline:
            item, = tree["query"]["query"]["body"]["select"]["items"]
            expr = item["expr"]
            plan = row["staticContract"]
            literal = "int" if plan["sourceType"] == "int8" else "text"
            require(expr["constructor"] == "cast" and expr["target"] ==
                    dict(name=dict(named=dict(identifier=plan["type"], schema=None)), modifiers=[])
                    and expr["arg"]["constructor"] == "literal" and literal in expr["arg"]["value"], (i, item))
            compare(types, row, result)
        records.append(dict(index=i, sql=sql, canonical=form, initial="42704", native=result, static=row))
    observed = digest([(r["index"], r["native"]) for r in records])
    require(observed == NATIVE, ("native type bindings changed", observed))
    controls(args, path, db, types)
    return records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-type-bindings", action="store_true",
                          help="replay the checkpoint preceding the type binding profile")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        records = replay(args, Path(tmp) / "schema.json", db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during type checks")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  extensions=EXTENSIONS, pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE,
                  records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("449 reviewed named casts, 368 paired inputs in two catalogs", dict(counts))


if __name__ == "__main__":
    main()
