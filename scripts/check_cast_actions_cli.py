#!/usr/bin/env python3
"""Check conditional cast projections by inspecting PG16.15 type bindings and rewrite trees."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, observe
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-cast-actions-v0.1"
EXTENSIONS = dict(citext="1.6", hstore="1.8", ltree="1.2")
# Sorted indices of every accepted SELECT still deferred at cast_type.
REVIEWED = ids("""
    15364 15370 15380 15454-15459 15461-15466 15662-15667 15674-15675 15777-15780 15782-15785 15794-15804
    15882-15893 15897-15900 15950 15957 15959 15964 15966 15972 16008 16019 16051-16052 16055 16063 16067
    16069 16074 16076-16077 16157-16158 16227-16230 16232-16233 16241-16246 16334-16337 16340-16342 16365
    16375 16379 16410-16411 16448 16450 16477-16478 16480-16482 17341 18054-18060 19046-19049 19088-19092
    19102 19662-19665 19866 19942 19950-19960 20307-20309 20339-20366 20423 20497-20514 20567 20570-20572
    20577-20578 20865-20868 20972-20974 21374-21391 21650 21775-21784 21849-21856 21858 21913-21917
    22212-22213 22338-22341 22615-22618 22694-22695 22699 22701-22702 22965-22967 23005-23007 23025-23027
    23204 23425 23433-23435 23438 23451 23602-23605 23649-23650 23652 23695-23699 23761-23763 25170 25185
    32627 32667 32670-32672 32699 32703 32712-32715 32737-32738 32842 32865-32868 32895 33224-33234 33442
    33446 34293-34296 34299 34487 34555 34619-34620 34674-34675 34926 34930 35010 35038 35201 35203 35358
    35363 35383-35384 35387 35392 36177-36180 36240 36290-36299 36303-36304 36402-36403 36414-36415
    36500-36503 36631-36633 36635-36680 37222 37796-37799
""")
HELD = set(ids("""
    15364 15380 15778-15779 15794 15897-15900 16379 19102 19942 20865-20868 21650 22212-22213 22694-22695
    22699 22701-22702 23425 23433-23435 23438 23451 25170 25185 32627 32667 32670-32672 32842 32865-32868
    34293-34296 34555 35010 35201 35203 36240 36402-36403 36414-36415 37222 37796-37799
"""))
RESOLVED = [i for i in REVIEWED if i not in HELD]
XML_RESOLVED = ids("19662-19665 23602-23605 23649-23650 23652 23695-23699 23761-23763")
MISSING_CALLS = ids("21374-21391")
SET_RETURNING = ids("20572 20577-20578")
PAIRS = "6eec8ccab8824482dd90a8989b697ecb4485ec8f0716a7edaf02599e91fdce6c"
TREES = "eed9ceb2fd94875aaa70e2fb7e67944a9d54499f1aa7a761f4e6b3e98b0d301a"
# Current syntax distinguishes comma-separated FROM items from CROSS JOIN.
LIST_PAIRS = "0f0bac7e27a96a7ba60163b495b9a8c5aab4b04e0f538a87efb7a06409ccfdd0"
LIST_TREES = "e52e35053c89ac1a8281e72970ead83e0475dae71fad3e4937c04a3929bb85cf"
PRIOR = "ee0104a3b83bddd521bd9d57d131b82495b82e0ade0c7a6956edc9dd35cecbfb"
CURRENT = "d6ab7742ccb8656a95362ff843be5e2c67b93f0773bfdedf230540afbc4a02de"
XML_PIN = "e97be27592b4cc760ac5a489b1e6f8a78bb3fb57a09818335e64284103ad7c62"
NATIVE = "8b20b9a48854612d65e8e338099af0eefdc547c694baede4822e88d086592b4f"


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in RESOLVED}


def previous(i, row):
    require(i in RESOLVED and row["profile"] == PROFILE and row["status"] == "valid", (i, row))
    profile = "sqlean-pg16-set-returning-select-v0.1" if i in SET_RETURNING else "sqlean-basic-select-v0.37"
    return dict(assurance="declarative",
                diagnostic=dict(code="cast_type", message="Cast target is outside the concrete PostgreSQL scalar profile"),
                evidence="none", profile=profile, status="unsupported")


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED and digest(indexed) == CURRENT,
            ("conditional cast reports changed", len(indexed), digest(indexed)))


def verify_xml(indexed):
    require([i for i, _ in indexed] == XML_RESOLVED and digest(indexed) == XML_PIN,
            ("conditional XML reports changed", len(indexed), digest(indexed)))


# The reference catalog is built from declarations, independently of the
# parser's inferred descriptors. No upstream function bodies are needed.
DDL = """
CREATE EXTENSION citext;
CREATE EXTENSION hstore;
CREATE EXTENSION ltree;
CREATE TYPE mood AS ENUM ('sad','ok','happy');
CREATE TYPE rainbow AS ENUM ('red','orange','yellow','green','blue','purple');
CREATE TYPE planets AS ENUM ('venus','earth','mars');
CREATE TYPE bogus AS ENUM ('good');
CREATE TYPE bogon AS ENUM ('good');
CREATE DOMAIN hstestdom1 AS integer NOT NULL DEFAULT 0;
CREATE TYPE testhstore0 AS (a integer,b text,c numeric,d float8);
CREATE TYPE testhstore1 AS (a integer,b text,c numeric,d float8,e hstestdom1);
CREATE TYPE jpop AS (a text,b int,c timestamp);
CREATE TYPE jpop2 AS (a int,b json,c int,d int);
CREATE DOMAIN js_int_not_null AS int NOT NULL;
CREATE DOMAIN js_int_array_1d AS int[] CHECK(array_length(VALUE, 1) = 3);
CREATE DOMAIN js_int_array_2d AS int[][] CHECK(array_length(VALUE, 2) = 3);
CREATE TYPE j_unordered_pair AS (x int,y int);
CREATE DOMAIN j_ordered_pair AS j_unordered_pair CHECK((value).x <= (value).y);
CREATE TYPE jsrec AS (i int,ia int[],ia1 int[],ia2 int[][],ia3 int[][][],ia1d js_int_array_1d,
  ia2d js_int_array_2d,t text,ta text[],c char(10),ca char(10)[],ts timestamp,js json,jsb jsonb,
  jsa json[],rec jpop,reca jpop[]);
CREATE TYPE jsrec_i_not_null AS (i js_int_not_null);
CREATE TYPE testtype1 AS (a int,b int);
CREATE TYPE testtype2 AS (a smallint,b bool);
CREATE TYPE testtype3 AS (a int,b text);
CREATE TYPE testtype4 AS (a int,b point);
CREATE TYPE testtype5 AS (a int);
CREATE TYPE testtype6 AS (a int,b point);
"""
ROUTINES = """pg_stat_statements_reset pg_stat_statements_info functest_a_1 functest_b_3 functest_c_3
functest_f_2 functest_s_1 functest_s_2 functest_s_3 functest_s_3a functest_s_10 functest_s_13 functest_s_15
functest_s_16 ptest1 ptest1s ptest8 func_with_set_params unreserved_test""".split()


def install(db):
    from psycopg.sql import SQL, Identifier
    db.execute(DDL)
    # Only the visible routine name or zero-argument signature is relevant
    # to a regproc/regprocedure input. These functions are never invoked.
    for name in ROUTINES:
        db.execute(SQL("CREATE FUNCTION public.{}() RETURNS integer LANGUAGE SQL AS 'SELECT 1'").format(Identifier(name)))
    db.execute("SET search_path=pg_catalog, public")
    require(dict(db.execute("SELECT extname, extversion FROM pg_extension WHERE extname <> 'plpgsql'")) ==
            EXTENSIONS and db.execute("SHOW xmloption").fetchone() == ("content",), "stock extension configuration")
    symbols = db.execute("""
        SELECT 'opno',o.oid,'operator',o.oprname,ARRAY[l.typname,r.typname],t.typname
          FROM pg_operator o JOIN pg_type l ON l.oid=o.oprleft JOIN pg_type r ON r.oid=o.oprright
          JOIN pg_type t ON t.oid=o.oprresult
        UNION ALL SELECT 'funcid',p.oid,'routine',p.proname,
          ARRAY(SELECT z.typname FROM unnest(p.proargtypes) WITH ORDINALITY u(ty,idx)
                JOIN pg_type z ON z.oid=u.ty ORDER BY u.idx),t.typname
          FROM pg_proc p JOIN pg_type t ON t.oid=p.prorettype""")
    return {(key, str(oid)): [kind, n, types, result] for key, oid, kind, n, types, result in symbols}


def objects(db):
    """Read the reference catalog by identity, including domain and array fields."""
    defs = {}
    for name, version in EXTENSIONS.items():
        defs[name] = dict(name=name, kind="extension", version=version)
    defs["xml"] = dict(kind="xml", name="xml", mode="content")
    for n, attrs in db.execute("""
        SELECT t.typname, json_agg(json_build_object('name',a.attname,'pgType',u.typname,
               'typmod', a.atttypmod,'collation',c.collname) ORDER BY a.attnum)
          FROM pg_type t JOIN pg_attribute a ON a.attrelid=t.typrelid AND a.attnum>0
          JOIN pg_type u ON u.oid=a.atttypid LEFT JOIN pg_collation c ON c.oid=a.attcollation
         WHERE t.typnamespace='public'::regnamespace AND t.typtype='c' GROUP BY t.typname"""):
        defs[n] = dict(kind="composite", name=n, fields=attrs, domainBase=None)
    for n, base, required, constraint in db.execute("""
        SELECT t.typname,b.typname,t.typnotnull,pg_get_expr(c.conbin,0)
          FROM pg_type t JOIN pg_type b ON b.oid=t.typbasetype
          LEFT JOIN pg_constraint c ON c.contypid=t.oid
         WHERE t.typnamespace='public'::regnamespace AND t.typtype='d'"""):
        if base in defs and defs[base]["kind"] == "composite":
            defs[n] = dict(defs[base], name=n, domainBase=base)
        else:
            dim = None
            if constraint:
                match = re.fullmatch(r"\(array_length\(VALUE, ([12])\) = 3\)", constraint)
                require(match, constraint)
                dim = int(match[1])
            defs[n] = dict(kind="domain", name=n, base=base, notNull=required, lengthThreeOn=dim)
    for n, labels in db.execute("""
        SELECT t.typname,array_agg(e.enumlabel ORDER BY e.enumsortorder)
          FROM pg_type t JOIN pg_enum e ON e.enumtypid=t.oid
         WHERE t.typnamespace='public'::regnamespace GROUP BY t.typname"""):
        defs[n] = dict(kind="enum", name=n, labels=labels)
    return defs


def native(db, symbols, sql):
    # Only pinned, reviewed SELECTs are stored as views. Rewriting exposes
    # type OIDs, modifiers and declared signatures without executing any rows.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW cast_demo AS " + sql)
        rows = db.execute("""
            SELECT a.attname,t.typname,a.atttypmod,c.collname,w.ev_action::text
              FROM pg_rewrite w JOIN pg_attribute a ON a.attrelid=w.ev_class AND a.attnum>0
              JOIN pg_type t ON t.oid=a.atttypid LEFT JOIN pg_collation c ON c.oid=a.attcollation
             WHERE w.ev_class='pg_temp.cast_demo'::regclass AND w.rulename='_RETURN'
             ORDER BY a.attnum""").fetchall()
        tree = rows[0][-1]
        calls = [symbols[k] for k in re.findall(r":(opno|funcid) ([0-9]+)", tree)]
        return dict(columns=[list(x[:-1]) for x in rows], calls=calls)


def sql_name(typ, mod):
    if typ in ("bpchar", "_bpchar"):
        return f"char({mod - 4})" + ("[]" if typ.startswith("_") else "")
    require(mod == -1, (typ, mod))
    if typ.startswith("_"):
        return ("integer" if typ == "_int4" else typ[1:]) + "[]"
    return "int32" if typ == "int4" else typ


def compare(objects, row, actual):
    plan = row["staticContract"]
    require(row["status"] == plan["status"] == "valid" and row["profile"] == PROFILE and
            row["evidence"] == "declarative-derivation" and row["typePrecision"] == "exact" and
            row["catalogUnchanged"] and "diagnostic" not in row and plan["kind"] == "select-cast-actions"
            and plan["conditions"] == row["externalConditions"] and len(plan["conditions"]) == 3, row)
    require(plan["requires"] and plan["descriptor"] and type(plan["returnsSet"]) is bool, plan)
    for needed in plan["requires"]:
        if needed["kind"] == "routine":
            require(needed["name"] in ROUTINES and type(needed["zeroArgumentsRequired"]) is bool, needed)
        else:
            require(objects.get(needed["name"]) == needed, needed)
    binding = plan["binding"]
    if binding:
        require([binding[k] for k in ("kind", "name", "arguments", "result")] == actual["calls"][0],
                (binding, actual))
    columns = actual["columns"]
    require(plan["descriptor"] == [dict(name=n, pgType=t, typmod=m, collation=c) for n, t, m, c in columns]
            and row["outputCollations"] == [x[3] for x in columns], (plan, columns))
    for claimed, (n, t, m, _) in zip(row["outputColumns"], columns, strict=True):
        require(claimed["name"] == n and claimed["type"] == sql_name(t, m)
                and type(claimed["nullable"]) is bool, (claimed, columns))


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(REVIEWED, queries, forms, strict=True))
    legacy = args.baseline or args.before_type_bindings
    require(len(pairs) == 431 and len(RESOLVED) == 371 and digest(pairs) == (PAIRS if legacy else LIST_PAIRS),
            "cast cohort drift")
    trees = [item["ast"] for item in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == (TREES if legacy else LIST_TREES), "cast projection AST drift")
    indexed = list(zip(REVIEWED, rows, strict=True))
    if not args.baseline:
        verify_changed([(i, r) for i, r in indexed if i not in HELD])
        verify_xml([(i, r) for i, r in indexed if i in XML_RESOLVED])
        if not args.before_type_bindings:
            import check_type_bindings_cli as bindings
            from check_expression_resolution_cli import restore_expressions
            indexed = restore_expressions(indexed, 31)
            indexed = bindings.restore(indexed, bindings.CASTS)
    prior = [r if args.baseline or i in HELD else previous(i, r) for i, r in indexed]
    require(digest(prior) == PRIOR, ("prior cast reports changed", digest(prior)))
    initial = {}
    for i, sql, form in pairs:
        if i not in HELD:
            state = "00000" if i in XML_RESOLVED else "42883" if i in MISSING_CALLS else "42704"
            require(observe(db, sql) == observe(db, form) == state, ("initial cast", i))
            initial[i] = state
    names = install(db)
    defs = objects(db)
    records = []
    for (i, sql, form), row in zip(pairs, rows, strict=True):
        if i in HELD:
            continue
        result = native(db, names, sql)
        require(result == native(db, names, form), ("cast spelling drift", i, result))
        if not args.baseline:
            compare(defs, row, result)
        records.append(dict(index=i, sql=sql, canonical=form, initial=initial[i], native=result, static=row))
    observed = digest([(r["index"], r["initial"], r["native"]) for r in records])
    require(observed == NATIVE, ("native cast bindings changed", observed))
    controls(args, path, db, names, defs)
    return records


def controls(args, path, db, names, defs):
    projected = """SELECT ia FROM json_populate_record(NULL::jsrec, '{"ia": [[1],[2,3]]}') AS p"""
    reference = "SELECT pg_get_functiondef('functest_a_1'::regproc)"
    good = [
        "SELECT 'A'::varchar < 'b'::citext AS less",
        "SELECT '12'::citext::bigint = 12",
        "SELECT regexp_matches('abc'::citext, '(a)') = ARRAY['a']",
        "SELECT 'a=>1,b=>2'::hstore - ARRAY[['a'],['b']]",
        "SELECT 'a.b'::ltree || 'c'::text",
        "SELECT enum_range(NULL::rainbow)",
        "SELECT row(1,true)::testtype2 *<> row(1,false)::testtype2",
        "SELECT row(1,2)::testtype1 < row(2)::testtype5",
        "SELECT xml '<doc/>' IS DOCUMENT",
        projected, reference,
    ]
    skipped = [
        ("SELECT 'abc'::citext::path <> '((1,2),(3,4))'::path", "42883"),
        ("SELECT substring('abc'::citext for 'x') = 'a'", "22P02"),
        ("SELECT 'abc'::varchar = 'abc'::citext WHERE TRUE", "00000"),
        ("SELECT enum_last('ultraviolet'::rainbow)", "22P02"),
        ("SELECT enum_range(NULL::rainbow, NULL::mood)", "42883"),
        ("SELECT row(1)::testtype1 < row(2)::testtype1", "42846"),
        ("SELECT missing FROM json_populate_record(NULL::jsrec, '{}') q", "42703"),
        ("SELECT ia FROM json_populate_record(NULL::jsrec, '{broken}') q", "22P02"),
        ("SELECT 'a'::other.citext = 'a'::varchar", "3F000"),
    ]
    sqls = good + [s for s, _ in skipped]
    forms, rows = paired(args.binary, path, EMPTY, sqls)
    triples = list(zip(range(len(sqls)), sqls, forms, strict=True))
    for i, sql, form in triples:
        if i < len(good):
            actual = native(db, names, sql)
            require(actual == native(db, names, form), (sql, actual))
            if not args.baseline:
                compare(defs, rows[i], actual)
        else:
            state = skipped[i - len(good)][1]
            require(observe(db, sql) == observe(db, form) == state and rows[i].get("profile") != PROFILE,
                    (sql, state, observe(db, sql), rows[i]))
    if not args.baseline:
        direct(args.binary, path, triples[:len(good)], rows[:len(good)])
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), good) == (forms[:len(good)], rows[:len(good)]),
            "unexpected raw-variable behavior")
    for schema in [dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, typeCatalog={}),
                   dict(tables=[dict(name="x", columns=[])])]:
        for r in paired(args.binary, path, schema, good)[1]:
            require(r.get("profile") != PROFILE, (schema, r))
    # The same identifier now designates a different row layout.
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA shadowed")
        db.execute("CREATE TYPE shadowed.jsrec AS (ia text)")
        db.execute("SET LOCAL search_path=shadowed,pg_catalog,public")
        for sql in (projected, forms[good.index(projected)]):
            require(native(db, names, sql)["columns"] == [["ia", "text", -1, "default"]], sql)
    # By-name regproc input becomes ambiguous in the presence of an overload.
    for sql in (reference, forms[good.index(reference)]):
        with db.transaction(force_rollback=True):
            db.execute("CREATE FUNCTION public.functest_a_1(int) RETURNS int LANGUAGE SQL AS 'SELECT 1'")
            require(observe(db, sql) == "42725", sql)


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
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during cast checks")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  extensions=EXTENSIONS, pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE,
                  records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("431 reviewed casts, 371 paired projections in two catalogs", dict(counts))


if __name__ == "__main__":
    main()
