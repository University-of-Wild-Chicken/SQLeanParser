#!/usr/bin/env python3
"""Replay literal extension calls and inspect PostgreSQL's resolved operator and routine identities."""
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

PROFILE = "sqlean-pg16-extension-projection-v0.1"
EXTENSIONS = dict(citext="1.6", cube="1.5", hstore="1.8", ltree="1.2", seg="1.4")
# Sorted unique source indices for every SELECT with a prior first diagnostic of cast_type.
REVIEWED = ids("""
    15364 15370 15380 15439 15454-15459 15461-15466 15469-15481 15491-15497 15508-15521
    15536-15537 15539-15541 15543 15545-15546 15582 15586 15593-15616 15618-15622 15625-15627
    15631-15640 15643-15649 15662-15667 15669-15670 15674-15675 15686-15690 15696-15711
    15715-15717 15751-15752 15760-15762 15766 15777-15780 15782-15785 15794-15804 15821-15828
    15844-15851 15869-15870 15882-15893 15897-15900 15908 15949-15950 15956-15969 15972
    16002-16009 16019 16022-16027 16051-16052 16055-16077 16079-16158 16162-16165 16167-16168
    16185-16187 16227-16230 16232-16233 16241-16246 16249 16307 16334-16337 16340-16342
    16352-16362 16365 16375 16379 16390-16397 16410-16415 16446-16451 16477-16478 16480-16482
    17341 18054-18060 18947 19036 19038-19041 19046-19049 19088-19092 19102 19118-19166
    19541-19545 19550-19589 19594-19602 19617-19618 19625-19638 19662-19665 19866 19890-19893
    19942 19950-19960 20307-20309 20339-20366 20423 20497-20514 20567 20570-20572 20577-20578
    20851-20854 20856 20858-20860 20865-20868 20972-20974 21374-21391 21650 21775-21784
    21828-21836 21849-21856 21858 21878-21882 21898-21905 21913-21917 22021 22027-22029
    22031-22036 22126-22132 22212-22213 22238-22241 22303-22308 22329-22330 22338-22343
    22615-22618 22694-22695 22699 22701-22702 22965-22967 23005-23007 23025-23027 23184-23187
    23191-23194 23204 23425 23433-23435 23438 23451 23602-23605 23649-23650 23652 23695-23699
    23761-23763 25170 25185 32612 32627 32667 32670-32672 32695-32703 32706-32716 32722-32723
    32728-32738 32740-32742 32842 32865-32868 32895-32898 33224-33234 33442 33446 34293-34296
    34299 34487 34555 34619-34620 34674-34675 34922-34936 35010 35038 35201 35203 35354-35367
    35383-35384 35387 35392 36177-36180 36240 36290-36299 36303-36304 36402-36403 36414-36415
    36500-36503 36631-36633 36635-36680 36732-36735 37222 37796-37799
""")
RESOLVED = ids("""
    15439 15469-15481 15491-15497 15508-15521 15536-15537 15539-15541 15543 15545-15546 15582
    15586 15593-15616 15618-15622 15625-15627 15631-15640 15643-15649 15669-15670 15686-15690
    15696-15711 15715-15717 15751-15752 15760-15762 15766 15821-15828 15844-15851 15869-15870
    15908 15949 15956 15958 15960-15963 15965 15967-15969 16002-16007 16009 16022-16027
    16056-16062 16064-16066 16068 16070-16073 16075 16079-16156 16162-16165 16167-16168
    16185-16187 16249 16307 16352-16362 16390-16397 16412-16415 16446-16447 16449 16451 18947
    19036 19038-19041 19118-19166 19541-19545 19550-19589 19594-19602 19617-19618 19625-19638
    19890-19893 20851-20854 20856 20858-20860 21828-21836 21878-21882 21898-21905 22021
    22027-22029 22031-22036 22126-22132 22238-22241 22303-22308 22329-22330 22342-22343
    23184-23187 23191-23194 32612 32695-32698 32700-32702 32706-32711 32716 32722-32723
    32728-32736 32740-32742 32896-32898 34922-34925 34927-34929 34931-34936 35354-35357
    35359-35362 35364-35367 36732-36735
""")
PAIRS = "067427eb949fdbb2925a40b6b19303928c49fc30dab7a97a93d810c9f6969ac0"
TREES = "b4b2409a25f6f1eb559e0002fc4468d65a2d465ab3f2ba911ecacab5c6cb292f"
# Current syntax distinguishes comma-separated FROM items from CROSS JOIN.
LIST_PAIRS = "ace86e317d80b8ace0496ca63eae531afd9c5febb68e947bf16f2ae76bce2b28"
LIST_TREES = "1a27f23bd434fa0b4ab92df3c22cb8667136f9795de23be961ce01645b5256c2"
PRIOR = "8a9f1e5f0937da2effcc3b96e75d3c64fd79136b20e8a2b5f23a92ea47b5e91a"
CURRENT = "e1c39b1103c3c40cb032e66631d451c254e43fff0626e2c4b7fc4fdfe83c2c92"
NATIVE = "ff8b02f282af79af1b8ada7b68fd552090aa99c64aabdd0190307fbfb93c801e"


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in RESOLVED}


def previous(i):
    require(i in RESOLVED, i)
    return dict(assurance="declarative",
                diagnostic=dict(code="cast_type", message="Cast target is outside the concrete PostgreSQL scalar profile"),
                evidence="none", profile="sqlean-basic-select-v0.37", status="unsupported")


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED and digest(indexed) == CURRENT,
            ("conditional extension reports changed", digest(indexed)))


def install(db):
    from psycopg.sql import Identifier, SQL
    db.execute("SET search_path=pg_catalog, public")
    for name in EXTENSIONS:
        db.execute(SQL("CREATE EXTENSION {} WITH SCHEMA public").format(Identifier(name)))
    require(dict(db.execute("SELECT extname, extversion FROM pg_extension WHERE extname <> 'plpgsql'")) ==
            EXTENSIONS, "stock extension versions")
    # A pg_proc OID need not differ from a pg_operator OID. Preserve the
    # system catalog in each key and retain argument order, even for casts.
    symbols = db.execute("""
        SELECT 'opno', o.oid, 'operator', o.oprname, ARRAY[l.typname,r.typname], t.typname
          FROM pg_operator o JOIN pg_type l ON l.oid=o.oprleft JOIN pg_type r ON r.oid=o.oprright
          JOIN pg_type t ON t.oid=o.oprresult
        UNION ALL
        SELECT 'funcid', p.oid, 'routine', p.proname,
          ARRAY(SELECT z.typname FROM unnest(p.proargtypes) WITH ORDINALITY u(ty,idx)
                JOIN pg_type z ON z.oid=u.ty ORDER BY u.idx), t.typname
          FROM pg_proc p JOIN pg_type t ON t.oid=p.prorettype WHERE NOT p.proretset""")
    return {(key, str(oid)): [kind, name, [spelling(x) for x in args], spelling(result)]
            for key, oid, kind, name, args, result in symbols}


def spelling(typ):
    return typ[1:] + "[]" if typ in ("_ltree", "_lquery", "_text") else typ


def native(db, symbols, sql):
    # Only use a pinned, single, FROM-free projection. Storing a temporary
    # view preserves the transformer's OIDs and collation without executing it.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW ext_projection AS " + sql)
        result, = db.execute("""
            SELECT a.attname,t.typname,a.atttypmod,c.collname,w.ev_action::text
              FROM pg_rewrite w
              JOIN pg_attribute a ON a.attrelid=w.ev_class AND a.attnum>0
              JOIN pg_type t ON t.oid=a.atttypid
              LEFT JOIN pg_collation c ON c.oid=a.attcollation
             WHERE w.ev_class='pg_temp.ext_projection'::regclass AND w.rulename='_RETURN'""").fetchall()
        name, label, modifier, coll, tree = result
        calls = [symbols[key] for key in re.findall(r":(opno|funcid) ([0-9]+)", tree)]
        return dict(name=name, type=spelling(label), modifier=modifier, collation=coll, calls=calls)


def compare(row, actual):
    plan = row["staticContract"]
    require(row["status"] == plan["status"] == "valid" and row["profile"] == PROFILE and
            row["evidence"] == "declarative-derivation" and row["typePrecision"] == "exact" and
            row["catalogUnchanged"] and "diagnostic" not in row and
            plan["kind"] == "select-extension-projection" and plan["extension"] in EXTENSIONS and
            plan["conditions"] == row["externalConditions"] and len(plan["conditions"]) == 3, row)
    expected = [[plan["application"], plan["name"], plan["argumentTypes"], plan["resultType"]]]
    nullable = (plan["name"] == "->" and plan["resultType"] == "text") or plan["name"] == "regexp_match"
    outer = plan["outer"]
    if outer and outer["kind"] == "comparison":
        require(plan["resultType"] == outer["operandType"], plan)
        operand = outer["operandType"]
        # The concrete text[] comparison instantiates the polymorphic
        # anyarray comparison in pg_operator.
        declared = "anyarray" if operand == "text[]" else operand
        expected.insert(0, ["operator", outer["name"], [declared, declared], "bool"])
    elif outer:
        require(outer == dict(kind="null-test"), plan)
        nullable = False
    if plan["name"] == "cube_enlarge":
        expected.append(["routine", "float8", ["int4"], "float8"])
    require(expected == actual["calls"] and actual["modifier"] == -1, (plan, actual))
    typ = {"int4": "int32", "float8": "double precision"}.get(actual["type"], actual["type"])
    require(row["outputColumns"] == [dict(name=actual["name"], type=typ, nullable=nullable)] and
            row["outputCollations"] == [actual["collation"]], (row, actual))


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(REVIEWED, queries, forms, strict=True))
    legacy = args.baseline or args.before_cast_actions or args.before_type_bindings
    require(len(pairs) == 991 and len(RESOLVED) == 560 and digest(pairs) == (PAIRS if legacy else LIST_PAIRS),
            "extension cohort drift")
    trees = [item["ast"] for item in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == (TREES if legacy else LIST_TREES), "extension AST drift")
    resolved = set(RESOLVED)
    selected = [(i, row) for i, row in zip(REVIEWED, rows, strict=True) if i in resolved]
    if not args.baseline:
        verify_changed(selected)
        if not args.before_cast_actions:
            import check_cast_actions_cli as casts
            require(set(casts.REVIEWED) == set(REVIEWED) - resolved, "cast diagnostic cohort drift")
            # Verify the complete follow-up separately before reconstructing
            # its earlier deferrals for the 991-row historical digest.
            revised = set(casts.RESOLVED)
            indexed = list(zip(REVIEWED, rows, strict=True))
            casts.verify_changed([(i, row) for i, row in indexed if i in revised])
            if not args.before_type_bindings:
                import check_type_bindings_cli as bindings
                from check_expression_resolution_cli import restore_expressions
                indexed = restore_expressions(indexed, 31)
                indexed = bindings.restore(indexed, bindings.CASTS)
            rows = [casts.previous(i, row) if i in revised else row for i, row in indexed]
    prior = [previous(i) if i in resolved and not args.baseline else row
             for i, row in zip(REVIEWED, rows, strict=True)]
    require(digest(prior) == PRIOR, ("prior extension reports changed", digest(prior)))
    prior_states = {}
    for i, sql, form in pairs:
        if i in resolved:
            state = observe(db, sql)
            require(state == observe(db, form) == "42704", (i, state))
            prior_states[i] = state
    symbols = install(db)
    records = []
    for (i, sql, form), row in zip(pairs, rows, strict=True):
        if i not in resolved:
            continue
        result = native(db, symbols, sql)
        require(result == native(db, symbols, form), (i, sql, result))
        if not args.baseline:
            compare(row, result)
        records.append(dict(index=i, sql=sql, canonical=form, initial=prior_states[i], native=result, static=row))
    observed = digest([(r["index"], r["native"]) for r in records])
    require(observed == NATIVE, ("extension view bindings changed", observed))
    controls(args, path, db, symbols)
    return records


def controls(args, path, db, symbols):
    positive = [
        "SELECT 'x'::citext = 'X'::citext AS ok",
        "SELECT 'x'::citext = 'X'::text AS ok",
        "SELECT regexp_match('abc'::citext, 'A') = ARRAY['a'] AS ok",
        "SELECT cube_enlarge('(1,2)'::cube, -1, 2)",
        "SELECT 'a.b.c'::ltree ~ 'a.*{1,3}'",
        "SELECT '1 .. 2'::seg &> '0 .. 1'::seg",
        "SELECT 'a=>b'::hstore -> 'absent'",
        "SELECT 'a=>b'::hstore -> ARRAY['a','b']",
    ]
    excluded = [
        "SELECT cube_dim('(1,2),(3)'::cube)",
        "SELECT '-.1'::seg = '0'::seg",
        "SELECT 'a'::ltree ~ '*{10,4}'",
        "SELECT 'a..b'::ltree ~ 'a.*'",
        "SELECT 'malformed'::hstore -> 'key'",
        "SELECT 'a'::citext = 'a'::citext WHERE true",
        "SELECT null::citext = 'a'",
        "SELECT 'a'::other.citext = 'a'",
        "SELECT 'a'::ltree @ 'a\t& b'::ltxtquery",
        "SELECT 'a'::ltree @ '" + "x" * 256 + "'::ltxtquery",
    ]
    queries = positive + excluded
    forms, rows = paired(args.binary, path, EMPTY, queries)
    cases = list(zip(range(len(queries)), queries, forms, strict=True))
    for i, query, form in cases:
        row = rows[i]
        if i < len(positive):
            answer = native(db, symbols, query)
            require(answer == native(db, symbols, form), (query, answer))
            if not args.baseline:
                compare(row, answer)
        else:
            state = observe(db, query)
            require(state == observe(db, form) and row.get("profile") != PROFILE, (query, state, row))
            require((state == "00000") == (i - len(positive) in (5, 6)), (query, state))
    if not args.baseline:
        direct(args.binary, path, cases[:len(positive)], rows[:len(positive)])
    # The extension remains installed, but the type name now resolves
    # to an unrelated domain. The visible cube_enlarge cannot accept it.
    for sql in (positive[3], forms[3]):
        with db.transaction(force_rollback=True):
            db.execute("CREATE SCHEMA hidden")
            db.execute("CREATE DOMAIN hidden.cube AS text")
            db.execute("SET LOCAL search_path=hidden,pg_catalog,public")
            require(observe(db, sql) == "42883", ("type shadowing", sql))
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries) == (forms, rows),
            "raw variable list affects extension decisions")
    for schema in [dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, typeCatalog={}),
                   dict(tables=[dict(name="x", columns=[])])]:
        for row in paired(args.binary, path, schema, positive)[1]:
            require(row.get("profile") != PROFILE, row)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-cast-actions", action="store_true",
                          help="after extension projections, before nested cast analysis")
    versions.add_argument("--before-type-bindings", action="store_true",
                          help="replay the checkpoint preceding the type binding profile")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        records = replay(args, Path(tmp) / "schema.json", db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during extension checks")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  extensions=EXTENSIONS, pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE,
                  records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("991 reviewed extension and type projections, 560 paired bindings in two catalogs", dict(counts))


if __name__ == "__main__":
    main()
