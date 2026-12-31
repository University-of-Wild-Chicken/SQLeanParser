#!/usr/bin/env python3
"""Check SELECT derivations on visible stock relations without executing the queries."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_catalog_select_cli import inventory
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-catalog-projection-v0.1"
REVIEWED = ids("""
    15352-15353 18144 18179-18180 18763 18941 19070-19071 19073 19079-19082 19185 19210
    19283-19285 19674 19992 20900-20903 21008-21015 21238-21239 21301-21302 21313 21509
    21554 21653 21948-21950 21962-21963 21966-21976 21983 21987 21989-21992 21994-22005
    22014 22459 23365 23407 23426 25150 25182 34641 35316-35325 35332-35337 36263-36265
    36386-36387 36471-36472 36587-36594 36596-36604 36950 36961
""")
RESOLVED = ids("""
    18144 18179-18180 19070-19071 19073 19080-19082 19210 19283-19285 19674 19992 20900
    20902-20903 21008-21015 21238-21239 21301-21302 21313 21653 21948-21950 21966-21970
    21973-21976 21983 21990-21991 21994-21998 22000-22005 22459 23365 23407 36265 36587
    36590-36594 36597-36601 36604
""")
PAIRS = "740a60d6169c08a1065eb375c18bc346fee0a7cc387d859e840417fffa19dc5d"
TREES = "0d8bf104b0a2af7927d5f116c4e027bc0a36906718cbd9d21836bd0144a73ce9"
# Current syntax distinguishes comma-separated FROM items from CROSS JOIN.
LIST_PAIRS = "fb06030aae1936cda08695f33cfe68d82784810509a4ca9e4ddeaca7964a7b56"
LIST_TREES = "f4ade648d9289d050371e514409767c57ac27a84791b6159ec066ad1c6319295"
PRIOR = "e072444c5fe4b9330ff8ac872a38f793aabd4a0c5fb3ce6577df1475c6ce9a4a"
CURRENT = "41a42e8d9c7989020f843bd1326c3b55e150f613509c45e8aca8ee3a0da94d89"
NATIVE = "f38eb8ef5397808682f4098ff8fed51cfa6de6e5afe43627fb386a9becf7cce1"
ATTRIBUTES = "535c73576936952fbf5f97d189a154dabcf208125f80972c7ace6c03bc00d88d"
OIDS = {"name": 19, "bool": 16, '"char"': 18, "oid": 26, "bigint": 20, "smallint": 21,
        "regclass": 2205, "regtype": 2206, "text": 25, "bit(32)": 1560, "aclitem[]": 1034,
        "aclitem": 1033, "regproc": 24, "pg_node_tree": 194}
COLLATIONS = {None: 0, "C": 950, "default": 100}


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in RESOLVED}


def previous(index):
    grouping = index == 36950
    message = ("Grouping over system relations needs a system catalog snapshot" if grouping else
               "Supply all stock system relation fields, effective visibility, and an unshadowed pg_catalog function environment")
    return dict(assurance="declarative", diagnostic=dict(code="system_catalog_snapshot", message=message),
                evidence="none", profile=("sqlean-basic-select-v0.37" if grouping else
                                          "sqlean-pg16-system-catalog-v0.1"), status="unsupported")


def verify_changed(indexed):
    require([i for i, r in indexed] == RESOLVED and digest(indexed) == CURRENT,
            "changed stock projection results")


def inspect(row):
    plan = row["staticContract"]
    require(row["status"] == "valid" and row["profile"] == PROFILE and row["evidence"] == "declarative-derivation"
            and row["typePrecision"] == "exact" and row["catalogUnchanged"] and "diagnostic" not in row
            and plan["status"] == "valid" and plan["kind"] == "select-catalog-projection"
            and plan["schema"] == "pg_catalog" and plan["relations"]
            and len(set(plan["relations"])) == len(plan["relations"])
            and plan["conditions"] == row["externalConditions"] and len(plan["conditions"]) == 3, row)


def attributes(db, sql, width):
    # Parse/Describe lacks collation OIDs. A view records all attribute
    # identities without evaluating the expression. Override duplicate labels.
    labels = ", ".join("v" + str(i) for i in range(width))
    with db.transaction(force_rollback=True):
        db.execute(f"CREATE TEMP VIEW cat_projection({labels}) AS " + sql)
        return db.execute("""SELECT atttypid, atttypmod, attcollation FROM pg_attribute
                              WHERE attrelid='pg_temp.cat_projection'::regclass AND attnum>0
                              ORDER BY attnum""").fetchall()


def describe(row, native, attrs):
    inspect(row)
    cols = [[c["name"], OIDS[c["type"]], 32 if c["type"] == "bit(32)" else -1] for c in row["outputColumns"]]
    require(native == ["00000", cols] and
            attrs == [(oid, mod, COLLATIONS[coll])
                      for (_, oid, mod), coll in zip(cols, row["outputCollations"], strict=True)],
            (row, native, attrs))


def replay(args, path, db):
    from check_select_obligations_cli import native
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(REVIEWED, queries, forms, strict=True))
    legacy = args.baseline
    require(len(pairs) == 125 and digest(pairs) == (PAIRS if legacy else LIST_PAIRS),
            "catalog query or rendering changed")
    trees = [doc["ast"] for doc in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == (TREES if legacy else LIST_TREES), "catalog AST drift")
    require(digest([previous(i) for i in REVIEWED]) == PRIOR, "historical SELECT inventory drift")
    if args.baseline:
        require(digest(rows) == PRIOR, "baseline results changed")
    else:
        verify_changed([(i, r) for i, r in zip(REVIEWED, rows, strict=True) if i in RESOLVED])
    observed, views, decided, data = [], [], [], []
    for (i, sql, form), row in zip(pairs, rows, strict=True):
        desc = native(db, sql)
        require(native(db, form) == desc, (i, sql, desc))
        observed.append([i, desc])
        attrs = None
        if desc[0] == "00000":
            attrs = attributes(db, sql, len(desc[1]))
            require(attributes(db, form, len(desc[1])) == attrs, (i, sql))
            views.append([i, attrs])
        if not args.baseline and i in RESOLVED:
            describe(row, desc, attrs)
            decided.append(((i, sql, form), row))
        elif not args.baseline:
            from check_system_sources_cli import INDICES, inspect, previous as earlier
            require(i in INDICES and earlier(row) == previous(i) and row["externalConditions"], (i, row))
            require((row["status"], row.get("diagnostic", {}).get("code")) ==
                    (("valid", None) if desc[0] == "00000" else ("invalid", "postgresql." + desc[0])), row)
            inspect(row, dict(state=desc[0], columns=desc[1], attributes=attrs))
            decided.append(((i, sql, form), row))
        else:
            require(row == previous(i), (i, row))
        data.append(dict(index=i, sql=sql, canonical=form, native=desc, attributes=attrs, static=row))
    require(digest(observed) == NATIVE and digest(views) == ATTRIBUTES, "PostgreSQL descriptors changed")
    if decided:
        direct(args.binary, path, [p for p, r in decided], [r for p, r in decided])
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries)[1] == rows, "raw parser drift")
    return data


def controls(binary, path, db):
    from check_select_obligations_cli import native
    from check_pg_system_catalog_cli import SHADOW, OTHER
    read = "SELECT relname FROM pg_class"
    qualified = "SELECT relname FROM pg_catalog.pg_class"
    queries = [read, qualified,
               "SELECT c.relname, n.nspname FROM pg_class c JOIN pg_namespace n ON c.relnamespace = n.oid",
               "SELECT relnamespace, count(*) FROM pg_class GROUP BY relnamespace",
               "SELECT count(*) FROM pg_class"]
    forms, rows = paired(binary, path, EMPTY, queries)
    for i, (sql, form, row) in enumerate(zip(queries, forms, rows, strict=True)):
        require(row["staticContract"]["relations"] ==
                (["pg_class", "pg_namespace"] if i == 2 else ["pg_class"]), (sql, row))
        for text in (sql, form):
            desc = native(db, text)
            describe(row, desc, attributes(db, text, len(desc[1])))

    # The compact profile must not replace a supplied binding or
    # disregard a malformed or more informative schema.
    for schema in (dict(EMPTY, postgresSystemCatalog={}), dict(EMPTY, rawModeVariables=["x"]),
                   dict(EMPTY, routineRegistry=dict(searchPath=["public"], definitions=[])),
                   dict(tables=[OTHER])):
        for row in paired(binary, path, schema, queries[:2])[1]:
            require(row["profile"] != PROFILE and row["status"] == "unsupported", row)
    shadow = dict(SHADOW, columns=[dict(name="relname", type="bigint")])
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA app")
        db.execute("CREATE TABLE app.pg_class (relname bigint)")
        db.execute("SET LOCAL search_path=app,pg_catalog")
        forms, rows = paired(binary, path, dict(tables=[shadow]), queries[:2])
        require(rows[0]["profile"] != PROFILE and rows[0]["status"] == "valid" and
                rows[0]["outputColumns"][0]["type"] == "bigint" and rows[1]["status"] == "unsupported", rows)
        for text, form, oid in zip(queries[:2], forms, (20, 19), strict=True):
            require(native(db, text) == native(db, form) == ["00000", [["relname", oid, -1]]], text)

    held = ["SELECT nonexisting_att FROM pg_class", "SELECT relname FROM pg_class FOR UPDATE"]
    forms, (missing, locked) = paired(binary, path, EMPTY, held)
    require(missing["status"] == "invalid" and missing["diagnostic"]["code"] == "postgresql.42703"
            and missing["systemSource"]["rule"] == "binding" and missing["externalConditions"]
            and native(db, held[0]) == native(db, forms[0]) == ["42703", []], missing)
    require(locked["status"] == "valid" and locked["profile"] != PROFILE
            and locked["priorDiagnostic"]["code"] == "system_catalog_snapshot"
            and locked["catalogQueryContext"] and locked["externalConditions"]
            and locked["outputColumns"] == [dict(name="relname", type="name", nullable=False)]
            and native(db, held[1]) == native(db, forms[1]) == ["00000", [["relname", 19, -1]]], locked)
    cte = "WITH pg_class AS (SELECT 1 AS relname) SELECT relname FROM pg_class"
    forms, rows = paired(binary, path, EMPTY, [cte])
    require(rows[0]["status"] == "valid" and rows[0]["profile"] != PROFILE and
            rows[0]["outputColumns"][0]["type"] == "int32" and
            native(db, cte) == native(db, forms[0]) == ["00000", [["relname", 23, -1]]], rows)
    # The returned text inherits the input collation on the two-argument
    # description overload. Only the one-argument overload uses the default.
    queries = ["SELECT obj_description(oid, 'pg_class') FROM pg_class",
               "SELECT shobj_description(oid, 'pg_database') FROM pg_class",
               "SELECT obj_description(oid) FROM pg_class",
               "SELECT pg_get_expr(adbin, adrelid) FROM pg_attrdef JOIN pg_class ON adrelid = pg_class.oid"]
    forms, rows = paired(binary, path, None, queries)
    for query, form, row, coll in zip(queries, forms, rows, ("C", "C", "default", "C"), strict=True):
        require(row["status"] == "valid" and row["outputCollations"] == [coll], (query, row))
        for sql in (query, form):
            require(attributes(db, sql, 1) == [(25, -1, COLLATIONS[coll])], sql)
    # These upstream initial-catalog projections used to report the default
    # collation for their final text column. Verify every attribute.
    texts = corpus()
    originals = [texts[i] for i in (19185, 36263, 36264)]
    forms, rows = paired(binary, path, None, originals)
    for query, form, row in zip(originals, forms, rows, strict=True):
        require(row["status"] == "valid" and row["outputCollations"][-1] == "C", row)
        for sql in (query, form):
            desc = native(db, sql)
            require(desc[0] == "00000", (sql, desc))
            attrs = attributes(db, sql, len(desc[1]))
            require([attr[2] for attr in attrs] == [COLLATIONS[c] for c in row["outputCollations"]], row)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as temp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015 and inventory(db) == 1358, "stock descriptor inventory drift")
        path = Path(temp) / "schema.json"
        cases = replay(args, path, db)
        if not args.baseline:
            controls(args.binary, path, db)
    require(sha256(args.binary.read_bytes()).hexdigest() == h, "parser drift")
    counts = Counter(r["static"]["status"] for r in cases)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015,
                  pairsSha256=PAIRS, treesSha256=TREES, counts=counts, cases=cases)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("125 catalog SELECTs in source and canonical form", dict(counts))


if __name__ == "__main__":
    main()
