#!/usr/bin/env python3
"""PostgreSQL 16.15 text search lookup, Parse and Describe. Never execute the tested SELECTs."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, observe
from check_stock_call_inputs_cli import OBJECTS, INPUT, SEARCH

PROFILE = "sqlean-pg16-search-projection-v0.1"
TREE_PIN = "dbcd4515b5ec20dbc72f0b8cc88c5c3c131ec67955694601f2d8c4697019a387"
# Type OID, output type, nullable, projected collation, PostgreSQL collation OID.
TYPES = {
    "ts_lexize": (1009, "text[]", True, "default", 100),
    "to_tsvector": (3614, "tsvector", False, None, 0),
    "to_tsquery": (3615, "tsquery", False, None, 0),
    "phraseto_tsquery": (3615, "tsquery", False, None, 0),
    "ts_headline": (25, "text", False, "default", 100),
}


def fields(expr, alias):
    name = expr["name"][-1]
    args = expr["args"]
    raw = args[0]["value"]["text"]["value"]
    key = dict(kind="dictionary" if name == "ts_lexize" else "configuration", name=raw.lower())
    inputs = [key]
    if name == "ts_headline":
        inputs = fields(args[2], None)[1] + inputs
    oid, typ, nullable, coll, coll_oid = TYPES[name]
    return name, inputs, dict(name=alias or name, type=typ, nullable=nullable), coll, (oid, coll_oid)


def inventory(keys):
    snapshot = deepcopy(SEARCH)
    namespace = snapshot["textSearchState"]
    for kind, name in sorted(keys):
        if kind == "dictionary":
            namespace["dictionaries"].append(dict(id=["public", name], owned=True, template="simple", options=[]))
        else:
            namespace["configurations"].append(dict(id=["public", name], owned=True, tokens=[], mappings=[]))
    return snapshot


def check_positive(row, inputs, col, coll):
    require(row["status"] == "valid" and row["profile"] == PROFILE and row["outputColumns"] == [col]
            and row["outputCollations"] == [coll] and row["searchInputs"] == inputs
            and row["evidence"] == "declarative-derivation" and row["typePrecision"] == "exact"
            and row["externalConditions"] and row["catalogUnchanged"] and "diagnostic" not in row, row)


RESOLVED = sorted(set(OBJECTS.reviewed) - set(OBJECTS.held))
PRIOR = "668a81d1c0dd0093fe1d3097c121b91c67fdb4e696f8d64027701a4d3d744dba"


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in RESOLVED}


def previous(row):
    """Reconstruct the prerequisite without changing any original metadata."""
    plan = dict(row["staticContract"])
    del plan["binding"], plan["resolution"]
    plan.update(status="unsupported", conditions=plan["conditions"][:-1])
    return dict(assurance="declarative",
                diagnostic=dict(code="literal_input",
                                message="The selected contextual type requires additional input rules"),
                evidence="none", profile="sqlean-basic-select-v0.37", staticContract=plan, status="unsupported")


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED, "changed dictionary and configuration cohort")
    before = []
    for _, row in indexed:
        plan = row["staticContract"]
        col, coll, keys = plan["columnIfBound"], plan["collationIfBound"], plan["searchInputs"]
        check_positive(row, keys, col, coll)
        # The corpus only needs non-stock names. The bound state de-duplicates
        # repeated inputs while the application keeps their original order.
        required = {k: list(dict.fromkeys(x["name"] for x in keys if x["kind"] == k))
                    for k in ("dictionary", "configuration")}
        witness = inventory(())["textSearchState"]
        witness["dictionaries"] = [dict(id=["public", name], owned=True, template="simple", options=[])
                                   for name in required["dictionary"]]
        witness["configurations"] = [dict(id=["public", name], owned=True, tokens=[], mappings=[])
                                     for name in required["configuration"]]
        require(plan["status"] == "valid" and plan["conditions"] == row["externalConditions"]
                and plan["resolution"] == "conditional" and plan["binding"] == witness, plan)
        original = previous(row)
        check_open(original, keys, col, coll)
        before.append(original)
    require(digest(before) == PRIOR, "previous search requirements drifted")


def check_open(row, inputs, col, coll):
    plan = row["staticContract"]
    require(row["status"] == plan["status"] == "unsupported" and row["evidence"] == "none"
            and code(row) == "literal_input" and "outputColumns" not in row and "outputCollations" not in row
            and plan["kind"] == "select-text-search" and plan["requiredCatalog"] == "textSearchState"
            and plan["columnIfBound"] == col and plan["collationIfBound"] == coll
            and plan["searchInputs"] == inputs and plan["conditions"], row)


def native(db, sql, col, expected):
    from psycopg import pq
    require(observe(db, sql) == "00000", sql)
    desc = db.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK and desc.nfields == 1, sql)
    oid, coll_oid = expected
    require((desc.fname(0).decode(), desc.ftype(0), desc.fmod(0)) == (col["name"], oid, -1), sql)
    # The wire RowDescription lacks a collation OID. A temporary view exposes it
    # in pg_attribute without running the expression or calling a dictionary.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW search_projection AS " + sql)
        attr = db.execute("""SELECT attname, atttypid, atttypmod, attcollation
                              FROM pg_attribute WHERE attrelid='pg_temp.search_projection'::regclass
                              AND attnum > 0 AND NOT attisdropped""").fetchall()
        require(attr == [(col["name"], oid, -1, coll_oid)], (sql, attr))
    return attr[0]


def controls(binary, path, db, env, before_bindings):
    dictionary = dict(kind="dictionary", name="intdict")
    outer = dict(kind="configuration", name="testcfg")
    inner = dict(kind="configuration", name="hunspell_tst")
    lexize = "SELECT pg_catalog.ts_lexize('INTDICT', 'x') AS word"
    headline = "SELECT ts_headline('testcfg', 'news', to_tsquery('hunspell_tst', 'fox'))"
    examples = [
        (lexize, [dictionary], "word", "ts_lexize"),
        (headline, [inner, outer], "ts_headline", "ts_headline"),
        ("SELECT plainto_tsquery('testcfg', 'cat | dog') AS q", [outer], "q", "to_tsquery"),
        ("SELECT websearch_to_tsquery('testcfg', 'fox') AS w", [outer], "w", "to_tsquery"),
    ]
    forms, rows = paired(binary, path, env, [ex[0] for ex in examples])
    for (sql, keys, label, kind), form, row in zip(examples, forms, rows, strict=True):
        oid, typ, nullable, coll, coll_oid = TYPES[kind]
        col = dict(name=label, type=typ, nullable=nullable)
        check_positive(row, keys, col, coll)
        for q in (sql, form):
            native(db, q, col, (oid, coll_oid))

    if not before_bindings:
        # Exercise distinct names, a repeated name, case folding and a mixed
        # stock/user binding. A stock name needs no second public object.
        extra = [headline, lexize, headline.replace("hunspell_tst", "testcfg"),
                 headline.replace("hunspell_tst", "english")]
        forms, compact = paired(binary, path, EMPTY, extra)
        for q, report, names in zip(extra, compact, [["hunspell_tst", "testcfg"],
                                                    ["intdict"], ["testcfg"], ["testcfg"]], strict=True):
            binding = report["staticContract"]["binding"]
            require([v["id"][1] for v in binding["dictionaries"] + binding["configurations"]] == names,
                    (q, binding))
            bound, = paired(binary, path, dict(EMPTY, textSearchState=binding), [q])[1]
            require(bound["status"] == report["status"] == "valid"
                    and bound["outputColumns"] == report["outputColumns"]
                    and bound["outputCollations"] == report["outputCollations"], (q, report, bound))
            require(observe(db, q) == "00000", q)

    def missing(snapshot, cases):
        forms, rows = paired(binary, path, snapshot, [q for q, _ in cases])
        for (sql, name), form, row in zip(cases, forms, rows, strict=True):
            require(row["status"] == "invalid" and code(row) == INPUT and row["missingObject"] == name, row)
            for q in (sql, form):
                with db.transaction(force_rollback=True):
                    require(observe(db, q) == "42704", q)

    missing(env, [(headline.replace("testcfg", "absent_outer"), "absent_outer"),
                  (headline.replace("hunspell_tst", "absent_inner"), "absent_inner"),
                  ("SELECT ts_lexize('testcfg', 'x')", "testcfg"),
                  ("SELECT to_tsquery('intdict', 'x')", "intdict")])
    hidden = deepcopy(env)
    hidden["textSearchState"]["searchPath"] = []
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO pg_catalog")
        missing(hidden, [(lexize, "intdict"), (headline, "hunspell_tst")])

    def outside(snapshot, queries):
        for row in paired(binary, path, snapshot, queries)[1]:
            require(row["status"] == "unsupported" and code(row) == "literal_input"
                    and row["profile"] != PROFILE and "staticContract" not in row, row)

    outside(env, ["SELECT ts_lexize('public.intdict','x')", "SELECT ts_lexize('1234','x')",
                  "SELECT ts_lexize('intdict',NULL)", "SELECT ts_lexize('intdict','x') WHERE false",
                  "SELECT ts_lexize('intdict','x'), 7"])
    duplicate = deepcopy(env)
    duplicate["textSearchState"]["dictionaries"] *= 2
    malformed = deepcopy(env)
    malformed["textSearchState"]["namespaces"] = []
    overload = "CREATE FUNCTION public.ts_lexize(text,text) RETURNS int LANGUAGE sql AS 'SELECT 1'"
    competing = dict(env, routineRegistry=dict(searchPath=["public"], definitions=[overload]))
    for snapshot in (duplicate, malformed, competing, dict(env, rawModeVariables=["x"])):
        outside(snapshot, ["SELECT ts_lexize('intdict','x')", headline])


def replay(args, path, db):
    from psycopg import sql
    texts = corpus()
    queries = [texts[i] for i in OBJECTS.reviewed]
    forms, compact = paired(args.binary, path, EMPTY, queries)
    triples = list(zip(OBJECTS.reviewed, queries, forms, strict=True))
    require(digest(triples) == OBJECTS.forms, "text search inputs changed")
    cases = [(i, q, c) for i, q, c in triples if i not in OBJECTS.held]
    queries = [q for _, q, _ in cases]
    empty = [r for i, r in zip(OBJECTS.reviewed, compact, strict=True) if i not in OBJECTS.held]
    asts = [r["ast"] for r in typed(args.binary, path, queries, EMPTY)]
    require(len(cases) == 151 and digest(asts) == TREE_PIN, "text search tree drift")
    items = [tree["query"]["query"]["body"]["select"]["items"][0] for tree in asts]
    specs = [fields(it["expr"], it["alias"]) for it in items]
    keys = {(k["kind"], k["name"]) for _, inputs, *_ in specs for k in inputs}
    env = inventory(keys)
    for i, (_, inputs, col, coll, _) in enumerate(specs):
        if args.baseline:
            require(empty[i]["status"] == "unsupported" and "staticContract" not in empty[i], empty[i])
        elif args.before_bindings:
            check_open(empty[i], inputs, col, coll)
        else:
            check_positive(empty[i], inputs, col, coll)
    if args.before_bindings:
        require(digest(empty) == PRIOR, "open literal input reports changed")
    if not (args.baseline or args.before_bindings):
        verify_changed(list(zip(RESOLVED, empty, strict=True)))
        direct(args.binary, path, cases, empty)
        groups = {}
        for q, row in zip(queries, empty, strict=True):
            witness = json.dumps(row["staticContract"]["binding"], sort_keys=True)
            groups.setdefault(witness, []).append((q, row))
        for witness, group in groups.items():
            snapshot = dict(EMPTY, textSearchState=json.loads(witness))
            supplied = paired(args.binary, path, snapshot, [q for q, _ in group])[1]
            for (_, compact_row), bound in zip(group, supplied, strict=True):
                require(all(compact_row[k] == bound[k] for k in
                            ["status", "outputColumns", "outputCollations", "searchInputs"]), bound)
        require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries)[1] == empty,
                "raw variables changed conditional lookups")
    absent = paired(args.binary, path, SEARCH, queries)[1]
    for case, row in zip(cases, absent, strict=True):
        require(row["status"] == "invalid" and code(row) == INPUT, (case, row))
        for q in case[1:]:
            with db.transaction(force_rollback=True):
                require(observe(db, q) == "42704", q)
    for kind, name in sorted(keys):
        template = ("CREATE TEXT SEARCH DICTIONARY public.{} (TEMPLATE=pg_catalog.simple)"
                    if kind == "dictionary" else
                    "CREATE TEXT SEARCH CONFIGURATION public.{} (PARSER=pg_catalog.default)")
        db.execute(sql.SQL(template).format(sql.Identifier(name)))
    current_forms, rows = paired(args.binary, path, env, queries)
    require(current_forms == [c for _, _, c in cases], "catalog changed the rendering")
    details = []
    for (i, q, c), row, (name, inputs, col, coll, expected), prior in zip(cases, rows, specs, empty, strict=True):
        if args.baseline:
            require(row["status"] == "unsupported" and code(row) == "literal_input", (i, row))
        else:
            check_positive(row, inputs, col, coll)
        attr = native(db, q, col, expected)
        require(attr == native(db, c, col, expected), q)
        details.append(dict(index=i, sql=q, canonical=c, function=name, inputs=inputs,
                            populated=row["status"], absent=INPUT, attribute=attr, static=prior))
    if not args.baseline:
        direct(args.binary, path, cases, rows)
    require(paired(args.binary, path, dict(env, rawModeVariables=[]), queries)[1] == rows, "raw variables drift")
    return details, env


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--baseline", action="store_true")
    mode.add_argument("--before-bindings", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    h = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as temp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(temp) / "schema.json"
        cases, snapshot = replay(args, path, db)
        if not args.baseline:
            controls(args.binary, path, db, snapshot, args.before_bindings)
    require(h == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "binary drift")
    counts = Counter(r["static"]["status"] for r in cases)
    report = dict(parserSha256=h, postgres=160015, baseline=args.baseline or args.before_bindings, counts=counts,
                  treeSha256=TREE_PIN, snapshot=snapshot, cases=cases)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PostgreSQL text search with a table list", dict(counts), "and 151 paired catalog comparisons")


if __name__ == "__main__":
    main()
