#!/usr/bin/env python3
"""Check guarded, qualified relation and attachment DROP against PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_closed_drop_cli import EMPTY, QUALIFIED_SKIP, corpus, observe, qualified, stock_targets
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES, catalog_row
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes

# The source positions belong to the pinned 1,432 relation DROP candidates.
PAIRS = "8f874cad219fb5db7fd8db15d3fc428a2081e4a036ecbf22e8541ba4ae1aab78"
PRIOR = "76ef849674723e38392a3ba6d24009a514223882805eed532dcc5b6cd75991b6"
NAMES = {550: "no_such_table", 556: "no_such_table", 557: "foo", 558: "foo", 559: "foo",
         560: "bar", 561: "foo", 562: "foo", 563: "bar"}
CONTROLS = [
    ("DROP TABLE IF EXISTS missing, no_such_schema.foo, missing, no_such_schema.foo CASCADE",
     [["missing"], ["no_such_schema", "foo"], ["missing"], ["no_such_schema", "foo"]]),
    ("DROP VIEW IF EXISTS open_ns.v, no_such_schema.v",
     [["open_ns", "v"], ["no_such_schema", "v"]]),
    ("DROP SEQUENCE IF EXISTS no_such_schema.seq, open_ns.seq",
     [["no_such_schema", "seq"], ["open_ns", "seq"]]),
    ("DROP POLICY IF EXISTS pol ON no_such_schema.t", [["no_such_schema", "t"]]),
    ('DROP INDEX IF EXISTS "open.ns"."item.a"', [["open.ns", "item.a"]]),
    ("DROP TABLE IF EXISTS open_ns.missing", [["open_ns", "missing"]]),
]
ACTORS = ROLES.replace("ACTOR", "current_user") + " WHERE rolname IN (current_user,session_user)"
SCHEMAS = ["no_such_schema", "open_ns", "open.ns", "witness_1"]
RELATIONS = ["no_such_table", "foo", "bar", "missing", "v", "seq", "t", "item.a", "witness_1"]


def ledger(db):
    """Read exactly the closed lookup keys and schema permissions needed here."""
    q = catalog_row("pg_namespace", "nspname", "nspowner", "nspname=ANY(%s)")
    schemas = db.execute("SELECT coalesce(json_agg(obj ORDER BY obj->>'name'),'[]') FROM (" + q + ") q",
                         (SCHEMAS,)).fetchone()[0]
    absent = db.execute("SELECT count(*) FROM pg_class WHERE relname=ANY(%s)", (RELATIONS,)).fetchone()[0]
    require(absent == 0, "new relation in compact absence comparison")
    closed = [["pg_class", n] for n in RELATIONS] + [["pg_namespace", n] for n in SCHEMAS]
    owners = db.execute("""SELECT json_build_object('database',current_database(),'actor',current_user,
        'sessionUser',session_user,'roles',(""" + ACTORS + """),'searchPath',current_schemas(true),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')
        ORDER BY nspname))""").fetchone()[0]
    require(owners["actor"] == "drop_reader" and owners["sessionUser"] != owners["actor"] and
            not any(r["superuser"] for r in owners["roles"] if r["name"] == owners["actor"]), owners)
    owners.update(objects=schemas, closedNames=closed)
    names = dict(owners=owners, members=[], relations=[], signatures=[])
    graph = dict(names=names, columns=[], additional=[], dependencies=[], closed=[], pinned=[], temporarySchema=None)
    return dict(graph=graph, closedNames=closed, inTransactionBlock=True, databaseEncoding=6, collationEncodings=[])


def compare(db, binary, path, cases, scenario):
    with db.transaction(force_rollback=True):
        db.execute('CREATE ROLE drop_reader; CREATE SCHEMA open_ns; CREATE SCHEMA "open.ns"; '
                   'GRANT USAGE ON SCHEMA open_ns,"open.ns" TO drop_reader')
        if scenario != "absent":
            db.execute("CREATE SCHEMA no_such_schema; CREATE SCHEMA witness_1")
        if scenario == "accessible":
            db.execute("GRANT USAGE ON SCHEMA no_such_schema,witness_1 TO drop_reader")
        db.execute("SET LOCAL ROLE drop_reader")
        before = ledger(db)
        owners = before["graph"]["names"]["owners"]
        require(("no_such_schema" in owners["usableSchemas"]) == (scenario == "accessible") and
                any(o["name"] == "no_such_schema" for o in owners["objects"]) == (scenario != "absent"), owners)
        forms, models = paired(binary, path, dict(EMPTY, objectDropState=before), [q for _, q, _, _ in cases])
        counts = Counter()
        for (i, q, expected, paths), form, row in zip(cases, forms, models, strict=True):
            require(form == expected and "objectEffect" not in row, (i, scenario, row))
            denied = scenario == "denied" and any(p[0] in {"no_such_schema", "witness_1"} for p in paths)
            if denied:
                require(row["status"] == "invalid" and code(row) == "postgresql.42501" and
                        "outputObjectDropState" not in row, (i, scenario, row))
            else:
                require(row["status"] == "valid" and row["resolvedObjectAddresses"] == [None] * len(paths)
                        and row["removedAddresses"] == [] and row["outputObjectDropState"] == before
                        and row["catalogUnchanged"], (i, scenario, row))
            for sql in (q, form):
                with db.transaction(force_rollback=True):
                    actual = observe(db, sql)
                    require(actual == ("42501" if denied else "00000"), (i, scenario, sql, actual))
                    counts[actual] += 1
                    if not denied:
                        require(ledger(db) == before, (i, scenario, "catalog changed"))
        require(ledger(db) == before, scenario)
        return counts


def boundaries(binary, path, db, baseline):
    table = dict(name="t", schema="public", exposeUnqualified=True, columns=[dict(name="a", type="int")])
    for env, statements in [
        (EMPTY, ["DROP INDEX CONCURRENTLY IF EXISTS open_ns.idx", "DROP INDEX IF EXISTS pg_temp.idx",
                 "DROP TABLE IF EXISTS open_ns.pg_class", "DROP TABLE IF EXISTS db.open_ns.missing"]),
        (dict(tables=[table]), ["DROP TABLE IF EXISTS open_ns.missing, public.t",
                                "DROP TRIGGER IF EXISTS x ON public.t"]),
        (dict(EMPTY, unregistered=True), ["DROP INDEX IF EXISTS open_ns.missing"]),
    ]:
        if env == EMPTY and not baseline:
            stock_targets(binary, path, db, statements, [
                ("00000", "schema", ["open_ns", "idx"]), ("00000", "schema", ["pg_temp", "idx"]),
                ("00000", "schema", ["open_ns", "pg_class"]), ("0A000", "database", ["db", "open_ns", "missing"]),
            ])
            continue
        _, rows = paired(binary, path, env, statements)
        for q, row in zip(statements, rows, strict=True):
            require(row["status"] == "unsupported" and code(row) == "object_drop.catalog" and
                    "objectEffect" not in row, (q, row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    selected = [(i, q, [["no_such_schema", NAMES[i]]]) for i, q in corpus() if i in QUALIFIED_SKIP]
    require(len(selected) == len(NAMES) == 9 and QUALIFIED_SKIP == set(NAMES), "changed qualified DROP set")
    selected.extend((2000+i, q, p) for i, (q, p) in enumerate(CONTROLS))
    generated = (probes() + probes(True))[2927]["sql"]
    require(generated == "DROP POLICY IF EXISTS witness_1 ON witness_1 . witness_1", generated)
    selected.append((2927, generated, [["witness_1", "witness_1"]]))
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        sources = [q for _, q, _ in selected]
        forms, rows = paired(args.binary, path, EMPTY, sources)
        cases = [(i, q, f, p) for (i, q, p), f in zip(selected, forms, strict=True)]
        pairs = [(i, q, f) for i, q, f, _ in cases]
        require(digest(pairs[:9]) == PAIRS, "changed source or canonical spelling")
        if args.baseline:
            require(digest([(*p, r) for p, r in zip(pairs[:9], rows[:9], strict=True)]) == PRIOR,
                    "prior qualified DROP reports changed")
        for (i, q, _, paths), row in zip(cases, rows, strict=True):
            if args.baseline:
                require(row["status"] == "unsupported" and code(row) == "object_drop.catalog", (i, q, row))
            else:
                qualified(row, paths)
        direct(args.binary, path, pairs, rows)
        require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), sources) == (forms, rows),
                "empty raw mode variables changed conditional lookup")
        boundaries(args.binary, path, db, args.baseline)
        totals = Counter()
        for scenario in ("absent", "accessible", "denied"):
            totals.update(compare(db, args.binary, path, cases, scenario))
        require(totals == {"00000": 68, "42501": 28}, totals)
    print("Qualified DROP", "baseline" if args.baseline else "current", len(selected), "commands", totals)


if __name__ == "__main__":
    main()
