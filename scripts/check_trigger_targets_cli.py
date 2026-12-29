#!/usr/bin/env python3
"""Compare closed trigger-target lookups with a fresh PostgreSQL 16.15 instance."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect

SOURCE = "bb2eafaa29f794456a78e1121ef81b9e04a9b873d78d01e6817819162ccc9b66"
FORMS = "e2313d37acc37091d0e766fe79e234d6cd2f96deef609704493ed52d05996b6a"
BEFORE = "504d6baf3f32ae2d12e9f7391c2487826efaa26ed2c24b4e0f1956eb7e0bfa85"
RETAINED = "0de64a8118a1cd22d0a5fb5eeeaf51b3bd1a75e0a7cfc0b9de2b4875033a1a93"
NATIVE = "c0d087025c42ca654818884b915ad6ea65152b0d8d11e44f1ce6f4b05538f1bd"
STRUCTURAL = {17, 45, 77, 79, 80, 135, 182, 253, 255}
PROTECTED = 125  # pg_description
UNCHANGED = STRUCTURAL | {PROTECTED}
EMPTY = {"tables": []}


def corpus():
    commit, _, sources, _ = collect()
    prefix = re.compile(r"^\s*create\s+(?:or\s+replace\s+)?(?:constraint\s+)?trigger\b", re.I)
    # Two malformed event lists are rejected during parsing with 42601.
    rejected = {("src/test/regress/sql/triggers.sql", line) for line in (452, 456)}
    queries = sorted(q for q, loc in sources.items() if prefix.match(q) and tuple(loc[0][:2]) not in rejected)
    require(commit == COMMIT and len(queries) == 399 and digest(queries) == SOURCE, "changed trigger sources")
    return queries


def changed():
    return [q for i, q in enumerate(corpus()) if i not in UNCHANGED]


def missing(report, relation):
    info = report["staticContract"]
    require(report["status"] == info["status"] == "invalid" and
            report["refutation"] == "closed-trigger-target" and
            code(report) == info["obstruction"] == "trigger.missing_relation" and
            info["kind"] == "trigger-prerequisites" and info["resolution"] == "closed-tables" and
            info["stage"] == "catalog-check" and info["obligations"] == [] and
            info["conditions"] == report["externalConditions"] and info["conditions"] and
            info["missingRelation"] == relation and relation in (info["relation"], info["fromRelation"]) and
            "triggerDescriptor" not in report, report)


def pending(report):
    info = report["staticContract"]
    require(report["status"] == "unsupported" and code(report) == "trigger.catalog" and
            info["kind"] == "trigger-prerequisites" and "triggerState" in info["obligations"] and
            info["obstruction"] is None and "refutation" not in report, report)


def observe(db, sql):
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
    except psycopg.Error as error:
        return error.sqlstate
    return "00000"


def check_corpus(args, path, db):
    queries = corpus()
    forms, rows = paired(args.binary, path, EMPTY, queries)
    require(digest(list(enumerate(forms))) == FORMS, "unreviewed trigger rendering")
    from check_system_protection_cli import confirm
    earlier = list(rows)
    if not args.baseline:
        earlier[PROTECTED] = confirm(rows[PROTECTED])
    require(digest([(i, earlier[i]) for i in sorted(UNCHANGED)]) == RETAINED, "changed earlier trigger outcomes")
    if args.baseline:
        require(digest(rows) == BEFORE, "changed trigger baseline")
    observations = []
    pairs = []
    for i, (sql, rendered, report) in enumerate(zip(queries, forms, rows, strict=True)):
        pairs.append((i, sql, rendered))
        state = observe(db, sql)
        require(state == observe(db, rendered), ("native canonical drift", sql))
        observations.append((i, state))
        if i in STRUCTURAL:
            require(report["refutation"] == "all-trigger-catalogs" and report["status"] == "invalid", sql)
        elif i == PROTECTED or args.baseline:
            pending(earlier[i])
        else:
            missing(report, report["staticContract"]["relation"])
    totals = Counter(state for i, state in observations if i not in UNCHANGED)
    require(totals == {"42P01": 376, "3F000": 13} and observations[PROTECTED][1] == "42501" and
            digest(observations) == NATIVE, totals)
    direct(args.binary, path, pairs, rows)
    require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries),
            "empty variable list changed trigger result")
    return dict(totals)


def controls(args, path, db):
    def snapshot(*names):
        return dict(tables=[dict(name=n, columns=[dict(name="x", type="int")]) for n in names])

    def case(context, sql, expected=None, target=None):
        (form,), (report,) = paired(args.binary, path, context, [sql])
        direct(args.binary, path, [(0, sql, form)], [report])
        if target is None or args.baseline:
            pending(report)
        else:
            missing(report, target)
        if expected is not None:
            require(observe(db, sql) == observe(db, form) == expected, (context, sql, form, expected))

    create = "CREATE TRIGGER a BEFORE INSERT ON {} FOR EACH ROW EXECUTE FUNCTION f()"
    constraint = "CREATE CONSTRAINT TRIGGER a AFTER UPDATE ON t FROM u FOR EACH ROW EXECUTE PROCEDURE f()"
    db.execute("CREATE FUNCTION f() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RETURN NEW; END $$")
    case(EMPTY, constraint, "42P01", ["t"])
    case(EMPTY, create.format('"MiXeD"'), "42P01", ["MiXeD"])
    case(EMPTY, create.format("private.t"), "3F000", ["private", "t"])
    # The same absence may be masked by a schema privilege failure.
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA private")
        db.execute("CREATE ROLE limited")
        db.execute("SET LOCAL ROLE limited")
        case(EMPTY, create.format("private.t"), "42501", ["private", "t"])

    # The unqualified stock name resolves to a writable temporary table
    # if one shadows it. Neither compact snapshot proves registration.
    case(EMPTY, create.format("pg_description"), "42501")
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP TABLE pg_description(x int)")
        case(snapshot("pg_description"), create.format("pg_description"), "00000")
    case(EMPTY, create.format("pg_temp.t"))
    case(EMPTY, create.format("pg_catalog.t"))
    case(EMPTY, create.format("information_schema.t"))
    case(EMPTY, create.format("postgres.public.t"))
    case(snapshot("t"), create.format("other.t"))
    case(dict(tables=[dict(name="t", columns=[dict(name="x", type="int")], primaryKey=["x"])]),
         create.format("u"))
    case(dict(tables=[dict(name="t", columns=[dict(name="x", type="int")], namedKeys={"u": ["x"]})]),
         create.format("u"))

    # A constraint trigger checks FROM even after its firing table resolves.
    db.execute("CREATE TABLE t(x integer)")
    case(snapshot("t"), constraint, "42P01", ["u"])
    case(snapshot("t"), create.format("t"), "00000")
    case(snapshot("t"), create.format("t").replace("FUNCTION f()", "FUNCTION absent()"), "42883")
    db.execute("CREATE TABLE u(x integer)")
    case(snapshot("t", "u"), constraint, "00000")

    # Omitting a view or temporary relation would violate the projection.
    db.execute("CREATE VIEW v AS SELECT x FROM t")
    db.execute("CREATE TEMP TABLE temp_t(x integer)")
    context = snapshot("t", "u", "v", "temp_t")
    case(context, create.format("v").replace("BEFORE", "INSTEAD OF"), "00000")
    case(context, create.format("temp_t"), "00000")
    case(context, create.format("public.unknown"), "42P01", ["public", "unknown"])

    # The parser retains long source names. PostgreSQL clips them at 63 bytes.
    long = "x" * 63
    db.execute("CREATE TABLE " + long + "(x integer)")
    case(snapshot("t", "u", "v", "temp_t", long), create.format(long + "z"), "00000")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        observed = check_corpus(args, path, db)
        controls(args, path, db)
    print("PostgreSQL 16.15 CREATE TRIGGER, 399 pinned commands, 389",
          "deferred" if args.baseline else "refuted", "10 retained", observed)


if __name__ == "__main__":
    main()
