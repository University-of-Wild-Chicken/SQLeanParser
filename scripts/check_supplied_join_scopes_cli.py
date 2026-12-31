#!/usr/bin/env python3
"""Check supplied join scope, relation input and grouped INTO certificates against PostgreSQL."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import describe, verify
from check_sql_polymorphic_families_cli import assurance

CONTEXTS = "7be5e35b418a03a25da0fd87bc104940c44bb4e21be9374376fae4b50dc98997"
NATIVE = "c973062737430f3b67812d4a6b6aace3348a36b189422cb1750db5bfaf7efc0e"
SYNTAX = "d65b4c53488a7afc37888600542d8649cccd3c883828d3b07100466343cdf912"
REPORTS = "716aa872d3e11934d2e24688f0b2af314b9e228a3054dffcc2f87541be232e57"
TABLES = {"items": {"x": "int", "y": "bigint", "title": "text"}, "bins": {"x": "int"}}
OVERLOAD = "CREATE FUNCTION public.nextval(text) RETURNS bigint LANGUAGE sql AS 'SELECT 5::bigint'"
REGCLASS = [
    "SELECT x, nextval('stock_ids') FROM items",
    "SELECT x FROM items WHERE x < 2+currval('public.ids')",
    "SELECT -nextval('ids')::bigint FROM items",
]
SYSTEM = ("SELECT tname, attname FROM (SELECT relname::information_schema.sql_identifier AS tname, * "
          "FROM (SELECT * FROM pg_class c) s) z RIGHT JOIN pg_attribute a ON a.attrelid=z.oid "
          "WHERE tname='items' AND attnum=1")
DOMAIN = ("SELECT d.n AS size FROM items i {} JOIN "
          "(SELECT 42::information_schema.cardinal_number AS n FROM items z, "
          "LATERAL (SELECT abs(z.x)+random()) g(v) WHERE z.x<0) d ON i.x=d.n")
INTO = "SELECT length(title) AS w INTO widths FROM items GROUP BY length(title)"
JOIN = [
    "SELECT * FROM items a CROSS JOIN (items a CROSS JOIN LATERAL (SELECT a.x) s)",
    "SELECT * FROM items a CROSS JOIN (bins a CROSS JOIN LATERAL (SELECT a.y) s)",
    "SELECT * FROM items a CROSS JOIN (bins b CROSS JOIN LATERAL (SELECT a.x) s)",
    "SELECT 1 FROM items a, LATERAL (SELECT max(a.x) FROM bins b) s",
    "SELECT 1 FROM items a CROSS JOIN LATERAL (SELECT min(DISTINCT a.y) FROM bins b) s",
    "SELECT 1 FROM items a, LATERAL (SELECT max(a.x) FROM bins a) s",
    "SELECT 1 FROM items a, LATERAL (SELECT min(a.z) FROM bins b) s",
    "SELECT * FROM (items a JOIN bins b ON a.x=b.x) j(p,q,r,s), LATERAL (SELECT j.p) t",
    "SELECT * FROM (items a JOIN bins b ON a.x=b.x) j, LATERAL (SELECT a.x) t",
    *[f"SELECT * FROM items a, LATERAL (SELECT {fn}(a.x,a.y) AS m) s"
      for fn in ("least", "greatest")],
    *[f"SELECT count(*) FROM items a, LATERAL (SELECT a.y OFFSET 0) s {kind} JOIN bins b "
      "ON s.y=b.x, LATERAL (SELECT b.x OFFSET 0) z WHERE z.x>a.x" for kind in ("FULL", "RIGHT")],
    "SELECT * FROM items a FULL JOIN LATERAL (SELECT a.x) b ON true",
    *[DOMAIN.format(k) for k in ("INNER", "LEFT", "RIGHT", "FULL")],
    DOMAIN.format("LEFT").replace("z.x)+", "z.title)+"),
    SYSTEM,
    INTO,
    INTO.replace("widths", "items"),
    INTO.replace("GROUP BY length(title)", "GROUP BY x"),
]


def scenarios():
    tables = [dict(name=name, columns=[dict(name=n, type=t, nullable=True) for n, t in fields.items()])
              for name, fields in TABLES.items()]
    basic = dict(tables=tables)
    closed = dict(basic, routineRegistry=dict(searchPath=["public"], definitions=[]))
    yield "tables", basic, JOIN + REGCLASS
    yield "closed", closed, JOIN + REGCLASS + [
        f"SELECT x, nextval('{s}') FROM items" for s in ("items", "pg_class", "42", "Missing", "bad.name.here")]
    yield "overload", dict(basic, routineRegistry=dict(searchPath=["public"], definitions=[OVERLOAD])), REGCLASS[:1]
    for table in ("pg_class", "pg_attribute"):
        shadow = dict(name=table, columns=[dict(name="x", type="int", nullable=True)])
        yield table, dict(tables=tables + [shadow]), [SYSTEM]


def materialize(db, sql, contract, checked):
    # Parse/Describe cannot show the columns created by SELECT INTO.
    with db.transaction(force_rollback=True):
        db.execute(sql)
        fields = db.execute("""
            SELECT c.relpersistence, a.attname, a.atttypid::int, NOT a.attnotnull
            FROM pg_class c JOIN pg_attribute a ON a.attrelid=c.oid
            WHERE c.oid='public.widths'::regclass AND a.attnum>0
            ORDER BY a.attnum""").fetchall()
        require(fields == [("p", "w", 23, True)], (sql, fields))
        for result in (contract, checked):
            catalog = result["outputCatalog"]["tables"]
            ns = result["outputTableNamespace"]
            new = ["public", "widths"]
            require(not result["catalogUnchanged"] and result["relationPersistence"] == fields[0][0]
                    and new in ns["relations"] and new in ns["types"] and ["public", "_widths"] in ns["types"]
                    and [[t["schema"], t["name"]] for t in catalog] == [["public", t] for t in TABLES] + [new]
                    and catalog[-1]["columns"] == [dict(name="w", nullable=True, type="INTEGER",
                                                       primaryKey=False, unique=False)], (sql, result))
    require(db.execute("SELECT to_regclass('public.widths')").fetchone() == (None,), sql)


def check(db, group, sql, forms, native, result, checked):
    detail = group, sql, native, result, checked
    if result["status"] == "unsupported":
        require(result["evidence"] == "none" and checked["status"] in ("rejected", "unsupported")
                and "outputColumns" not in result and "outputCatalog" not in result, detail)
        return
    verify(result, native, sql)
    if result["status"] == "invalid":
        require(checked["status"] == "rejected" and checked["diagnostic"] == result["diagnostic"], detail)
        if sql in REGCLASS:
            relation = [["stock_ids"], ["public", "ids"], ["ids"]][REGCLASS.index(sql)]
            routine = "currval" if "currval" in sql else "nextval"
            oid = db.execute("SELECT %s::regprocedure::oid", (routine + "(regclass)",)).fetchone()[0]
            for report in (result, checked):
                require(group == "closed" and report["missingRelation"] == relation
                        and report["procedureOid"] == oid, detail)
        return
    columns = result["outputColumns"]
    if group == "tables" and ("least(" in sql or "greatest(" in sql):
        # The expanded checker retains the integer family. The contract
        # above must still match all four PostgreSQL type OIDs exactly.
        require(checked["profile"] == "sqlean-expanded-v0" and checked["typePrecision"] == "family", detail)
        columns = [dict(c, type="int") if c["type"] in ("int32", "bigint") else c for c in columns]
    require(checked["status"] == "checked" and checked["outputColumns"] == columns, detail)
    if sql == INTO:
        for form in forms:
            materialize(db, form, result, checked)
    if sql.startswith("SELECT d.n"):
        require(result["outputColumns"][0]["nullable"] == ("LEFT" in sql or "FULL" in sql), detail)


def run(args, root):
    binary = digest(args.binary)
    pg = digest(args.local_bin / "postgres")
    contexts, syntax, native, reports = [], [], [], []
    cohorts = {}
    executions = 0
    with local_cluster(args.local_bin) as db:
        for name, fields in TABLES.items():
            db.execute(f"CREATE TABLE {name} (" + ", ".join(n + " " + t for n, t in fields.items()) + ")")
        for group, schema, queries in scenarios():
            path = root / (group + ".json")
            path.write_text(json.dumps(schema))
            counts = Counter()
            with db.transaction(force_rollback=True):
                if group.startswith("pg_"):
                    db.execute(f"CREATE TABLE public.{group} (x int)")
                    db.execute("SET LOCAL search_path = public, pg_catalog")
                for definition in schema.get("routineRegistry", {}).get("definitions", []):
                    db.execute(definition)
                for sql in queries:
                    item, = typed(args.binary, path, [sql])
                    printed = item["canonical"]
                    back, = typed(args.binary, path, [printed])
                    forms = sql, printed
                    require((item["ast"], printed, item["static"]) ==
                            (back["ast"], back["canonical"], back["static"]), ("round trip", sql))
                    answers, pairs = [], []
                    for form in forms:
                        # A failed parse aborts the transaction. Isolate each spelling.
                        with db.transaction(force_rollback=True):
                            answers.append(describe(db, form))
                        pairs.append([assurance(args.binary, form, tier, path) for tier in ("contract", "checked")])
                    require(answers[0] == answers[1] and pairs[0] == pairs[1] and item["static"] == pairs[0][0],
                            ("direct comparison", sql, answers, pairs))
                    result, checked = pairs[0]
                    check(db, group, sql, forms, answers[0], result, checked)
                    if sql == INTO and result["status"] == "valid":
                        executions += len(forms)
                    counts[result["status"]] += 1
                    contexts.append([schema, sql])
                    syntax.append([item["ast"], printed])
                    native.append(answers[0])
                    reports.append(pairs[0])
            cohorts[group] = counts
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "binary changed")
    size = len(contexts)
    totals = sum(cohorts.values(), Counter())
    require(totals == dict(valid=26, invalid=11, unsupported=23) and executions == 4, (totals, executions))
    for name, values, expected in (("inputs", contexts, CONTEXTS), ("native", native, NATIVE),
                                  ("syntax", syntax, SYNTAX), ("assurance", reports, REPORTS)):
        require(fingerprint(values) == expected, (name, fingerprint(values), expected))
    return dict(binarySha256=binary, driverSha256=digest(Path(__file__)), postgresSha256=pg,
                serverVersion=160015, contexts=size, cohorts=cohorts, counts=totals, typedChecks=2 * size,
                nativeChecks=2 * size, directAssuranceChecks=4 * size, rollbackIntoExecutions=executions,
                contextsSha256=fingerprint(contexts), syntaxSha256=fingerprint(syntax),
                nativeSha256=fingerprint(native), reportsSha256=fingerprint(reports))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["cohorts"])


if __name__ == "__main__":
    main()
