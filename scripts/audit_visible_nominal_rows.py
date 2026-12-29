#!/usr/bin/env python3
"""Check exact composite-argument overloads against PostgreSQL 16.15.

Install one application function at a time. Confirm the selected declaration
and its whole-row argument in a view, without evaluating the SQL. Keep
unsupported reports distinct from incorrect descriptors or rejections.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_visible_row_notation import inventory, observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PATHS
from check_visible_table_expressions_cli import cases, table_snapshot
from generate_postgresql_row_stock import inventory as declarations


LOWER = "CREATE FUNCTION public.lower(text) RETURNS text LANGUAGE SQL AS $$SELECT 'ok'::text$$"
KINDS = ("field", "cast", "lower", "competingLower")


def inputs(name):
    quoted = '"' + name.replace('"', '""') + '"'
    ddl = f"CREATE FUNCTION public.{quoted}(public.measurements) RETURNS integer LANGUAGE SQL AS $$SELECT 1$$"
    field = "m." + quoted
    for kind in KINDS:
        term = field if kind == "field" else field + "::text"
        if kind in ("lower", "competingLower"):
            term = "lower(" + term + ")"
        query = "SELECT " + term + " AS v FROM public.measurements AS m"
        yield kind, query, [ddl, LOWER] if kind == "competingLower" else [ddl]


def inspect(db, sql, oid, row, outer, result):
    actual = observe(db, sql)
    require(actual == ("00000", [("v", result)]), (sql, actual))
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW selected AS " + sql)
        tree, coll = db.execute("""
            SELECT r.ev_action::text, c.collname
              FROM pg_catalog.pg_rewrite r
              JOIN pg_catalog.pg_attribute a ON a.attrelid=r.ev_class AND a.attnum=1
              LEFT JOIN pg_catalog.pg_collation c ON a.attcollation=c.oid
             WHERE r.ev_class='pg_temp.selected'::regclass AND r.rulename='_RETURN'""").fetchone()
        target = tree.rpartition(":targetList ")[2].partition(":override")[0]
        ids = [int(n) for n in re.findall(r":(?:funcid|aggfnoid) (\d+)", target)]
        require(ids == ([outer, oid] if outer else [oid]) and f":varattno 0 :vartype {row} " in target
                and ":hasAggs false" in tree, (sql, ids, outer, oid))
        return result, coll


def native(db, name, items, rendered, row, mode):
    evidence = []
    with db.transaction(force_rollback=True):
        db.execute(items[0][2][0])
        oid, = db.execute("""
            SELECT oid FROM pg_catalog.pg_proc
             WHERE pronamespace='public'::regnamespace AND proname=%s AND proargtypes[0]=%s
               AND pronargs=1 AND prorettype=23 AND prokind='f'""", (name, row)).fetchone()
        for (kind, sql, ddl), canonical in zip(items, rendered, strict=True):
            if len(ddl) == 2:
                db.execute(ddl[1])
            outer, label = None, None
            if kind in ("lower", "competingLower"):
                outer, = db.execute("SELECT 'lower(text)'::regprocedure::oid").fetchone()
                public = kind == "competingLower" and mode == "publicFirst"
                require((outer == 870) == (not public), (name, mode, outer))
                label = "public" if public else "pg_catalog"
            result = 23 if kind == "field" else 25
            cols = inspect(db, sql, oid, row, outer, result)
            require(cols == inspect(db, canonical, oid, row, outer, result), (mode, name, kind))
            evidence.append((name, kind, label, *cols))
    return evidence


def compare(opts, db, snapshot, names, table, mode, path):
    db.execute("SET LOCAL search_path = " + ", ".join(path))
    row, = db.execute("SELECT 'public.measurements'::regtype::oid").fetchone()
    effective = ["pg_catalog", "public"] if mode == "implicit" else path
    cases_by_name = [list(inputs(n)) for n in names]
    programs = [item for group in cases_by_name for item in group]
    queries = [sql for _, sql, _ in programs]
    contexts = [dict(tables=[table], routineRegistry=dict(searchPath=path, definitions=ddl))
                for _, _, ddl in programs]
    schema = dict(statementContexts=contexts)
    rows = typed(opts.binary, snapshot, queries, schema)
    rendered = [r["canonical"] for r in rows]
    printed = typed(opts.binary, snapshot, rendered, schema)
    evidence = []
    for i, (name, group) in enumerate(zip(names, cases_by_name, strict=True)):
        sub = rendered[len(KINDS)*i:len(KINDS)*(i+1)]
        evidence.extend(native(db, name, group, sub, row, mode))
    counts, codes = Counter(), Counter()
    samples = {}
    for sql, a, b, obs in zip(queries, rows, printed, evidence, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), (sql, a, b))
        name, kind, outer, result, coll = obs
        check = a["static"]
        if check["status"] == "unsupported":
            codes[check["diagnostic"]["code"]] += 1
            key = "deferred"
        else:
            expected = dict(name="v", type="int32" if result == 23 else "text", nullable=True)
            key = ("matched" if check["status"] == "valid" and check.get("outputColumns") == [expected]
                   and check.get("outputCollations") == [coll] else "different")
        counts[kind + "/" + key] += 1
        if name == "count" or key == "different":
            samples[name + "/" + kind] = dict(sql=sql, selectedOuterSchema=outer, resultOid=result,
                                               collation=coll, contract=check)
    return dict(effectivePath=effective, outcomes=counts, reasons=codes, examples=samples,
                nativeSha256=fingerprint(evidence), reportsSha256=fingerprint([r["static"] for r in rows]),
                syntaxSha256=fingerprint([(r["ast"], r["canonical"]) for r in rows]))


def audit(opts, snapshot):
    start = digest(opts.binary)
    _, table, _ = cases()
    with local_cluster(opts.local_bin) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "PostgreSQL 16.15 required")
        _, stock, choices = declarations()
        require(inventory(db) == stock, "system declarations differ")
        names = sorted(set(choices) | {"abs", "length", "lower", "app_name"})
        require(len(names) == 44 and all(n not in [c["name"] for c in table["columns"]] for n in names),
                "unexpected field collision")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        require(table_snapshot(db) == table, "table schema changed")
        profiles = {mode: compare(opts, db, snapshot, names, table, mode, path) for mode, path in PATHS.items()}
    require(digest(opts.binary) == start, "parser changed")
    contexts = len(names) * len(KINDS) * len(PATHS)
    return dict(names=names, table=table, paths=PATHS, profiles=profiles, contexts=contexts,
                typedChecks=2 * contexts, nativeChecks=2 * contexts, viewChecks=2 * contexts,
                sourcesSha256=fingerprint([list(inputs(n)) for n in names]), serverVersion=160015,
                postgresSha256=digest(opts.local_bin / "postgres"), binarySha256=start, driverSha256=digest(Path(__file__)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = audit(args, Path(folder) / "schema.json")
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for key, profile in report["profiles"].items():
        print(key, profile["outcomes"])
        require(not any(k.endswith("/different") for k in profile["outcomes"]), "nominal row mismatch")
