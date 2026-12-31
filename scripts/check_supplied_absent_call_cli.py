#!/usr/bin/env python3
"""Check SELECT call refutations and lookup boundaries on PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PROFILE = "sqlean-pg16-supplied-absent-call-v0.1"
TABLES = {
    "sales": {"store": "integer", "units": "integer", "item": "text", "paid": "boolean"},
    "bins": {"store": "integer", "capacity": "bigint"},
}
INSTALLED = [
    "CREATE FUNCTION public.missing(x integer) RETURNS integer LANGUAGE sql AS 'SELECT x+1'",
    "CREATE FUNCTION public.missing(x bigint) RETURNS bigint LANGUAGE sql AS 'SELECT x+1'",
    "CREATE FUNCTION public.spread(VARIADIC x integer[]) RETURNS integer LANGUAGE sql AS 'SELECT array_length(x,1)'",
    "CREATE PROCEDURE public.report(x integer) LANGUAGE sql AS 'SELECT 1'",
]


def schema(definitions, path=("public",)):
    data = dict(tables=[
        dict(name=table, columns=[dict(name=name, type=typ, nullable=False) for name, typ in fields.items()])
        for table, fields in TABLES.items()
    ])
    if definitions is not None:
        data["routineRegistry"] = dict(searchPath=list(path), definitions=definitions)
    return data


def absent(sql, arity=1, *, name="missing", source=False):
    return sql, "42883", dict(name=name, arity=arity, range=source)


# Repeat the same SQL with and without an explicit closed inventory. The
# server has no user routines in either case. Only the supplied evidence varies.
MISSING = [
    absent("SELECT missing(units) FROM sales"),
    absent("SELECT missing(*) FROM sales", 0),
    absent("SELECT missing() FROM sales", 0),
    absent("SELECT missing(units, store) FROM sales", 2),
    absent("SELECT missing(NULL)"),
    absent("SELECT missing(1, 'hi')", 2),
    absent("SELECT missing(x => 1)"),
    absent("SELECT missing(x := 1, y := 3)", 2),
    absent("SELECT missing(1, y => store) FROM sales", 2),
    absent("SELECT missing(VARIADIC ARRAY[store, units]) FROM sales"),
    absent("SELECT missing(store) WITHIN GROUP (ORDER BY units) FROM sales", 2),
    absent("SELECT missing(0.15) WITHIN GROUP (ORDER BY units DESC, store ASC) FROM sales", 3),
    absent("SELECT missing(store) OVER (PARTITION BY units) FROM sales"),
    absent("SELECT sum(units) OVER (ROWS missing(1) PRECEDING) FROM sales"),
    absent("SELECT pg_typeof(missing(units)) FROM sales"),
    absent("SELECT other(1, missing(units), ghost) FROM sales"),
    absent("SELECT store, missing(units) FROM sales"),
    absent("SELECT missing(1), ghost FROM sales"),
    absent("SELECT missing(1) FROM sales WHERE ghost = 0"),
    absent("SELECT missing(store) -> 'foo' FROM sales"),
    absent("SELECT missing(s) FROM sales s"),
    absent("SELECT store(s) FROM sales s(renamed)", name="store"),
    absent("SELECT * FROM missing(1)", source=True),
    absent("SELECT * FROM sales s, missing(s.units)", source=True),
    absent("SELECT * FROM sales s CROSS JOIN missing(s.units)", source=True),
    absent("SELECT * FROM sales s, LATERAL missing(s.units)", source=True),
]

# When another rule already diagnoses an earlier error, check its identity
# even for the operator error that happens to have the same SQLSTATE.
EARLIER = [
    ("SELECT other(ghost, missing(units)) FROM sales", "42703", "column_binding"),
    ("SELECT other(missing(ghost)) FROM sales", "42703", "column_binding"),
    ("SELECT ghost, missing(units) FROM sales", "42703", "column_binding"),
    ("SELECT missing(ghost) FROM sales", "42703", "column_binding"),
    ("SELECT missing(ns.store) FROM sales", "42P01", "relation_reference"),
    ("SELECT missing(store) FROM sales, bins", "42702", "column_binding"),
    ("SELECT missing(1) FROM absent_table", "42P01", "relation_binding"),
    ("SELECT missing(1) FROM sales s, sales s", "42712", "duplicate_relation_alias"),
    ("SELECT missing(1 + true) FROM sales", "42883", "operator_signature"),
    ("SELECT missing('wat' + 1) FROM sales", "22P02", "postgresql.22P02"),
    ("SELECT missing(VARIADIC ARRAY[]) FROM sales", "42P18", "array_constructor_type"),
    ("SELECT missing(VARIADIC ARRAY[store, paid]) FROM sales", "42804", "array_constructor_type"),
]

# A visible name, a conversion or an attribute prevents the absence
# conclusion even if a separate arity or argument test would still fail.
GUARDS = [
    ("SELECT missing(x => store, x => 1) FROM sales", "42601", "unsupported"),
    ("SELECT missing(x => store, 1) FROM sales", "42601", "unsupported"),
    ("SELECT missing(VARIADIC store) FROM sales", "42883", "unsupported"),
    ("SELECT missing(DISTINCT store) FROM sales", "42883", "unsupported"),
    ("SELECT missing(ALL store) FROM sales", "42883", "unsupported"),
    ("SELECT missing(store) FILTER (WHERE ghost > 0) FROM sales", "42703", "unsupported"),
    ("SELECT sum(item) OVER (ROWS missing(1) PRECEDING) FROM sales", "42883", "unsupported"),
    ("SELECT sum(units) OVER (ROWS missing(store) PRECEDING) FROM sales", "42883", "unsupported"),
    ("SELECT public.missing(units) FROM sales", "42883", "unsupported"),
    ("SELECT missing(" + ",".join(["1"] * 101) + ")", "54023", "unsupported"),
    ("SELECT int8(units) FROM sales", "00000", "unsupported"),
    ("SELECT sales(s) FROM sales s", "42883", "unsupported"),
    ("SELECT _sales('{}') FROM sales", "00000", "unsupported"),
    ("SELECT store(s) FROM sales s", "00000", "valid"),
    ("SELECT renamed(s) FROM sales s(renamed)", "00000", "valid"),
    ("SELECT missing(s) FROM sales s(missing)", "00000", "valid"),
    ("SELECT lower(item) FROM sales", "00000", "valid"),
    ("SELECT lower(units) FROM sales", "42883", "postgresql.42883"),
    *[(f"SELECT {name}(s) FROM sales s", "00000", "unsupported")
      for name in ("ctid", "tableoid", "xmin", "xmax", "cmin", "cmax")],
]

OVERLOADS = [
    ("SELECT missing(units) FROM sales", "00000", "unsupported"),
    ("SELECT missing(x => store) FROM sales", "00000", "unsupported"),
    ("SELECT * FROM missing(1)", "00000", "unsupported"),
    ("SELECT missing() FROM sales", "42883", "unsupported"),
    ("SELECT missing(paid) FROM sales", "42883", "unsupported"),
    ("SELECT missing(1, 2)", "42883", "unsupported"),
    ("SELECT missing(NULL) FROM sales", "42725", "unsupported"),
    ("SELECT missing(store) OVER () FROM sales", "42809", "unsupported"),
    ("SELECT report(1) FROM sales", "42809", "unsupported"),
    ("SELECT spread(VARIADIC ARRAY[store]) FROM sales", "00000", "unsupported"),
    ("SELECT spread(store, units) FROM sales", "00000", "unsupported"),
    ("SELECT missing(store) FROM sales, bins", "42702", "column_binding"),
    absent("SELECT other(units) FROM sales", name="other"),
    absent('SELECT "MISSING"(store) FROM sales', name="MISSING"),
]


def groups():
    yield "tables", schema(None), [(sql, state, "unsupported") for sql, state, _ in MISSING]
    yield "empty", schema([]), MISSING + EARLIER + GUARDS
    yield "different-path", schema([], ("public", "pg_catalog")), [
        ("SELECT missing(units) FROM sales", "42883", "unsupported")]
    yield "installed", schema(INSTALLED), OVERLOADS


def verify(sql, expected, native, contract, checked):
    detail = sql, expected, native, contract, checked
    if isinstance(expected, dict):
        require(contract["status"] == "invalid" and checked["status"] == "rejected", detail)
        for result in (contract, checked):
            require(result["profile"] == PROFILE and result["diagnostic"]["code"] == "postgresql.42883"
                    and result["evidence"] == "none" and result["externalConditions"]
                    and result["missingCall"] == expected and "outputColumns" not in result, detail)
        return
    for result in (contract, checked):
        require(result["profile"] != PROFILE and "missingCall" not in result, detail)
    if expected == "valid":
        require(contract["status"] == "valid" and checked["status"] == "checked"
                and contract["outputColumns"] == checked["outputColumns"], detail)
        cols = contract["outputColumns"]
        require(len(cols) == len(native["columns"]) and all(
            col["name"] == name and same_type(col["type"], typ)
            for col, (name, typ) in zip(cols, native["columns"], strict=True)), detail)
        return
    require("outputColumns" not in contract and "outputColumns" not in checked, detail)
    if expected == "unsupported":
        require(contract["status"] == "unsupported" and checked["status"] in {"unsupported", "rejected"}, detail)
        # Legacy executable rejection is independent of the closed-world rule.
        require(checked["diagnostic"]["code"] in {contract["diagnostic"]["code"], "expanded.rejected"}, detail)
    else:
        require(contract["status"] == "invalid" and contract["diagnostic"]["code"] == expected
                and checked["status"] == "rejected"
                and checked["diagnostic"]["code"] in {expected, "expanded.rejected"}, detail)


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    contexts, syntax, native, reports, cache = [], [], [], [], {}
    cohorts = {}
    with local_cluster(args.local_bin) as db:
        for table, fields in TABLES.items():
            columns = ", ".join(f"{name} {typ} NOT NULL" for name, typ in fields.items())
            db.execute(f"CREATE TABLE {table} ({columns})")
        for cohort, inventory, inputs in groups():
            path = root / f"{cohort}.json"
            path.write_text(json.dumps(inventory))
            registry = inventory.get("routineRegistry", {})
            db.execute("SET search_path = " + ", ".join(registry.get("searchPath", ["public"])))
            for definition in registry.get("definitions", []):
                db.execute(definition)
            parsed = typed(args.binary, path, [sql for sql, _, _ in inputs])
            rendered = typed(args.binary, path, [item["canonical"] for item in parsed])
            counts = Counter()
            for (sql, state, expected), item, back in zip(inputs, parsed, rendered, strict=True):
                canonical = item["canonical"]
                require(item["ast"] == back["ast"] and canonical == back["canonical"], ("round trip", sql))
                contexts.append(fingerprint([inventory, sql]))
                syntax.append([item["ast"], canonical])
                forms = []
                for spelling, row in ((sql, item), (canonical, back)):
                    observed = observe(db, spelling, cache)
                    if state == "00000":
                        require(observed["status"] == "described" and observed["parameters"] == [],
                                (cohort, sql, observed))
                    else:
                        require(observed == dict(status="prepare_error", sqlstate=state),
                                (cohort, sql, state, observed))
                    pair = [assurance(args.binary, spelling, tier, path) for tier in ("contract", "checked")]
                    require(row["static"] == pair[0], ("script differs", cohort, spelling, row["static"], pair[0]))
                    verify(spelling, expected, observed, *pair)
                    forms.append((observed, pair))
                require(forms[0] == forms[1], ("canonical changed", cohort, sql, forms))
                native.append(forms[0][0])
                reports.append(forms[0][1])
                counts[forms[0][1][0]["status"]] += 1
            cohorts[cohort] = counts
    size = len(contexts)
    refuted = sum("missingCall" in result for result, _ in reports)
    require(len(set(contexts)) == size == 103 and refuted == 28, (size, refuted, cohorts))
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return dict(binarySha256=binary, postgresSha256=pg, serverVersion=160015, driverSha256=digest(Path(__file__)),
                contexts=size, contextsSha256=fingerprint(sorted(contexts)), syntaxSha256=fingerprint(syntax),
                reportsSha256=fingerprint(reports), nativeSha256=fingerprint(native), cohorts=cohorts,
                counts=Counter(doc["status"] for doc, _ in reports), refutations=refuted,
                checked=Counter(doc["status"] for _, doc in reports),
                sqlstates=Counter(obs.get("sqlstate", "00000") for obs in native),
                nativeChecks=2 * size, typedChecks=2 * size, assuranceChecks=4 * size)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Supplied absent calls", result["contexts"], result["refutations"], result["counts"])
