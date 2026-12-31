#!/usr/bin/env python3
"""Compare SELECT and EXPLAIN call lookup order with PostgreSQL 16.15."""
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
from check_sql_polymorphic_families_cli import assurance
from check_supplied_absent_call_cli import PROFILE, TABLES, schema

JOIN = " FROM sales s LEFT JOIN bins b ON s.store = b.store"
FILTER = "SELECT *" + JOIN + " WHERE missing(s.units, 42)"
GROUP = "SELECT sum(missing(units)) FROM sales GROUP BY missing(units)"
ROW = "SELECT (b.*).capacity, inspect_bin(b)" + JOIN + " LEFT JOIN sales t ON true"
INSTALLED = [
    "CREATE FUNCTION public.missing(x integer) RETURNS integer LANGUAGE sql AS 'SELECT x'",
    "CREATE FUNCTION public.missing(x integer, y integer) RETURNS boolean LANGUAGE sql AS 'SELECT x=y'",
]

# Each tuple carries the server SQLSTATE and, only where justified by the
# supplied catalog, the exact absent application to be identified.
REFUTATIONS = [
    (ROW, "42883", ("inspect_bin", ("bins",))),
    (FILTER, "42883", ("missing", ("integer", "integer"))),
    (GROUP, "42883", ("missing", ("integer",))),
    ("SELECT * FROM sales s(b) LEFT JOIN bins b ON true WHERE capacity(b)", "42883", ("capacity", ("integer",))),
    ("SELECT (b.*).capacity, inspect_bin(b) FROM sales s(b) LEFT JOIN bins b ON true",
     "42883", ("inspect_bin", ("integer",))),
    ("SELECT (b.*).renamed, store(b) FROM sales s LEFT JOIN bins b(renamed) ON true", "42883", ("store", ("bins",))),
    ("SELECT * FROM sales WHERE missing(units) GROUP BY ghost", "42883", ("missing", ("integer",))),
    ("SELECT store, max(other(units + 1)) FROM sales WHERE ghost", "42883", ("other", ("integer",))),
]

# Avoid crediting an unknown function for an earlier operator error, even
# though both report 42883. Attribute notation uses exposed column aliases.
OPERATOR_ERRORS = [FILTER.replace("s.units", "1 + true"), GROUP.replace("units", "1 + true", 1)]
GUARDS = [
    ("SELECT * FROM sales s LEFT JOIN bins b ON true WHERE capacity(b)", "42804", None),
    ("SELECT (b.*).capacity, inspect_bin(b) FROM sales s LEFT JOIN bins b(capacity,capacity) ON true",
     "42702", None),
    (ROW.replace(".capacity", ".ghost"), "42703", None),
    (ROW.replace("inspect_bin", "capacity"), "00000", None),
    (ROW.replace("inspect_bin", "ctid"), "00000", None),
    (ROW.replace("b.store", "b.ghost"), "42703", None),
    ("SELECT (b.*).store, absent(b) FROM sales s LEFT JOIN bins b(renamed) ON true", "42703", None),
    ("SELECT (b.*).renamed, renamed(b) FROM sales s LEFT JOIN bins b(renamed) ON true", "00000", None),
    (FILTER.replace("s.units", "store"), "42702", None),
    (FILTER.replace("s.units", "s.ghost"), "42703", None),
    (FILTER.replace("s.units", "q.units"), "42P01", None),
    *[(sql, "42883", None) for sql in OPERATOR_ERRORS],
    (FILTER.replace("s.store", "s.ghost"), "42703", None),
    (FILTER.replace("SELECT *", "SELECT ghost"), "42703", None),
    (GROUP.replace("units", "ghost", 1), "42703", None),
    (GROUP.replace("sum(", "ghost, sum("), "42703", None),
    ("SELECT sum(abs(units)) FROM sales GROUP BY abs(units)", "00000", None),
]


def groups():
    yield "open", schema(None), [(sql, state, None) for sql, state, _ in REFUTATIONS]
    yield "empty", schema([]), REFUTATIONS + GUARDS
    yield "installed", schema(INSTALLED), [(FILTER, "00000", None), (GROUP, "00000", None)]


def prepare(db, sql, state, expected, operator):
    from psycopg import pq
    result = db.pgconn.prepare(b"", sql.encode())
    if state == "00000":
        require(result.status == pq.ExecStatus.COMMAND_OK, (sql, result.error_message))
        return [state, None]
    require(result.status == pq.ExecStatus.FATAL_ERROR, (sql, state, result.status))
    actual = result.error_field(pq.DiagnosticField.SQLSTATE).decode()
    message = result.error_field(pq.DiagnosticField.MESSAGE_PRIMARY).decode()
    require(actual == state, (sql, state, actual, message))
    if expected:
        signature = expected[0] + "(" + ", ".join(expected[1]) + ")"
        require(message == f"function {signature} does not exist", (sql, expected, message))
    if operator:
        require(message.startswith("operator does not exist:"), (sql, message))
    return [actual, message]


def verify(sql, plan, state, expected, contract, checked):
    pair = contract, checked
    if not expected:
        if state == "00000":
            require(contract["status"] != "invalid", (sql, pair))
        else:
            require(contract["status"] != "valid" and checked["status"] != "checked", (sql, pair))
        for item in pair:
            require(PROFILE not in (item.get("profile"), item.get("explainedProfile"))
                    and "missingCall" not in item, (sql, item))
        return
    require(contract["status"] == "invalid" and checked["status"] == "rejected", (sql, pair))
    for item in pair:
        require(item["diagnostic"]["code"] == "postgresql.42883" and item["evidence"] == "none"
                and item["externalConditions"] and "outputColumns" not in item, (sql, item))
        if plan:
            require(item["profile"] == "sqlean-pg16-explain-v0.1"
                    and item["explainedProfile"] == PROFILE, (sql, item))
        else:
            require(item["profile"] == PROFILE and item["missingCall"] ==
                    dict(name=expected[0], arity=len(expected[1]), range=False), (sql, item))


def run(args, root):
    binary, postgres = digest(args.binary), digest(args.local_bin / "postgres")
    contexts, syntax, native, reports = [], [], [], []
    counts, decisions = Counter(), Counter()
    with local_cluster(args.local_bin) as db:
        db.execute("SET search_path = public")
        for name, fields in TABLES.items():
            columns = ", ".join(f"{n} {t} NOT NULL" for n, t in fields.items())
            db.execute(f"CREATE TABLE {name} ({columns})")
        for label, inventory, cases in groups():
            path = root / f"{label}.json"
            path.write_text(json.dumps(inventory))
            for definition in inventory.get("routineRegistry", {}).get("definitions", []):
                db.execute(definition)
            for plan in (False, True):
                sqls = [("EXPLAIN (VERBOSE, COSTS OFF) " if plan else "") + sql for sql, _, _ in cases]
                parsed = typed(args.binary, path, sqls)
                rendered = typed(args.binary, path, [item["canonical"] for item in parsed])
                for sql, (query, state, expected), item, back in zip(sqls, cases, parsed, rendered, strict=True):
                    canonical = item["canonical"]
                    require(item["ast"] == back["ast"] and canonical == back["canonical"], ("round trip", sql))
                    contexts.append(fingerprint([inventory, sql]))
                    syntax.append([item["ast"], canonical])
                    forms = []
                    for spelling, row in ((sql, item), (canonical, back)):
                        observed = prepare(db, spelling, state, expected, query in OPERATOR_ERRORS)
                        pair = [assurance(args.binary, spelling, tier, path) for tier in ("contract", "checked")]
                        require(row["static"] == pair[0], ("script differs", spelling, row["static"], pair[0]))
                        verify(spelling, plan, state, expected, *pair)
                        forms.append((observed, pair))
                    require(forms[0] == forms[1], ("canonical changed", sql, forms))
                    native.append(forms[0][0])
                    reports.append(forms[0][1])
                    counts[label] += 1
                    if expected:
                        decisions["explain" if plan else "select"] += 1
    size = len(contexts)
    require(len(set(contexts)) == size == 72 and decisions == {"select": 8, "explain": 8}, (counts, decisions))
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == postgres, "executables changed")
    return dict(binarySha256=binary, postgresSha256=postgres, serverVersion=160015, driverSha256=digest(Path(__file__)),
                contexts=size, contextsSha256=fingerprint(sorted(contexts)), syntaxSha256=fingerprint(syntax),
                nativeSha256=fingerprint(native), reportsSha256=fingerprint(reports), cohorts=counts, refutations=decisions,
                sqlstates=Counter(state for state, _ in native), nativeChecks=2*size, typedChecks=2*size,
                assuranceChecks=4*size)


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
    print("Supplied call precedence", result["contexts"], result["refutations"], result["sqlstates"])
