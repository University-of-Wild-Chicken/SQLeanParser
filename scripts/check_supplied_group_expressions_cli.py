#!/usr/bin/env python3
"""Check grouped expression derivations against PostgreSQL 16.15 Parse and Describe."""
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

PROFILE = "sqlean-pg16-supplied-group-expressions-v0.1"
TABLES = {
    "sales": {"store": "integer", "units": "integer", "item": "text", "paid": "boolean"},
    "bins": {"store": "integer", "capacity": "bigint"},
}
SCHEMA = dict(tables=[
    dict(name=table, columns=[dict(name=name, type=typ, nullable=False) for name, typ in fields.items()])
    for table, fields in TABLES.items()
])

# All input fields are NOT NULL. Each list gives result nullability under
# grouping and any additional null extension introduced by the outer join.
VALID = [
    ("SELECT store, units, grouping(store, units) AS mask FROM sales GROUP BY ROLLUP (store, units) "
     "HAVING grouping(units) = 1 ORDER BY mask, 1", [True, True, False]),
    ("SELECT store, units, grouping(units) FROM sales GROUP BY store, CUBE(units) "
     "HAVING grouping(units) >= 0 ORDER BY 3", [False, True, False]),
    ("SELECT s.store AS bucket, grouping(s.store) FROM sales s GROUP BY GROUPING SETS ((s.store), ()) "
     "HAVING grouping(s.store) >= 0 ORDER BY bucket", [True, False]),
    ("SELECT store, item || '!' AS tagged FROM sales GROUP BY GROUPING SETS (store, item) "
     "HAVING item = 'pump'", [True, True]),
    ("SELECT paid, NOT paid AS pending, store FROM sales GROUP BY GROUPING SETS (paid, store) "
     "HAVING paid", [True, True, True]),
    ("SELECT * FROM (SELECT 9 AS tag, store, sum(units) AS sold FROM sales "
     "GROUP BY GROUPING SETS (1, 2)) s WHERE tag = 9 AND store = 23", [True, True, True]),
    ("SELECT grouping(r.n) FROM sales s CROSS JOIN LATERAL (SELECT (SELECT s.units) AS n) r "
     "GROUP BY r.n", [False]),
    ("SELECT (SELECT grouping(r.n)) FROM sales s CROSS JOIN LATERAL (SELECT (SELECT s.units) AS n) r "
     "GROUP BY r.n", [False]),
    ("SELECT store, sum(DISTINCT units) FROM sales a GROUP BY GROUPING SETS ((store, units), (store)) "
     "HAVING EXISTS (SELECT 1 FROM bins b WHERE sum(DISTINCT a.units) = b.capacity)", [False, True]),
    ("SELECT sum(units) FROM sales GROUP BY paid, ROLLUP(store::text) ORDER BY 1", [True]),
    ("SELECT length(item) FROM sales GROUP BY length(item)", [False]),
    ("SELECT store, float8(count(*))/(SELECT count(*) FROM bins) FROM sales "
     "GROUP BY store ORDER BY store", [False, False]),
    ("SELECT * FROM (VALUES (1),(2)) v(k) LEFT JOIN LATERAL "
     "(SELECT v.k, store, units, count(*) FROM sales GROUP BY CUBE(store, units)) s ON TRUE "
     "ORDER BY v.k, store, units", [False, True, True, True, True]),
    ("SELECT ARRAY(SELECT ROW(v.k, s.*) FROM (SELECT store, units, count(*) FROM sales "
     "GROUP BY ROLLUP(store, units) ORDER BY store, units) s) FROM (VALUES (1),(2)) v(k)", [False]),
    ("SELECT grouping(store)+1 AS value FROM sales GROUP BY ROLLUP(store) "
     "HAVING grouping(store) = 0", [False]),
    ("SELECT grouping(store + 1) FROM sales GROUP BY ROLLUP(store + 1) "
     "HAVING grouping(store + 1) >= 0", [False]),
    ("SELECT store, sum(units)::float8 FROM sales GROUP BY ROLLUP(store) "
     "HAVING grouping(store) >= 0", [True, True]),
    ("SELECT store, (SELECT count(*))::numeric FROM sales GROUP BY ROLLUP(store) "
     "HAVING grouping(store) >= 0", [True, False]),
    ("SELECT store, (SELECT sum(capacity) FILTER (WHERE store = 1) FROM bins) FROM sales "
     "GROUP BY ROLLUP(store) HAVING grouping(store) >= 0", [True, True]),
    ("SELECT store, (sum(units)::float8)::numeric FROM sales GROUP BY ROLLUP(store) "
     "HAVING grouping(store) >= 0", [True, True]),
    ("SELECT store, (SELECT grouping(store))::float8 FROM sales GROUP BY ROLLUP(store) "
     "HAVING grouping(store) >= 0", [True, False]),
    ("SELECT 1, grouping(1) FROM sales GROUP BY ROLLUP(1) HAVING grouping(1) >= 0", [True, False]),
    ("SELECT grouping(" + ",".join(["store"] * 31) + ") FROM sales GROUP BY ROLLUP(store) "
     "HAVING grouping(store) >= 0", [False]),
]

# The lowered projection and HAVING check must preserve ownership and
# ambiguity boundaries. A missing routine definition remains unresolved.
BOUNDARY = [
    ("SELECT grouping(" + ",".join(["store"] * 32) + ") FROM sales GROUP BY ROLLUP(store) "
     "HAVING grouping(store) >= 0", "54023"),
    ("SELECT 1, (SELECT grouping(store,1)) FROM sales GROUP BY ROLLUP(1,store) "
     "HAVING grouping(1) >= 0", "42803"),
    ("SELECT store, grouping(store) FROM sales GROUP BY CUBE(" + ",".join(["store"] * 13)
     + ") HAVING grouping(store) >= 0", "54011"),
    ("SELECT store, units FROM sales GROUP BY ROLLUP(store) HAVING grouping(store) >= 0", "42803"),
    ("SELECT grouping(units) FROM sales GROUP BY ROLLUP(store) HAVING grouping(store) = 1", "42803"),
    ("SELECT grouping(store) FROM sales GROUP BY ROLLUP(store) HAVING grouping(units) = 1", "42803"),
    ("SELECT grouping(store) FROM sales s, bins b GROUP BY ROLLUP(store) HAVING grouping(store) = 1", "42702"),
    ("SELECT grouping(ghost) FROM sales GROUP BY ROLLUP(ghost) HAVING grouping(ghost) = 1", "42703"),
    ("SELECT grouping(ghost.store) FROM sales GROUP BY ROLLUP(ghost.store) HAVING grouping(ghost.store) = 1",
     "42P01"),
    ("SELECT store AS k FROM sales GROUP BY ROLLUP(store) HAVING grouping(k) = 1", "42703"),
    ("SELECT store FROM sales GROUP BY ROLLUP(store) HAVING grouping(store)", "42804"),
    ("SELECT store FROM sales GROUP BY ROLLUP(store) HAVING grouping(store) = 1 ORDER BY 2", "42P10"),
    ("SELECT store, store+1 AS store FROM sales GROUP BY ROLLUP(store) "
     "HAVING grouping(store) = 1 ORDER BY store", "42702"),
    ("SELECT store FROM sales GROUP BY ROLLUP(2) HAVING grouping(store) = 1", "42P10"),
    ("SELECT store FROM sales a GROUP BY ROLLUP(store) "
     "HAVING EXISTS (SELECT 1 FROM bins a WHERE sum(a.store) = a.capacity)", "42803"),
    ("SELECT grouping(r.n) FROM sales s CROSS JOIN LATERAL (SELECT (SELECT s.unknown_field) AS n) r "
     "GROUP BY r.n", "42703"),
    ("SELECT (SELECT grouping(store+1)) FROM sales GROUP BY ROLLUP(store+1) "
     "HAVING grouping(store+1) >= 0", "42803"),
    ("SELECT 1, (SELECT grouping(1)) FROM sales GROUP BY ROLLUP(1)", "42803"),
    ("SELECT * FROM (VALUES (1),(2)) v(k) LEFT JOIN LATERAL "
     "(SELECT v.k, store, units, count(*) FROM sales v GROUP BY CUBE(store, units)) s ON TRUE "
     "ORDER BY v.k, store, units", "42703"),
    ("SELECT * FROM (VALUES (1),(2)) v(k) LEFT JOIN LATERAL "
     "(SELECT v.k, store, units, count(*) FROM sales GROUP BY CUBE(store, units)) s ON TRUE ORDER BY k",
     "42702"),
    ("SELECT ARRAY(SELECT ROW(v.k, absent_alias.*) FROM (SELECT store, units, count(*) FROM sales "
     "GROUP BY ROLLUP(store, units) ORDER BY store, units) s) FROM (VALUES (1),(2)) v(k)", "42P01"),
    ("SELECT ARRAY(SELECT ROW(v.k, v.*) FROM (SELECT store, units, count(*) FROM sales "
     "GROUP BY ROLLUP(store, units) ORDER BY store, units) v) FROM (VALUES (1),(2)) v(k)", "42703"),
    ("SELECT * FROM (SELECT 9 AS tag, store AS tag, sum(units) AS sold FROM sales "
     "GROUP BY GROUPING SETS (1,2)) s WHERE tag = 9", "42702"),
    ("SELECT custom(store) FROM sales GROUP BY ROLLUP(store) HAVING grouping(store) = 1", "42883"),
    ("SELECT grouping(store) FROM sales GROUP BY ROLLUP(store) HAVING grouping(store) = 1 LIMIT 2", "00000"),
]


def setup(conn):
    conn.execute("SET search_path = public")
    for table, fields in TABLES.items():
        columns = ", ".join(f"{name} {typ} NOT NULL" for name, typ in fields.items())
        conn.execute(f"CREATE TABLE {table} ({columns})")


def verify(sql, expected, observed, contract, checked):
    detail = sql, observed, expected, contract, checked
    if expected is None:
        # The executable fallback can independently reject an expression
        # outside this fragment. Neither tier may claim a group derivation.
        require(contract["status"] == "unsupported", detail)
        require(checked["status"] == "unsupported" or
                (checked["status"] == "rejected" and checked["diagnostic"]["code"] == "expanded.rejected"),
                detail)
        for report in (contract, checked):
            require(report["profile"] != PROFILE and "outputColumns" not in report
                    and report["evidence"] == "none", detail)
        return
    require(contract["status"] == "valid" and contract["typePrecision"] == "exact"
            and contract["evidence"] == "declarative-derivation"
            and checked["status"] == "checked" and checked["evidence"] == "checker-acceptance", detail)
    require(contract["outputColumns"] == checked["outputColumns"] and
            contract["externalConditions"] == checked["externalConditions"], detail)
    fields = observed["columns"]
    for report in (contract, checked):
        cols = report["outputColumns"]
        require(report["profile"] == PROFILE and report["externalConditions"]
                and report["catalogUnchanged"] and [col["nullable"] for col in cols] == expected, detail)
        require(report["outputCollations"] == ["default" if typ == "text" else None for _, typ in fields],
                detail)
        require(len(cols) == len(fields) and all(col["name"] == label and same_type(col["type"], typ)
                                                 for col, (label, typ) in zip(cols, fields, strict=True)), detail)


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    path = root / "schema.json"
    path.write_text(json.dumps(SCHEMA))
    cases = ([(sql, "00000", expected) for sql, expected in VALID]
             + [(sql, code, None) for sql, code in BOUNDARY])
    contexts = sorted(fingerprint([SCHEMA, sql]) for sql, _, _ in cases)
    require(len(set(contexts)) == len(cases) == 48, ("changed grouping contexts", len(cases)))
    parsed = typed(args.binary, path, [sql for sql, _, _ in cases])
    printed = typed(args.binary, path, [item["canonical"] for item in parsed])
    syntax, native, reports, cache = [], [], [], {}
    with local_cluster(args.local_bin) as db:
        setup(db)
        for (sql, state, expected), item, back in zip(cases, parsed, printed, strict=True):
            canonical = item["canonical"]
            require(item["ast"] == back["ast"] and canonical == back["canonical"], ("typed round trip", sql))
            syntax.append([item["ast"], canonical])
            forms = []
            for spelling, row in ((sql, item), (canonical, back)):
                observed = observe(db, spelling, cache)
                if state == "00000":
                    require(observed["status"] == "described" and observed["parameters"] == [],
                            (sql, observed))
                else:
                    require(observed == dict(status="prepare_error", sqlstate=state), (sql, state, observed))
                pair = [assurance(args.binary, spelling, tier, path) for tier in ("contract", "checked")]
                require(row["static"] == pair[0], ("script disagrees with contract", spelling, row["static"], pair[0]))
                verify(spelling, expected, observed, *pair)
                forms.append((observed, pair))
            require(forms[0] == forms[1], ("canonical changed", sql, forms))
            native.append(forms[0][0])
            reports.append(forms[0][1])
    counts = Counter(doc["status"] for doc, _ in reports)
    require(counts == dict(valid=23, unsupported=25), counts)
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return dict(binarySha256=binary, postgresSha256=pg, serverVersion=160015, driverSha256=digest(Path(__file__)),
                contexts=len(contexts), contextsSha256=fingerprint(contexts), syntaxSha256=fingerprint(syntax),
                reportsSha256=fingerprint(reports), nativeSha256=fingerprint(native), counts=counts,
                checked=Counter(doc["status"] for _, doc in reports),
                sqlstates=Counter(obs.get("sqlstate", "00000") for obs in native),
                nativeChecks=2 * len(cases), typedChecks=2 * len(cases), assuranceChecks=4 * len(cases))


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
    print("Supplied group expressions", result["contexts"], result["counts"], result["sqlstates"])
