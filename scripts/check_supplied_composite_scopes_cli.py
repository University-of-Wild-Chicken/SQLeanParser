#!/usr/bin/env python3
"""Check supplied composite scopes against PostgreSQL 16.15 Parse and Describe."""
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

PROFILE = "sqlean-pg16-supplied-composite-scopes-v0.1"
TABLES = {
    "shipments": {"id": "integer", "weight": "bigint"},
    "caps": {"id": "integer"},
    "rates": {"id": "smallint"},
}
SCHEMA = dict(tables=[
    dict(name=table, columns=[dict(name=name, type=typ, nullable=True) for name, typ in fields.items()])
    for table, fields in TABLES.items()
])

# Fields of the nullable side of an outer join stay nullable. A base
# table has a named row type, a join alias has RECORD, and a scalar
# subquery may supply NULL even if its child has no nullable columns.
VALID = [
    ("SELECT * FROM shipments s, LATERAL (VALUES (s.*::shipments)) a", [True, True, False]),
    ("SELECT * FROM shipments s CROSS JOIN LATERAL (VALUES (s.*::public.shipments)) a(saved)",
     [True, True, False]),
    ("SELECT * FROM shipments s WHERE s.* IN (VALUES (s.*::shipments))", [True, True]),
    ("SELECT s.id, (SELECT p::text) FROM shipments s LEFT JOIN "
     "((SELECT FROM caps WHERE id = 2) a CROSS JOIN (SELECT FROM rates WHERE id = 3) b) p "
     "ON s.weight = 17 ORDER BY 1", [True, True]),
    ("SELECT s.id, width FROM shipments s LEFT JOIN "
     "((SELECT FROM caps WHERE id = 2) a LEFT JOIN (SELECT FROM rates) b ON true) p "
     "ON s.weight = 12, length(p::text) width ORDER BY 1", [True, True]),
    ("SELECT 2 FROM (unnest(ARRAY[2, (SELECT sum(id) FROM caps)]) u(n) RIGHT JOIN "
     "(VALUES (5)) v(n) USING (n) FULL JOIN shipments ON true) joined, length(joined::text) size",
     [False]),
    ("SELECT joined IS NULL FROM caps c LEFT JOIN (shipments s JOIN LATERAL "
     "(SELECT c.id FROM (VALUES (2)) v) t(k) ON true) joined ON false", [False]),
    ("SELECT joined FROM caps c LEFT JOIN (LATERAL (VALUES (c.id)) v(k) CROSS JOIN shipments s) joined "
     "ON joined.id = 9 AND joined.weight > 7, rates r WHERE c.id > 1 ORDER BY 1", [True]),
    ("SELECT c.id, (SELECT joined::text) FROM caps c LEFT JOIN "
     "(LATERAL (SELECT c.id) a(k) CROSS JOIN (SELECT 3) b(y)) joined ON c.id = 3 ORDER BY 1",
     [True, True]),
    ("SELECT * FROM caps c LEFT JOIN LATERAL "
     "(SELECT coalesce(c) FROM rates r WHERE c.id = r.id) z ON true", [True, True]),
    ("SELECT c.id, t.x, s.weight FROM caps c, LATERAL (SELECT (j IS NULL)::int "
     "FROM ((SELECT c.id) a LEFT JOIN (SELECT 1) b ON false) j) t(x) LEFT JOIN shipments s "
     "ON t.x = s.weight ORDER BY 1", [True, False, True]),
    ("SELECT c.id, s.weight, t.y FROM caps c, shipments s LEFT JOIN LATERAL "
     "(SELECT 5 FROM ((SELECT c.id) a LEFT JOIN (SELECT 1) b ON false) j "
     "WHERE length(j::text) > 3) t(y) ON true WHERE c.id = 2 ORDER BY 1, 2", [True, True, True]),
    ("SELECT 1 FROM ((SELECT (SELECT 7) AS x) a CROSS JOIN caps c) j "
     "WHERE (SELECT 2 WHERE j IS NULL) IS NULL", [False]),
    ("SELECT 1 FROM ((SELECT (SELECT 7) AS x) a CROSS JOIN caps c) j "
     "WHERE (3, 4) IN (SELECT (j IS NULL)::int, count(*) FROM rates)", [False]),
    ("SELECT 1 FROM ((SELECT (SELECT 7) AS x) a CROSS JOIN caps c) j "
     "WHERE EXISTS (SELECT 1 FROM rates TABLESAMPLE SYSTEM ((j IS NULL)::int * 50))", [False]),
    ("SELECT (SELECT row_alias FROM (SELECT 1, 2 WHERE id > 0 UNION ALL "
     "SELECT 3, 4.0 WHERE id <= 0) row_alias) FROM caps", [True]),
]

# Do not borrow a hidden sibling, discard a conflicting column, replace
# a named cast with a structural match, or treat a system field as a row.
BOUNDARY = [
    ("SELECT * FROM shipments s, LATERAL (VALUES (s.*::caps)) a", "42846"),
    ("SELECT * FROM shipments s, LATERAL (VALUES (s.*::missing_type)) a", "42704"),
    ("SELECT * FROM shipments s, LATERAL (VALUES (missing.*::shipments)) a", "42P01"),
    ("SELECT * FROM shipments s, LATERAL (VALUES (s.*::shipments)) s", "42712"),
    ("SELECT * FROM shipments s, LATERAL (VALUES (s.*::shipments)) a(x,y)", "42P10"),
    ("SELECT * FROM shipments s, (VALUES (s.*::shipments)) a", "42P01"),
    ("SELECT * FROM shipments s RIGHT JOIN LATERAL (VALUES (s.*::shipments)) a ON true", "42P10"),
    ("SELECT * FROM caps c LEFT JOIN LATERAL "
     "(SELECT coalesce(c) FROM rates r WHERE c.ghost = r.id) z ON true", "42703"),
    ("SELECT * FROM caps c LEFT JOIN LATERAL "
     "(SELECT coalesce(c) FROM rates r WHERE ghost.id = r.id) z ON true", "42P01"),
    ("SELECT t.x FROM caps c, LATERAL "
     "(SELECT s.weight FROM (SELECT 1 AS n) s) t(x)", "42703"),
    ("SELECT t.x FROM shipments s, LATERAL "
     "(SELECT s.weight FROM (SELECT 1 AS n) s) t(x)", "42703"),
    ("SELECT * FROM caps c, shipments s, LATERAL (SELECT id) t", "42702"),
    ("SELECT (SELECT s::text) FROM (shipments s JOIN caps c ON true) j", "42703"),
    ("SELECT (SELECT j::text) FROM (shipments s JOIN caps c ON true) j ORDER BY 2", "42P10"),
    ("SELECT 1 FROM ((SELECT (SELECT 7) AS x) a CROSS JOIN caps c) j "
     "WHERE (3, 4) IN (SELECT (j IS NULL)::int FROM rates)", "42601"),
    ("SELECT 1 FROM ((SELECT (SELECT 7) AS x) a CROSS JOIN caps c) j "
     "WHERE (3, 4) IN (SELECT (j IS NULL)::int, count(*) FROM rates j)", "42803"),
    ("SELECT 1 FROM ((SELECT (SELECT 7) AS x) a CROSS JOIN caps c) j "
     "WHERE EXISTS (SELECT 1 FROM rates TABLESAMPLE missing_method ((j IS NULL)::int * 10))", "42704"),
    ("SELECT (SELECT row_alias FROM (SELECT 1, 2 WHERE id > 0 UNION ALL "
     "SELECT 3 WHERE id <= 0) row_alias) FROM caps", "42601"),
]


def setup(db):
    db.execute("SET search_path = public")
    for table, fields in TABLES.items():
        definition = ", ".join(f"{name} {typ}" for name, typ in fields.items())
        db.execute(f"CREATE TABLE {table} ({definition})")


def verify(sql, expected, observed, contract, checked):
    detail = sql, observed, expected, contract, checked
    if expected is None:
        require(contract["status"] == "unsupported" and checked["status"] in {"unsupported", "rejected"},
                detail)
        require(checked["diagnostic"]["code"] in {"expanded.rejected", contract["diagnostic"]["code"]}, detail)
        for report in (contract, checked):
            require(report["profile"] != PROFILE and report["evidence"] == "none"
                    and "outputColumns" not in report, detail)
        return
    require(contract["status"] == "valid" and contract["typePrecision"] == "exact"
            and contract["evidence"] == "declarative-derivation"
            and checked["status"] == "checked" and checked["evidence"] == "checker-acceptance", detail)
    require(contract["outputColumns"] == checked["outputColumns"] and
            contract["externalConditions"] == checked["externalConditions"], detail)
    fields = observed["columns"]
    identities = observed.get("catalog_types", {})
    for report in (contract, checked):
        cols = report["outputColumns"]
        require(report["profile"] == PROFILE and report["externalConditions"]
                and report["catalogUnchanged"] and [col["nullable"] for col in cols] == expected, detail)
        require(report["outputCollations"] == ["default" if typ == "text" else None for _, typ in fields],
                detail)
        require(len(cols) == len(fields), detail)
        for i, (col, (label, typ)) in enumerate(zip(cols, fields, strict=True)):
            nominal = identities.get(str(i))
            require(col["name"] == label and col.get("typeIdentity") == nominal, detail)
            if nominal is not None:
                # Observe resolves the live OID to a schema and type name.
                # An anonymous record cannot stand in for the named row.
                require(nominal == dict(schema="public", name=typ, array=False) and typ in TABLES
                        and col["type"] == f'"public"."{typ}"', detail)
            else:
                require(same_type(col["type"], typ), detail)


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    path = root / "schema.json"
    path.write_text(json.dumps(SCHEMA))
    cases = ([(sql, "00000", expected) for sql, expected in VALID]
             + [(sql, code, None) for sql, code in BOUNDARY])
    contexts = sorted(fingerprint([SCHEMA, sql]) for sql, _, _ in cases)
    require(len(set(contexts)) == len(cases) == 34, ("changed composite contexts", len(cases)))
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
    require(counts == dict(valid=16, unsupported=18), counts)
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
    print("Supplied composite scopes", result["contexts"], result["counts"], result["sqlstates"])
