#!/usr/bin/env python3
"""Compare supplied nested query scopes with PostgreSQL 16.15 Parse/Describe."""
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


CONTEXTS = "318d85c3222102319b54baf52221ab5a3393abf4e26fd2d6c52644a0b2d1c51b"
NATIVE = "0751de52dd07c15f56a6b7d99d876691984680db82411949910701c1238cc2c3"
# Prior contract and checked reports for the 13 conservative boundary cases.
BOUNDARIES = "e68f80e150134c68dc6a2fd10202d879557bdaa53e0b3e2148211265a2f07f03"
PROFILE = "sqlean-pg16-supplied-nested-scopes-v0.1"
TABLES = {
    "accounts": {"id": "int", "region": "int", "balance": "bigint"},
    "entries": {"id": "bigint", "account_id": "int", "amount": "smallint"},
    "flags": {"id": "int", "enabled": "boolean"},
}
SCHEMA = dict(tables=[
    dict(name=name, columns=[dict(name=col, type=t, nullable=True) for col, t in cols.items()])
    for name, cols in TABLES.items()
])


def recursive(anchor, step, union="UNION"):
    return (f"SELECT sum(s.n) FROM accounts a CROSS JOIN LATERAL (WITH RECURSIVE walk(n) AS "
            f"(SELECT {anchor} {union} SELECT {step} FROM walk WHERE n<10) SELECT * FROM walk) s")


def snapshot(definition, body="SELECT (SELECT n FROM snapshot)"):
    return f"SELECT (WITH snapshot{definition} {body}) FROM accounts a"


def ranged(arg, alias="s", lateral="LATERAL"):
    return (f"SELECT * FROM (VALUES(2,1),(4,3)) v(x,y), {lateral} (SELECT id FROM accounts a "
            f"WHERE id = ANY (SELECT account_id FROM entries e WHERE e.amount > {arg} OFFSET 0)) {alias}")


def valid():
    yield ("SELECT a.id, e.amount FROM accounts a LEFT JOIN entries e ON a.id=e.account_id "
           "WHERE e.id = ANY (SELECT id FROM flags f WHERE f.id < a.id)")
    for test in ("= ANY", "< ALL", "IN"):
        yield f"SELECT a.id FROM accounts a WHERE a.id {test} (SELECT account_id FROM entries e WHERE e.id>a.balance)"
    yield ("SELECT (SELECT account_id FROM entries e WHERE a.id=e.account_id AND EXISTS "
           "(SELECT 1 FROM flags f WHERE f.id=e.id AND f.id=a.id)) FROM accounts a")
    yield ranged("v.x")
    yield ("SELECT * FROM accounts a, LATERAL (SELECT * FROM entries e, LATERAL "
           "(SELECT * FROM (SELECT id FROM flags f WHERE f.id IN "
           "(SELECT a.id WHERE e.id=(SELECT greatest(a.id,f.id))) OFFSET 0) z) g WHERE e.id=g.id) j")
    yield ("SELECT s.* FROM (VALUES(1)) v(x) LEFT JOIN (SELECT 9 AS c, f.id AS y FROM flags f "
           "WHERE NOT EXISTS (SELECT 1 FROM entries e WHERE e.account_id=f.id)) s ON true WHERE s.c=s.y")
    yield ("SELECT (SELECT linked) AS observed FROM (SELECT EXISTS(SELECT 1 FROM entries e "
           "WHERE account_id=a.id) AS linked, 3 AS k FROM accounts a) d JOIN flags f ON f.id=k")
    yield ("SELECT sum(s.matching::int) FROM accounts a CROSS JOIN LATERAL "
           "(SELECT f.id IN (SELECT account_id FROM entries WHERE amount<=a.region) AS matching, "
           "random() AS r FROM flags f WHERE f.id=a.id) s")
    for operation in ("UNION", "UNION ALL"):
        yield recursive("a.id", "n+1", operation)
    yield snapshot("(n) AS (VALUES(a.id))")
    yield snapshot("(n) AS (VALUES(a.id))", "VALUES((SELECT n FROM snapshot))")
    yield snapshot("(n) AS (VALUES(a.balance))", "VALUES((SELECT n FROM snapshot))")
    yield snapshot("(n) AS (VALUES(a.id))", "SELECT n FROM snapshot")
    yield ("WITH a AS (SELECT balance AS k,(SELECT id) AS n FROM accounts), "
           "b AS (SELECT k,row_number() OVER (PARTITION BY k) AS r FROM a), "
           "c AS (SELECT a.k, ARRAY(SELECT b.k FROM b WHERE b.k=a.k) FROM a) SELECT * FROM c")
    for option in ("", "MATERIALIZED ", "NOT MATERIALIZED "):
        yield (f"SELECT id FROM (WITH prior AS {option}(SELECT * FROM entries) "
               "SELECT id,(SELECT amount FROM prior WHERE prior.account_id=a.id) AS delta FROM accounts a) s")
    yield ("WITH prior AS (SELECT * FROM entries) "
           "SELECT id,(SELECT amount FROM prior WHERE prior.account_id=a.id) AS delta FROM accounts a")
    # The CTE hides the base accounts table. Its id is bigint and the
    # surrounding flags.id is integer. Native labels alone cannot detect a leak.
    yield ("WITH accounts AS (SELECT * FROM entries) SELECT id,"
           "(SELECT id FROM accounts WHERE account_id=f.id) AS ref FROM flags f")


def invalid():
    yield recursive("a.id", "n+1::bigint"), "42804"
    yield recursive("a.id::smallint", "n+1", "UNION ALL"), "42804"
    yield recursive("a.region::smallint", "n+1::bigint"), "42804"


def boundaries():
    yield ranged("v.x", lateral=""), "42P01"
    yield ranged("v.missing"), "42703"
    yield ranged("v.x", alias="s(x,y)"), "42P10"
    yield ranged("v.x", alias="v"), "42712"
    yield ("SELECT * FROM accounts a RIGHT JOIN LATERAL (SELECT id FROM entries e "
           "WHERE id = ANY(SELECT id FROM flags f WHERE f.id=a.id)) s ON TRUE"), "42P10"
    yield recursive("a.id", "sum(n)"), "42P19"
    yield snapshot("(n) AS (VALUES(a.missing))"), "42703"
    yield snapshot("(n,k) AS (VALUES(a.id))"), "42P10"
    yield snapshot("(n) AS (VALUES(a.id))", "SELECT (SELECT n,n FROM snapshot)"), "42601"
    yield "SELECT (SELECT id FROM entries e, flags f WHERE e.account_id=a.id) FROM accounts a", "42702"
    for subquery, state in [
        ("SELECT e.id,e.amount FROM entries e WHERE e.account_id=a.id", "42601"),
        ("SELECT f.enabled FROM flags f WHERE f.id=a.id", "42883"),
        ("SELECT e.id FROM entries e WHERE e.account_id=missing.id", "42P01"),
    ]:
        yield f"SELECT a.id FROM accounts a WHERE a.id = ANY ({subquery})", state


def cases():
    return ([("valid", q, "00000") for q in valid()] + [("invalid", *row) for row in invalid()]
            + [("unsupported", *row) for row in boundaries()])


def setup(conn):
    conn.execute("SET search_path = public")
    for table, columns in TABLES.items():
        fields = ", ".join(f"{col} {typ}" for col, typ in columns.items())
        conn.execute(f"CREATE TABLE {table} ({fields})")


def verify(sql, mode, state, observed, contract, checked):
    detail = (sql, observed, contract, checked)
    require(contract["status"] == mode, detail)
    if mode == "unsupported":
        require(checked["status"] == "rejected" and contract["profile"] != PROFILE and
                checked["profile"] != PROFILE and contract["diagnostic"]["code"] in
                {"lateral_source", "subquery_correlation"}, detail)
        return
    require(checked["status"] == ("checked" if mode == "valid" else "rejected"), detail)
    for doc in (contract, checked):
        require(doc["profile"] == PROFILE and doc["externalConditions"], detail)
        if mode == "invalid":
            require(doc["evidence"] == "none" and "outputColumns" not in doc and
                    doc["diagnostic"]["code"] == "postgresql." + state, detail)
            continue
        columns = doc["outputColumns"]
        require(doc["catalogUnchanged"] and doc["outputCollations"] == [None] * len(columns)
                and len(columns) == len(observed["columns"]), detail)
        for col, (name, typ) in zip(columns, observed["columns"], strict=True):
            require(col["name"] == name and same_type(col["type"], typ), detail)
    if mode == "valid":
        require(contract["typePrecision"] == "exact" and contract["evidence"] == "declarative-derivation"
                and checked["evidence"] == "checker-acceptance"
                and contract["outputColumns"] == checked["outputColumns"], detail)


def replay(binary, path, conn, inputs):
    statements = typed(binary, path, [sql for _, sql, _ in inputs])
    rendered = typed(binary, path, [s["canonical"] for s in statements])
    cache, syntax, native, results = {}, [], [], []
    for (mode, source, state), item, back in zip(inputs, statements, rendered, strict=True):
        canonical = item["canonical"]
        require(back["ast"] == item["ast"] and back["canonical"] == canonical, ("typed round trip", source))
        syntax.append([item["ast"], canonical])
        observations, reports = [], []
        for sql, row in ((source, item), (canonical, back)):
            observed = observe(conn, sql, cache)
            if state == "00000":
                require(observed["status"] == "described" and observed["parameters"] == [], (sql, observed))
            else:
                require(observed == dict(status="prepare_error", sqlstate=state), (sql, observed, state))
            observations.append(observed)
            pair = [assurance(binary, sql, tier, path) for tier in ("contract", "checked")]
            require(row["static"] == pair[0], ("script disagrees with contract", sql, row["static"], pair[0]))
            verify(sql, mode, state, observed, *pair)
            reports.append(pair)
        require(observations[0] == observations[1] and reports[0] == reports[1], ("canonical changed", source))
        native.append(observations[0])
        results.append(reports[0])
    return syntax, native, results


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    path = root / "schema.json"
    path.write_text(json.dumps(SCHEMA))
    inputs = cases()
    contexts = sorted(fingerprint([SCHEMA, sql]) for _, sql, _ in inputs)
    size = len(contexts)
    require(size == len(set(contexts)) == 38 and fingerprint(contexts) == CONTEXTS, "changed scope inputs")
    with local_cluster(args.local_bin) as conn:
        setup(conn)
        syntax, native, results = replay(args.binary, path, conn, inputs)
    counts = Counter(doc["status"] for doc, _ in results)
    states = Counter(observed.get("sqlstate", "00000") for observed in native)
    deferred = [pair for pair in results if pair[0]["status"] == "unsupported"]
    require(counts == dict(valid=22, invalid=3, unsupported=13), counts)
    require(fingerprint(native) == NATIVE, ("changed PostgreSQL observations", fingerprint(native)))
    require(fingerprint(deferred) == BOUNDARIES, ("changed boundary reports", fingerprint(deferred)))
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return dict(binarySha256=binary, postgresSha256=pg, serverVersion=160015, driverSha256=digest(Path(__file__)),
                contexts=size, contextsSha256=CONTEXTS, syntaxSha256=fingerprint(syntax), nativeSha256=NATIVE,
                reportsSha256=fingerprint(results), counts=counts, sqlstates=states, boundariesSha256=BOUNDARIES,
                checked=Counter(doc["status"] for _, doc in results),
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
    print("Supplied nested scopes", result["contexts"], result["counts"], result["sqlstates"])
