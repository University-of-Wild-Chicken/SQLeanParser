#!/usr/bin/env python3
"""Compare row policy predicate transformation, role lookup and policy updates."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_routine_options_cli import assurance
from check_initial_scalar_calls_cli import typed
from check_postgresql_cli import connection
from check_postgresql_production_pairs_cli import probes
from check_row_policy_cli import META, OBJ, PROFILE, STATE, TABLE

RELATION = "witness_1"
POLICIES = META.replace("items", RELATION)
FINGERPRINT = "59ba18c1d0aa9388f7550218b10519d73f76b17104242c2b01e6dfbc5c750c5b"


def inputs():
    grammar = probes() + probes(True)
    selected = [33, 72, *range(2302, 2446), 18213, 18214]
    rows = [(str(i), grammar[i]["sql"]) for i in selected if i not in (2306, 2349, 2366, 2414, 2431)]
    assert len(rows) == 143 and hashlib.sha256(json.dumps(rows).encode()).hexdigest() == FINGERPRINT
    return [q for _, q in rows]


def empty_names():
    return dict(creationSchema="public", namespaces=["pg_catalog", "public"], createSchemas=["public"],
                searchPath=["pg_catalog", "public"], relations=[], types=[])


def snapshot(server, present):
    if not present:
        return dict(tables=[], tableNamespace=empty_names())
    table = dict(TABLE, name=RELATION, columns=TABLE["columns"][:1])
    state = dict(STATE, objects=[dict(STATE["objects"][0], id=dict(OBJ, name=RELATION), columns=["k"])])
    return dict(tables=[table], privilegeState=state, policyState=server.execute(POLICIES).fetchone()[0])


def observe(server, q):
    with server.transaction(force_rollback=True):
        try:
            server.execute(q)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", server.execute(POLICIES).fetchone()[0]


def compare(binary, server, path, q, result):
    sqlstate, output = observe(server, q)
    contract = assurance(binary, q, "contract", path)
    checked = assurance(binary, q, "checked", path)
    for report, yes, no in ((result, "valid", "invalid"), (contract, "valid", "invalid"),
                             (checked, "checked", "rejected")):
        assert report["profile"] == PROFILE, (q, report)
        if sqlstate == "00000":
            assert report["status"] == yes and report["outputPolicyState"] == output, (q, report, output)
        else:
            assert report["status"] == no and "outputPolicyState" not in report, (q, report, sqlstate)
            assert report["diagnostic"]["code"] == "postgresql." + sqlstate, (q, report, sqlstate)
    return sqlstate


def matrix(binary, server, path):
    from check_literal_statement_coverage import POLICY_CLAUSES
    clauses = ["CREATE POLICY bad ON items FOR SELECT WITH CHECK (true)",
               "CREATE POLICY bad ON items FOR DELETE WITH CHECK (true)",
               "CREATE POLICY bad ON items FOR INSERT USING (true)"]
    assert {hashlib.sha256(q.encode()).hexdigest() for q in clauses} == POLICY_CLAUSES
    assert server.execute("SELECT to_regclass('items')").fetchone() == (None,)
    path.write_text('{"tables":[]}')
    for q, row in zip(clauses, typed(binary, clauses, path), strict=True):
        assert compare(binary, server, path, q, row["static"]) == "42601"
        initial, = typed(binary, [q], None)
        assert initial["static"]["diagnostic"]["code"] == "postgresql.42601"
    originals = inputs()
    totals = Counter()
    for setup in (None, "CREATE TABLE witness_1 (k int)", "CREATE POLICY witness_1 ON witness_1",
                  "DROP POLICY witness_1 ON witness_1; CREATE POLICY witness_1 ON witness_1 FOR INSERT"):
        if setup:
            server.execute(setup)
        context = snapshot(server, setup is not None)
        path.write_text(json.dumps(context))
        source = list(typed(binary, originals, path))
        rendered = [row["canonical"] for row in source]
        canonical = list(typed(binary, rendered, path))
        for q, a, b in zip(originals, source, canonical, strict=True):
            assert a["canonical"] == b["canonical"] and a["ast"] == b["ast"], q
            x = compare(binary, server, path, q, a["static"])
            y = compare(binary, server, path, a["canonical"], b["static"])
            assert x == y, (q, x, y)
            totals[x] += 1
        assert snapshot(server, setup is not None) == context
    assert totals == {"42P01": 143, "42601": 384, "42804": 6, "42703": 6,
                      "42704": 3, "42710": 16, "00000": 14}, totals
    return totals


def omitted(binary, path):
    path.write_text('{"tables":[]}')
    originals = inputs()
    docs = list(typed(binary, originals, path))
    counts = Counter()
    for text, row in zip(originals, docs, strict=True):
        independent = "DEFAULT" in text
        for doc, bad in [(row["static"], "invalid"), (assurance(binary, text, "checked", path), "rejected")]:
            assert doc["status"] == (bad if independent else "unsupported"), (text, doc)
            assert doc["diagnostic"]["code"] == ("policy.default" if independent else "policy.catalog")
        counts[independent] += 1
    assert counts == {True: 128, False: 15}, counts


def controls(binary, server, path):
    catalog = snapshot(server, True)
    for context, sql, expected in [
        ({"tables": []}, "CREATE POLICY a ON missing FOR INSERT USING (true)", "42601"),
        (catalog, "CREATE POLICY p ON missing TO missing USING (DEFAULT)", "42704"),
        (catalog, "ALTER POLICY witness_1 ON witness_1 TO missing USING (DEFAULT)", "42704"),
        (catalog, "CREATE POLICY witness_1 ON witness_1 FOR DELETE WITH CHECK (false)", "42601"),
        (catalog, "ALTER POLICY witness_1 ON witness_1 USING (true)", "42601"),
        (catalog, "ALTER POLICY absent ON witness_1 USING (false)", "42704"),
        ({k: v for k, v in catalog.items() if k != "policyState"},
         "ALTER POLICY p ON witness_1 USING (DEFAULT)", "42601"),
    ]:
        path.write_text(json.dumps(context))
        row, = typed(binary, [sql], path)
        assert compare(binary, server, path, sql, row["static"]) == expected
    for context, q in [
        ({"tables": []}, "CREATE POLICY a ON missing"),
        (dict(tables=[], tableNamespace=empty_names()), "CREATE POLICY a ON missing TO missing"),
        (dict(tables=[], tableNamespace=empty_names()), "CREATE POLICY a ON app.missing"),
        (dict(tables=[], tableNamespace=dict(empty_names(), relations=[["public", "missing"]])),
         "CREATE POLICY a ON missing"),
        ({k: v for k, v in catalog.items() if k != "policyState"}, "ALTER POLICY p ON witness_1"),
    ]:
        path.write_text(json.dumps(context))
        for tier in ("contract", "checked"):
            doc = assurance(binary, q, tier, path)
            assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "policy.catalog", doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, prepare_threshold=None) as db:
        assert db.info.server_version == 160015
        db.execute("CREATE ROLE reader")
        path = Path(tmp) / "schema.json"
        totals = matrix(args.binary, db, path)
        omitted(args.binary, path)
        controls(args.binary, db, path)
    print("143 row-policy pairs in four catalogs with SQLSTATE and policy rows", dict(totals))


if __name__ == "__main__":
    main()
