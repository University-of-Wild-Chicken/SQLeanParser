#!/usr/bin/env python3
"""Check conditional destination contracts on PostgreSQL 16.15.

COPY TO PROGRAM and file statements stay in the parser. Only independently
pinned STDOUT siblings may reach a PostgreSQL COPY command. The reviewed
EXPLAIN and view probes run in separate rollback transactions.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_routine_options_cli import assurance
from check_initial_utility_environment_cli import LOCAL, STREAM
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

# Original eight cases, followed by independent probes with a different
# destination, plan format, operator, drop behavior, row count or lock.
CASES = [
    (LOCAL[15][0], "explain-create-table", "text"),
    (LOCAL[16][0], "create-view", "app"),
    (LOCAL[22][0], "drop-view", "pg_temp"),
    (LOCAL[33][0], "create-view", "missing_namespace"),
    *((STREAM[i][0], "copy-to", STREAM[i][2]) for i in (1, 2, 4, 5)),
    ("EXPLAIN (FORMAT JSON) CREATE TABLE public.d AS SELECT FROM pg_catalog.pg_class",
     "explain-create-table", "json"),
    ("CREATE VIEW aux AS SELECT 3 OPERATOR(other_ns.-) 1 AS sub", "create-view", "other_ns"),
    ("DROP VIEW pg_temp.another CASCADE", "drop-view", "pg_temp"),
    ("COPY (SELECT WHERE false) TO PROGRAM 'demo_1'", "copy-to", "COPY (SELECT WHERE false) TO STDOUT"),
    ("COPY (SELECT FOR SHARE) TO '/tmp/x_1.csv'", "copy-to", "COPY (SELECT FOR SHARE) TO STDOUT"),
]
PAIRS = "c5f4d17da89795ca93b3d8be1d6ccbdf3970637c69e5d38a25965a67d32f3c4a"
SIBLINGS = "c20fb491db6b592cb6e9944afb7dc5b755f528444b3e1c2cf3637bb7e92d8db4"
PRIOR = "3940dc6ef89d45108b78405352008489f029ba6966587e3a642aa575e43f4f37"


def select_pairs(binary, path):
    texts = [q for q, _, _ in CASES]
    forms = typed(binary, path, texts, None)
    pairs = list(zip(texts, [d["canonical"] for d in forms], strict=True))
    streams = [s for _, action, s in CASES if action == "copy-to"]
    output = typed(binary, path, streams, None)
    siblings = list(zip(streams, [d["canonical"] for d in output], strict=True))
    require(fingerprint(pairs) == PAIRS and fingerprint(siblings) == SIBLINGS, "changed utility SQL pairs")
    return forms, pairs, siblings


def observe(bins, pairs, siblings):
    import psycopg
    require(fingerprint(pairs) == PAIRS and fingerprint(siblings) == SIBLINGS, "unreviewed SQL")
    with local_cluster(bins) as db:
        require(db.execute("SELECT pg_my_temp_schema(), 'pg_class'::regclass::oid").fetchone() == (0, 1259),
                "unexpected namespace state")
        streams = iter(siblings)
        for (_, action, detail), pair in zip(CASES, pairs, strict=True):
            if action == "copy-to":
                protocol = next(streams)
                require(protocol[0] == detail, "wrong COPY sibling")
                for sql in protocol:
                    require(sql.rstrip(";").endswith(" TO STDOUT") and "PROGRAM" not in sql and "'" not in sql,
                            "only the reviewed client protocol is allowed")
                    with db.transaction(force_rollback=True), db.cursor().copy(sql) as stream:
                        data = b"".join(stream)
                    require(data == (b"" if "WHERE" in sql else b"\n"), (sql, data))
                continue
            for sql in pair:
                require(sql.startswith(("EXPLAIN ", "CREATE VIEW ", "DROP VIEW ")), "unexpected command")
                try:
                    with db.transaction(force_rollback=True):
                        cur = db.execute(sql)
                        require(action == "explain-create-table", (sql, "view accepted"))
                        col, = cur.description
                        require(col.name == "QUERY PLAN" and col.type_code == {"text": 25, "json": 114}[detail], sql)
                        require(cur.fetchall() and db.execute(
                            "SELECT to_regclass('public.sample'), to_regclass('public.d')"
                        ).fetchone() == (None, None), ("EXPLAIN changed the catalog", sql))
                except psycopg.Error as exc:
                    require(action in {"create-view", "drop-view"} and exc.sqlstate == "3F000"
                            and detail in exc.diag.message_primary, (sql, exc))
        require(next(streams, None) is None, "untested COPY siblings")


def verify(doc, fresh, action, detail, sql):
    result = doc["utilityDestination"]
    require(result["action"] == action and doc["externalConditions"] and
            doc["status"] == fresh["status"] and doc["profile"] == fresh["profile"], (sql, doc))
    if action == "copy-to":
        channel = "program" if " TO PROGRAM " in sql else "file"
        require(result == dict(action=action, channel=channel, descriptorOnly=True,
                               execution="external", protocolSibling="stdout") and
                doc["status"] == "valid" and doc["copyColumns"] == fresh["copyColumns"] == [] and
                doc["copyOptions"] == fresh["copyOptions"] and doc["catalogUnchanged"] and
                doc["staticContract"]["channel"] == channel, (sql, doc))
    elif action == "explain-create-table":
        require(result["sourceOid"] == 1259 and result["created"] is False and doc["catalogUnchanged"]
                and doc["status"] == "valid" and doc["outputColumns"] == fresh["outputColumns"] ==
                [dict(name="QUERY PLAN", type=detail, nullable=False)]
                and doc["outputCollations"] == fresh["outputCollations"]
                and "outputMaterializationState" not in doc, (sql, doc))
    else:
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.3F000"
                and result["sqlstate"] == "3F000" and result["missingSchema"] == detail, (sql, doc))


def exclusions(binary, path, texts):
    outside = [
        "COPY (SELECT 1) TO PROGRAM 'unavailable'", "COPY (SELECT) TO PROGRAM 'demo --arg'",
        "COPY (SELECT) TO '/tmp/../t'", "COPY (SELECT) TO '/tmp/x' WITH (FORMAT csv)",
        "COPY (SELECT) TO 'relative'", "COPY (SELECT) TO PROGRAM ''",
        "COPY (SELECT FROM missing) TO '/tmp/x'", "COPY data FROM PROGRAM 'demo'",
        "EXPLAIN ANALYZE CREATE TABLE public.d AS SELECT FROM pg_catalog.pg_class",
        "EXPLAIN CREATE TABLE public.d AS SELECT oid FROM pg_catalog.pg_class",
        "CREATE VIEW public.dep AS SELECT 1 OPERATOR(pg_catalog.+) 2 AS f", "DROP VIEW IF EXISTS pg_temp.another",
    ]
    for qs, schema in ((outside, {"tables": []}), (texts, {"tables": [], "rawModeVariables": ["v"]})):
        for item in typed(binary, path, qs, schema):
            require("utilityDestination" not in item["static"], item)
    denied = dict(tables=[], copyState=dict(database="postgres", readFiles=False, writeFiles=False,
                                           runPrograms=False, relations=[]))
    for item in typed(binary, path, [q for q in texts if q.startswith("COPY ")], denied):
        row = item["static"]
        require("utilityDestination" not in row and row["status"] == "invalid" and
                row["diagnostic"]["code"] == "postgresql.42501", row)


def check(args, path):
    fresh, pairs, siblings = select_pairs(args.binary, path)
    observe(args.local_bin, pairs, siblings)
    texts, printed = zip(*pairs, strict=True)
    source = typed(args.binary, path, texts, {"tables": []})
    rendered = typed(args.binary, path, printed, {"tables": [], "rawModeVariables": []})
    path.write_text('{"tables":[]}')
    records, prior = [], []
    for i, ((sql, action, detail), pair) in enumerate(zip(CASES, pairs, strict=True)):
        a, b = source[i], rendered[i]
        doc = a["static"]
        require(a["ast"] == b["ast"] == fresh[i]["ast"] and a["canonical"] == b["canonical"] == pair[1]
                and doc == b["static"], (sql, "source/rendering drift"))
        verify(doc, fresh[i]["static"], action, detail, sql)
        prior.append((doc["priorDiagnostic"], doc.get("staticContract")))
        for text in pair:
            for tier, status in (("contract", doc["status"]), ("checked", "checked" if doc["status"] == "valid"
                                                             else "rejected")):
                answer = assurance(args.binary, text, tier, path)
                require(answer["status"] == status and all(answer.get(k) == doc.get(k) for k in
                        ("utilityDestination", "priorDiagnostic", "staticContract", "externalConditions",
                         "diagnostic", "copyOptions", "copyColumns", "catalogUnchanged")), (text, answer))
        records.append(dict(sqlSha256=sha(sql), canonicalSha256=sha(pair[1]), action=action,
                            observed="stdout-sibling" if action == "copy-to" else "direct",
                            status=doc["status"], staticSha256=fingerprint(doc)))
    require(fingerprint(prior) == PRIOR, "original diagnostic or contract changed")
    exclusions(args.binary, path, texts)
    return records


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = check(args, Path(tmp) / "schema.json")
    report = dict(serverVersion=160015, pairsSha256=PAIRS, protocolSha256=SIBLINGS, priorSha256=PRIOR,
                  driverSha256=digest(Path(__file__)), binarySha256=digest(args.binary),
                  postgresSha256=digest(args.local_bin / "postgres"),
                  counts=Counter(r["action"] for r in records), records=records)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Verified 13 destination pairs, including six COPY pairs checked only via STDOUT siblings.")


if __name__ == "__main__":
    main()
