#!/usr/bin/env python3
"""Sequence DDL with partial PostgreSQL 16.15 namespace and counter observations."""
import argparse
import re
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_create_population_cli import PHYSICAL
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired
from check_sequence_production_pairs_cli import (
    EARLY_CODE, IMPOSSIBLE, SETUPS, pairs, scalar, snapshot,
)
from check_vendored_postgresql_cli import collect
from table_creation_catalog import NAMESPACE_SQL

SETUP = dict(SETUPS, shadow=SETUPS["sequence"] +
             "; CREATE TEMP SEQUENCE witness_1 AS SMALLINT START 8; SELECT nextval('witness_1')")
EXTRA = [
    "CREATE SEQUENCE fresh INCREMENT BY -3 CACHE 2",
    "CREATE UNLOGGED SEQUENCE fresh AS INTEGER START 27 RESTART WITH 32 CYCLE",
    "CREATE TEMP SEQUENCE fresh AS SMALLINT CACHE 2",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 CACHE 0",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 SEQUENCE NAME fresh",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 AS text",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 INCREMENT 0",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 START 1.25",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 CACHE 9223372036854775808",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 CYCLE NO CYCLE",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 OWNED BY missing.x",
    "ALTER SEQUENCE public.witness_1 CYCLE",
    "ALTER SEQUENCE public.witness_1 AS SMALLINT INCREMENT BY 2 CACHE 4",
    "ALTER SEQUENCE IF EXISTS public.witness_1 CACHE 0",
    "ALTER SEQUENCE witness_1 MAXVALUE 5",
    "ALTER SEQUENCE witness_1 START 4 RESTART",
    "ALTER SEQUENCE IF EXISTS witness_1 RESTART WITH 3",
    "ALTER SEQUENCE IF EXISTS witness_1 CACHE 1.25",
    "ALTER SEQUENCE IF EXISTS witness_1 AS text",
]
CREATE = ["CREATE SEQUENCE IF NOT EXISTS witness_1 CACHE 0",
          "CREATE SEQUENCE IF NOT EXISTS witness_1 AS text",
          "CREATE SEQUENCE IF NOT EXISTS witness_1 CYCLE NO CYCLE",
          "CREATE SEQUENCE witness_1 CACHE 0",
          "CREATE SEQUENCE witness_1 AS text",
          "CREATE SEQUENCE witness_1 CYCLE NO CYCLE"]


def normalize(env):
    doc = deepcopy(env)
    doc["tableNamespace"]["relations"].sort()
    if "sequenceState" in doc:
        doc["sequenceState"]["entries"].sort(key=lambda x: (x["id"]["schema"], x["id"]["name"]))
    return doc


def registration(db, mode):
    data = dict(tables=[], tableNamespace=scalar(db, NAMESPACE_SQL))
    if mode in ("inventory", "source"):
        state = snapshot(db)
        data.update(tables=state["tables"], sequenceState=state["sequenceState"])
    if mode == "source":
        seq = data["sequenceState"]
        seq["closedNames"] += [n for n in names() if n not in seq["closedNames"]]
        seq["entries"] = []
        for entry in counters(db):
            row = dict(entry, owner=seq["actor"], identity=False, ownedBy=None)
            if row["persistence"] == "p":
                del row["persistence"]
            seq["entries"].append(row)
    if mode in ("storage", "heap"):
        data["tableStorage"] = scalar(db, PHYSICAL)
    if mode == "heap":
        data["tableStorage"]["simpleParents"] = [["public", "witness_1"]]
        data["tables"] = snapshot(db)["tables"]
    return normalize(data)


def upstream():
    lines = [*range(6, 12), *range(22, 34), 35, 36, *range(38, 44), *range(45, 49),
             112, 113, 133, 151, 152, 173, 178, 179, 184, 187, 188, 191, 199, 207, 215, 224,
             231, 258, 266, 276, 284, 301]
    source = {line: q for q, refs in collect()[2].items()
              for path, line, _, _ in refs if path == "src/test/regress/sql/sequence.sql"}
    selected = [(line, source[line]) for line in lines]
    require(len(selected) == 52 and digest(selected) ==
            "31f04c3f93e68533aca572b5d6bb549d6472ef3e8247e3e03e69d8f1a8f1cb9b", "reviewed SQL changed")
    return selected


def names():
    return ["sequence_test", "sequence_testx", "sequence_test_unlogged", "sequence_test_temp1",
            "foo_seq", "myseq2", "myseq3", "seq", "seq2", "seq3"] + [
                "sequence_test" + str(i) for i in range(2, 15)]


def counters(db):
    result = []
    for schema, name, persist, direct_owner, params in db.execute("""
        SELECT n.nspname,c.relname,c.relpersistence,pg_get_userbyid(c.relowner)=current_user,
            json_build_object('type',seqtypid::regtype::text,
            'start',seqstart,'increment',seqincrement,'min',seqmin,'max',seqmax,'cycle',seqcycle,'cache',seqcache)
        FROM pg_sequence s JOIN pg_class c ON s.seqrelid=c.oid JOIN pg_namespace n ON c.relnamespace=n.oid
        WHERE c.relname=ANY(%s) AND n.nspname=ANY(current_schemas(true)) ORDER BY n.nspname,c.relname""",
        (["witness_1", "fresh"] + names(),)):
        require(direct_owner and re.fullmatch(r"pg_temp_[0-9]+|public", schema) and re.fullmatch(r"[a-z0-9_]+", name),
                ("unexpected counter", schema, name))
        last, called = db.execute(f'SELECT last_value, is_called FROM "{schema}"."{name}"').fetchone()
        result.append(dict(id=dict(schema=schema, name=name), persistence=persist,
                           params=dict(params, last=last, called=called)))
    return result


def observe(db, text, mode):
    notices = []

    def handler(n):
        if n.severity_nonlocalized == "NOTICE":
            notices.append(n.sqlstate)

    db.add_notice_handler(handler)
    try:
        with db.transaction(force_rollback=True):
            try:
                db.execute(text)
            except psycopg.Error as e:
                return e.sqlstate, None, None, []
            return "00000", registration(db, mode), counters(db), notices
    finally:
        db.remove_notice_handler(handler)


def verify(key, row, code, before, after, actual, notices):
    require(row["externalConditions"], key)
    if code != "00000":
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                and row["refutation"] == "sequence-lookup" and not {"sequenceChange", "outputCatalog"} & row.keys(),
                (key, code, str(row)[:320]))
        return
    require(row["status"] == "valid" and row["outputColumns"] == [] and
            normalize(row["outputCatalog"]) == after, (key, str(row)[:340]))
    require(row["catalogUnchanged"] == (before == after), ("catalog change", key))
    require(row.get("outputSequenceState") == row["outputCatalog"].get("sequenceState"), ("counter post-state", key))
    if notices:
        require(notices in (["42P07"], ["42P01"], ["00000"]) and row["catalogUnchanged"] and row["skipped"]
                and "sequenceChange" not in row and before == after, (key, notices))
    else:
        require(not row.get("skipped") and row["sequenceChange"] in actual, (key, row.get("sequenceChange"), actual))


def stable(values):
    # The backend number of the temporary namespace is not stable.
    return [dict(r, id=dict(r["id"], schema="pg_temp")) if r["id"]["schema"].startswith("pg_temp_")
            else r for r in values or []]


def compare(args, db, path, mode, tag, items, rows, supplied=None):
    env = supplied if supplied is not None else registration(db, mode)
    before = counters(db)
    forms, docs = paired(args.binary, path, env, [q for _, q, _ in items])
    for (i, q, expected), form, row in zip(items, forms, docs, strict=True):
        key = tag, i, q
        require(expected is None or form == expected, key)
        obs = observe(db, q, mode)
        require(obs == observe(db, form, mode), ("canonical", key))
        code, after, actual, notices = obs
        for sql in (q, form):
            checked_report(args.binary, path, sql, row)
        if args.baseline:
            require(row["status"] == "unsupported", ("prior", key, str(row)[:300]))
        else:
            verify(key, row, code, env, after, actual, notices)
        rows.append((key, form, code, stable(before), stable(actual), notices))
    if supplied is not None:
        require(len(items) == 1, "one handoff at a time")
        if code == "00000":
            db.execute(q)
            successor = after if args.baseline else normalize(row["outputCatalog"])
        else:
            successor = env
        require(registration(db, mode) == successor, ("handoff", key))
        return successor
    print(tag, len(items), flush=True)


def guards(args, db, path):
    db.execute("CREATE SEQUENCE witness_1; CREATE TYPE busy AS ENUM ('tag')")
    base = registration(db, "inventory")
    sparse = registration(db, "namespace")
    tests = []
    stmt = "ALTER SEQUENCE witness_1 CYCLE"
    tests.extend([(sparse, stmt), (sparse, "CREATE TEMPORARY SEQUENCE fresh"),
                  (base, "CREATE SEQUENCE busy"), (base, "ALTER SEQUENCE witness_1 OWNED BY anchor.ident"),
                  (base, "ALTER SEQUENCE witness_1 AS int8"), (base, "ALTER SEQUENCE other.witness_1 CYCLE"),
                  (dict(base, rawModeVariables=["x"]), stmt), (dict(base, extra=True), stmt)])
    for name in ("entries", "owner", "identity", "bounds", "temp", "create", "path", "duplicate", "acl"):
        env = deepcopy(base)
        seq, ns = env["sequenceState"], env["tableNamespace"]
        row = seq["entries"][0]
        if name == "entries":
            seq["entries"] = []
        elif name == "owner":
            row["owner"] = "pg_monitor"
        elif name == "identity":
            row["identity"] = True
        elif name == "bounds":
            row["params"]["increment"] = 0
        elif name == "temp":
            seq["tempNamespace"] = "pg_temp_0"
        elif name == "create":
            seq["createSchemas"] = []
        elif name == "path":
            ns["searchPath"].remove("pg_catalog")
        elif name == "duplicate":
            ns["relations"].append(["public", "witness_1"])
        elif name == "acl":
            seq["defaultAclSchemas"] = []
        tests.append((env, stmt if name != "acl" else "CREATE SEQUENCE fresh"))
    foreign = deepcopy(base)
    foreign["sequenceState"]["tables"][0]["owner"] = "pg_monitor"
    tests.append((foreign, "ALTER SEQUENCE anchor CYCLE"))
    wrong_acl = registration(db, "storage")
    wrong_acl["tableStorage"]["tempPrivilege"] = False
    tests.append((wrong_acl, "CREATE TEMP SEQUENCE fresh"))
    for data, sql in tests:
        forms, reports = paired(args.binary, path, data, [sql])
        require(reports[0]["status"] == "unsupported", ("unexpected decision", sql, str(reports[0])[:264]))
        for text in (sql, forms[0]):
            checked_report(args.binary, path, text, reports[0])
    return len(tests)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    rows = []
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "context.json"
        pending = [(i, q, c) for i, q, c in pairs(args.binary, path) if i < 30000
                   and i not in EARLY_CODE and i not in IMPOSSIBLE]
        require(len(pending) == 42, pending)
        db.execute("CREATE TEMP TABLE init_scope(x int); CREATE TABLE public.anchor(ident int)")
        for tag, setup in SETUP.items():
            with db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                extra = [(None, q, None) for q in EXTRA if tag != "absent" or "OWNED BY" not in q]
                compare(args, db, path, "inventory", tag, pending + extra, rows)
        compare(args, db, path, "storage", "storage", pending, rows)
        regular = [case for case in pending if "TEMP" not in case[1]]
        compare(args, db, path, "namespace", "namespace", regular, rows)
        with db.transaction(force_rollback=True):
            db.execute("CREATE TABLE witness_1(k int); SET LOCAL ROLE pg_monitor")
            compare(args, db, path, "namespace", "denied",
                    [case for case in regular if case[1].startswith("CREATE")] + [(None, q, None) for q in CREATE], rows)
        with db.transaction(force_rollback=True):
            db.execute("CREATE TABLE witness_1(k int)")
            compare(args, db, path, "heap", "heap", regular, rows)
        with db.transaction(force_rollback=True):
            db.execute("CREATE TEMP TABLE witness_1(k int); CREATE ROLE reader; "
                       "REVOKE TEMPORARY ON DATABASE postgres FROM PUBLIC; SET LOCAL ROLE reader")
            temp = [c for c in pending if "TEMP" in c[1]]
            compare(args, db, path, "storage", "temp-denied",
                    temp + [(None, q.replace("CREATE SEQUENCE", "CREATE TEMP SEQUENCE"), None) for q in CREATE], rows)
        with db.transaction(force_rollback=True):
            held = guards(args, db, path)
        with db.transaction(force_rollback=True):
            # Only the selected DDL is replayed. No intervening nextval or
            # setval calls from the source file are assumed.
            env = registration(db, "source")
            for line, sql in upstream():
                env = compare(args, db, path, "source", "source", [(line, sql, None)], rows, env)
    counts = dict(sorted(Counter(r[2] for r in rows).items()))
    stats = (len(rows), counts, sum(r[2] == "00000" and r[3] != r[4] for r in rows),
             sum(bool(r[5]) for r in rows), held, digest(rows))
    require(stats == (427, {"00000": 203, "22003": 1, "22023": 37, "22P02": 3, "42501": 24,
                            "42601": 6, "42704": 3, "42809": 56, "42P01": 70, "42P07": 24},
                      129, 60, 19, "390b135afdbc99715ce9abb2a964b8611379ceff20a36b0105e0459c69319423"), stats)
    source = Counter(r[2] for r in rows if r[0][0] == "source")
    require(source == {"00000": 38, "22023": 13, "42704": 1}, source)
    print("Sequence lookup", stats)


if __name__ == "__main__":
    main()
