#!/usr/bin/env python3
"""PostgreSQL 16.15 CREATE TABLE LIKE and OF with a source-only inventory."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_creation_lookup_cli import compare
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_table_creation_prerequisites_cli import NAMES, SETUP, START, heaps, inventory, observe

LIKE = [1259, 1277, 1362, 1366, 1367, *range(1594, 1618)]
TYPED = [311, 312, *range(1287, 1294), 1296, 1300,
         *range(1305, 1312), 1314, 1318, 1373, *range(1386, 1392)]
COMMIT = [1301, 1302, 1303, 1319, 1320, 1321]
ROLE = ["CREATE ROLE reader NOLOGIN", "GRANT CREATE ON SCHEMA public TO reader",
        "GRANT USAGE ON SCHEMA ddl TO reader", "SET LOCAL ROLE reader"]
CONTEXTS = [
    ("later", SETUP["simple"], LIKE),
    ("partitioned", SETUP["list"], LIKE),
    ("temporary", SETUP["temp"], LIKE),
    ("composite", SETUP["type"], LIKE + TYPED),
    ("implicit", SETUP["implicit_temp"], LIKE + TYPED + COMMIT),
    ("other", SETUP["other"], LIKE),
    ("zero", SETUP["zero"], LIKE),
    ("xtype", SETUP["xtype"], LIKE + TYPED),
    ("denied-table", SETUP["simple"] + ROLE, LIKE),
    ("denied-composite", SETUP["type"] + ["REVOKE USAGE ON TYPE ddl.witness_1 FROM PUBLIC"] + ROLE,
     LIKE + [311, 312, 1293, 1296, 1300, 1311, 1314, 1318, 1373, *range(1386, 1392)]),
]
EXTRA = [
    "CREATE TABLE fresh OF ddl.witness_1 (between NOT NULL, witness_1 WITH OPTIONS NULL)",
    "CREATE TABLE fresh OF witness_1 (abort WITH OPTIONS NOT NULL)",
    "CREATE TEMP TABLE fresh OF witness_1 (between NOT NULL) ON COMMIT DELETE ROWS",
    "CREATE UNLOGGED TABLE fresh OF witness_1 (abort, abort)",
    "CREATE TABLE fresh OF witness_1 (missing)",
    "CREATE TABLE fresh (LIKE ddl.witness_1, spare int)",
    "CREATE TABLE fresh (before_copy int, LIKE witness_1, after_copy text)",
    "CREATE UNLOGGED TABLE fresh (LIKE witness_1 INCLUDING ALL)",
    "CREATE TEMP TABLE fresh (LIKE ddl.witness_1) ON COMMIT DROP",
]
PIN = "515455d76751b00e9cba7f1d2638a083f87a45032b2974cd2867f32b56172d0d"


def snapshot(db, label):
    env = inventory(db, False)
    storage = env.pop("tableStorage")
    if not label.startswith("denied-"):
        env["viewDefinitions"] = dict(temporarySchema=storage["tempSchema"],
                                      canCreateTemporary=storage["tempPrivilege"], views=[])
    permissions = db.execute("""SELECT nspname, relname, has_table_privilege(c.oid, 'SELECT')
         FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace
         WHERE c.relkind IN ('r','p') AND c.relname='witness_1' ORDER BY nspname""").fetchall()
    tables = [[[schema, name], access] for schema, name, access in permissions]
    env["tableSources"] = dict(compositeTypes=storage["compositeTypes"],
                               tables=tables, plainCopies=storage["copySources"])
    return env


def replay(args, path, db, label, env, cases, events, hold=False):
    forms, reports = paired(args.binary, path, env, [q for _, q in cases])
    sample = {}
    for (i, sql), form, row in zip(cases, forms, reports, strict=True):
        case = label, i
        observed = observe(db, sql)
        require(observed == observe(db, form), ("canonical PostgreSQL", case))
        status, after, _ = observed
        fields = None
        if after and label != "guarded":
            before = {(t["schema"], t["name"]) for t in env["tables"]}
            new, = [r for r in after[0] if tuple(r["id"]) not in before]
            fields = [new["columns"], new["persistence"], new["ofType"]]
            if label == "physical":
                require(not new["sequences"] and not new["constraints"] and
                        all(not identity and not generated and default is None
                            for _, _, _, identity, generated, default in new["physical"]), ("copy leak", case))
            if label == "optional":
                require(any(identity or generated or default is not None
                            for _, _, _, identity, generated, default in new["physical"]), ("expected extras", case))
        events.append([label, i, sql, form, status, fields, hold])
        if args.baseline or hold:
            require(row["status"] == "unsupported" and "outputCatalog" not in row,
                    ("expected deferral", case, sql, row["status"], code(row)))
        else:
            require(row.get("externalConditions"), ("unresolved source", case, sql, code(row)))
            result = compare(row, env, observed, case)
            if label == "guarded":
                require(status == "00000" and result == "skipped" and "createdOfType" not in row and
                        row["outputCatalog"]["tableSources"] == env["tableSources"], (case, result))
            elif status == "00000":
                require(result == "created" and row["createdOfType"] == new["ofType"]
                        and row["outputCatalog"]["tableSources"] == env["tableSources"], (case, result))
            else:
                require(row.get("refutation") == "table-sources" and code(row) == "postgresql." + status,
                        (case, status, row.get("refutation"), code(row)))
        sample.setdefault((" OF " in sql, status), ((i, sql, form), row))
    if not hold:
        pairs, selected = zip(*sample.values(), strict=True)
        direct(args.binary, path, pairs, selected)


def withheld(args, path, db, env, events):
    for label, change in [
        ("unlisted", lambda x: x["tableSources"].update(tables=[], plainCopies=[])),
        ("unknown-effects", lambda x: x["tableSources"].update(plainCopies=[])),
        ("duplicate", lambda x: x["tableSources"]["tables"].extend(x["tableSources"]["tables"])),
        ("unknown-field", lambda x: x["tableSources"].update(unknown=True)),
        ("inconsistent", lambda x: x["tableSources"]["compositeTypes"].append(
            dict(id=["ddl", "witness_1"], usable=True, fields=[["n", "int4"]]))),
        ("mixed", lambda x: x.update(rawModeVariables=["x"])),
    ]:
        partial = deepcopy(env)
        change(partial)
        replay(args, path, db, label, partial, [(0, "CREATE TABLE fresh (LIKE witness_1 INCLUDING ALL)")],
               events, hold=True)


def physical(args, path, db, events):
    # No plainCopies attestation. The source has a dropped column, a key,
    # a generated expression, an identity and a stored default.
    with db.transaction(force_rollback=True):
        for sql in START + [
            "CREATE TABLE ddl.src(gone integer, k bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY, "
            "qty int NOT NULL DEFAULT 3, product text, in_stock boolean GENERATED ALWAYS AS (qty > 0) STORED)",
            "ALTER TABLE ddl.src DROP COLUMN gone",
        ]:
            db.execute(sql)
        ns, = db.execute(NAMES).fetchone()
        src, = heaps(db)
        require(src["id"] == ["ddl", "src"] and src["sequences"] and src["constraints"] and
                db.execute("SELECT has_table_privilege('ddl.src','SELECT')").fetchone() == (True,), src)
        table = dict(name="src", schema="ddl", exposeUnqualified=True,
                     columns=[dict(name=n, type=t, nullable=b) for n, t, b in src["columns"]],
                     primaryKey=["k"], uniqueKeys=[], namedKeys={"src_pkey": ["k"]})
        env = dict(tables=[table], tableNamespace=ns, tableSources=dict(
            compositeTypes=[], tables=[[src["id"], True]], plainCopies=[]))
        opts = [
            "", " EXCLUDING ALL", " INCLUDING ALL EXCLUDING ALL",
            " INCLUDING GENERATED EXCLUDING GENERATED",
            " INCLUDING DEFAULTS EXCLUDING DEFAULTS",
            " INCLUDING IDENTITY EXCLUDING IDENTITY",
            " INCLUDING INDEXES EXCLUDING ALL",
            " INCLUDING ALL EXCLUDING ALL INCLUDING DEFAULTS EXCLUDING DEFAULTS",
            " INCLUDING IDENTITY INCLUDING GENERATED EXCLUDING GENERATED EXCLUDING IDENTITY",
        ]
        replay(args, path, db, "physical", env,
               [(i, "CREATE TABLE dest (LIKE src" + flags + ")") for i, flags in enumerate(opts)], events)
        held = ["INCLUDING DEFAULTS", "INCLUDING IDENTITY", "INCLUDING GENERATED",
                "INCLUDING ALL EXCLUDING ALL INCLUDING GENERATED"]
        replay(args, path, db, "optional", env,
               [(i, "CREATE TABLE dest (LIKE src " + flags + ")") for i, flags in enumerate(held)],
               events, hold=True)
        require(heaps(db) == [src], "physical source drift")


def boundaries(args, path, db):
    # The old generic checker already skipped permanent names but lost
    # tableSources. Do not count these skips as newly decided cases.
    with db.transaction(force_rollback=True):
        name = "a" * 63
        for sql in START + ["CREATE TABLE public.witness_1(x int)",
                            f"CREATE TYPE ddl.witness_1 AS ({name} int)"]:
            db.execute(sql)
        env = dict(snapshot(db, "composite"), rawModeVariables=[])
        sql = ["CREATE TABLE IF NOT EXISTS witness_1 (LIKE missing)",
               "CREATE TABLE IF NOT EXISTS witness_1 OF missing",
               f"CREATE TABLE dest OF ddl.witness_1 ({name}a NOT NULL)",
               f'CREATE TABLE dest OF ddl.witness_1 ("{name}é" NOT NULL)',
               f"CREATE TABLE dest OF ddl.witness_1 ({name}, {name}a)"]
        forms, rows = paired(args.binary, path, env, sql)
        pairs = []
        for i, (q, form, row) in enumerate(zip(sql, forms, rows, strict=True)):
            observed = observe(db, q)
            require(observed == observe(db, form), ("edge roundtrip", q))
            require(observed[0] == ("42701" if i == 4 else "00000"), ("edge state", q, observed[0]))
            if args.baseline:
                require(row["status"] == ("valid" if i < 2 else "unsupported"), (i, q, row["status"]))
            elif i < 2:
                require(row["status"] == "valid" and row["catalogUnchanged"] and row["skipped"]
                        and row["outputCatalog"] == env, ("lost source evidence", q))
            elif i == 4:
                require(row["status"] == "invalid" and code(row) == "postgresql.42701", (q, row))
            else:
                require(compare(row, env, observed, ("name limit", i)) == "created"
                        and row["outputCatalog"]["rawModeVariables"] == [], ("clipped identifier", q))
            pairs.append((i, q, form))
        direct(args.binary, path, pairs, rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    events = []
    raw = probes()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "sources.json"
        for label, setup, indexes in CONTEXTS:
            with db.transaction(force_rollback=True):
                for sql in START + setup:
                    db.execute(sql)
                env = snapshot(db, label)
                replay(args, path, db, label, env, [(i, raw[i]["sql"]) for i in indexes], events)
                if label == "temporary":
                    replay(args, path, db, "guarded", env,
                           [(0, "CREATE TEMP TABLE IF NOT EXISTS witness_1 OF missing"),
                            (1, "CREATE TEMP TABLE IF NOT EXISTS witness_1 (LIKE ddl.missing)")], events)
                if label == "composite":
                    replay(args, path, db, "additional", dict(env, rawModeVariables=[]),
                           list(enumerate(EXTRA)), events)
                if label in ("later", "denied-table"):
                    withheld(args, path, db, env, events)
                require(snapshot(db, label) == env, ("rollback", label))
        physical(args, path, db, events)
        boundaries(args, path, db)
    counts = Counter("held" if hold else state for *_, state, fields, hold in events)
    print("CREATE TABLE sources", len(events), dict(counts), digest(events))
    require(digest(events) == PIN, (digest(events), counts))


if __name__ == "__main__":
    main()
