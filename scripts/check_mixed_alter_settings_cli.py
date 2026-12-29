#!/usr/bin/env python3
"""Check multi-action ALTER TABLE setting lists against PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_closed_alter_cli import lookup
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_mixed_alter_statistics_cli import OPTIONS, TABLE, check_effect, schema
from check_postgresql_grammar_cli import require


PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-23-sequences-and-roles/alter-composition.json")
PIN = "f0ae18e89086fd078984ad28d2a64f92279899a5cb8663cf566c66820d5b5311"
PRESERVED = "f7b4ea5536af4f212cdc5dfff09d118b4682ca12a8ec1d87461edcc2cf675ce9"
SETUP = "CREATE TABLE t (x int, y text);"
BASE = "ALTER x SET NOT NULL"
STORAGE = "ALTER y SET STORAGE MAIN"
COMPRESSION = "ALTER y SET COMPRESSION pglz"
RLS = "ENABLE ROW LEVEL SECURITY"
REPLICA = "REPLICA IDENTITY FULL"
LZ4 = "ALTER y SET COMPRESSION lz4"
# SQL issued to the private instance comes exclusively from this list and
# the pinned historical probe. Never execute arbitrary parser output.
FORMS = {
    BASE: 'ALTER COLUMN "x" SET NOT NULL',
    STORAGE: 'ALTER COLUMN "y" SET STORAGE "main"',
    COMPRESSION: 'ALTER COLUMN "y" SET COMPRESSION "pglz"',
    LZ4: 'ALTER COLUMN "y" SET COMPRESSION "lz4"',
    "ALTER y SET STATISTICS 5": 'ALTER COLUMN "y" SET STATISTICS 5',
    "ALTER y SET STORAGE DEFAULT": 'ALTER COLUMN "y" SET STORAGE DEFAULT',
    "ALTER y SET COMPRESSION DEFAULT": 'ALTER COLUMN "y" SET COMPRESSION DEFAULT',
    "ALTER y SET STORAGE /* skip, */ EXTERNAL": 'ALTER COLUMN "y" SET STORAGE "external"',
    'ALTER y SET STORAGE "MAIN"': 'ALTER COLUMN "y" SET STORAGE "MAIN"',
    'ALTER y SET COMPRESSION "PGLZ"': 'ALTER COLUMN "y" SET COMPRESSION "PGLZ"',
    'ALTER "y,z" SET STORAGE MAIN': 'ALTER COLUMN "y,z" SET STORAGE "main"',
    "ALTER z SET NOT NULL": 'ALTER COLUMN "z" SET NOT NULL',
    "ALTER x DROP IDENTITY": 'ALTER COLUMN "x" DROP IDENTITY',
    "ALTER x SET STORAGE EXTENDED": 'ALTER COLUMN "x" SET STORAGE "extended"',
    "ALTER x SET COMPRESSION pglz": 'ALTER COLUMN "x" SET COMPRESSION "pglz"',
    "ALTER y SET STORAGE bad": 'ALTER COLUMN "y" SET STORAGE "bad"',
    "ALTER y SET COMPRESSION bad": 'ALTER COLUMN "y" SET COMPRESSION "bad"',
    "ENABLE REPLICA RULE absent": 'ENABLE REPLICA RULE "absent"',
    "REPLICA IDENTITY USING INDEX absent": 'REPLICA IDENTITY USING INDEX "absent"',
    **{k: k for k in (RLS, REPLICA, "FORCE ROW LEVEL SECURITY", "NO FORCE ROW LEVEL SECURITY",
                      "DISABLE ROW LEVEL SECURITY", "REPLICA IDENTITY NOTHING", "REPLICA IDENTITY DEFAULT",
                      "SET WITHOUT OIDS", "ENABLE TRIGGER USER")},
}


@dataclass(frozen=True)
class Pair:
    actions: tuple
    sqlstate: str = "00000"
    guarded: bool = False
    pending: bool = False

    def sql(self, rendered=False):
        target = '"t"' if rendered else 't'
        guard = "IF EXISTS " if self.guarded else ""
        actions = [FORMS[k] for k in self.actions] if rendered else self.actions
        return f"ALTER TABLE {guard}{target} {', '.join(actions)};"


MISSES = [Pair((BASE, k)) for k in (STORAGE, COMPRESSION, RLS, REPLICA)] + [Pair((STORAGE, BASE))]
GUARD = Pair((BASE, STORAGE), guarded=True)
EXTRA = [
    GUARD,
    Pair((BASE, "ALTER y SET STORAGE /* skip, */ EXTERNAL", "ALTER y SET STATISTICS 5", COMPRESSION)),
    Pair((STORAGE, "ALTER y SET STORAGE DEFAULT", BASE, COMPRESSION, "ALTER y SET COMPRESSION DEFAULT")),
    Pair((RLS, BASE, "FORCE ROW LEVEL SECURITY", REPLICA)),
    Pair((BASE, "NO FORCE ROW LEVEL SECURITY", "DISABLE ROW LEVEL SECURITY")),
    Pair((BASE, "REPLICA IDENTITY NOTHING", "REPLICA IDENTITY DEFAULT")),
    Pair((BASE, "SET WITHOUT OIDS")),
    Pair((BASE, 'ALTER y SET STORAGE "MAIN"')),
    Pair((BASE, 'ALTER "y,z" SET STORAGE MAIN'), "42703"),
    Pair(("ALTER z SET NOT NULL", RLS), "42703"),
    Pair((BASE, "ALTER y SET STORAGE bad"), "22023"),
    Pair((BASE, "ALTER y SET COMPRESSION bad"), "22023"),
    Pair((BASE, 'ALTER y SET COMPRESSION "PGLZ"'), "22023"),
    Pair((BASE, "ALTER x SET STORAGE EXTENDED"), "0A000"),
    Pair((BASE, "ALTER x SET COMPRESSION pglz"), "0A000"),
    Pair((BASE, "ENABLE TRIGGER USER"), pending=True),
    Pair((BASE, "ENABLE REPLICA RULE absent"), "42704", pending=True),
    Pair((BASE, "REPLICA IDENTITY USING INDEX absent"), "42704", pending=True),
    Pair(("ALTER z SET NOT NULL", "ALTER x SET STORAGE EXTENDED"), "42703", pending=True),
]


def pinned(baseline):
    data = PROBE.read_bytes()
    require(sha256(data).hexdigest() == PIN, "unreviewed composition probe")
    probe = json.loads(data)
    rows = probe["records"]
    require(probe["postgres"] == 160015 and probe["setup"] == SETUP and len(rows) == 12 and
            [r["sql"] for r in rows if r["status"] == "typed-unavailable"] == [p.sql() for p in MISSES],
            "changed composition cohort")
    if baseline:
        for row in rows:
            p = subprocess.run([baseline, "--postgres-typed"], input=row["sql"], text=True,
                               capture_output=True, timeout=30)
            doc = json.loads(p.stdout)
            require(not p.stderr and doc["status"] == row["status"], (row["sql"], doc))
            if row["status"] == "typed":
                require(p.returncode == 0 and doc["statements"][0]["canonical"] == row["canonical"], doc)
            else:
                require(p.returncode == 3 and doc["diagnostic"] == row["diagnostic"], doc)
    return rows


def settings(db):
    return db.execute("""SELECT jsonb_build_object(
        'table',jsonb_build_object('schema','public','name','t'),
        'rowSecurity',c.relrowsecurity,'forceSecurity',c.relforcerowsecurity,
        'replicaIdentity',c.relreplident,
        'lz4',(SELECT 'lz4'=ANY(enumvals) FROM pg_settings WHERE name='default_toast_compression'),
        'columns',(SELECT jsonb_agg(jsonb_build_object(
            'name',a.attname,'ordinal',a.attnum,'defaultStorage',t.typstorage,
            'storage',a.attstorage,'compression',a.attcompression) ORDER BY a.attnum)
            FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
            WHERE attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped))
        FROM pg_class c WHERE c.oid='public.t'::regclass""").fetchone()[0]


def snapshot(db, slots=False):
    doc = schema(db, slots)
    h = settings(db)
    require(h["table"] == TABLE and db.execute("SELECT NOT EXISTS(TABLE public.t)").fetchone() == (True,),
            "unexpected fixture")
    doc["relationAlterState"]["relationships"]["settings"] = [h]
    return doc


def observe(db, sql, slots=False, empty=False):
    import psycopg
    from psycopg import pq
    try:
        with db.transaction(force_rollback=True):
            raw = db.pgconn.prepare(b"", sql.encode("utf8"))
            require(raw.status == pq.ExecStatus.COMMAND_OK, (sql, raw.error_message))
            require(db.execute(sql, prepare=True).statusmessage == "ALTER TABLE", sql)
            if empty:
                require(db.execute("SELECT to_regclass('public.t')").fetchone() == (None,), sql)
                return "00000", None
            after = snapshot(db, slots)["relationAlterState"]
            return "00000", (after["relations"], after["relationships"])
    except psycopg.Error as e:
        return e.sqlstate, None


def check_probe(binary, path, db, rows):
    from psycopg import pq

    controls = [r for r in rows if r["status"] == "typed"]
    items = typed(binary, path, [r["sql"] for r in controls], None)
    digest = sha256(json.dumps([(r["ast"], r["canonical"], r["static"]) for r in items],
                               sort_keys=True).encode()).hexdigest()
    require(digest == PRESERVED, ("changed control AST or fresh static result", digest))
    render = {c.sql(): c.sql(True) for c in MISSES}
    for r in rows:
        form = r.get("canonical") or render[r["sql"]]
        result = observe(db, r["sql"])
        require(result == observe(db, form) and result[0] == "00000", r["sql"])
        (rel,), links = result[1]
        h, = links["settings"]
        native = dict(prepare="COMMAND_OK", sqlstate="00000", xNotNull=rel["columns"][0]["notNull"],
                      yStorage=h["columns"][1]["storage"], yCompression=h["columns"][1]["compression"],
                      yStatistics=links["statistics"][1]["value"], rowSecurity=h["rowSecurity"],
                      replicaIdentity=h["replicaIdentity"])
        require(native == r["native"], (r["sql"], native))
    for clause in ("ALTER y SET STORAGE 'MAIN'", "ENABLE ROW SECURITY",
                   "REPLICA IDENTITY INDEX absent", "ALTER y SET COMPRESSION"):
        sql = f"ALTER TABLE t {BASE}, {clause};"
        with db.transaction(force_rollback=True):
            result = db.pgconn.prepare(b"", sql.encode("utf8"))
            require(result.status == pq.ExecStatus.FATAL_ERROR and
                    result.error_field(pq.DiagnosticField.SQLSTATE) == b"42601", sql)
        p = subprocess.run([binary, "--postgres-typed"], input=sql, text=True, capture_output=True, timeout=30)
        require(p.returncode == 1 and not p.stderr and json.loads(p.stdout)["status"] == "grammar-rejected",
                (sql, p.stdout, p.stderr))


def single_steps(binary, path):
    # Each component has an independently parsed standalone tree.
    singles = typed(binary, path, [Pair((k,)).sql() for k in FORMS], None)
    expected = {}
    for k, item in zip(FORMS, singles, strict=True):
        require(item["canonical"] == Pair((k,)).sql(True), (k, item["canonical"]))
        tree = item["ast"]
        if "relationSettings" in tree:
            value, = tree["relationSettings"]["cmd"]["settings"]
            expected[k] = value if "statistics" in value else {"setting": {"value": value}}
        elif "alterTable" in tree:
            action, = tree["alterTable"]["actions"]
            expected[k] = {"legacy": {"action": action}}
        else:
            step, = tree["relationAlteration"]["command"]["target"]["relation"]["steps"]
            expected[k] = step
    return expected


def paired(binary, path, expected, doc, cases):
    src = typed(binary, path, [p.sql() for p in cases], doc)
    rendered = typed(binary, path, [p.sql(True) for p in cases], doc)
    for pair, a, b in zip(cases, src, rendered, strict=True):
        require(a["canonical"] == pair.sql(True) == b["canonical"] and a["ast"] == b["ast"]
                and a["static"] == b["static"], (pair, a, b))
        target = a["ast"]["relationAlteration"]["command"]["target"]["relation"]
        require(target["name"]["path"] == ["t"] and target["guarded"] == pair.guarded and
                target["steps"] == [expected[k] for k in pair.actions], (pair, target))
    return [a["static"] for a in src]


def replay(binary, path, db, expected, cases, slots=False):
    before = snapshot(db, slots)
    models = paired(binary, path, expected, before, cases)
    for pair, model in zip(cases, models, strict=True):
        native = observe(db, pair.sql(), slots)
        require(native[0] == pair.sqlstate and native == observe(db, pair.sql(True), slots),
                (pair, native))
        if pair.pending:
            require(model["status"] == "unsupported" and "outputRelationAlterState" not in model, (pair, model))
        else:
            check_effect(model, native, before, pair.sql())
    require(snapshot(db, slots) == before, "rollback changed the fixture")
    return Counter(row["status"] for row in models)


def guard_projections(binary, path, db, expected):
    before = snapshot(db)
    for key in ("absent", "empty", "duplicate", "ordinal", "storage", "identity", "capability"):
        doc = deepcopy(before)
        links = doc["relationAlterState"]["relationships"]
        h, = links["settings"]
        cases = MISSES
        if key == "absent":
            del links["settings"]
        elif key == "empty":
            links["settings"] = []
        elif key == "duplicate":
            links["settings"].append(h)
        elif key == "ordinal":
            h["columns"][1]["ordinal"] = 1
        elif key == "storage":
            h["columns"][0]["storage"] = "m"
        elif key == "identity":
            h["replicaIdentity"] = "i"
        else:
            h["lz4"] = False
            cases = [Pair((BASE, LZ4))]
        for row in paired(binary, path, expected, doc, cases):
            require(row["status"] == "unsupported" and "outputRelationAlterState" not in row, (key, row))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", type=Path)
    args = parser.parse_args()
    rows = pinned(args.baseline)
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        binary, path = args.binary, Path(tmp) / "schema.json"
        expected = single_steps(binary, path)
        db.execute(OPTIONS)
        db.execute("CREATE ROLE syntax_probe NOLOGIN")
        db.execute("GRANT USAGE, CREATE ON SCHEMA public TO syntax_probe")
        db.execute("SET ROLE syntax_probe")
        cases = MISSES + [GUARD]
        closed = paired(binary, path, expected, {"tables": []}, cases)
        labels = {BASE: "set-not-null", STORAGE: "set-storage", COMPRESSION: "set-compression",
                  RLS: "row-security", REPLICA: "replica-identity"}
        for p, model in zip(cases, closed, strict=True):
            lookup(model, p.guarded)
            require(model["staticContract"]["actions"] == [labels[k] for k in p.actions], (p, model))
            for form in (False, True):
                require(observe(db, p.sql(form), empty=True)[0] == ("00000" if p.guarded else "42P01"), p)
        with db.transaction(force_rollback=True):
            db.execute(SETUP)
            check_probe(binary, path, db, rows)
            cases = MISSES + EXTRA
            if settings(db)["lz4"]:
                cases.append(Pair((BASE, LZ4)))
            counts = replay(binary, path, db, expected, cases)
            guard_projections(binary, path, db, expected)
        db.execute("RESET ROLE")
        with db.transaction(force_rollback=True):
            db.execute(SETUP)
            db.execute("GRANT SELECT ON t TO syntax_probe")
            db.execute("SET LOCAL ROLE syntax_probe")
            replay(binary, path, db, expected, [Pair(p.actions, "42501") for p in MISSES])
        with db.transaction(force_rollback=True):
            db.execute("CREATE TABLE t (x int GENERATED ALWAYS AS IDENTITY, y text)")
            replay(binary, path, db, expected, [Pair(("ALTER x DROP IDENTITY", STORAGE))], slots=True)
    print("ALTER setting composition: 5 former misses, 7 preserved controls,", dict(counts),
          "for ordinary owner, plus closed lookup, non-owner, identity sequence and inventory checks")


if __name__ == "__main__":
    main()
