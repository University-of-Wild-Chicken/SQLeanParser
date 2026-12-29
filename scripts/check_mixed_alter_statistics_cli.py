#!/usr/bin/env python3
"""Replay mixed ALTER TABLE statistics edits and their PostgreSQL 16.15 effects."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_closed_alter_cli import lookup
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_relation_production_pairs_cli import OPTIONS, PROFILE, PROJECTION, SLOT_ROWS

PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-23-object-removal/new-sql-probe.json")
PIN = "8b82549b6bce9d21509ea766f310a0a74eccaf37565a0c3f7028279abfa5b12c"
SETUP = "CREATE TABLE t (x int GENERATED ALWAYS AS IDENTITY, y int);"
TABLE = {"schema": "public", "name": "t"}
IDENTITY = "ALTER x DROP IDENTITY, ALTER y SET STATISTICS 5"
# Each action list is a literal reviewed for execution on a private test server.
EXTRA = [
    ("ALTER y SET STATISTICS -1, ALTER y SET NOT NULL", "00000"),
    ("ALTER x SET NOT NULL, ALTER y SET STATISTICS +3", "00000"),
    ("ALTER x SET NOT NULL, ALTER y SET STATISTICS 12_000", "00000"),
    ("ALTER x SET NOT NULL, ALTER y SET STATISTICS 0x10, ALTER y SET STATISTICS 7", "00000"),
    ("ALTER x SET STATISTICS 0, ALTER x DROP IDENTITY, ALTER y SET STATISTICS +10", "00000"),
    ("ALTER y DROP IDENTITY IF EXISTS, ALTER x SET STATISTICS 7", "00000"),
    ("ALTER x SET STATISTICS 5, ALTER y SET NOT NULL", "00000"),
    ("ALTER y SET STATISTICS -2, ALTER x DROP IDENTITY", "22023"),
    ("ALTER 1 SET STATISTICS 3, ALTER x DROP IDENTITY", "0A000"),
    ("ALTER x SET NOT NULL, ALTER 0 SET STATISTICS 5", "22023"),
    ("ALTER 32768 SET STATISTICS 5, ALTER y SET NOT NULL", "22023"),
    ("ALTER x RESTART WITH 5, ALTER z SET STATISTICS 5", "42703"),
    ("ALTER z SET NOT NULL, ALTER y SET STATISTICS 5", "42703"),
    ("ALTER y DROP IDENTITY, ALTER x SET STATISTICS 5", "55000"),
    ("ALTER y ADD GENERATED ALWAYS AS IDENTITY, ALTER x SET STATISTICS 5", "55000"),
]
COMPETING = "ALTER z SET STATISTICS 4, ALTER y DROP IDENTITY"


def pinned():
    raw = PROBE.read_bytes()
    require(sha256(raw).hexdigest() == PIN, "unreviewed baseline")
    rows = json.loads(raw)
    require(rows["postgres"] == 160015 and rows["alterSetup"] == SETUP, "wrong probe")
    alter = [r for r in rows["records"] if r["family"] == "AlterTableStmt"]
    require(Counter(r["status"] for r in alter) == {"typed": 7, "typed-unavailable": 6}, "wrong cohort")
    return alter


def ast_hash(item):
    return sha256(json.dumps(item["ast"], sort_keys=True).encode()).hexdigest()


def check_prior(binary, records):
    for r in records:
        p = subprocess.run([binary, "--postgres-typed"], input=r["sql"], capture_output=True,
                           text=True, timeout=30)
        old = json.loads(p.stdout)
        require(not p.stderr and old["status"] == r["status"], (r["sql"], old))
        if r["status"] == "typed":
            item, = old["statements"]
            require(p.returncode == 0 and ast_hash(item) == r["astSha256"] and
                    item["canonical"] == r["canonical"], item)
        else:
            require(p.returncode == 3 and old["diagnostic"] == r["diagnostic"], old)


def mixed(actions, code="00000", guard=False):
    # The expected SQL and ordered statistics arguments are derived only
    # from the reviewed input literals, independently of the CLI output.
    words = "ALTER TABLE " + ("IF EXISTS " if guard else "")
    forms, expected = [], []
    for action in actions.split(", "):
        m = re.fullmatch(r"ALTER (?:COLUMN )?([xyz]|[0-9]+) (.+)", action)
        name, op = m.groups()
        named = name.isalpha()
        if op.startswith("SET STATISTICS "):
            n = int(op.split()[-1], 0)
            col = {"named": {"n": name}} if named else {"numbered": {"ordinal": int(name)}}
            expected.append({"column": col, "target": n})
            op = f"SET STATISTICS {n}"
        else:
            expected.append(None)
        target = f'"{name}"' if named else name
        forms.append(f"ALTER COLUMN {target} {op}")
    source = f"{words}t {actions};"
    return source, words + '"t" ' + ", ".join(forms) + ";", expected, code


def projection(db, slots=True):
    rels, tables, indexes, types = db.execute(PROJECTION.replace("witness_1", "t")).fetchone()[0]
    if not rels:
        require(not tables and not indexes and not types, "partially absent table")
        return [], dict(tables=[], indexes=[], types=[], closedTypes=["t"])
    require(len(rels) == 1 and rels[0]["id"] == TABLE and not indexes, rels)
    values = db.execute("""SELECT attname,attstattarget FROM pg_attribute
        WHERE attrelid='public.t'::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum""")
    links = dict(tables=tables, indexes=indexes, types=types, closedTypes=["t"],
                 statistics=[dict(table=TABLE, column=k, value=v) for k, v in values])
    if slots:
        inventory = []
        for name, identity, seq, free, isolated, owned in db.execute(SLOT_ROWS.replace("witness_1", "t")):
            require(name in ("x", "y") and seq == f"t_{name}_seq", (name, seq))
            if identity:
                require(isolated and not free, seq)
                value, called = db.execute("SELECT last_value,is_called FROM public." + seq).fetchone()
                owned.update(lastValue=value, isCalled=called)
            else:
                require(free, seq)
                owned = None
            # Only x has the fixed NOT NULL precondition of an IdentitySlot.
            if name == "x":
                inventory.append(dict(table=TABLE, column=name, sequence=seq, owned=owned))
        require(len(inventory) == 1, inventory)
        links["identitySlots"] = inventory
    return rels, links


def schema(db, slots=True):
    rels, links = projection(db, slots)
    state, = db.execute("""SELECT jsonb_build_object(
        'database',current_database(), 'schemas',ARRAY(SELECT nspname FROM pg_namespace),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
        'searchPath',current_schemas(true), 'tablespaces',ARRAY(SELECT spcname FROM pg_tablespace),
        'writableSpaces',ARRAY(SELECT spcname FROM pg_tablespace WHERE has_tablespace_privilege(oid,'CREATE')),
        'defaultSpace',(SELECT spcname FROM pg_tablespace JOIN pg_database ON dattablespace=pg_tablespace.oid
                        WHERE datname=current_database()), 'methods',ARRAY(SELECT amname FROM pg_am WHERE amtype='t'),
        'superuser',rolsuper) FROM pg_roles WHERE rolname=current_user""").fetchone()
    require(state["searchPath"] == ["pg_catalog", "public"] and
            db.execute("SELECT to_regclass('pg_catalog.t')").fetchone() == (None,), state)
    if slots and rels:
        env, = db.execute("""SELECT jsonb_build_object(
            'actor',current_user, 'sessionRole',session_user, 'roles',ARRAY(SELECT rolname FROM pg_roles),
            'independentHeaps',jsonb_build_array(jsonb_build_array(
               jsonb_build_object('schema','public','name','t'),pg_get_userbyid(relowner))),
            'stockScalars',true, 'closedCollations','[]'::jsonb, 'collations','[]'::jsonb)
            FROM pg_class WHERE oid='public.t'::regclass""").fetchone()
        links["environment"] = env
    return dict(tables=[], relationAlterState=dict(state, closedNames=["t"], relations=rels, relationships=links))


def observe(db, sql, slots=True):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            result = db.execute(sql)
            require(result.statusmessage == "ALTER TABLE", sql)
            return "00000", projection(db, slots)
    except psycopg.Error as e:
        return e.sqlstate, None


def compare_pair(binary, path, schema_doc, cases):
    left = typed(binary, path, [q for q, *_ in cases], schema_doc)
    right = typed(binary, path, [q for _, q, *_ in cases], schema_doc)
    for (src, form, expected, _), a, b in zip(cases, left, right, strict=True):
        require(a["canonical"] == form == b["canonical"] and a["ast"] == b["ast"] and
                a["static"] == b["static"], (src, form, a, b))
        target = a["ast"]["relationAlteration"]["command"]["target"]["relation"]
        require(target["guarded"] == src.startswith("ALTER TABLE IF EXISTS ") and
                target["name"]["path"] == ["t"] and
                [s.get("statistics") for s in target["steps"]] == expected, (src, target))
    return [x["static"] for x in left]


def check_effect(model, observed, before, source):
    code, after = observed
    if code != "00000":
        require(model["status"] == "invalid" and model["diagnostic"]["code"] == "postgresql." + code and
                "outputRelationAlterState" not in model, (source, code, model))
        return
    require(model["status"] == "valid" and model["profile"] == PROFILE and
            model["evidence"] == "declarative-derivation", (source, model))
    rels, links = after
    want = deepcopy(before["relationAlterState"])
    want["relations"] = rels
    want["relationships"].update(links)
    require(model["outputRelationAlterState"] == want, (source, model["outputRelationAlterState"], want))


def replay(binary, path, db, cases, slots=True, unsupported=False):
    before = schema(db, slots)
    models = compare_pair(binary, path, before, cases)
    for (src, form, _, code), model in zip(cases, models, strict=True):
        a = observe(db, src, slots)
        b = observe(db, form, slots)
        require(a == b and a[0] == code, (src, code, a, b))
        if unsupported:
            require(model["status"] == "unsupported" and "outputRelationAlterState" not in model,
                    (src, model))
        else:
            check_effect(model, a, before, src)
    require(schema(db, slots) == before, "rollback changed the catalog")


def closed(binary, path, db, cases):
    models = compare_pair(binary, path, {"tables": []}, cases)
    for (src, form, _, _), model in zip(cases, models, strict=True):
        guarded = "TABLE IF EXISTS " in src
        lookup(model, guarded)
        require("set-statistics" in model["staticContract"]["actions"], model)
        for query in (src, form):
            require(observe(db, query)[0] == ("00000" if guarded else "42P01"), query)


def controls(binary, path, db, records):
    prior = [r for r in records if r["status"] == "typed"]
    a = typed(binary, path, [r["sql"] for r in prior], None)
    b = typed(binary, path, [r["canonical"] for r in prior], None)
    for r, src, form in zip(prior, a, b, strict=True):
        require(src["canonical"] == form["canonical"] == r["canonical"] and
                ast_hash(src) == ast_hash(form) == r["astSha256"] and
                src["static"] == form["static"], (r["sql"], src))
        # The ADD COLUMN control creates two more attributes. Only the
        # mixed cases assert a complete identity-slot inventory.
        obs = observe(db, r["sql"], slots=False)
        require(obs == observe(db, r["canonical"], slots=False) and obs[0] == "00000", r["sql"])
    for clause in ("y SET STATISTICS DEFAULT", "y SET STATISTICS -1.5",
                   "-1 SET STATISTICS 5", "y SET STATISTICS 2147483648"):
        sql = f"ALTER TABLE t ALTER x DROP IDENTITY, ALTER {clause};"
        require(observe(db, sql)[0] == "42601", sql)
        p = subprocess.run([binary, "--postgres-typed"], input=sql, text=True,
                           capture_output=True, timeout=30)
        require(p.returncode == 1 and not p.stderr and json.loads(p.stdout)["status"] == "grammar-rejected",
                (sql, p.stdout, p.stderr))


def guard_inventory(binary, path, db, cases):
    doc = schema(db)
    links = doc["relationAlterState"]["relationships"]
    no_stats = deepcopy(doc)
    del no_stats["relationAlterState"]["relationships"]["statistics"]
    model, = compare_pair(binary, path, no_stats, [cases[0]])
    require(model["status"] == "valid" and model["outputRelationAlterState"]["relationships"]["statistics"] ==
            [dict(table=TABLE, column="y", value=5)], model)
    for changed in (links["statistics"] * 2, [dict(table=TABLE, column="y", value=10001)],
                    [dict(table=TABLE, column="absent", value=0)]):
        invalid = deepcopy(doc)
        invalid["relationAlterState"]["relationships"]["statistics"] = changed
        row, = compare_pair(binary, path, invalid, cases[:1])
        require(row["status"] == "unsupported" and "outputRelationAlterState" not in row, row)


def run(binary, path, db, records):
    missed = [mixed(r["sql"].removeprefix("ALTER TABLE t ").removesuffix(";"))
              for r in records if r["status"] == "typed-unavailable"]
    require(missed[0] == mixed(IDENTITY), "first missed probe changed")
    guard = mixed(IDENTITY, guard=True)
    cases = missed + [mixed(*item) for item in EXTRA] + [guard]
    db.execute(OPTIONS)
    db.execute("CREATE ROLE mixed_probe NOLOGIN")
    db.execute("GRANT USAGE, CREATE ON SCHEMA public TO mixed_probe")
    closed(binary, path, db, missed + [guard])
    # Ordinal errors occur during the grammar action even on a guarded miss.
    replay(binary, path, db, [mixed("ALTER x SET NOT NULL, ALTER 0 SET STATISTICS 5", "22023", True)])
    with db.transaction(force_rollback=True):
        db.execute(SETUP)
        controls(binary, path, db, records)
        replay(binary, path, db, cases)
        replay(binary, path, db, [mixed(COMPETING, "55000")], unsupported=True)
        guard_inventory(binary, path, db, missed)
        db.execute("SET LOCAL ROLE mixed_probe")
        replay(binary, path, db, [mixed(IDENTITY, "42501")], slots=False)
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE mixed_probe")
        db.execute(SETUP)
        replay(binary, path, db, [c for c in missed if "SET NOT NULL" in c[0]] +
               [mixed("ALTER y SET NOT NULL, ALTER y SET STATISTICS 5")], slots=False)
        replay(binary, path, db, [c for c in missed if "SET NOT NULL" not in c[0]],
               slots=False, unsupported=True)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE t (x int NOT NULL, y int)")
        replay(binary, path, db, [mixed("ALTER x ADD GENERATED ALWAYS AS IDENTITY, ALTER y SET STATISTICS 5")])
    print("ALTER statistics: 6 former misses, 7 preserved controls,",
          len(cases), "present pairs", dict(Counter(c[-1] for c in cases)),
          "plus closed lookup, ordinal, authority, sequence and inventory checks")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", type=Path)
    opts = parser.parse_args()
    records = pinned()
    if opts.baseline:
        check_prior(opts.baseline, records)
    with TemporaryDirectory() as temp, local_cluster(opts.local_bin) as db:
        run(opts.binary, Path(temp) / "schema.json", db, records)


if __name__ == "__main__":
    main()
