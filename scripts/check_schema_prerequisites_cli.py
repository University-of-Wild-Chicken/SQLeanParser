#!/usr/bin/env python3
"""Check 35 CREATE SCHEMA pairs and their ordered children in live PostgreSQL 16 catalogs."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_create_schema_cli import PROFILE, STATE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
import check_object_privilege_pairs_cli as acl
import check_schema_creation_effects_cli as effects
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
import check_table_creation_prerequisites_cli as storage

IDS = [74, 306, 307, 308, *range(552, 564), 565, 566, *range(568, 585)]
REVIEWED = "a417c04c1a8c7319abb92e0ad5975c7761fb54c8d1b9e27680e99d01c4e1f189"
NO_RELATION = {570, 571, 579, 581}
IMPOSSIBLE = {568, 583, 584} | NO_RELATION
TABLES = {575, 576, 577, 578}
CHILD = "sqlean-pg16-schema-elements-v0.1"
HEADER_ERRORS = {"schema.role": "42704", "schema.database_create": "42501", "schema.duplicate": "42P06"}
CASES = {
    "absent": (IDS, storage.START, "e291ec80d0c7be6fef0a529c1da530e23ed0b87bca9fe6b94cde0eb2c400dda3"),
    "occupied": (
        IDS,
        [
            "CREATE ROLE witness_1",
            "CREATE SCHEMA witness_1",
            "CREATE SCHEMA abort",
            "CREATE SCHEMA between",
            "CREATE SCHEMA sqlean_test",
        ],
        "fb338c6036195eb75ab12681d9602d523824f727ff7a2da269cc9f83a75a7bc1",
    ),
    "role": (
        IDS,
        ["CREATE ROLE editor", "SET LOCAL ROLE editor"],
        "ac1d27d6901f977c3080cbf0cec2f80d4d2c1c63bfd1ecb47caaf96342be7362",
    ),
    "composite": (
        TABLES,
        storage.START + [storage.COMPOSITE],
        "6f99067ba503b831844e06feae55e57acc7584cc958dab7bce56d31c7ba68c35",
    ),
    "partition": (
        TABLES,
        storage.START + [storage.LIST],
        "d3f3dbfffdbdfd82c137c7612829069da453fdfab685eab6bfe64d27c3a36210",
    ),
    "outer": (
        NO_RELATION | {553, 561, 572},
        [
            "CREATE ROLE witness_1",
            "CREATE TABLE public.witness_1(witness_1 int)",
            "REVOKE ALL ON TABLE public.witness_1 FROM CURRENT_ROLE",
            "CREATE FUNCTION public.witness_1() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RETURN NEW; END $$",
        ],
        "c74e91347cc6f093e899ccc3df9aa9dc6306c847407911933866a1a75846acb1",
    ),
}
RELATIONS = """SELECT c.relname,c.relkind,pg_get_userbyid(c.relowner),
  ARRAY(SELECT a.attname FROM pg_attribute a WHERE a.attrelid=c.oid AND attnum>0 AND NOT a.attisdropped ORDER BY attnum)
  FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace WHERE n.nspname=%s ORDER BY c.relname"""
LINKS = """SELECT CASE WHEN reloftype>0 THEN ARRAY[t.typnamespace::regnamespace::text,t.typname::text] END,
  ARRAY(SELECT ARRAY[p.relnamespace::regnamespace::text,p.relname::text] FROM pg_inherits i
    JOIN pg_class p ON p.oid=i.inhparent WHERE i.inhrelid=c.oid ORDER BY i.inhseqno),
  pg_get_expr(c.relpartbound,c.oid)
  FROM pg_class c LEFT JOIN pg_type t ON t.oid=c.reloftype
  WHERE c.relnamespace='witness_1'::regnamespace AND c.relname='witness_1'"""


def scalar(db, sql):
    return db.execute(sql).fetchone()[0]


def privilege_state(db):
    ctx = scalar(db, acl.STATE)
    # The header carries the namespace owner. Project only the outer
    # table ACL here, leaving the new schema default ACL out of scope.
    rows = scalar(db, acl.projection("SELECT * FROM (" + acl.REGISTRY + ") objects WHERE kind = 'table'"))
    return acl.sorted_state(dict(ctx, acl=rows["acl"] or [], objects=rows["objects"] or []))


def inventory(db, label):
    state = scalar(db, STATE)
    env = storage.inventory(db, False) if label in {"absent", "composite", "partition"} else dict(tables=[])
    if label in {"outer", "absent"}:
        env["privilegeState"] = privilege_state(db)
        if label == "absent":
            env["closedPrivilegeNames"] = [["pg_class", "witness_1"]]
    return dict(env, schemaState=state)


def observe(db, env, i, sql):
    import psycopg

    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            final = scalar(db, STATE)
            entries = [e for e in final["namespaces"] if e not in env["schemaState"]["namespaces"]]
            require(len(entries) <= 1, ("unexpected namespace", i, entries))
            classes = []
            if entries:
                classes = db.execute(RELATIONS, (entries[0]["name"],)).fetchall()
            links = db.execute(LINKS).fetchone() if i in TABLES else None
            rights = privilege_state(db) if i == 572 else None
            return "00000", (final["namespaces"], entries, classes, links, rights)
    except psycopg.Error as exc:
        return exc.sqlstate, None


def compare(i, row, observed):
    code, data = observed
    require("staticContract" not in row, ("registered precedence", i))
    if code != "00000":
        issue = row.get("diagnostic", {}).get("code")
        expected = HEADER_ERRORS.get(issue)
        if issue and issue.startswith("postgresql."):
            expected = issue.removeprefix("postgresql.")
        require(
            row["status"] == "invalid" and expected == code and "outputNamespaces" not in row,
            ("schema SQLSTATE", i, code, issue),
        )
        return
    namespaces, entries, classes, links, rights = data
    require(
        row["status"] == "valid"
        and row["schemaCreated"] == bool(entries)
        and sorted(row["outputNamespaces"], key=lambda e: e["name"]) == namespaces,
        ("namespaces", i, row.get("diagnostic")),
    )
    if row["profile"] == PROFILE:
        require(not classes, ("unexpected relations", i))
        return
    name = entries[0]["name"]
    require(
        row["schemaRelations"] == [[name, n] for n, k, o, c in classes]
        and all(o == entries[0]["owner"] for n, k, o, c in classes),
        ("created names", i, classes),
    )
    require(
        [s["name"] for s in row["schemaSequences"]] == [n for n, k, o, c in classes if k == "S"],
        ("sequences", i),
    )
    require(
        [(v["name"], v["columns"]) for v in row["schemaViews"]]
        == [(n, c) for n, k, o, c in classes if k == "v"],
        ("views", i),
    )
    tables = [(t["name"], [c["name"] for c in t["columns"]]) for t in row["schemaTables"]["tables"]]
    require(tables == [(n, c) for n, k, o, c in classes if k == "r"], ("tables", i, tables, classes))
    if links:
        child = next(t for t in row["schemaTableStorage"]["stored"] if t["id"] == [name, "witness_1"])
        require(
            (child["ofType"], child["parents"]) == links[:2]
            and (links[2] == "DEFAULT") == bool(child["properties"]["bound"]),
            ("parent or type", i, links, child),
        )
    if rights:
        rights["searchPath"].insert(0, name)
        after = acl.sorted_state(row["schemaPrivilegeState"])
        for key in ["namespaces", "usableSchemas"]:
            after[key] = sorted(after[key])
        require(after == rights and len(rights["acl"]) == 7, ("child owner grant", i, after, rights))


def samples(binary, path, forms, env):
    left = typed(binary, path, [q for i, q in forms], env)
    pairs = [(i, q, a["canonical"]) for (i, q), a in zip(forms, left, strict=True)]
    right = typed(binary, path, [c for i, q, c in pairs], env)
    controls = []
    for (i, q, c), a, b in zip(pairs, left, right, strict=True):
        require(
            a["ast"] == b["ast"] and a["static"] == b["static"] and c == b["canonical"], ("typed round trip", i)
        )
        profile = CHILD if "schemaElements" in a["ast"] else PROFILE
        if i in effects.GENERATED and "schemaState" not in env:
            profile = effects.PROFILE
        require(a["static"]["profile"] == profile, ("profile", i, a))
        if i in {74, 553, 568, 570, 572, 575, 577, 583}:
            controls.append(((i, q, c), a["static"]))
    direct(binary, path, [p for p, r in controls], [r for p, r in controls])
    return pairs, left


def compact(binary, path, forms, env):
    from check_schema_materialization_cli import SCHEMAS, original
    pairs, left = samples(binary, path, forms, env)
    require(len(pairs) == 35 and digest(pairs) == REVIEWED, "unreviewed CREATE SCHEMA pairs")
    for (i, q, c), a in zip(pairs, left, strict=True):
        row = a["static"]
        if i in effects.GENERATED:
            effects.effect(row, *effects.header(a["ast"]))
            continue
        if i in SCHEMAS:
            row = original(i, row)
        report = row["staticContract"]
        status = "invalid" if i in IMPOSSIBLE else "unsupported"
        require(
            row["evidence"] == "none"
            and row["status"] == report["status"] == status
            and report["conditions"]
            and report["kind"] == "schema-prerequisites"
            and report["stage"] == "catalog-check",
            ("compact descriptor", i, row),
        )
        require(
            report["resolution"] == ("schema-refutation" if i in IMPOSSIBLE else "registration")
            and row["diagnostic"]["code"]
            == ("schema_element.shape" if i in IMPOSSIBLE else "schema.environment"),
            ("compact outcome", i, row),
        )
        payload = next(iter(a["ast"].values()))
        h = payload.get("header", payload.get("command"))
        t = h["target"]
        auth = t["named"]["authorization"] if "named" in t else t["authorization"]["role"]
        require(
            (report["name"], report["authorization"], report["ifNotExists"])
            == (t.get("named", {}).get("name"), acl.role(auth) if auth else None, h["ifNotExists"]),
            ("schema binding", i, report),
        )
        children = report["executionOrder"]
        require(
            [e["kind"] for e in children] == [next(iter(e)) for e in payload.get("elements", [])],
            ("child binding", i, children),
        )
        needs = [("schemaState", "SchemaContract.Context")]
        if i in TABLES:
            needs += [
                ("tableNamespace", "TableNamespace.State"),
                ("tableStorage", "DDLContract.TableStorage.State"),
            ]
            require(
                children[0]["parent" if i >= 577 else "type"] == ["witness_1"],
                ("child dependency", i, children),
            )
        if i == 572:
            needs += [("privilegeState", "PrivilegeContract.State")]
            require(children[0]["targets"] == [["witness_1"]], ("grant binding", i, children))
        require(report["obligations"] == [dict(field=k, type=v) for k, v in needs], ("input types", i, report))
    return pairs, [a["static"] for a in left]


def open_controls(binary, path, pairs, env):
    for remove, ids in [
        ("tableStorage", TABLES),
        ("tableNamespace", TABLES),
        ("closedPrivilegeNames", {572}),
        ("privilegeState", {572}),
    ]:
        data = {k: v for k, v in env.items() if k != remove}
        rows = typed(binary, path, [q for i, q, c in pairs if i in ids], data)
        for a in rows:
            row = a["static"]
            require(
                row["status"] == "unsupported" and "staticContract" not in row, ("missing state", remove, row)
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    source = probes()
    forms = [(i, source[i]["sql"]) for i in IDS]
    require(all(source[i]["mode"] == "default" for i in IDS), IDS)
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        path = Path(root) / "input.json"
        pairs, rows = compact(args.binary, path, forms, dict(tables=[]))
        require(
            compact(args.binary, path, forms, dict(tables=[], rawModeVariables=[])) == (pairs, rows),
            "descriptor disagreement",
        )
        totals = Counter()
        results = defaultdict(set)
        for label, (ids, setup, pinned) in CASES.items():
            with db.transaction(force_rollback=True):
                for sql in setup:
                    db.execute(sql)
                env = inventory(db, label)
                selected = [p for p in pairs if p[0] in ids]
                native = []
                for i, q, c in selected:
                    result = observe(db, env, i, q)
                    require(result == observe(db, env, i, c), ("native round trip", label, i))
                    results[i].add(result[0])
                    totals[result[0]] += 1
                    native.append((i, result))
                codes = [(i, r[0]) for i, r in native]
                require(digest(codes) == pinned, ("unexpected native states", label, codes))
                current, answers = samples(args.binary, path, [(i, q) for i, q, c in selected], env)
                require(current == selected, ("schema modified rendering", label))
                for (i, result), a in zip(native, answers, strict=True):
                    compare(i, a["static"], result)
                if label == "absent":
                    open_controls(args.binary, path, pairs, env)
        for i in IDS:
            require(
                results[i] - {"00000"} and ("00000" in results[i]) == (i not in IMPOSSIBLE),
                ("catalog variation", i, results[i]),
            )
    print("Passed 35 CREATE SCHEMA pairs in both compact spellings and six live catalogs.", dict(totals))


if __name__ == "__main__":
    main()
