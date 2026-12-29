#!/usr/bin/env python3
"""Compare conditional enum edits with PostgreSQL 16.15 and the concrete type catalog."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_enum_ddl_cli import initial
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus


PROFILE = "sqlean-pg16-enum-ddl-v0.1"
IDS = (2128, 2129, 2130, 2132, 2134, 2135, *range(2143, 2154), 7714, 7716, 7719, 7720, 7721, 7725,
       7733, 7746, 7754, 7758, 7759, 7761, 7771, *range(7784, 7788), 7789, *range(25934, 25965),
       28778, 28794, 28797, 28810, 28819, 28827)
PAIRS = "a1d966b249da792bd8c29f82e214febbc9d2f28d16b31ce4bf17361575638827"
TREES = "7c28514ea9b7603b72856763cc0d7847b6bdfe24f6afe4be9b4b6bacef4a0b94"
BEFORE = "fc2e910fec0a9eb689f157f098ea360ec47e8df02d7a15a373dadf8f29956814"
NATIVE = "70ab16218f09066190159627b6879e9675e8d664b77bd068c16808c4b69da963"
CONTROLS = (
    "CREATE TYPE phase AS ENUM ()",
    """CREATE TYPE "Odd.Type" AS ENUM ('', 'a', 'A', 'it''s')""",
    "ALTER TYPE phase ADD VALUE IF NOT EXISTS 'x' BEFORE 'x'",
    "ALTER TYPE phase ADD VALUE IF NOT EXISTS 'x' AFTER 'missing'",
    "ALTER TYPE postgres.app.phase ADD VALUE 'qualified'",
    "ALTER TYPE phase ADD VALUE '" + "é" * 31 + "a'",
    "ALTER TYPE phase RENAME VALUE '' TO 'new'",
    "CREATE TYPE phase AS ENUM ('red', 'red')",
    "ALTER TYPE phase RENAME VALUE 'a' TO 'a'",
    "ALTER TYPE phase ADD VALUE 'x' AFTER 'x'",
    "ALTER TYPE phase ADD VALUE '" + "é" * 32 + "'",
    "ALTER TYPE phase ADD VALUE IF NOT EXISTS '" + "é" * 32 + "'",
    "CREATE TYPE " + "t" * 63 + " AS ENUM ('x')",
    "ALTER TYPE other.app.phase ADD VALUE 'new'",
)
CONTROL_PINS = ("6e0399784e3be60e02ee180c188f0bff35e17c8520921b339b433a1af24deef7",
                "97e377d97f6f6bf59d7f2bbbe8989645798c8f0744d5547a348a397041058d0a")
OBLIGATION = [dict(field="typeCatalog", type="NominalContract.Snapshot")]


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in IDS}


def expected_effect(cmd):
    kind, args = next(iter(cmd["edit"].items()))
    if kind == "create":
        return dict(kind="createEnum", resolve="creation-schema", arrayName="_" + cmd["name"],
                    labels=args["labels"])
    if kind == "rename":
        return dict(kind="renameEnumLabel", resolve="visible-enum", old=args["oldName"],
                    new=args["newName"], preservePosition=True)
    position = dict(kind="append")
    if args["placement"]:
        side, label = next(iter(args["placement"].items()))
        position = dict(kind=side, neighbor=label["label"])
    return dict(kind="addEnumLabel", resolve="visible-enum", label=args["label"],
                onDuplicate="skip" if args["ifNotExists"] else "reject", whenAbsent=position)


def inspect(row, cmd):
    effect = expected_effect(cmd)
    plan = row["staticContract"]
    conditions = row["externalConditions"]
    action = ("add-if-absent" if effect.get("onDuplicate") == "skip" else next(iter(cmd["edit"])))
    target = [cmd[k] for k in ("database", "schema", "name") if cmd[k] is not None]
    require(plan == dict(kind="enum-prerequisites", stage="catalog-check", status="valid",
                         resolution="conditional-enum", action=action, target=target, effect=effect,
                         obligations=OBLIGATION, conditions=conditions), (cmd, plan))
    require(row["status"] == "valid" and row["profile"] == PROFILE and len(conditions) == 3 and
            row["typePrecision"] == "exact" and row["evidence"] == "declarative-derivation" and
            row["outputColumns"] == row["outputCollations"] == [] and
            not {"catalogUnchanged", "diagnostic", "outputCatalog"} & row.keys(), row)


def snapshot(db):
    state = initial()
    types = state["typeCatalog"]
    types["searchPath"] = ["app", "pg_catalog"]
    types["closedNamespaces"].append("addr_nsp")
    for ns, name, array, labels in db.execute("""
        SELECT n.nspname,t.typname,a.typname,
               ARRAY(SELECT e.enumlabel::text FROM pg_enum e WHERE e.enumtypid=t.oid ORDER BY e.enumsortorder)
          FROM pg_type t JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid AND a.typnamespace=t.typnamespace
          JOIN pg_namespace n ON n.oid=t.typnamespace
         WHERE n.nspname IN ('app','addr_nsp') AND t.typtype='e' ORDER BY n.nspname,t.typname"""):
        types["enums"].append(dict(schema=ns, name=name, labels=labels))
        types["otherTypes"].append(dict(schema=ns, name=array))
    return state


def seed(db, cmd, labels):
    from psycopg import sql
    db.execute(sql.SQL("CREATE TYPE {} AS ENUM ({})").format(
        sql.Identifier(cmd["schema"] or "app", cmd["name"]), sql.SQL(",").join(map(sql.Literal, labels))))


def observe(db, text):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            return "00000", snapshot(db)
    except psycopg.Error as error:
        return error.sqlstate, None


def scenarios(effect):
    kind = effect["kind"]
    if kind == "createEnum":
        yield "ready", None, "00000", None
        yield "duplicate", ["other"], "42710", "enum_duplicate_type"
        return
    yield "absent", None, "42704", "enum_binding"
    if kind == "renameEnumLabel":
        yield "ready", ["prefix", effect["old"], "suffix"], "00000", None
        yield "duplicate", [effect["old"], effect["new"]], "42710", "enum_duplicate_label"
        yield "missing-old", [], "22023", "enum_old_label"
    else:
        near = effect["whenAbsent"].get("neighbor")
        labels = ["prefix", "suffix"] if near is None else ["prefix", near, "suffix"]
        if near != effect["label"]:
            yield "ready", labels, "00000", None
        if near is not None:
            yield "missing-neighbor", [], "22023", "enum_neighbor"
        if effect["onDuplicate"] == "skip":
            yield "skip", [effect["label"]], "00000", None
        else:
            yield "duplicate", [effect["label"]], "42710", "enum_duplicate_label"


def apply_effect(cmd, effect, before, after):
    ns, name = cmd["schema"] or "app", cmd["name"]
    kind = effect["kind"]
    rows = before["typeCatalog"]["enums"]
    if kind == "createEnum":
        require(not rows and effect["arrayName"] == "_" + name, (cmd, before))
        labels = effect["labels"]
    else:
        labels = rows[0]["labels"].copy()
        if kind == "renameEnumLabel":
            require(effect["new"] not in labels, (cmd, labels))
            labels[labels.index(effect["old"])] = effect["new"]
        elif effect["label"] in labels:
            require(effect["onDuplicate"] == "skip" and before == after, (cmd, before, after))
        else:
            placement = effect["whenAbsent"]
            index = len(labels) if placement["kind"] == "append" else (
                labels.index(placement["neighbor"]) + int(placement["kind"] == "after"))
            labels.insert(index, effect["label"])
    require(after["typeCatalog"]["enums"] == [dict(schema=ns, name=name, labels=labels)] and
            after["typeCatalog"]["otherTypes"] == [dict(schema=ns, name="_" + name)],
            (cmd, labels, after))


def concrete(binary, path, tests):
    # Give every statement its own actual before-image, including after a
    # repeated insertion. The checker never infers a server catalog here.
    for i in range(0, len(tests), 48):
        part = tests[i:i+48]
        env = {"statementContexts": [case[2] for case in part]}
        left = typed(binary, path, [case[0] for case in part], env)
        right = typed(binary, path, [case[1] for case in part], env)
        for (sql, form, before, after, diagnostic), a, b in zip(part, left, right, strict=True):
            r = a["static"]
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == form and
                    r == b["static"] and r["profile"] == PROFILE and "staticContract" not in r, (sql, r))
            if after is not None:
                require(r["status"] == "valid" and r["outputCatalog"] == after and
                        r["catalogUnchanged"] == (before == after), (sql, r, after))
            else:
                status = "unsupported" if diagnostic == "enum_binding" else "invalid"
                require(r["status"] == status and code(r) == diagnostic and "outputCatalog" not in r, (sql, r))


def one(db, sql, form, cmd, effect, tests):
    observations = []
    for step, labels, state, error in scenarios(effect):
        with db.transaction(force_rollback=True):
            if labels is not None:
                seed(db, cmd, labels)
            before = snapshot(db)
            result, after = observe(db, sql)
            require(result == state and (result, after) == observe(db, form) and snapshot(db) == before,
                    (sql, step, result, state))
            if after is not None:
                apply_effect(cmd, effect, before, after)
            tests.append((sql, form, before, after, error))
            observations.append(dict(setup=step, before=labels, state=result,
                                     after=None if after is None else after["typeCatalog"]["enums"][0]["labels"]))
    require(any(x["state"] == "00000" for x in observations), sql)
    return observations


def repeated(db, group, tests):
    # The thirty statements in insenum exercise ordering across PostgreSQL
    # sort-key renumbering. Compare the logical order rather than float keys.
    rows = [r for r in group if r["command"]["name"] == "insenum"]
    rows = [r for r in rows if "add" in r["command"]["edit"]]
    rows.sort(key=lambda r: int(r["command"]["edit"]["add"]["label"][1:]))
    require(len(rows) == 30, "insenum population")
    orders = []
    for field in ("sql", "canonical"):
        with db.transaction(force_rollback=True):
            seed(db, rows[0]["command"], ["L1", "L2"])
            for i, row in enumerate(rows):
                before = snapshot(db)
                db.execute(row[field])
                after = snapshot(db)
                cmd = row["command"]
                apply_effect(cmd, row["effect"] or expected_effect(cmd), before, after)
                actual = after["typeCatalog"]["enums"][0]["labels"]
                if field == "sql":
                    tests.append((row["sql"], row["canonical"], before, after, None))
                    orders.append(actual)
                else:
                    require(orders[i] == actual, (i, actual))
    require(orders[-1] == ["L1", *[f"i{i}" for i in range(1, 31)], "L2"], orders[-1])
    return orders[-1]


def replay(args, path, db, tests, controls=False):
    index = list(range(len(CONTROLS))) if controls else IDS
    texts = CONTROLS if controls else corpus()
    queries = [texts[i] for i in index]
    original = typed(args.binary, path, queries, EMPTY)
    commands = [x["ast"]["enumDDL"]["command"] for x in original]
    forms = [x["canonical"] for x in original]
    items = list(zip(index, queries, forms, strict=True))
    rows = [x["static"] for x in original]
    pins = (digest(items), digest(commands))
    require(pins == (CONTROL_PINS if controls else (PAIRS, TREES)), ("enum input or AST drift", pins))
    if args.baseline and not controls:
        require(digest(rows) == BEFORE, "baseline enum rows")
    rendered = typed(args.binary, path, forms, dict(EMPTY, rawModeVariables=[]))
    for (i, _, f), a, b in zip(items, original, rendered, strict=True):
        require(a["static"] == b["static"] and a["ast"] == b["ast"] and b["canonical"] == f,
                ("rendering drift", i))
    direct(args.binary, path, items, rows)
    records = []
    for (i, sql, form), row, cmd in zip(items, rows, commands, strict=True):
        eligible = not controls or i < 7 or i == 13
        if eligible and not args.baseline:
            inspect(row, cmd)
            effect = row["staticContract"]["effect"]
        else:
            blocked = controls and i in (7, 8, 9, 10)
            require((row["status"], code(row)) == (("invalid", "enum.labels") if blocked else
                                                   ("unsupported", "type_catalog_missing")), (sql, row))
            effect = None
        if eligible and (not controls or i != 13):
            native = one(db, sql, form, cmd, effect or expected_effect(cmd), tests)
        else:
            with db.transaction(force_rollback=True):
                if i != 7 and i != 12:
                    seed(db, cmd, ["a"])
                state, after = observe(db, sql)
                expected = {7: "23505", 8: "42710", 9: "22023", 10: "42602", 11: "42602",
                            12: "00000", 13: "0A000"}[i]
                require(state == expected and (state, after) == observe(db, form), (i, sql, state))
                native = [dict(setup="boundary", state=state)]
        records.append(dict(index=i, sql=sql, canonical=form, command=cmd, effect=effect, native=native))
    return records


def boundaries(binary, path, db):
    queries = ["CREATE TYPE phase AS ENUM ('x')", "ALTER TYPE phase ADD VALUE 'y'"]
    for env in (dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, extraInventory={}),
                dict(tables=[dict(name="t", columns=[dict(name="x", type="int32")])])):
        for row in paired(binary, path, env, queries)[1]:
            require(row["status"] == "unsupported" and code(row) == "type_catalog_missing", row)
    # The compact action leaves schema rights and ownership external.
    forms, _ = paired(binary, path, EMPTY, queries)
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE enum_reader NOLOGIN")
        db.execute("GRANT USAGE ON SCHEMA app TO enum_reader")
        for i in range(2):
            if i:
                db.execute("RESET ROLE")
                db.execute(queries[0])
            db.execute("SET LOCAL ROLE enum_reader")
            require(observe(db, queries[i]) == observe(db, forms[i]) == ("42501", None), queries[i])
    with db.transaction(force_rollback=True):
        db.execute("CREATE DOMAIN app._phase AS integer")
        env = initial()
        env["typeCatalog"]["otherTypes"].append(dict(name="_phase", schema="app"))
        forms, rows = paired(binary, path, env, queries[:1])
        require(rows[0]["status"] == "unsupported" and code(rows[0]) == "enum_namespace", rows)
        state, after = observe(db, queries[0])
        require(state == "00000" and observe(db, forms[0]) == (state, after) and
                after["typeCatalog"]["otherTypes"][0]["name"] != "_phase", after)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE addr_nsp.phase AS ENUM ('x')")
        db.execute("CREATE DOMAIN app.phase AS integer")
        db.execute("SET LOCAL search_path=app,addr_nsp,pg_catalog")
        env = snapshot(db)
        env["typeCatalog"]["searchPath"].insert(1, "addr_nsp")
        env["typeCatalog"]["otherTypes"].append(dict(name="phase", schema="app"))
        forms, rows = paired(binary, path, env, queries[1:])
        require(rows[0]["status"] == "unsupported" and code(rows[0]) == "enum_binding" and
                observe(db, queries[1]) == observe(db, forms[0]) == ("42809", None), rows)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--local-bin", type=Path, required=True)
    ap.add_argument("--baseline", action="store_true")
    ap.add_argument("--report-json", type=Path)
    args = ap.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    tests = []
    with TemporaryDirectory() as temp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute("CREATE SCHEMA app; CREATE SCHEMA addr_nsp; SET search_path=app,pg_catalog")
        path = Path(temp) / "schema.json"
        records = replay(args, path, db, tests)
        controls = replay(args, path, db, tests, True)
        order = repeated(db, records, tests)
        concrete(args.binary, path, tests)
        boundaries(args.binary, path, db)
    require(sha256(args.binary.read_bytes()).hexdigest() == binary, "enum parser changed")
    native = digest([r["native"] for r in records + controls])
    require(native == NATIVE, ("enum SQLSTATE or ordered label drift", native))
    counts = Counter(x["state"] for r in records for x in r["native"])
    report = dict(parserSha256=binary, postgres=160015, baseline=args.baseline,
                  pairSha256=PAIRS, treeSha256=TREES, nativeSha256=native, counts=counts,
                  records=records, controls=controls, insertionOrder=order, concretePairs=len(tests))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("72 enum commands, 14 controls,", len(tests), "concrete pairs, native states", dict(counts))


if __name__ == "__main__":
    main()
