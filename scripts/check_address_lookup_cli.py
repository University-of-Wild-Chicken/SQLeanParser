#!/usr/bin/env python3
"""Project owner and object-address decisions from smaller PostgreSQL 16.15 inventories."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import check_object_prerequisites_cli as fixture
from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

base = fixture.base

PROJECTIONS = "ac7aab259995f0053e9a3dd180d8516d153c902ffa6882dbe3429c83e11484ba"
MOVE_PAIRS = "2d6396ef5829e9e6c60012819c3e6966cb713e6ad217068ce3f751b1513fa9cf"
MOVES = {
    "absent": "4d75d02f619b0e46b037634922929edf7934584bb30aaab30564e0aff34fa95b",
    "core": "dc9943502f4cf83eeb5097d2405233f981da3fa67fcff6c02edfbb39716fb28a",
}


def reviewed(binary, path):
    probes = base.probes() + base.probes(True)
    forms = {}
    for kind, signature in fixture.REVIEWED.items():
        ids = sorted(
            i
            for lo, hi in base.RANGES + base.ADJACENT
            for i in range(lo, hi + 1)
            if base.family(probes[i]["sql"]) == kind and i not in base.EARLY
        )
        sql = [probes[i]["sql"] for i in ids]
        rendered = base.typed(binary, path, sql, {"tables": []})
        pairs = [(i, q, x["canonical"]) for i, q, x in zip(ids, sql, rendered, strict=True)]
        require((len(pairs), base.digest(pairs)) == signature, ("unreviewed command pairs", kind))
        forms.update({p[0]: p for p in pairs})
    return forms


def inputs(schemas):
    state = schemas["catalogObjects"]
    return [
        ("renameState", state["inventory"], None),
        ("catalogObjects", state, "objectOwners"),
        ("objectOwners", schemas["objectOwners"], "catalogObjects"),
    ]


def compare(model, native, case, before, checked=False):
    if model["status"] == "unsupported":
        require(not any(k.startswith("output") for k in model) and "descriptionChange" not in model, case)
        return
    if native[0] != "00000" or base.family(case[1]) == "objectOwners":
        base.compare(model, native, case[:2], checked)
        return
    require(case[1].startswith("COMMENT"), ("unexpected membership decision", case))
    address = model["commentAddress"]
    value = model["descriptionChange"]
    target = "pg_shdescription" if address["catalog"] in {
        "pg_tablespace", "pg_database", "pg_authid"
    } else "pg_description"
    require(
        model["commentCatalog"] == target and "outputDescriptions" not in model
        and model["status"] == ("checked" if checked else "valid")
        and model["externalConditions"] and model["outputColumns"] == [],
        (case, model),
    )
    changes = [d for d in before if d["address"] != address]
    if value is not None:
        changes.append({"address": address, "value": value})

    def ordered(rows):
        return sorted(rows, key=lambda d: tuple(sorted(d["address"].items())))

    require(ordered(changes) == ordered(native[1]), (case, "description patch", value, address))


def replay(binary, path, label, rows, schemas, actual):
    results = []
    for key, state, family in inputs(schemas):
        chosen = [p for p in rows if family is None or base.family(p[1]) == family]
        if not chosen:
            continue
        schema = {"tables": [], key: state}
        left = base.typed(binary, path, [q for _, q, _ in chosen], schema)
        right = base.typed(binary, path, [c for _, _, c in chosen], schema)
        for (i, q, c), x, y in zip(chosen, left, right, strict=True):
            require(
                x["ast"] == y["ast"] and x["canonical"] == y["canonical"] == c and x["static"] == y["static"],
                ("rendering", label, key, i),
            )
            row = x["static"]
            case = i, q, key, label
            prior = schemas["catalogObjects"]["descriptions"]
            compare(row, actual[i], case, prior)
            results.append((label, key, i, row["status"], (row.get("diagnostic") or {}).get("code")))
            if i in {153, 155, 2192, 2194, 3002, 3012, 3016, 3053, 30, 4476, 4508}:
                for text in (q, c):
                    checked = base.checked_report(binary, path, text, row)
                    compare(checked, actual[i], case, prior, True)
    return results


def guards(binary, path, db, schemas, queries):
    # Judge replacements and both forms of deletion against non-empty
    # catalogs. The AST is independent of the existing pg_description row.
    db.execute("COMMENT ON FUNCTION witness_1() IS 'before'; COMMENT ON SUBSCRIPTION witness_1 IS 'old'")
    descriptions = base.read(db, queries[1])
    labels = ["'after'", "''", "NULL"]
    commands = [
        f"COMMENT ON {obj} IS {label}"
        for obj in ("FUNCTION witness_1()", "SUBSCRIPTION witness_1")
        for label in labels
    ]
    for key, state, _ in inputs(schemas):
        if key == "catalogObjects":
            continue
        schema = {"tables": [], key: state, "rawModeVariables": []}
        source = base.typed(binary, path, commands, schema)
        canonical = base.typed(binary, path, [v["canonical"] for v in source], schema)
        for sql, x, y in zip(commands, source, canonical, strict=True):
            row = x["static"]
            expected = base.observe(db, queries, sql)
            require(
                expected == base.observe(db, queries, x["canonical"])
                and x["ast"] == y["ast"] and row == y["static"]
                and row["status"] == "valid"
                and row["descriptionChange"] == ("after" if sql.endswith("'after'") else None)
                and "catalogUnchanged" not in row,
                ("replacement or removal", key, sql, row),
            )
            compare(row, expected, (-1, sql), descriptions)
            base.checked_report(binary, path, sql, row)
    owners = schemas["objectOwners"]
    inv = schemas["catalogObjects"]["inventory"]
    open_ledger = {k: v for k, v in owners.items() if k != "closedNames"}
    invalid = {**inv, "members": inv["members"] * 2}
    for edit in [
        {"objectOwners": open_ledger},
        {"renameState": {**inv, "owners": open_ledger}},
        {"renameState": {**inv, "owners": {**owners, "closedNames": []}}},
        {"renameState": invalid},
        {"renameState": inv, "objectOwners": owners},
        {"renameState": inv, "unrelated": True},
    ]:
        for record in base.typed(binary, path, [commands[0], "COMMENT ON POLICY witness_1 ON witness_1 IS NULL"],
                                 {"tables": [], **edit}):
            row = record["static"]
            require(row["status"] == "unsupported" and "descriptionChange" not in row, (edit.keys(), row))
    for edit in [
        {"renameState": invalid},
        {"renameState": inv, "catalogObjects": schemas["catalogObjects"]},
        {"catalogObjects": {**schemas["catalogObjects"], "membership": schemas["catalogObjects"]["membership"] * 2}},
    ]:
        record, = base.typed(binary, path, ["ALTER FUNCTION witness_1() OWNER TO CURRENT_USER"], {"tables": [], **edit})
        require(record["static"]["status"] == "unsupported", ("owner projection guard", record["static"]))


def moves(binary, path, db, schemas):
    import psycopg

    def status(sql):
        try:
            with db.transaction(force_rollback=True):
                db.execute(sql)
                return "00000"
        except psycopg.Error as exc:
            return exc.sqlstate

    probes = base.probes() + base.probes(True)
    ids = sorted(
        i
        for lo, hi in base.RANGES + base.ADJACENT
        for i in range(lo, hi + 1)
        if base.family(probes[i]["sql"]) == "schemaMoveState" and i not in base.EARLY
    )
    sql = [probes[i]["sql"] for i in ids]
    schema = {"tables": [], "catalogObjects": schemas["catalogObjects"]}
    source = base.typed(binary, path, sql, schema)
    pairs = [(i, q, x["canonical"]) for i, q, x in zip(ids, sql, source, strict=True)]
    require(len(ids) == 24 and base.digest(pairs) == MOVE_PAIRS, "unreviewed schema moves")
    canonical = base.typed(binary, path, [c for _, _, c in pairs], schema)
    results = []
    for (i, q, c), x, y in zip(pairs, source, canonical, strict=True):
        row = x["static"]
        native = status(q)
        require(
            native == status(c) and x["ast"] == y["ast"] and row == y["static"]
            and x["canonical"] == y["canonical"] == c, ("move rendering", i)
        )
        if row["status"] == "invalid":
            require(row["refutation"] in {"schema-move-lookup", "schema-move-object"}, ("lookup refutation", i, row))
            base.compare(row, (native, None), (i, q))
        elif row["status"] == "valid":
            from check_schema_relocation_cli import transition
            require(native == "00000", ("unexpected relocation", i, row))
            for text in (q, c):
                transition(db, text, schemas, row)
        else:
            require(row["status"] == "unsupported" and "outputNamespaces" not in row, ("move boundary", i, row))
        if i in {29, 174, 180}:
            for text in (q, c):
                base.checked_report(binary, path, text, row)
        results.append((i, native, row["status"]))
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    require(base.digest(fixture.SETUP) == fixture.FIXTURES, "unreviewed private object catalogs")
    outcomes, results, relocation = [], [], []
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "catalog.json"
        forms = reviewed(args.binary, path)
        plans = fixture.selections(forms)
        with fixture.local(args.local_bin) as db:
            for label, setup in fixture.SETUP.items():
                rows = [forms[i] for i in plans[label]]
                with db.transaction(force_rollback=True):
                    if setup:
                        db.execute(setup)
                    schemas, queries = fixture.catalog(db)
                    actual = {}
                    for i, q, c in rows:
                        value = base.observe(db, queries, q)
                        require(value == base.observe(db, queries, c), (label, i, "canonical outcome"))
                        actual[i] = value
                        outcomes.append((label, i, value[0]))
                    if label in MOVES:
                        checked = moves(args.binary, path, db, schemas)
                        require(base.digest(checked) == MOVES[label], ("schema-move drift", label))
                        relocation.extend(checked)
                    results.extend(replay(args.binary, path, label, rows, schemas, actual))
                    if label == "core":
                        guards(args.binary, path, db, schemas, queries)
    require(len(outcomes) == 480 and base.digest(outcomes) == fixture.OBSERVED, "native outcome drift")
    require(
        len(results) == 960 and base.digest(results) == PROJECTIONS
        and Counter(x[3] for x in results) == {"valid": 285, "invalid": 482, "unsupported": 193}
        and len({x[2] for x in results if x[3] != "unsupported"}) == 224,
        ("owner or address decision drift", base.digest(results)),
    )
    require(Counter(x[2] for x in relocation) == {"invalid": 38, "valid": 9, "unsupported": 1}, "move decisions")
    print(
        "Passed 1,008 supplied contexts for 260 generated pairs on PostgreSQL 16.15 "
        "(294 valid, 520 invalid, 194 unsupported), plus description changes and inventory guards."
    )


if __name__ == "__main__":
    main()
