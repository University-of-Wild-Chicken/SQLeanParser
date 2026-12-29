"""Replay ordered foreign option edits against concrete catalogs and PostgreSQL."""
from collections import Counter

from check_definition_prerequisites_cli import code
from check_domain_production_pairs_cli import typed
from check_foreign_catalog_cli import normalize
from check_postgresql_grammar_cli import require


def expected_edits(args):
    edits = []
    for i, op in enumerate(args.get("options", [])):
        (mode, arg), = op.items()
        if mode == "explicitAdd":
            mode = "add"
        edit = dict(key=arg["name"], edit=mode, requiresPresent=mode != "add")
        if mode != "drop":
            edit["valueFrom"] = i
        edits.append(edit)
    return edits


def apply_edits(record, row, after):
    effect = record["effect"]
    options = row["options"]
    for edit in effect["edits"]:
        seen = next((i for i, pair in enumerate(options) if pair[0] == edit["key"]), None)
        if edit["requiresPresent"] != (seen is not None):
            return ("42704" if seen is None else "42710"), None
        if edit["edit"] == "drop":
            del options[seen]
        else:
            raw = record["command"]["options"][edit["valueFrom"]]
            pair = [edit["key"], next(iter(raw.values()))["value"]]
            if seen is None:
                options.append(pair)
            else:
                options[seen] = pair
    return "00000", after


def replay_actions(args, path, db, records, label, evaluate):
    from check_foreign_production_pairs_cli import foreign, observe
    before = foreign(db)
    schema = dict(tables=[], foreignState=before)
    sources = typed(args.binary, path, [row["sql"] for row in records], schema)
    forms = typed(args.binary, path, [row["canonical"] for row in records], schema)
    counts = Counter()
    for row, source, form in zip(records, sources, forms, strict=True):
        require(source["static"] == form["static"] and source["ast"] == form["ast"], (label, row["index"]))
        result = source["static"]
        state, after = evaluate(row, before)
        for sql in (row["sql"], row["canonical"]):
            native, out = observe(db, sql)
            require(native == state and (out is None) == (after is None), (label, sql, state, native))
            if after:
                require(result["status"] == "valid" and
                        result.get("catalogUnchanged", False) == (after == before) and
                        normalize(result["outputForeignState"]) == normalize(out) == normalize(after),
                        (label, sql, result["status"]))
            else:
                require(result["status"] == "invalid" and code(result) == "postgresql." + state
                        and "outputForeignState" not in result, (label, sql, state, code(result)))
        counts[state] += 1
        row.setdefault("native", {})[label] = state
    require(foreign(db) == before, ("DDL escaped rollback", label))
    return counts
