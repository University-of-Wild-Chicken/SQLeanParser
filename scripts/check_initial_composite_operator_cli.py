#!/usr/bin/env python3
"""Check independent operator support lookups and text-search composite fields.

Only standalone declarations and vetted variants derived from them are
submitted to a disposable PostgreSQL instance. No module is loaded.
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe as describe
from check_assurance_cli import EXE, ROOT
from check_composite_creation_cli import check_plan
from check_initial_database_transitions_cli import initial, local_cluster
from check_initial_definitions_cli import composite, typed as explicit
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_initial_unexpanded_module_cli import FIXTURE, SOURCE, parser as canonical
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require

LINES = (17, 42, 48, 59, 71, 83, 288, 300, 312, 919, 931, 943, 1535)
PAIRS = "7442e036c221ce1081939037c1f427156f93fdafe0b806d787e0088aefe899dc"
SPEC = ROOT / "SQLean/InitialCatalog/Callable.lean"


def declarations():
    raw = FIXTURE.read_bytes()
    require(digest(raw) == SOURCE, "changed operator fixture")
    lines = raw.decode().splitlines(keepends=True)
    base = ["".join(lines[n - 1:]).split(";", 1)[0].strip() for n in LINES]
    return base + [
        base[1].replace("rum_ts_distance", "missing_method"),
        base[2].replace("rum_distance_query", "absent_operand"),
        base[0].replace("rum_distance_query", "row_type_fts").replace("method int", "body tsvector"),
        base[5].replace("rum_timestamp_right_distance", "timestamp_eq"),
    ]


def verify_types(db):
    names = ["money", "timestamp", "timestamptz", "tsvector", "tsquery"]
    rows = db.execute("""
        SELECT oid, typname, typarray, typlen, typbyval, typalign
          FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND typisdefined
            AND typname=ANY(%s) AND typtype='b' AND typcollation=0 AND typelem=0
          ORDER BY oid
    """, (names,)).fetchall()
    require([row[1] for row in rows] == names, ("wrong operand inventory", rows))
    rendered = ",\n    ".join(
        f'⟨{oid},"pg_catalog","{name}","b",true,true,true,true,some {array},false,{width},'
        f'{str(by_value).lower()},"{align}"⟩' for oid, name, array, width, by_value, align in rows)
    require(f"private def leftOperands : List Ty := [\n    {rendered}]" in SPEC.read_text(),
            "changed operand types")


def expected_composite(i):
    name, second, ty = (("rum_distance_query", "method", "int4") if i == 0
                        else ("row_type_fts", "body", "tsvector"))
    slots = [{"name": n, "type": {"name": t, "modifier": -1, "collation": None}}
             for n, t in (("query", "tsquery"), (second, ty))]
    return {"id": {"name": name, "schema": "public"}, "slots": slots,
            "owner": "sqlean_test", "independent": True}


def native(db, text, index, supplied=None):
    import psycopg
    with db.transaction(force_rollback=True):
        if supplied is not None:
            require(index == 2 and db.execute(supplied).statusmessage == "CREATE TYPE", "missing prelude")
        try:
            status = db.execute(text, prepare=False).statusmessage
        except psycopg.Error as exc:
            missing_type = index in (2, 14) and supplied is None
            expected = ("42704", "typenameType") if missing_type else ("42883", "LookupFuncName")
            require((exc.sqlstate, exc.diag.source_function) == expected, ("error order", index, exc))
            return {"sqlstate": exc.sqlstate, "source": exc.diag.source_function, "message": exc.diag.message_primary}
        if index == 16:
            require(status == "CREATE OPERATOR", "stock procedure should exist")
            return {"sqlstate": "00000"}
        require(index in (0, 15) and status == "CREATE TYPE", ("unexpected registration", text))
        item = {"outputComposite": expected_composite(index)}
        return {"sqlstate": "00000", "outputComposite": composite(db, item)}


def replay(bins, pairs):
    require([x for x, _ in pairs] == declarations() and fingerprint(pairs) == PAIRS, "unreviewed operator")
    results = []
    with local_cluster(bins) as db:
        initial(db)
        verify_types(db)
        for i, pair in enumerate(pairs):
            answers = []
            for j, text in enumerate(pair):
                require(describe(db, text, {}) == {"status": "described", "columns": [], "parameters": []},
                        ("native parse", i))
                receipt = native(db, text, i)
                if i == 2:
                    receipt["withComposite"] = native(db, text, i, pairs[0][j])
                answers.append(receipt)
            require(answers[0] == answers[1], ("different result", pair, answers))
            results.append(answers[0])
        initial(db)
    require(digest(encoded(results)) == "d9dbb2010ff35391a8662ab485b116ee6db92f2aa03e78af762d7bb644729bfc",
            "changed native lookup or field layout")
    return results


def check(binary, text, empty, i, receipt):
    script = typed(binary, text)["static"]
    contract, checked = (assurance(binary, text, tier) for tier in ("contract", "checked"))
    supplied = explicit(binary, text, empty)[0]
    if i in (0, 15):
        stored = receipt["outputComposite"]
        check_plan(supplied, [stored["id"]["name"]], stored["slots"])
    else:
        from check_initial_callable_cli import effect
        from check_standalone_definitions_cli import inspect
        inspect(supplied, dict(state=receipt["sqlstate"], effect=effect(script) if i == 16 else None))
    for item, is_checked in ((script, False), (contract, False), (checked, True)):
        if i == 16:
            require(item["status"] == ("checked" if is_checked else "valid"),
                    ("failed to resolve timestamp_eq", text))
            shell, defined = item["outputCallableDefinitionState"]["objects"]["operators"]
            require((defined["name"], defined["left"], defined["right"], defined["implementation"],
                     defined["result"], defined["commutator"]) == ("|=>", 1114, 1114, 2052, 16, shell["oid"])
                    and (shell["name"], shell["implementation"], shell["commutator"]) == ("<=|", 0, defined["oid"]),
                    ("incorrect operator or commutator shell", text))
        elif i in (0, 15):
            require(item["status"] == ("checked" if is_checked else "valid")
                    and item["outputComposite"] == receipt["outputComposite"], ("composite fields", item))
        else:
            require(item["status"] == ("rejected" if is_checked else "invalid")
                    and item["diagnostic"]["code"] == "postgresql." + receipt["sqlstate"]
                    and "outputCallableDefinitionState" not in item, ("wrong operator lookup", text, item))
        require(item["externalConditions"], ("undocumented initial environment", item))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres", FIXTURE, SPEC]
    hashes = [digest(p.read_bytes()) for p in files]
    pairs = [(text, canonical(args.binary, text)) for text in declarations()]
    observations = replay(args.local_bin, pairs)
    with TemporaryDirectory() as folder:
        empty = Path(folder) / "empty.json"
        empty.write_text('{"tables":[]}')
        for i, (pair, receipt) in enumerate(zip(pairs, observations, strict=True)):
            for text in pair:
                check(args.binary, text, empty, i, receipt)
    require([digest(p.read_bytes()) for p in files] == hashes, "changed inputs")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "pairsSha256": PAIRS, "pairs": pairs, "observations": observations}
        args.report_json.write_bytes(encoded(report) + b"\n")
    print("Passed 13 composite/operator declaration pairs, four mutations and the dependent operand lookup")


if __name__ == "__main__":
    main()
