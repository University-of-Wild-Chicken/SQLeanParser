#!/usr/bin/env python3
"""Verify inline types against an isolated PostgreSQL 16.15 instance."""

from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [8652, 29146, 29147, 29152, 29153, 29154, 29155, 29163]
GENERATED = []
PINS = (
    "a49064817b8c5271065a1d0d0a1c9a2984e6bd6e9662c093372ef69b1f12a837",
    "364517bbd3e19e6e38d23ba64563b779f8c62f18a812564917c21e43ee4aef5a",
    "f75c3293097841eb99232c65058b669e5de6faa8df7da763e4f5a7650ad82584",
    "39a44d961014f41262fc8c412c6810d463d1f14d3883dcd53f37c66a0b507d09",
)


def changed():
    return changed_inputs(INDICES, {'42804': [29146, 29147], '23514': [29152, 29154]})


def previous(row):
    comp = dict(row["inlineCompilation"], status="unsupported",
                diagnostic=dict(code="plpgsql.definition",
                                message="This body requires additional PL/pgSQL compilation rules"))
    return dict(assurance="declarative", diagnostic=dict(
        code="plpgsql_local_type", message="The variable type requires additional PostgreSQL type rules"),
        evidence="none", inlineCompilation=dict(sorted(comp.items())), profile=row["profile"],
        staticContract=row["inlineType"]["requirements"], status="unsupported")


def spellings(binary, path, pairs, docs, baseline):
    from check_inline_catalog_cli import normalized
    for env in (dict(tables=[]), dict(tables=[], rawModeVariables=[])):
        for column in (1, 2):
            rows = typed(binary, path, [p[column] for p in pairs], env)
            for a, b in zip(docs, rows, strict=True):
                expected = normalized(a["static"])
                if baseline and "rawModeVariables" in env:
                    del expected["staticContract"]
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and
                        expected == normalized(b["static"]), b)
                comp = b["static"]["inlineCompilation"]
                require(comp["status"] == ("unsupported" if baseline else "valid") and
                        comp["stage"] == "plpgsql-inline-compilation" and comp["source"], comp)
                if column == 2:
                    require(comp["source"].replace("'", "''") in b["source"], comp)


def observe(db, ast, query):
    body = ast["doBlock"]["body"]
    if "locals" in body:
        decl, = body["locals"]
        name = decl["scalar"]["decl"]["type"]["name"]["named"]["identifier"]
    else:
        name = "xml"
    notices = []

    def receive(info):
        notices.append(info.message_primary)

    with db.transaction(force_rollback=True):
        if name == "hstore":
            db.execute("CREATE EXTENSION hstore VERSION '1.8'")
        elif name == "test_01":
            db.execute("SET LOCAL plpgsql.extra_errors = 'strict_multi_assignment'")
            db.execute("CREATE TYPE test_01 AS (a integer, b integer)")
        elif name in ("plpgsql_domain", "plpgsql_arr_domain"):
            array = name == "plpgsql_arr_domain"
            base, value = ("integer[]", "val[1]") if array else ("integer", "val")
            db.execute(f"CREATE FUNCTION is_positive(val {base}) RETURNS boolean AS "
                       f"$$BEGIN RETURN {value} > 0; END$$ LANGUAGE plpgsql IMMUTABLE")
            db.execute(f"CREATE DOMAIN {name} AS {base} CHECK (is_positive(VALUE))")
        else:
            require(name == "xml" and db.execute("SHOW server_encoding").fetchone() == ("UTF8",), name)
        db.add_notice_handler(receive)
        try:
            state = execute(db, query)
        finally:
            db.remove_notice_handler(receive)
        if name == "test_01":
            require(notices in ([], ["ok"]), notices)
            return dict(state=state, name=name, failedWrite=1 + len(notices))
        if name == "hstore":
            require(len(notices) == 1 and notices[0].endswith("h[a] = b"), notices)
            return dict(state=state, name=name, value="b")
        if name == "xml":
            require(not notices, notices)
        return dict(state=state, name=name)


def inspect(row, native):
    action = row["inlineType"]
    if native["name"] == "xml":
        require(action["entryObservation"]["xpathEvaluated"] and action["environment"]["plpgsqlEntry"] ==
                dict(encoding="UTF8", stockXml=True), action)
        return
    result = action["resolvedLocal"]
    require(result["type"] == native["name"] and (result["sqlstate"] or "00000") == native["state"] and
            result["failedWrite"] == native.get("failedWrite", 2 if native["state"] == "23514" else None) and
            result["value"] == native.get("value"), result)


def controls(args, db, path):
    sql = "DO $$ DECLARE x unknown_local; BEGIN x := 0; END $$"
    doc, = typed(args.binary, path, [sql], dict(tables=[], plpgsqlLocalBinding={}))
    require("inlineType" not in doc["static"] and doc["static"]["status"] == "unsupported", doc)


if __name__ == "__main__":
    from check_inline_catalog_cli import both_tiers
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls,
           spelling_check=spellings, direct_check=both_tiers)
