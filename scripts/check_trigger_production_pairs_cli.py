#!/usr/bin/env python3
"""Replay trigger event, argument, UPDATE OF and WHEN pairs on PostgreSQL 16."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import digest
from check_trigger_targets_cli import missing
from check_initial_routine_options_cli import assurance
from check_initial_scalar_calls_cli import typed
from check_policy_production_pairs_cli import empty_names
from check_postgresql_cli import connection
from check_postgresql_production_pairs_cli import probes
from check_trigger_cli import DESCRIPTORS, FUNCS, PROFILE, TARGETS, TRIGGERS

NAME = "witness_1"
FINGERPRINT = "3adeca3b87cefc5e7a836d1c7a43491fcee9b5e9d1838f61e87a11a629913a32"
RELATIONS = TARGETS.replace("('t','vw','other')", "('witness_1')")
ROUTINES = FUNCS.split(" WHERE (n.nspname=")[0] + " WHERE n.nspname='app' AND p.proname='witness_1'"
HANDLER = "CREATE FUNCTION witness_1() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN RETURN NEW; END$$"


def indexed_inputs():
    grammar = probes() + probes(True)
    ids = [81, 316, *range(2448, 2566), 18215]
    excluded = {2451, 2452, 2457, 2460, 2461, 2462, 2467, 2474, 2528, 2545}
    pairs = [(str(i), grammar[i]["sql"]) for i in ids if i not in excluded]
    assert len(pairs) == 111 and hashlib.sha256(json.dumps(pairs).encode()).hexdigest() == FINGERPRINT
    return [(int(i), q) for i, q in pairs]


def inputs():
    return [q for _, q in indexed_inputs()]


def rows(db, stmt):
    return db.execute(stmt).fetchone()[0] or []


def setup(db, mode):
    db.execute("CREATE SCHEMA app; SET search_path=app,pg_catalog,public")
    order = ["app", "pg_catalog", "public"]
    if mode == "absent":
        names = dict(empty_names(), creationSchema="app", namespaces=order, createSchemas=["app", "public"],
                     searchPath=order)
        return dict(tables=[], tableNamespace=names)
    if mode == "view":
        db.execute("CREATE VIEW witness_1 AS SELECT 0 AS witness_1")
    else:
        db.execute("CREATE TABLE witness_1 (" + ("k" if mode == "column" else "witness_1") + " int)")
    if mode != "handler":
        db.execute(HANDLER)
    if mode == "duplicate":
        db.execute("CREATE TRIGGER witness_1 BEFORE INSERT ON witness_1 EXECUTE FUNCTION witness_1()")
    targets = rows(db, RELATIONS)
    state = dict(database="postgres", searchPath=order, usableSchemas=order,
                 targets=targets, closedFunctions=[NAME], functions=rows(db, ROUTINES), triggers=rows(db, TRIGGERS))
    target, = targets
    table = dict(schema="app", name=NAME, columns=[dict(name=n, type="integer") for n in target["attributes"]])
    return dict(tables=[table], triggerState=state)


def observation(db, text):
    with db.transaction(force_rollback=True):
        try:
            db.execute(text)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        row, = rows(db, DESCRIPTORS)
        return "00000", row


def descriptor(doc, expected, prior):
    new = doc["triggerDescriptor"].copy()
    old = expected.copy()
    assert new.pop("replaced") == bool(prior)
    assert old.pop("origin") == "O"
    oid = old.pop("oid")
    assert not prior or prior[0]["oid"] == oid
    args = new.pop("arguments")
    assert old.pop("nargs") == len(args)
    assert old.pop("argumentHex") == b"".join(s.encode() + b"\0" for s in args).hex()
    con = old.pop("constraintEntry")
    # FROM sets pg_trigger.tgconstrrelid. The pg_constraint entry for
    # a user-defined constraint trigger still has confrelid = 0.
    assert con == (["t", new["name"], new["deferrable"], new["initiallyDeferred"], True, True]
                   if new["constraint"] else None), (new, con)
    assert new == old, (new, old)


def compare(binary, db, path, text, doc, prior):
    state, output = observation(db, text)
    contract = assurance(binary, text, "contract", path)
    checked = assurance(binary, text, "checked", path)
    for result, yes, no in [(doc, "valid", "invalid"), (contract, "valid", "invalid"),
                            (checked, "checked", "rejected")]:
        assert result["profile"] == PROFILE, (text, result)
        if state == "00000":
            assert result["status"] == yes, (text, result)
            descriptor(result, output, prior)
        else:
            assert result["status"] == no and "triggerDescriptor" not in result, (text, state, result)
            assert result["diagnostic"]["code"] == "postgresql." + state, (text, state, result)
    return state


def matrix(binary, db, path):
    originals = inputs()
    totals = {}
    for mode in ("absent", "handler", "column", "matching", "duplicate", "view"):
        with db.transaction(force_rollback=True):
            context = setup(db, mode)
            path.write_text(json.dumps(context))
            first = list(typed(binary, originals, path))
            second = list(typed(binary, [r["canonical"] for r in first], path))
            prior = rows(db, DESCRIPTORS)
            counts = Counter()
            for q, a, b in zip(originals, first, second, strict=True):
                assert a["ast"] == b["ast"] and a["canonical"] == b["canonical"], q
                left = compare(binary, db, path, q, a["static"], prior)
                right = compare(binary, db, path, b["canonical"], b["static"], prior)
                assert left == right, (q, left, right)
                counts[left] += 1
            assert rows(db, DESCRIPTORS) == prior
            totals[mode] = dict(counts)
    assert [c.get("00000", 0) for c in totals.values()] == [0, 0, 33, 35, 1, 25], totals
    assert totals["absent"] == {"42P01": 111}
    assert totals["handler"]["42883"] == 36
    return totals


EXCLUDED = {2450: "timing", 2479: "repeated_column", 2489: "numeric_predicate", 18215: "statement_column",
            **dict.fromkeys((2453, *range(2480, 2487)), "transition")}


def compact(i, item):
    doc = item["static"]
    cmd = item["ast"]["createTrigger"]["cmd"]
    contract = doc["staticContract"]
    assert contract["kind"] == "trigger-prerequisites" and contract["conditions"]
    assert contract["name"] == cmd["name"] and contract["rowLevel"] == cmd["rowLevel"]
    assert contract["relation"] == [cmd["relation"]["name"]] and contract["handler"] == [cmd["function"]["name"]]
    assert contract["timing"] == cmd["timing"] and contract["handlerArguments"] == cmd["arguments"]
    assert contract["events"] == [e if isinstance(e, str) else "update" for e in cmd["events"]]
    assert contract["updateColumns"] == [n for e in cmd["events"] if isinstance(e, dict)
                                         for n in e["update"]["columns"]]
    assert contract["transitionNames"] == [x["name"] for x in cmd["transitions"]]
    assert "triggerState" in contract["obligations"] and "triggerDescriptor" not in doc
    assert contract["obstruction"] == EXCLUDED.get(i)
    if i in EXCLUDED:
        assert doc["refutation"] == "all-trigger-catalogs"


def omitted(binary, path):
    # A listed relation preserves the handler and privilege obligations.
    witness = dict(tables=[dict(name=NAME, columns=[dict(name=NAME, type="int")])])
    path.write_text(json.dumps(witness))
    pairs = indexed_inputs()
    originals = [s for _, s in pairs]
    docs = list(typed(binary, originals, path))
    canonical = [row["canonical"] for row in docs]
    assert digest([row["static"] for row in docs]) == "4bfcf6c3bdc08ace3f148b06c9eed258783c5f75265d477c99bdef757a9afd2a"
    path.write_text(json.dumps(dict(witness, rawModeVariables=[])))
    other = list(typed(binary, canonical, path))
    counts = Counter()
    for (i, text), a, b in zip(pairs, docs, other, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], (i, text)
        if "DEFAULT" in text:
            code = "default"
        else:
            compact(i, a)
            code = EXCLUDED.get(i, "catalog")
        checked = assurance(binary, text, "checked", path)
        assert checked.get("staticContract") == a["static"].get("staticContract")
        for doc, bad in [(a["static"], "invalid"), (checked, "rejected")]:
            assert doc["status"] == ("unsupported" if code == "catalog" else bad), (text, doc)
            assert doc["diagnostic"]["code"] == "trigger." + code, (text, doc)
        counts[code] += 1
    assert counts == {"default": 64, "catalog": 35, "timing": 1, "transition": 8,
                      "repeated_column": 1, "numeric_predicate": 1, "statement_column": 1}
    # Removing the only possible target decides precisely the 35 commands
    # that still need registration metadata with the target present.
    empty = {"tables": []}
    printed, absent = paired(binary, path, empty, originals)
    assert printed == canonical
    assert (printed, absent) == paired(binary, path, dict(empty, rawModeVariables=[]), originals)
    resolved = 0
    for (i, sql), item, report in zip(pairs, docs, absent, strict=True):
        before = item["static"]
        if before["status"] == "unsupported":
            missing(report, [NAME])
            for key in ("relation", "fromRelation", "handler", "events", "timing", "rowLevel",
                        "updateColumns", "handlerArguments", "transitionNames"):
                assert report["staticContract"][key] == before["staticContract"][key], (i, key)
            resolved += 1
        else:
            assert report == before, (i, sql)
    assert resolved == 35
    direct(binary, path, [(i, sql, form) for (i, sql), form in zip(pairs, printed, strict=True)], absent)
    forms = originals + canonical
    for text, item in zip(forms, typed(binary, forms), strict=True):
        fresh = item["static"]
        code = "trigger.default" if "DEFAULT" in text else "postgresql.42P01"
        assert fresh["status"] == "invalid" and fresh["diagnostic"]["code"] == code
        assert "staticContract" not in fresh
    path.write_text('{"tables":[],"triggerState":{}}')
    partial, = typed(binary, originals[:1], path)
    assert partial["static"]["status"] == "invalid" and "staticContract" not in partial["static"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, prepare_threshold=None) as db:
        assert db.info.server_version == 160015
        path = Path(tmp) / "schema.json"
        totals = matrix(args.binary, db, path)
        omitted(args.binary, path)
    print("111 trigger pairs over six target and handler states", totals)


if __name__ == "__main__":
    main()
