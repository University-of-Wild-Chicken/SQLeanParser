#!/usr/bin/env python3
"""Check PL/pgSQL cursor and FOR binding on source and canonical SQL against PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, ROOT
from check_definition_prerequisites_cli import code, digest
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_loop_rows_cli import FIELD, NO_ROWS, SETUP, STORE, inventory
from check_plpgsql_mutation_rows_cli import EMPTY, MISSING, invoke, pair
from check_postgresql_grammar_cli import require

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-23-record-loops"
ADJACENT = BASE.parent / "2026-12-23-qualified-loops/qualified/probe.py"
FILES = {
    "next": "d50e631b30b01067cd6ab140bd187ff12bf4e3f7b3e17f61fefd05c8473926da",
    "loops": "d303101f9f9350454edc0068bdfd4aa39a9686a3c38d2d3760d7d810c3f4368d",
}
INITIAL = [(1, None, None, None, None)]
MUTATED = [(1, 2, 3, 1, 1)]


def cases():
    rows = []
    for group, pin in FILES.items():
        path = BASE / group / "results.json"
        require(sha256(path.read_bytes()).hexdigest() == pin, ("changed input", group))
        original = json.loads(path.read_text())["cases"]
        for row in original if group == "next" else original[54:78]:
            source = row.get("source", row.get("command"))
            kind = ("select" if source in {"read", "select"} else
                    "upsert" if source in {"fieldUpsert", "upsert"} else "update")
            rows.append(dict(row, group=group, kind=kind, expected=(2, 3)))
    require(len(rows) == 48, "incomplete comparison")
    require(sha256(ADJACENT.read_bytes()).hexdigest() ==
            "e97f70d9f1c626cb757c42fcd6213b6fb052b009c0787cc0c419dd4e66140024", "changed adjacent script")
    controls = [dict(row, group="adjacent", kind="select")
                for row in runpy.run_path(str(ADJACENT))["adjacent"]()]
    require(len(controls) == 16, "incomplete adjacent comparison")
    for row in rows:
        if row.get("source") != "groupedUpdate" and not (
                row["group"] == "loops" and row["kind"] == "update" and row["target"] == "groupSelect"):
            continue
        sql = row["sql"]

        def change(group, old, new, expected):
            require(sql.count(old) == 1, ("missing control fragment", group, sql))
            controls.append(dict(row, group=group, origin=row["group"], sql=sql.replace(old, new), expected=expected))

        change("noResult", " RETURNING (c).x AS x,(a[1]).x AS y", "", "42P11")
        if "vx:=r.x" in sql:
            change("missingRead", "vx:=r.x", "vx:=r.absent", "42703")
        if row["wrapper"] == "fieldFor":
            q = "src." if row.get("qualified") else ""
            change("missingTarget", f"FOR {q}r.x", f"FOR {q}r.absent", "42703")
            change("reordered", f"FOR {q}r.x,{q}r.y", f"FOR {q}r.y,{q}r.x", (3, 2))
        elif "INTO vx,vy" in sql:
            change("reordered", "INTO vx,vy", "INTO vy,vx", (3, 2))
        elif "FOR vx,vy" in sql:
            change("reordered", "FOR vx,vy", "FOR vy,vx", (3, 2))
    return rows + controls


def routine(case):
    return "loop_probe" if case.get("origin", case["group"]) == "loops" else "next_probe"


def operation(case):
    name = case["wrapper"]
    if name in {"fieldFor", "scalarFor"}:
        return name
    if name == "boundFor" or (name == "cursorFor" and routine(case) == "next_probe"):
        return "cursorFor"
    return "fetch"


def observe(db, case, sql, mode):
    name = routine(case)
    call = "SELECT * FROM next_probe()" if name == "next_probe" else "SELECT * FROM loop_probe()"
    if mode == "missing":
        expected, stored = "42P01", []
    elif mode == "unseeded":
        inserted = case["kind"] == "upsert"
        expected = [(None, None)] if inserted or operation(case) == "fetch" else []
        stored = INITIAL if inserted else []
    else:
        value = case["expected"]
        expected = value if isinstance(value, str) else [value]
        stored = INITIAL if case["kind"] == "select" else MUTATED
    created = False
    try:
        with db.transaction(force_rollback=True):
            if mode == "regular":
                db.execute("INSERT INTO dst(id) VALUES(1)")
            elif mode == "missing":
                db.execute("SET LOCAL search_path = empty_probe, pg_catalog")
            db.execute(sql, prepare=True)
            created = True
            actual = db.execute(call, prepare=True).fetchall()
            require(actual == expected and db.execute(STORE).fetchall() == stored,
                    ("invocation", mode, sql, actual, expected, stored))
    except psycopg.Error as exc:
        require(created and exc.sqlstate == expected, ("creation or invocation", mode, sql, expected, exc))
    require(db.execute(STORE).fetchall() == [] and db.execute(
        "SELECT to_regprocedure('next_probe()') IS NULL, to_regprocedure('loop_probe()') IS NULL"
    ).fetchone() == (True, True), "escaped rollback")


def evidence(case, body):
    group = case["group"]
    if group == "adjacent":
        if case["wrapper"] in {"innerFieldWrite", "outerFieldWrite", "innerFieldRead", "array",
                                "qualifiedArray", "qualifiedRange"}:
            require(body["status"] == "unsupported" and code(body) == "environment_type"
                    and "qualifiedRows" not in body, body)
            return
        info = body["qualifiedRows"]
        wrapper = case["wrapper"]
        if wrapper in {"cursorArgument", "qualifiedArgument", "namedArgument"}:
            require(info["context"] == dict(formal="v"), info)
        elif wrapper in {"shadowInner", "shadowOuter"}:
            require(info["context"] == dict(cursorScope="inner" if wrapper == "shadowInner" else "outer"), info)
        elif wrapper in {"mixedFirst", "mixedLast", "mixedFields"}:
            slots = {"mixedFirst": ["x", "vy"], "mixedLast": ["vx", "y"], "mixedFields": ["x", "y"]}
            require(info["slots"] == slots[wrapper] and info["sourceColumns"] == ["?column?", "?column?"], info)
        elif wrapper == "dottedName":
            require(info["references"] == [[None, "src.cur"]], info)
        elif wrapper == "quotedBlock":
            require(info["references"] == [["A.B", "C.Q"]], info)
        else:
            raise AssertionError(("unreviewed adjacent case", wrapper))
    else:
        info = body["qualifiedRows"]
        dest = operation(case)
        block = "src" if routine(case) == "next_probe" else "blk" if case["wrapper"] == "qualifiedOpen" else None
        qualifier = block if case.get("qualified") or case["wrapper"] == "qualifiedOpen" else None
        owner = "r" if dest == "fieldFor" else "cur"
        count = dict(fieldFor=2, cursorFor=1, fetch=3, scalarFor=0)[dest]
        require(info["references"] == [[qualifier, owner]] * count and info["destination"]["kind"] == dest
                and info["block"] == block and info["loop"] == (
                    "emit_loop" if block == "src" and dest != "fetch" else None), info)
        if dest == "fieldFor":
            require(info["destination"]["initialized"] == ["x", "y"], info)
        if dest == "fetch":
            require(info["destination"]["bound"] == (case["wrapper"] in {"cursorFetch", "cursorFor"}), info)
        if group == "noResult":
            require(body["status"] == "invalid" and code(body) == NO_ROWS and
                    info["input"] == dict(producesRows=False) and info["sourceColumns"] is None, body)
            return
        require(info["sourceColumns"] == ["x", "y"] and info["input"]["kind"] == case["kind"], info)
        if case["kind"] != "select":
            require(info["input"]["target"] == ["dst"] and
                    info["input"]["cte"] == ("changed" if case.get("cte") else None), info)
        if group in {"missingRead", "missingTarget"}:
            require(body["status"] == "invalid" and code(body) == FIELD and info["missingField"] == "absent"
                    and ("absent" in info["slots"]) == (group == "missingTarget"), body)
            return
        slots = ["x", "y"] if dest in {"cursorFor", "fieldFor"} else ["vx", "vy"]
        require(info["slots"] == (slots[::-1] if group == "reordered" else slots), info)
    require(body["status"] == "valid" and body["externalConditions"] and
            body["evidence"] == "declarative-derivation" and body["outputColumns"] == [] and
            body["routineOutputColumns"] == [dict(name=n, type="int32", nullable=True) for n in ("vx", "vy")] and
            "outputCatalog" not in body and "catalogUnchanged" not in body, body)


# Pin the complete source reports for both catalog snapshots. This includes
# typed trees, SQL rendered for native replay, body and creation assurances,
# and every historical parse miss.
PINS = {
    True: ("69c9e713b30a78a8954c4f062b9ddd6c700414b17a48f80fb171fa150053a4d5",
           "ac22c859e8f1a1c5494d87bae77bd723f98fd3bab7b80d1d1d860884e086591c"),
    False: ("6cc416e394c8b3e0efbb02f2892d329866f87432ebb7c18274ea745274d972e5",
            "4a10ec061eecdfd723980940d34996e21fd9509cabb269fae8e3b78316deeebf"),
}
LABELLED_CURSOR_PIN = "6536aec88a348630a16b06b3a3f83c9a38068512361aaf2b74239b489e74da09"
LABELLED_LOOPS = {1: "cursorFor", 49: "qualifiedArgument", 50: "namedArgument",
                  53: "shadowOuter", 63: "quotedBlock"}


def read(args, path, rows, snapshot, matched=None):
    from check_plpgsql_creation_actions_cli import check_registration, previous
    path.write_text(json.dumps(snapshot))
    replies = [invoke(args.binary, path, case["sql"]) for case in rows]
    empty = matched is not None
    historical = replies
    if empty and not args.baseline:
        # Compare compact installations with a supplied registry before
        # checking the original cursor and body pins on the prior envelope.
        historical = deepcopy(replies)
        for case, reply in zip(rows, historical, strict=True):
            entry, = reply["statements"]
            creation = entry["static"]
            check_registration(args.binary, snapshot, case["sql"], creation)
            if creation["status"] == "valid":
                entry["static"] = previous(creation)
        # With no composite inventory the core PL/pgSQL checker now derives
        # these five labelled loops before the qualified-row fallback runs.
        # Only their assumptions and the fallback's binding detail differ.
        require(digest(historical) == LABELLED_CURSOR_PIN, ("changed labelled loops", digest(historical)))
        for i, wrapper in LABELLED_LOOPS.items():
            body = historical[i]["statements"][0]["static"]["bodyAssurance"]
            fallback = matched[i]["static"]["bodyAssurance"]
            require(rows[i]["wrapper"] == wrapper and body["status"] == "valid" and
                    "qualifiedRows" not in body and body["externalConditions"] and
                    body["externalConditions"] != fallback["externalConditions"], (i, body))
            for field in ("qualifiedRows", "externalConditions"):
                body[field] = fallback[field]
    require(digest(historical) == PINS[args.baseline][empty],
            ("changed qualified reports", args.baseline, empty, digest(historical)))
    entries = [(reply["statements"][0] if reply["status"] == "typed" else None) for reply in replies]
    require(entries.count(None) == (24 if args.baseline else 0), "unexpected typed coverage")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    rows = cases()
    require(len(rows) == 94 and digest([case["sql"] for case in rows]) ==
            "d5db45aeba82600a3d449fd1918900eea2c8e9b0d3db67f4a1c5ac6b3509d3b8", "unreviewed PL fixture")
    matched, missing = Counter(), Counter()
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as db, db.transaction(force_rollback=True):
        path = Path(directory) / "schema.json"
        for text in SETUP:
            db.execute(text, prepare=True)
        env = inventory(db)
        entries = read(args, path, rows, env)
        absent = read(args, path, rows, EMPTY, entries)
        for case, entry, empty in zip(rows, entries, absent, strict=True):
            matrix = case["group"] in FILES
            for text in [case["sql"]] + ([entry["canonical"]] if entry else []):
                observe(db, case, text, "regular")
                if matrix and case["kind"] != "select":
                    observe(db, case, text, "missing")
                    observe(db, case, text, "unseeded")
            if not entry:
                if matrix:
                    matched["untyped"] += 1
                    missing["untyped"] += 1
                continue
            path.write_text(json.dumps(env))
            body = pair(args.binary, path, case, entry, baseline=args.baseline)
            if args.baseline:
                require(body["status"] == "unsupported" and code(body) == "environment_type", body)
            else:
                evidence(case, body)
            path.write_text(json.dumps(dict(env, rawModeVariables=[])))
            raw, = invoke(args.binary, path, case["sql"])["statements"]
            require(raw == entry, ("raw variables", case["sql"]))
            path.write_text(json.dumps(EMPTY))
            other = pair(args.binary, path, case, empty, baseline=args.baseline)
            if matrix:
                matched[body["status"]] += 1
                missing[code(other) or other["status"]] += 1
                if not args.baseline and case["kind"] != "select":
                    require(other["status"] == "invalid" and "outputColumns" not in other, other)
        if args.baseline:
            require(matched == dict(untyped=8, unsupported=40) and
                    missing == dict(untyped=8, valid=10, plpgsql_loop_mutation=20, relation_binding=10),
                    (matched, missing))
        else:
            require(matched == dict(valid=48) and missing == {"valid": 12, MISSING: 25, "relation_binding": 11},
                    (matched, missing))
            sample = next(c for c in rows if c["group"] == "next" and c["kind"] == "upsert" and c["qualified"])
            no_key = env["tables"][0].copy()
            del no_key["primaryKey"]
            for scope in (dict(tables=env["tables"]), dict(env, plpgsqlCompositeTypes=[]),
                          dict(env, extraState={}), dict(env, tables=[no_key])):
                path.write_text(json.dumps(scope))
                item, = invoke(args.binary, path, sample["sql"])["statements"]
                deferred = pair(args.binary, path, sample, item)
                require(deferred["status"] == "unsupported" and "qualifiedRows" not in deferred, deferred)
    print("PostgreSQL 16.15 qualified FOR and cursor bodies", "prior" if args.baseline else "current",
          "matched", dict(matched), "empty", dict(missing), "16 adjacent and 30 generated controls")


if __name__ == "__main__":
    main()
