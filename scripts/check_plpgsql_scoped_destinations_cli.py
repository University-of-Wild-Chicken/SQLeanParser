#!/usr/bin/env python3
"""Check PL/pgSQL destinations in shadowed blocks against PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, ROOT
from check_definition_prerequisites_cli import code, digest
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_mutation_rows_cli import EMPTY, MISSING, invoke, pair
from check_postgresql_grammar_cli import require

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/frontier"
PROBE = BASE / "probe.py"
require(sha256(PROBE.read_bytes()).hexdigest() ==
        "5b9c2d3905c0392fd7787823f162da7c25056a78caeae246e9d19fbe98594a47", "destination probe drift")
P = runpy.run_path(str(PROBE))
START = [
    "CREATE ROLE probe_runner NOLOGIN",
    "GRANT CREATE ON SCHEMA public TO probe_runner",
    "SET LOCAL ROLE probe_runner",
    "SET LOCAL search_path = public",
    "CREATE TABLE cache(id int NOT NULL, val int NOT NULL)",
    "INSERT INTO cache VALUES (1,0)",
]
WRITES = {"update", "cte"}


def slot(owner, name, field=None):
    return dict(owner=owner, name=name, field=field)


def cases():
    frozen = BASE / "results.json"
    require(sha256(frozen.read_bytes()).hexdigest() ==
            "f323d4e5f900ed91f73672faba0ba78b0123a3cffdad3932aec0f1687626f099", "prior evidence drift")
    original = json.loads(frozen.read_text())["cases"]
    reads = [slot("inner", "v"), slot("outer", "v"), slot("inner", "r", "x"), slot("outer", "r", "x")]
    require(len(original) == 40, "incomplete destination matrix")
    for row in original:
        target = reads[P["DESTINATIONS"].index(row["target"])]
        yield dict(row, wrapper="function", block="src", reads=reads, writes=[target], error=None)

    # Different field sets expose a lookup in the wrong block. The two
    # records share one field and place their distinctive fields in opposite
    # positions. Return them in a different order from the original queries.
    head = ("CREATE FUNCTION scope_probe() RETURNS TABLE (iv int,ov int,ix int,ox int) LANGUAGE plpgsql AS $$ "
            "<<frame>> DECLARE counter int := 210; rec record; c SCROLL CURSOR FOR SELECT 1104 AS n; "
            "BEGIN SELECT 211 AS common_f,212 AS far_f INTO rec; "
            "DECLARE counter int := 310; rec record; "
            "BEGIN SELECT 311 AS near_f,312 AS common_f INTO rec; ")
    tail = " RETURN QUERY SELECT frame.rec.far_f,rec.near_f,frame.counter,counter; END; END frame $$"
    reads = [slot("outer", "rec", "far_f"), slot("inner", "rec", "near_f"),
             slot("outer", "counter"), slot("inner", "counter")]
    targets = [("frame.rec.far_f", reads[0]), ("rec.near_f", reads[1]),
               ("rec.far_f", slot("inner", "rec", "far_f")),
               ("frame.rec.near_f", slot("outer", "rec", "near_f"))]
    for group, (template, value, _) in P["TEMPLATES"].items():
        template = template.replace("src.cur", "frame.c").replace("written", "affected")
        if group != "diagnostics":
            template = template.replace(str(value), str(1000 + value))
            if group == "execute":
                template = template.replace("USING 102", "USING 1102")
            value += 1000
        for i, (target, binding) in enumerate(targets):
            statement = template.format(dest=target)
            expected = [212, 311, 210, 310]
            if i < 2:
                expected[i] = value
            yield dict(sql=head + statement + tail, wrapper="function", group=group, target=target,
                       expected=expected, stored=value if group in WRITES else 0, block="frame",
                       reads=reads, writes=[binding], error="42703" if i >= 2 else None)
        if group in {"select", "foreach"}:
            for i, (bad_target, bad_binding) in enumerate(targets[2:]):
                statement = template.format(dest=targets[i][0])
                read_slots = reads.copy()
                read_slots[i] = bad_binding
                wrong = tail.replace(targets[i][0], bad_target)
                yield dict(sql=head + statement + wrong, wrapper="function", group=group,
                           target=targets[i][0], expected=None, stored=0, block="frame",
                           reads=read_slots, writes=[targets[i][1]], error="42703")

    # Opposite orders assign different values to the same pair of slots.
    for group, operation, left, right in [
        ("select", "SELECT 401,402 INTO STRICT {dest};", 401, 402),
        ("fetch", "OPEN frame.c; FETCH FIRST FROM frame.c INTO {dest}; CLOSE frame.c;", 411, 412),
        ("update", "UPDATE cache SET val=421 WHERE id=1 RETURNING val,id INTO STRICT {dest};", 421, 1),
        ("cte", "WITH affected AS (UPDATE cache SET val=431 WHERE id=1 RETURNING val,id) "
                "SELECT val,id INTO STRICT {dest} FROM affected;", 431, 1),
    ]:
        header = head.replace("1104 AS n", "411 AS a,412 AS b") if group == "fetch" else head
        for order in ((0, 1), (1, 0)):
            names = ",".join(targets[i][0] for i in order)
            first, last = order
            values = [left, right]
            yield dict(sql=header + operation.format(dest=names) + tail, wrapper="function",
                       group=group, target=names, expected=[values[first], values[last], 210, 310],
                       stored=left if group in WRITES else 0, block="frame", reads=reads,
                       writes=[reads[first], reads[last]], error=None)


def inventory(db):
    for text in START:
        db.execute(text, prepare=True)
    environment = db.execute("""SELECT current_user, current_schema, current_setting('is_superuser'),
        current_schemas(true), (SELECT count(*) FROM pg_index WHERE indrelid='cache'::regclass)""").fetchone()
    require(environment == ("probe_runner", "public", "off", ["pg_catalog", "public"], 0),
            "wrong creation or lookup environment")
    rows = db.execute("""SELECT attname, atttypid::int, NOT attnotnull
        FROM pg_attribute WHERE attrelid='public.cache'::regclass AND attnum>0 AND NOT attisdropped
        ORDER BY attnum""").fetchall()
    require(rows == [("id", 23, False), ("val", 23, False)], ("wrong cache metadata", rows))
    return dict(tables=[dict(schema="public", name="cache", exposeUnqualified=True,
                             columns=[dict(name=n, type="int", nullable=b) for n, _, b in rows])])


def without_cache(db, text):
    with db.transaction(force_rollback=True):
        db.execute("DROP TABLE cache")
        require(db.execute("SELECT to_regclass('cache') IS NULL").fetchone() == (True,), "visible cache")
        db.execute(text, prepare=True)
        try:
            rows = db.execute(P["CALL"], prepare=True).fetchall()
        except psycopg.Error as error:
            return dict(invoke=error.sqlstate, message=error.diag.message_primary)
        return dict(invoke="00000", returned=rows)


# The previous renderer attached part of a target to the last SQL expression.
# In two reversed lists the rendered function failed even before invocation.
OLD_COLUMN = {20: "val", 24: "val", 59: "val", 62: "val", 63: "val", 66: "val", 89: "id", 91: "id"}
OLD_SYNTAX = {90, 92}


def observe(db, row, text, index, empty, old_render):
    create_error = old_render and index in OLD_SYNTAX
    try:
        result = without_cache(db, text) if empty else P["native"](db, row, text)
    except psycopg.Error as exc:
        require(create_error and exc.sqlstate == "42601" and
                exc.diag.message_primary == '"frame.rec" is not a scalar variable', (index, text, exc))
    else:
        require(not create_error, ("unexpected creation", index, text))
        if empty and row["group"] in WRITES:
            require(result["invoke"] == "42P01" and result["message"] == 'relation "cache" does not exist',
                    (index, text, result))
        elif old_render and index in OLD_COLUMN:
            require(result["invoke"] == "42P01" and
                    result["message"] == f'missing FROM-clause entry for table "{OLD_COLUMN[index]}"',
                    (index, text, result))
        elif row["error"]:
            field = next(ref["field"] for ref in row["writes"] + row["reads"]
                         if (ref["owner"], ref["field"]) in {("inner", "far_f"), ("outer", "near_f")})
            require(result["invoke"] == "42703" and
                    result["message"] == f'record "rec" has no field "{field}"', (index, text, result))
        else:
            require(result["invoke"] == "00000" and result["returned"] == [tuple(row["expected"])],
                    (index, text, result))
    require(db.execute(P["ABSENT"]).fetchone() == (True,) and db.execute(P["STORE"]).fetchall() == [(1, 0)],
            ("rollback failed", index, text))


# Pin both the public trees and the text sent to the non-superuser. Check
# the entire historical replies, including the old typed failures.
TREES = {
    True: "106dddbd5e22c6bacfc1970e9e38cb35ed4e5ad54bb115555231b4317d0c27a3",
    False: "75797baf67dd9084e66c23eb6219ff04ca8c84300c09a49f0bb6001eea663e98",
}
HISTORICAL = ("3ee4a6e33993221dd24947096bb3cf8e1767847ce56e624cd462bc118a1c0c83",
              "f2a226f59b0ac6eebbb97a1961ce73dab2245d563a0d4c44b82811f7f204b719")
REGISTRATION = "777e63d7b1a4378505762da574cee91563a49eb75f49657f608a12ae4cbd674b"


def read(args, path, rows, empty):
    from check_plpgsql_creation_actions_cli import inspect_creation, previous
    replies = [invoke(args.binary, path, row["sql"]) for row in rows]
    if args.baseline:
        require(digest(replies) == HISTORICAL[empty], ("changed baseline", empty, digest(replies)))
    entries = [(r["statements"][0] if r["status"] == "typed" else None) for r in replies]
    pairs = [(e["ast"], e["canonical"]) if e else None for e in entries]
    require(digest(pairs) == TREES[args.baseline], ("changed syntax", digest(pairs)))
    for i, entry in enumerate(entries, 1):
        if entry is None:
            continue
        creation = entry["static"].copy()
        body = creation.pop("bodyAssurance")
        if empty and not args.baseline and creation["status"] == "valid":
            # pair() compares the installed signature to a closed registry.
            # Continue checking the earlier pending-registration digest here.
            inspect_creation(creation)
            creation = previous(creation)
        require(digest(creation) == REGISTRATION and code(creation) == "plpgsql.creation_catalog"
                and body["stage"] == "plpgsql-body", ("registration drift", i, entry))
    return entries


# These prior body refusals already report a missing field or table. Their
# complete reports must stay identical even as the other bodies gain bindings.
FIELD_ERRORS = {43, 47, 53, 57, 61, 69, 73, 77, 81}
RELATION_ERRORS = {17, 18, 19, 60, 61}
PRESERVED = ("c5996d8eadfa4186ad531d54fe56780a0e17679a1d8c1a874dace8128df1a98f",
             "f9b18ed20bbd8a0cb725b1242180f7aa510f9f76b48fdb6197dc6b95edd1c05b")


def evidence(row, index, body, empty, preserved):
    relation = "cache" if row["group"] in WRITES else None
    earlier = index in FIELD_ERRORS or (empty and index in RELATION_ERRORS)
    if earlier:
        preserved.append((index, body))
        require("scopedDestinations" not in body, (index, body))
    else:
        expected = dict(block=row["block"], reads=row["reads"], writes=row["writes"], relation=relation)
        require(body.get("scopedDestinations") == expected, ("incorrect binding", index, expected, body))
    if empty and relation:
        diagnostic = "relation_binding" if earlier else MISSING
    else:
        diagnostic = "postgresql.42703" if row["error"] else None
    if diagnostic:
        require(body["status"] == "invalid" and code(body) == diagnostic and "outputColumns" not in body,
                (index, diagnostic, body))
    else:
        columns = [dict(name=n, type="int32", nullable=True) for n in ("iv", "ov", "ix", "ox")]
        require(body["status"] == "valid" and code(body) is None and body["externalConditions"]
                and body["evidence"] == "declarative-derivation" and body["routineOutputColumns"] == columns
                and body["outputColumns"] == body["outputCollations"] == []
                and "outputCatalog" not in body and "catalogUnchanged" not in body, (index, body))


def guard_environments(binary, path, sample, entry, schema):
    # A richer catalog may carry another search path or row definition.
    # Keep the existing uncertainty when this rule cannot certify its input.
    hidden = dict(schema["tables"][0], schema="private", exposeUnqualified=False)
    composite = dict(schema="public", name="pair", exposeUnqualified=True,
                     columns=[dict(name="a", type="int", nullable=True)])
    for context in (dict(tables=[hidden]), dict(schema, extraState={}),
                    dict(schema, plpgsqlCompositeTypes=[composite])):
        path.write_text(json.dumps(context))
        item, = invoke(binary, path, sample["sql"])["statements"]
        answer = pair(binary, path, sample, item)
        require(answer["status"] == "unsupported" and "scopedDestinations" not in answer, answer)
    path.write_text(json.dumps(dict(schema, rawModeVariables=[])))
    item, = invoke(binary, path, sample["sql"])["statements"]
    require(item == entry, ("raw mode changed the statement", sample["sql"]))


def check(args, db, rows, path, schema, empty):
    path.write_text(json.dumps(schema))
    entries = read(args, path, rows, empty)
    core, controls = Counter(), Counter()
    preserved = []
    for i, (row, entry) in enumerate(zip(rows, entries, strict=True), 1):
        tally = core if i <= 40 else controls
        observe(db, row, row["sql"], i, empty, False)
        if entry is None:
            tally["untyped"] += 1
            continue
        observe(db, row, entry["canonical"], i, empty, args.baseline)
        body = pair(args.binary, path, row, entry, baseline=args.baseline)
        if not args.baseline:
            evidence(row, i, body, empty, preserved)
        tally[body["status"]] += 1
    if args.baseline:
        expected = (({"untyped": 5, "unsupported": 34, "invalid": 1},
                     {"untyped": 15, "unsupported": 24, "invalid": 13}),
                    ({"untyped": 5, "unsupported": 31, "invalid": 4},
                     {"untyped": 15, "unsupported": 23, "invalid": 14}))
    else:
        require(digest(preserved) == PRESERVED[empty], ("earlier rejections changed", empty, preserved))
        expected = (({"valid": 40}, {"valid": 28, "invalid": 24}),
                    ({"valid": 32, "invalid": 8}, {"valid": 20, "invalid": 32}))
    require((core, controls) == expected[empty], ("changed counts", empty, core, controls))
    if not empty:
        guard_environments(args.binary, path, rows[23], entries[23], schema)
    print("PostgreSQL 16.15 scoped destinations", "prior" if args.baseline else "current",
          "empty" if empty else "matched", "original", dict(core), "controls", dict(controls))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    rows = list(cases())
    require(len(rows) == len({row["sql"] for row in rows}) == 92 and digest([r["sql"] for r in rows]) ==
            "77299fb31ca0f0795050f3490deed121240be069745394647d4abe545b2fd270", "unreviewed input")
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as db, db.transaction(force_rollback=True):
        path = Path(directory) / "schema.json"
        check(args, db, rows, path, inventory(db), False)
        check(args, db, rows, path, EMPTY, True)


if __name__ == "__main__":
    main()
