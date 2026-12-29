#!/usr/bin/env python3
"""Compare PL/pgSQL composite SELECT INTO with physical rows on PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import native as registration
from check_plpgsql_resolved_locals_cli import sources
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

# None is a physical column that is subsequently dropped.
LAYOUTS = [
    (None, "integer", "integer"), ("integer", "text"), ("boolean", "bigint"),
    ("smallint", None, "boolean"), ("varchar(1)", "char(2)", "integer"),
    ("boolean", "boolean", None, "boolean"), ("smallint",), ("bigint",),
    ("text", None, "varchar", None, "varchar(2)"), ("char(2)", None),
    ("bigint", "smallint", None, "integer", "text"), (None, "varchar(1)", "boolean", "char(3)"),
]
# These literals contain neither commas nor semicolons.
DERIVED = [
    "select 2,3 into t", "select 32768 into t", "select -32768, -1, 4 into t",
    "select 2147483648, -32769 into t", "select 'bad', null into t",
    "select '界 ', 'y', '42' into t", "select true, false into t",
    "select '0x2A', '1_2' into t", "select null, null, null into strict t",
    "select 'not an integer', 2 into strict t where false",
    "select 'bad', 'bad', 1 into t where null",
    "select 1, 0 into t; select 9, 8, 7 into t where false",
    "select 1, 0 into t; select 99999, 2 into t; select 100 into strict t where false",
    "select 1, 0 into t; select 9, 8, 7 into strict t where false",
    "select 1, 0 into t where true; select null into t; select 'x' into t",
    "select '10', 'true', '界界界' into t where true",
    "select '9223372036854775808', 9 into t",
]
SELECT = re.compile(r"\bselect\s+([^;]+?)\s+into\s+(?:strict\s+)?t\b[^;]*;", re.I)
CASES = "59c53f355cf35fa2bc0788ad6b49a9443999298a461c83b5f659348ec1b242d4"
PRESERVED = "747d4256f0dc696f855ed2f88afe9a9632453dc164aac87497be740ccd924027"


def blocks(binary, path, baseline=False):
    pinned = sources()
    sql = [pinned[2686], pinned[2696]] + [
        f"DO $$ DECLARE t test_01; BEGIN {command}; END $$;" for command in DERIVED]
    sql += [f"DO $$ DECLARE t {ref}; BEGIN SELECT 2, 3 INTO t; END $$;"
            for ref in ("test_01%ROWTYPE", "public.test_01%ROWTYPE", "public.test_01")]
    basic = typed(binary, path, sql, {"tables": []})
    # Four inputs also have a separate strict record-into decision on
    # the compact profile. The physical layouts below are independent.
    decided = [] if baseline else [2, 1, None, 1]
    for item, failed in zip(basic, decided):
        body = item["static"]
        state = "42804" if failed else None
        require(body["status"] == ("invalid" if failed else "valid")
                and body["inlineCompilation"]["status"] == "valid"
                and body["inlineType"]["resolvedLocal"] == dict(type="test_01", stage="inline-entry",
                    rule="record-into", sqlstate=state, value=None, failedWrite=failed), body)
    if baseline:
        require(all(i["static"]["status"] == "unsupported" for i in basic), basic)
    else:
        # Without the installed relation or type, declaration lookup
        # precedes the assignment. Preserve the separate layout replay.
        for text, item in zip(sql[4:], basic[4:], strict=True):
            body = item["static"]
            code = "postgresql.42P01" if "%ROWTYPE" in text else "postgresql.42704"
            require(body["status"] == body["inlineCompilation"]["status"] == "invalid"
                    and body["diagnostic"]["code"] == code
                    and body["routineAnalysis"]["rule"] == "local-declaration", (text, body))
    return [(text, item["canonical"]) for text, item in zip(sql, basic, strict=True)]


def install(db, layout, strict, composite=False):
    # Dropping a bounded character field retains its typmod in pg_attribute.
    removed = "integer" if layout == LAYOUTS[0] else "char(3)"
    columns = ", ".join(f"f{i} {typ or removed}" for i, typ in enumerate(layout))
    kind = "TYPE test_01 AS" if composite else "TABLE test_01"
    drop = "TYPE test_01 DROP ATTRIBUTE" if composite else "TABLE test_01 DROP COLUMN"
    db.execute(f"CREATE {kind} ({columns})")
    for i, typ in enumerate(layout):
        if typ is None:
            db.execute(f"ALTER {drop} f{i}")
    mode = "strict_multi_assignment" if strict else "none"
    db.execute(f"SET LOCAL plpgsql.extra_errors = '{mode}'")
    require(db.execute("SHOW plpgsql.extra_errors").fetchone() == (mode,), mode)
    data = db.execute("""SELECT attnum, atttypid, atttypmod, attisdropped FROM pg_attribute
        WHERE attrelid='public.test_01'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
    require([d for _, _, _, d in data] == [t is None for t in layout], data)
    binding = dict(schema="public", name="test_01", attributeOids=[oid for _, oid, _, _ in data],
                   typmods=[m for _, _, m, _ in data], strictMultiAssignment=strict)
    if None in layout:
        binding["dropped"] = [d for _, _, _, d in data]
    return dict(tables=[], plpgsqlLocalBinding=binding), [i for i, _, _, d in data if not d]


def invoke(db, text):
    try:
        with db.transaction():
            db.execute(text)
    except psycopg.Error as exc:
        require(exc.sqlstate in {"P0002", "42804", "22P02", "22003", "22001"}, (text, exc))
        return exc.sqlstate
    return None


def native(db, forms, live, strict, numbering="physical"):
    text, rendered = forms
    state = invoke(db, text)
    require(invoke(db, rendered) == state, forms)
    # Probe after each assignment, including those preceding a later failure.
    rows = []

    def notice(diag):
        if diag.message_primary.startswith("assigned "):
            found, row = json.loads(diag.message_primary.removeprefix("assigned "))
            rows.append(dict(found=found, values=list(row.values())))

    observed, n = SELECT.subn(
        lambda m: m[0] + " RAISE NOTICE 'assigned %', json_build_array(found, row_to_json(t));", text)
    db.add_notice_handler(notice)
    try:
        require(n and invoke(db, observed) == state, forms)
    finally:
        db.remove_notice_handler(notice)
    require(len(rows) < n if state else len(rows) == n, (forms, state, rows))
    slot = None
    if state in ("22P02", "22003", "22001"):
        # Replace successive suffixes with NULL. The first failing prefix
        # locates the physical attribute even when the errors would tie.
        parts = SELECT.findall(text)[len(rows)].split(",")
        for width, attnum in enumerate(live[:len(parts)], 1):
            values = ", ".join(parts[:width] + ["NULL"] * (len(parts) - width))
            first = invoke(db, f"DO $$ DECLARE t test_01; BEGIN SELECT {values} INTO t; END $$;")
            if first == state:
                slot = attnum
                break
            require(first in (None, "42804"), (values, first, state))
        require(slot is not None, forms)
    return dict(type="test_01", numbering=numbering, strictMultiAssignment=strict, liveAttributes=live, assignments=rows,
                failedWrite=len(rows) + 1 if state else None, failedAttribute=slot, sqlstate=state)


def check(args, path, forms, env, expected=None, preserved=False):
    diagnostic = "plpgsql_record_assignment" if "plpgsqlLocalBinding" not in env else (
        "plpgsql_row_type" if "%ROWTYPE" in forms[0] else "plpgsql_local_type")
    pair = typed(args.binary, path, forms, env)
    require(pair[0]["ast"] == pair[1]["ast"], forms)
    for form, item in zip(forms, pair, strict=True):
        doc = item["static"]
        compilation = doc.pop("inlineCompilation")
        require(compilation["status"] == "unsupported" and
                compilation["stage"] == "plpgsql-inline-compilation", compilation)
        for tier in ("contract", "checked"):
            result = assurance(args.binary, form, tier, path)
            if tier == "contract":
                require(encoded(result) == encoded(doc), (form, env, doc, result))
            if preserved:
                require(expected["sqlstate"] is None and "compositeInto" not in result and
                        result["status"] == ("valid" if tier == "contract" else "checked"), result)
                continue
            if args.baseline or expected is None:
                require(result["status"] == "unsupported" and "compositeInto" not in result and
                        result["diagnostic"]["code"] == diagnostic, (form, env, result))
                continue
            require("compositeInto" in result and encoded(result["compositeInto"]) == encoded(expected) and result["externalConditions"],
                    (form, env, expected, result))
            if expected["sqlstate"]:
                require(result["status"] == ("invalid" if tier == "contract" else "rejected") and
                        result["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], result)
            else:
                require(result["status"] == ("valid" if tier == "contract" else "checked"), result)


def guards(args, path, forms, env):
    for patch in [{"schema": "other"}, {"name": "other"}, {"dropped": [False, False, False]},
                  {"dropped": None}, {"attributeOids": [0, 23]}, {"attributeOids": [0, 23, 99999]},
                  {"attributeOids": [0, 23, 1043], "typmods": [-1, -1, 4]},
                  {"typmods": [2147483648, -1, -1]}, {"typmods": [-1, 4, -1]}, {"strictMultiAssignment": 1},
                  {"typmods": [-1, -1]}, {"extra": True}, {"dropped": [True, True, True],
                  "attributeOids": [0, 0, 0]}]:
        bad = deepcopy(env)
        bad["plpgsqlLocalBinding"].update(patch)
        check(args, path, forms, bad)
    missing = deepcopy(env)
    del missing["plpgsqlLocalBinding"]["dropped"]
    check(args, path, forms, missing)
    check(args, path, forms, dict(env, extra=True))


def registry(db, layout, composite, strict, visible):
    fields = db.execute("""SELECT attname, format_type(atttypid, atttypmod)
        FROM pg_attribute WHERE attrelid='public.test_01'::regclass
        AND attnum>0 AND NOT attisdropped ORDER BY attnum""").fetchall()
    cols = [dict(name=f"f{i}", type=typ) for i, typ in enumerate(layout) if typ]
    require([(c["name"], c["type"].replace("varchar", "character varying").replace("char(", "character("))
             for c in cols] == fields, (cols, fields))
    desc = dict(schema="public", name="test_01", columns=cols, exposeUnqualified=visible)
    env = dict(tables=[])
    env["plpgsqlCompositeTypes" if composite else "tables"] = [desc]
    if strict:
        env["plpgsqlStrictMultiAssignment"] = True
    return env, list(range(1, len(cols) + 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    counts = Counter()
    observations = []
    controls = []
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "into.json"
        pairs = blocks(args.binary, path, args.baseline)
        if not args.baseline:
            for source, canonical in pairs[4:]:
                code = "42P01" if "%ROWTYPE" in source else "42704"
                for form in (source, canonical):
                    require(registration(db, form) == code, (form, code))
        for layout in LAYOUTS:
            for strict in (False, True):
                with db.transaction(force_rollback=True):
                    env, live = install(db, layout, strict)
                    if layout == LAYOUTS[0] and not strict:
                        guards(args, path, pairs[0], env)
                    for i, forms in enumerate(pairs):
                        expected = native(db, forms, live, strict)
                        check(args, path, forms, env, expected)
                        counts["upstream" if i < 2 else "derived", expected["sqlstate"] or "00000"] += 1
                        observations.append([forms, env, expected])
        for composite in (False, True):
            for layout in LAYOUTS[:6]:
                for strict in (False, True):
                    with db.transaction(force_rollback=True):
                        install(db, layout, strict, composite)
                        for i in (0, 1, 3, 6, 11, 15, 19, 20, 21):
                            forms = pairs[i]
                            env, live = registry(db, layout, composite, strict, "public." not in forms[0])
                            expected = native(db, forms, live, strict, "live")
                            # Equal integer layouts already use the ordinary descriptor proof.
                            preserved = layout == LAYOUTS[0] and i in (19, 20, 21)
                            check(args, path, forms, env, expected, preserved)
                            if preserved:
                                controls.append([forms, env, expected])
                                continue
                            counts["upstream" if i < 2 else "derived", expected["sqlstate"] or "00000"] += 1
                            observations.append([forms, env, expected])
    require(len(observations) == 732 and len(controls) == 12 and
            len(set(map(encoded, observations + controls))) == 744, "changed case population")
    require(digest(encoded(observations)) == CASES and digest(encoded(controls)) == PRESERVED,
            "changed PostgreSQL definitions, descriptors, writes or outcomes")
    print("Composite SELECT INTO", len(observations), dict(counts))


if __name__ == "__main__":
    main()
