#!/usr/bin/env python3
"""Compare PG16.15 RETURN NEXT effects and RETURN QUERY receiver startup."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_row_entry_cli import sources
from check_plpgsql_row_sequence_cli import SEQ, TARGET, image, reset
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


INPUTS = "50abd77c924ed6208aeef602e9b6609fb45e0a637ecf984066a134d576e1efc9"
RESULTS = "454aef893234874a588264b525f102fd35514ce626cd72b25ec255813a63dacf"
EXPECTED = {("sequence", "00000"): 60, ("sequence", "22004"): 120, ("sequence", "2200H"): 24,
            ("sequence", "42804"): 48, ("sequence", "42809"): 24, ("sequence", "42P01"): 24,
            ("series-map", "00000"): 144, ("series-map", "42725"): 18, ("series-map", "42804"): 240,
            ("series-map", "42883"): 54}
TYPES = {
    16: ("boolean", "n > 0"), 20: ("bigint", "n::bigint * 1000000000"),
    21: ("smallint", "n::smallint"), 23: ("integer", "n * n"),
    25: ("text", "'⛵' || n"), 1043: ("varchar", "n::text::varchar"),
    1007: ("integer[]", "ARRAY[[n,NULL],[-n,0]]"), 1009: ("text[]", "ARRAY[n::text, NULL]"),
}
ARG_TYPES = {16: "boolean", 23: "integer", 25: "text", 1042: "bpchar", 1043: "varchar"}
SEQUENCES = [
    ("integer",), ("integer", "bigint", "boolean"), ("bigint", "integer"),
    ("smallint", "bigint"), ("bigint", "bigint"), ("integer", "integer"),
    ("integer", "text"), ("text", "bigint"), ("integer[]", "bigint"),
    ("integer", "boolean"), ("integer", "smallint"), ("varchar(2)", "bigint"),
]
LIMITS = [None, -9, -8, -1, 0, 4]


def descriptor(db, name, layout):
    """Verify physical order including an old, dropped leading attribute."""
    fields = ", ".join(f"c{i} {t}" for i, t in enumerate(layout))
    db.execute(f"CREATE TYPE {name} AS (old integer, {fields})")
    db.execute(f"ALTER TYPE {name} DROP ATTRIBUTE old")
    actual = db.execute("""SELECT attname, format_type(atttypid,atttypmod)
        FROM pg_attribute WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped
        ORDER BY attnum""", (name,)).fetchall()
    require(actual == [(f"c{i}", t.replace("varchar", "character varying"))
                       for i, t in enumerate(layout)], (layout, actual))
    return dict(name=name, schema="public", exposeUnqualified=True,
                columns=[dict(name=f"c{i}", type=t) for i, t in enumerate(layout)])


def environment(desc, values, src):
    return dict(tables=[], plpgsqlCompositeTypes=[desc], routineInvocationArguments=values,
                routineInvocationNulls=[x is None for x in values], plpgsqlRowSource=src)


def invoke(db, sql, args):
    try:
        with db.transaction():
            rows = [list(row) for row in db.execute(sql, args, prepare=False).fetchall()]
    except psycopg.Error as err:
        require(err.sqlstate in {"42804", "2200H", "22004", "42P01", "42809", "42883", "42725"},
                (sql, args, err))
        return dict(sqlstate=err.sqlstate)
    return dict(sqlstate="00000", rows=rows)


def sequence_call(db, form, values, data):
    with db.transaction(force_rollback=True):
        db.execute(form)
        params = data.get("params")
        if params:
            reset(db, params)
        result = invoke(db, "SELECT * FROM rngfunc_mat(%s::integer,%s::integer)", values)
        if params:
            after = image(db)
            reset(db, params)
            consumed = []
            if result["sqlstate"] == "42804":
                consumed.append(db.execute("SELECT nextval('rngfunc_rescan_seq2')").fetchone()[0])
            require(after == image(db), (params, values, result, after))
            result["sequenceEffect"] = dict(nextval=consumed, last=after["last"], called=after["called"])
        return result


def sequences(db, forms):
    for layout in SEQUENCES:
        with db.transaction(force_rollback=True):
            desc = descriptor(db, TARGET, layout)
            for kind in ("absent", "table", "fresh", "called", "exhausted"):
                with db.transaction(force_rollback=True):
                    src = dict(sequence=SEQ)
                    if kind in ("absent", "table"):
                        if kind == "table":
                            db.execute(f"CREATE TABLE {SEQ}(v integer)")
                        src["lookup"] = kind
                    else:
                        db.execute(f"CREATE SEQUENCE {SEQ} AS smallint INCREMENT 2 MINVALUE -4 MAXVALUE 10 START -2")
                        reset(db, dict(last=10 if kind == "exhausted" else -2, called=kind != "fresh"))
                        src["params"] = image(db)
                    for values in [[-2, 2], [5, 4], [None, 3], [3, None], [2**31 - 1, 2**31 - 1]]:
                        results = [sequence_call(db, form, values, src) for form in forms]
                        require(results[0] == results[1], (layout, kind, values, results))
                        yield "sequence", forms, environment(desc, values, src), results[0]


def install(db, candidates):
    db.execute("CREATE SEQUENCE call_count")
    db.execute("CREATE TABLE map_calls(k text, v jsonb)")
    for arg, result in candidates:
        typ, expr = TYPES[result]
        db.execute(f"""CREATE FUNCTION fipshash({ARG_TYPES[arg]}) RETURNS {typ}
            VOLATILE LANGUAGE plpgsql AS $body$
            DECLARE n integer := $1::text::integer; x {typ};
            BEGIN
              PERFORM nextval('call_count');
              IF n <> -4 THEN x := {expr}; END IF;
              INSERT INTO map_calls VALUES ($1::text, to_jsonb(x));
              RETURN x;
            END $body$""")
    rows = db.execute("""SELECT proargtypes[0], prorettype FROM pg_proc
        WHERE proname='fipshash' AND pg_function_is_visible(oid) ORDER BY oid""").fetchall()
    require(rows == candidates, (rows, candidates))
    return [dict(argumentOid=a, resultOid=b) for a, b in rows]


def mapping_call(db, form, limit):
    with db.transaction(force_rollback=True):
        db.execute(form)
        db.execute("SELECT setval('call_count',1,false)")
        result = invoke(db, "SELECT * FROM ret_query2(%s::integer)", (limit,))
        calls = [list(r) for r in db.execute("SELECT k,v FROM map_calls ORDER BY ctid")]
        n, called = db.execute("SELECT last_value, is_called FROM call_count").fetchone()
        # Sequence effects survive a rolled-back command. A descriptor failure
        # must not hide even one invocation of the volatile map function.
        require(len(calls) == (n if called else 0), (limit, n, calls, result))
        return result, calls


def mappings():
    for oid, (typ, _) in TYPES.items():
        actual = (typ, "integer", "boolean")
        exact = [(23, 25), (1043, 20), (25, oid), (1042, 16)]
        for sig in [exact, [(1043, oid)], [(23, 16), (1042, oid)]]:
            yield sig, actual
        for layout in [(typ, "bigint", "boolean"), (typ, "integer"), (typ, "integer", "text"),
                       (typ, "integer", "boolean", "integer"), ("varchar(3)", "integer", "boolean")]:
            yield exact, layout
    for candidates in [[], [(23, 23)], [(23, 23), (16, 20)], [(1042, 20), (1043, 16)]]:
        for layout in [("text", "integer", "boolean"), ("bigint", "integer", "boolean"), ("integer",)]:
            yield candidates, layout


def mapped(db, forms):
    for signatures, layout in mappings():
        with db.transaction(force_rollback=True):
            desc = descriptor(db, "record_type", layout)
            inventory = install(db, signatures)
            for limit in LIMITS:
                records = [mapping_call(db, form, limit) for form in forms]
                require(encoded(records[0]) == encoded(records[1]), (signatures, layout, limit, records))
                native, calls = records[0]
                data = dict(function="fipshash", candidates=inventory, calls=calls)
                yield "series-map", forms, environment(desc, [limit], data), native


def check(args, path, forms, env, expected=None):
    left, right = typed(args.binary, path, forms, env)
    require(left["ast"] == right["ast"] and left["static"] == right["static"], (forms, env, left, right))
    doc = left["static"]
    body = doc["bodyAssurance"]
    require(doc["status"] == "unsupported" and body["stage"] == "plpgsql-body", (env, doc))
    for form in forms:
        for tier in ("contract", "checked"):
            observation = assurance(args.binary, form, tier, path)
            creation = observation.pop("creationAssurance")
            if tier == "contract":
                require(encoded(doc) == encoded(dict(creation, bodyAssurance=observation)), (env, doc, observation))
            if args.baseline or expected is None:
                require(observation["status"] == "unsupported" and "rowInvocation" not in observation and
                        observation["diagnostic"]["code"] == "plpgsql_row_input", (env, observation))
                continue
            require(observation["externalConditions"] and
                    encoded(observation["rowInvocation"]) == encoded(expected), (env, observation, expected))
            if expected["sqlstate"] == "00000":
                require(observation["status"] == ("valid" if tier == "contract" else "checked"), observation)
            else:
                require(observation["status"] == ("invalid" if tier == "contract" else "rejected") and
                        observation["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], observation)


def guards(args, path, pair, env):
    for key, val in [
        ("function", "other"), ("candidates", [dict(argumentOid=25, resultOid=9999)]),
        ("candidates", [dict(argumentOid=9999, resultOid=25)]),
        ("candidates", [dict(argumentOid=25, resultOid=25, extra=1)]),
        ("candidates", [dict(argumentOid=25, resultOid=25)] * 2), ("candidates", []),
        ("calls", []), ("calls", [["-8", True]]), ("calls", [["08", "missing"]]),
        ("calls", [["-8", "ok"], ["-8", "again"]]), ("other", 1),
    ]:
        edited = deepcopy(env)
        edited["plpgsqlRowSource"][key] = val
        check(args, path, pair, edited)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    programs = sources(args.binary)
    seq = programs[("rangefuncs.sql", 237)]
    mapper = programs[("plpgsql.sql", 2876)]
    counts, pairs, outcomes = Counter(), [], []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "rows.json"
        for cases in (sequences(db, seq), mapped(db, mapper)):
            for operation, forms, env, native in cases:
                desc, = env["plpgsqlCompositeTypes"]
                expected = dict(type=desc["name"], columns=[x["name"] for x in desc["columns"]],
                                operation=operation, **native)
                if desc["columns"][0]["type"] == "text" and env["routineInvocationArguments"] == [-8] and \
                        env["plpgsqlRowSource"].get("candidates") == [dict(argumentOid=1043, resultOid=25)]:
                    guards(args, path, forms, env)
                check(args, path, forms, env, expected)
                counts[operation, native["sqlstate"]] += 1
                pairs.append((forms[1], env))
                outcomes.append(native)
    print("PL/pgSQL stream transfers", len(pairs), dict(sorted(counts.items())), digest(encoded(pairs)),
          digest(encoded(outcomes)))
    require(len(set(map(encoded, pairs))) == len(pairs) and digest(encoded(pairs)) == INPUTS, "changed input")
    require(counts == EXPECTED and digest(encoded(outcomes)) == RESULTS, "changed outcomes")


if __name__ == "__main__":
    main()
