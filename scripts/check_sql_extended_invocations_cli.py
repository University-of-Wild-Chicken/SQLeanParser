#!/usr/bin/env python3
"""Compare extra concrete SQL body invocations outside the finite family certificates."""
import argparse
from sql_family_context import invocation
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_polymorphic_source_calls import COMMIT, SOURCES, digest, encoded
from check_postgresql_cli import connection, sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, observe, supplied


# Reviewed occurrence numbers in the 90-definition SQL corpus. Both
# least_accum occurrences count. None of these vectors are family members.
# Name, text, rendering and target call are bound together before native use.
REGRESS = "src/test/regress/sql/"
SPANS = {
    1: ("contrib/postgres_fdw/sql/postgres_fdw.sql", 926, 50240, 50403),
    8: (REGRESS + "create_aggregate.sql", 100, 2728, 2891),
    9: (REGRESS + "create_aggregate.sql", 108, 2993, 3173),
    14: (REGRESS + "create_procedure.sql", 152, 2588, 2689),
    27: (REGRESS + "polymorphism.sql", 6, 152, 244),
    28: (REGRESS + "polymorphism.sql", 15, 385, 489),
    48: (REGRESS + "polymorphism.sql", 237, 7107, 7222),
    53: (REGRESS + "polymorphism.sql", 661, 22794, 22951),
    84: (REGRESS + "window.sql", 1551, 56008, 56164),
    85: (REGRESS + "window.sql", 1555, 56166, 56323),
    86: (REGRESS + "window.sql", 1559, 56325, 56470),
    87: (REGRESS + "window.sql", 1583, 56913, 57059),
    88: (REGRESS + "window.sql", 1587, 57061, 57208),
    89: (REGRESS + "window.sql", 1591, 57210, 57359),
}
REVIEWED = "c4da140083955d651bafc84c672fdabc55a4e2252c27421611e2f0fc1e87804c"
OBSERVATIONS = "bfed2f0474f513a45696c23ce13d5b5ee024022d4bbec477d44e76e50947b635"
EXPECTED = {"00000": 18, "42883": 24, "42P13": 5, "42725": 1}
TYPES = ["uuid", "time", "interval", "jsonb", "varchar", "timestamp with time zone"]
VALUES = {
    "uuid": "'12345678-1234-1234-1234-123456789abc'",
    "time": "'12:34:56'", "interval": "'3 days'", "jsonb": "'42'", "varchar": "'vx'",
    "timestamp with time zone": "'2020-01-02 12:34:56+00'", "text": "'abc'",
}


def vectors():
    for index in [1, 8, 9]:
        for t in TYPES:
            yield index, [t, t + "[]"]
    for t in ["uuid", "jsonb"]:
        yield 53, [t + "[]"]
    for t in TYPES:
        if t != "varchar":
            yield 14, [t, t]
        yield 27, [t]
        yield 28, [t]
        if t != "interval":
            yield 48, [t, t, t]
    for index in range(84, 90):
        yield index, ["text", "varchar"]


def command(proc, types):
    def literal(t):
        if t.endswith("[]"):
            v = literal(t[:-2])
            return f"ARRAY[{v},{v}]::{t}"
        return f"({VALUES[t]})::{t}"

    target = ".".join(sql_identifier(proc[k]) for k in ("schema", "name"))
    args = list(map(literal, types))
    layout = proc.get("parameterLayout", {})
    require(len(proc["args"]) == len(args) and proc["kind"] in ("p", "f"), proc)
    if layout.get("variadic"):
        require(layout["modes"][-1] == "v" and types[-1].endswith("[]"), proc)
        args[-1] = "VARIADIC " + args[-1]
    if proc["kind"] == "p":
        require(layout["modes"] == ["b", "b"], proc)
        return f"CALL {target}({', '.join(args)})"
    return f"SELECT * FROM {target}({', '.join(args)})"


def registration(binary, source):
    item, = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=source.encode(),
                                               timeout=30))["statements"]
    status = item["static"]
    body = invocation(status["bodyAssurance"])
    require(status["status"] == "valid" and status["stage"] == "sql-creation"
            and body["status"] == "unsupported" and body["stage"] == "sql-body"
            and body["diagnostic"]["code"] == "routine_polymorphic_invocation", (source, status))
    return item["canonical"], status["outputRoutine"], body["polymorphicFamily"]


def reviewed(binary):
    definitions = {}
    for index, (file, line, start, end) in SPANS.items():
        text = (SOURCES / file).read_text()
        require(0 <= start < end <= len(text) and text.count("\n", 0, start) + 1 == line, (file, line))
        source = text[start:end]
        printed, proc, family = registration(binary, source)
        # The stored SQL text follows each spelling. All remaining pg_proc
        # fields, and the unsupplied invocation certificate, must agree.
        again, rendered_proc, rendered_family = registration(binary, printed)
        require(again == printed and family == rendered_family
                and rendered_proc == dict(proc, source=rendered_proc["source"]), (file, line, "registration"))
        definitions[index] = (source, printed, proc, family)
    pairs = []
    for index, types in vectors():
        source, printed, proc, family = definitions[index]
        require(all(v["types"] != types for v in family["broadVectors"] + family["vectors"]), (index, types, "overlap"))
        pairs.append([index, types, source, printed, command(proc, types)])
    require(len(pairs) == 48 and digest(encoded(pairs)) == REVIEWED,
            "changed SQL sources, renderings, argument vectors or native calls")
    return pairs


def check_catalog(conn):
    require(conn.info.server_version == 160015 and conn.execute("""
        SELECT current_user='sqlean_test' AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
          AND NOT EXISTS(TABLE pg_event_trigger) AND current_setting('check_function_bodies')='on'
          AND current_schemas(true)='{pg_catalog,public}'::name[]
        """).fetchone() == (True,), "expected isolated initial PostgreSQL 16.15 catalog")
    require(conn.execute("SELECT oid,proargtypes::text,prorettype FROM pg_proc WHERE proname='quote_nullable' "
                         "ORDER BY 1").fetchall() == [(1289, "25", 25), (1290, "2283", 25)], "quote_nullable")
    require(conn.execute("SELECT castsource,casttarget,castcontext,castmethod FROM pg_cast WHERE "
                         "(castsource,casttarget) IN ((1043,25),(25,1043)) ORDER BY 1").fetchall() ==
            [(25, 1043, "i", "b"), (1043, 25, "i", "b")], "text and varchar")
    # TIME can implicitly serve as an interval, but Boolean/integer
    # conversion is explicit. A scalar result cannot become a singleton
    # of its array type through an assignment cast.
    require(conn.execute("""
        SELECT castsource,casttarget,castcontext,castmethod FROM pg_cast
        WHERE (castsource,casttarget) IN
              ((1083,1186),(16,23),(16,20),(16,1700),(23,16),(23,1083),(23,1186),(23,2950),(23,1184),(23,3802))
           OR (castsource IN (16,23,20,1700,25,1082,114)
               AND casttarget=(SELECT typarray FROM pg_type WHERE oid=castsource))
        ORDER BY 1,2
        """).fetchall() == [(16, 23, "e", "f"), (23, 16, "e", "f"), (1083, 1186, "i", "f")],
            "time and scalar assignment casts")
    require(conn.execute("SELECT oid,oprleft,oprright,oprresult FROM pg_operator WHERE oprname='+' "
                         "AND (oprleft,oprright) IN ((1083,1186),(1186,1083),(1083,1083)) ORDER BY 1").fetchall() ==
            [(1800, 1083, 1186, 1083), (1849, 1186, 1083, 1083)], "time + time")
    require(conn.execute("SELECT oid,proargtypes[0],prorettype FROM pg_proc WHERE proname='min' "
                         "AND proargtypes[0] IN (1083,1184,1186,25,1043,2950,3802) ORDER BY 1").fetchall() ==
            [(2139, 1083, 1083), (2143, 1184, 1184), (2144, 1186, 1186), (2145, 25, 25)], "min signatures")


def replay(conn, pairs):
    check_catalog(conn)
    results = []
    for index, types, source, rendered, call in pairs:
        a, b = [observe(conn, text, call) for text in (source, rendered)]
        require(a == b, (index, types, a, b))
        results.append(a)
    require(Counter(r["sqlstate"] for r in results) == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            "changed PostgreSQL invocation states, descriptors or returned rows")
    return results


# Authored controls for scalar assignment. The opposite order of two
# commands matters. Explicit casts and ARRAY construction are positive cases.
ASSIGNMENT_INPUT = "dfd66d65f687c9c500603631bee347d4107858badf827ee87cb8a010b573f940"
ASSIGNMENT_ROWS = "574081efc4feda686ad49eb9a66f699b1a85e26c87e9e057f79aa70d321d86a6"
ASSIGNMENT_ARGS = {"integer": "3", "bigint": "4", "numeric": "3.25", "text": "'abc'",
                   "json": "'42'", "date": "'2020-01-12'", "boolean": "TRUE"}


def scalar_cases():
    for actual in ASSIGNMENT_ARGS:
        yield "anyarray", "SELECT x", actual, "42P13"
    for actual in ["integer", "bigint", "numeric"]:
        yield "anyelement", "SELECT TRUE", actual, "42P13"
        yield "anyelement", "SELECT x; SELECT TRUE", actual, "42P13"
    yield "anyelement", "SELECT TRUE", "boolean", "00000"
    yield "anyelement", "SELECT TRUE; SELECT x", "integer", "00000"
    yield "anyelement", "SELECT TRUE::integer", "integer", "00000"
    yield "anyarray", "SELECT ARRAY[x]", "boolean", "00000"


def scalar_controls(binary, schema):
    pairs, checked = [], {}
    schema.write_text('{"tables":[]}')
    for result, body, actual, expected in scalar_cases():
        source = f"CREATE FUNCTION sqlean_shape(x anyelement) RETURNS {result} LANGUAGE SQL AS $${body}$$;"
        if source not in checked:
            item, = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=source.encode(),
                                                       timeout=30))["statements"]
            printed = item["canonical"]
            for text in (source, printed):
                for tier in ("contract", "checked"):
                    implicit = invocation(assurance(binary, text, tier))
                    explicit = assurance(binary, text, tier, schema)
                    if result == "anyarray" and body == "SELECT ARRAY[x]":
                        from check_sql_polymorphic_containers_cli import check_containers
                        explicit = check_containers(explicit, tier, ["array:1"], strict=False)
                    for outcome in (implicit, explicit):
                        require(outcome["status"] == "unsupported" and
                                outcome["diagnostic"]["code"] == "routine_polymorphic_invocation", (text, outcome))
                    require(implicit["stage"] == "sql-body" and implicit["creationAssurance"]["status"] ==
                            ("valid" if tier == "contract" else "checked"), (text, implicit))
                    require("creationAssurance" not in explicit and "polymorphicFamily" not in explicit,
                            (text, explicit))
            checked[source] = printed
        sql = f"SELECT * FROM public.sqlean_shape(({ASSIGNMENT_ARGS[actual]})::{actual})"
        pairs.append((actual, source, checked[source], sql, expected))
    require(len(pairs) == 17 and digest(encoded(pairs)) == ASSIGNMENT_INPUT, "changed scalar control")
    return pairs


def scalar_replay(conn, pairs):
    results = []
    for actual, source, printed, sql, expected in pairs:
        a, b = [observe(conn, text, sql) for text in (source, printed)]
        require(a == b and a["sqlstate"] == expected, (actual, source, a, b))
        results.append(a)
    require(digest(encoded(results)) == ASSIGNMENT_ROWS, "changed scalar assignment observations")
    return results


def compare(binary, schema, source, printed, types, native):
    typed = supplied(binary, (source, printed), {"types": types, "expectedRecord": None}, schema)
    state = native["sqlstate"]
    expected = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
    require((typed["status"], typed["code"]) == expected, (source, types, native, typed))
    return typed


def validate_report(report, parser_sha, postgres_sha):
    """Check both ordered populations and the typed counterexamples against native observations."""
    rows, controls = report["invocations"], report["assignmentControls"]
    require(report["parserSha256"] == parser_sha and report["postgresSha256"] == postgres_sha
            and report["postgresCommit"] == COMMIT and report["serverVersion"] == 160015
            and report["reviewedSha256"] == REVIEWED and report["nativeSha256"] == OBSERVATIONS,
            "mixed extended SQL invocation reports")
    require(len(rows) == 48 and len(controls) == 17 and
            Counter(r["native"]["sqlstate"] for r in rows) == report["counts"] == EXPECTED,
            "changed extended SQL invocation population")
    require(digest(encoded([r["native"] for r in rows])) == OBSERVATIONS and
            digest(encoded([r["native"] for r in controls])) == ASSIGNMENT_ROWS,
            "changed native SQL invocation results")
    for row in rows + controls:
        state = row["native"]["sqlstate"]
        expected = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
        require((row["typed"]["status"], row["typed"]["code"]) == expected,
                ("unmatched SQL invocation", row))
    require(digest(encoded([rows, controls])) == "41b490b99aed545811715de8f6ce7845b52e182613cb2dc4c128319565f56b64",
            "changed SQL arguments, order, declarations, calls or typed results")
    return {"occurrences": len(SPANS), "counts": EXPECTED,
            "assignmentControls": Counter(r["native"]["sqlstate"] for r in controls)}


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = reviewed(args.binary)
    with TemporaryDirectory() as tmp:
        controls = scalar_controls(args.binary, Path(tmp) / "empty.json")
    with connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        native = replay(conn, pairs)
        assignments = scalar_replay(conn, controls)
    observations, authored = [], []
    with TemporaryDirectory() as tmp:
        for (index, types, source, printed, call), result in zip(pairs, native, strict=True):
            typed = compare(args.binary, Path(tmp) / "context.json", source, printed, types, result)
            file, line, _, _ = SPANS[index]
            observations.append({"source": file, "line": line, "types": types, "call": call,
                                 "sqlSha256": digest(source.encode()), "canonicalSha256": digest(printed.encode()),
                                 "typed": typed, "native": result})
        for (actual, source, printed, call, _), result in zip(controls, assignments, strict=True):
            typed = compare(args.binary, Path(tmp) / "context.json", source, printed, [actual], result)
            authored.append({"source": source, "canonical": printed, "types": [actual],
                             "call": call, "typed": typed, "native": result})
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed binary during SQL replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"parserSha256": hashes[0], "postgresSha256": hashes[1], "postgresCommit": COMMIT,
                  "serverVersion": 160015, "counts": EXPECTED, "reviewedSha256": REVIEWED,
                  "nativeSha256": OBSERVATIONS, "invocations": observations, "assignmentControls": authored}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(authored)} paired scalar assignment controls")
    print(f"Passed {len(observations)} paired extra SQL body invocations against PostgreSQL 16.15 {EXPECTED}")


if __name__ == "__main__":
    main()
