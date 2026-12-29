#!/usr/bin/env python3
"""Check symbolic series CTAS on a fresh PostgreSQL 16.15 database.

No CTAS or generator is executed. Parse and Describe verify each command
and its source SELECT separately. Python range endpoints check the Lean
cardinality and symbolic terms without enumerating rows or drawing values.
"""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
import check_materialization_transitions_cli as transitions
from check_assurance_cli import EXE
from check_initial_catalog_select_cli import direct
from check_initial_expressions_cli import typed
from check_initial_transfer_cli import SYMBOLIC, PROFILE as TRANSFER, REGISTRATION_PROFILE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-initial-series-population-v0.1"
MAX = 2147483647
# Statement, destination, explicit destination columns, bounds and step,
# target terms. Integers denote the repetition count of the current index.
CASES = [
    (SYMBOLIC[0], "q", [], (1, 65536, 1), ["index"]),
    (SYMBOLIC[1], "q", [], (-MAX, MAX, 1), ["index"]),
    (SYMBOLIC[2], "q", [], (1, 1024, 1), [256]),
    (SYMBOLIC[3], "q", [], (1, 3, 1), ["random"]),
    ("CREATE TABLE public.wide AS SELECT g.i AS n FROM pg_catalog.generate_series(2147483647,-2147483647,-2) AS g(i)",
     "wide", [], (MAX, -MAX, -2), ["index"]),
    ("CREATE TABLE test (sample_a,sample_b) AS SELECT random(),pg_catalog.random() FROM generate_series(3,1,-1) gen",
     "test", ["sample_a", "sample_b"], (3, 1, -1), ["random", "random"]),
    ("CREATE TABLE wide(a,b,c) AS SELECT x,repeat(x::text,1000),random() FROM generate_series(1,100000,7) x",
     "wide", ["a", "b", "c"], (1, 100000, 7), ["index", 1000, "random"]),
    ("CREATE TABLE empty AS SELECT random() FROM generate_series(1,-1,2)",
     "empty", [], (1, -1, 2), ["random"]),
    ("CREATE TABLE demo AS SELECT repeat(i::text,257) AS c FROM generate_series(-999,-1000,-1) i",
     "demo", [], (-999, -1000, -1), [257]),
]

# Zero step and duplicate destination names pass Parse. This contract
# requires nonzero step and legal stored columns before emitting any terms.
GUARDS = [
    ("CREATE TABLE inf AS SELECT random() FROM generate_series(1,9,0)", "00000", None),
    ("CREATE TABLE dup AS SELECT random(),random() FROM generate_series(1,2)", "00000", None),
    ("CREATE TABLE absent AS SELECT bad FROM generate_series(1,65537) v", "42703", None),
    ("CREATE TABLE astray AS SELECT z.v FROM generate_series(1,65537) v", "42P01", None),
    ("CREATE TABLE filtered AS SELECT random() FROM generate_series(1,2) i WHERE i>1", "00000", None),
    ("CREATE TABLE temp AS SELECT random() FROM generate_series(1,3) WITH NO DATA", "00000", None),
    ("CREATE TABLE trial AS SELECT repeat(t.x::text,1073741824) AS p FROM generate_series(1,65537) t(x)", "00000", None),
    ("CREATE TABLE prior AS SELECT i FROM generate_series(1,3) i", "00000", TRANSFER),
    ("CREATE TABLE previous AS SELECT i FROM generate_series(1,65535) i", "00000", REGISTRATION_PROFILE),
    ("CREATE TABLE sample AS SELECT pg_catalog.repeat(t.n::text,0) FROM pg_catalog.generate_series(-2147483647,2147483647,2147483647) t(n)",
     "00000", TRANSFER),
]


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()


def stock(conn):
    rows = conn.execute("""
        SELECT p.oid,proname,proargtypes::text,prorettype,proretset,provolatile,proisstrict,prosrc
        FROM pg_catalog.pg_proc p WHERE pronamespace=11 AND
            (proname='generate_series' AND prorettype=23 OR proname IN ('repeat','random','int4out','textin'))
        ORDER BY p.oid
    """).fetchall()
    require(rows == [
        (43, "int4out", "23", 2275, False, "i", True, "int4out"),
        (46, "textin", "2275", 25, False, "i", True, "textin"),
        (1066, "generate_series", "23 23 23", 23, True, "i", True, "generate_series_step_int4"),
        (1067, "generate_series", "23 23", 23, True, "i", True, "generate_series_int4"),
        (1598, "random", "", 701, False, "v", True, "drandom"),
        (1622, "repeat", "25 23", 25, False, "i", True, "repeat"),
    ], rows)
    return rows


def cell(term, n, i, j):
    if term == "index":
        return {"integer": {"value": n}}
    if term == "random":
        return {"draw": {"row": i, "column": j}}
    return {"repeatText": {"unit": str(n), "copies": term}}


def expected(case, raw):
    sql, name, aliases, (lo, hi, step), targets = case
    # Python's exclusive endpoint and unbounded arithmetic also handle the
    # final overflowing int4 step without constructing the population.
    span = range(lo, hi + (1 if step > 0 else -1), step)
    count, columns = len(span), []
    for j, ((label, wire), term) in enumerate(zip(raw, targets, strict=True)):
        typ, display = {"index": ("int4", "integer"), "random": ("float8", "double precision")}.get(term, ("text", "text"))
        require(wire == display, (sql, j, raw, term))
        columns.append(dict(name=aliases[j] if j < len(aliases) else label, sqlType=typ,
                            collation="default" if typ == "text" else None, nullable=True))

    def row(i):
        return [cell(term, span[i], i, j) for j, term in enumerate(targets)] if count else None

    return dict(cardinality=count, series=dict(first=lo, stop=hi, step=step),
                targets=[{"repeatText": {"copies": t}} if isinstance(t, int) else t for t in targets],
                firstRow=row(0), lastRow=row(count - 1),
                destination=dict(name=name, arrayType="_" + name, columns=columns, kind="r",
                                 accessMethod="heap", owner="sqlean_test", schema="public", tablespace=0))


def check(conn, binary, explicit):
    require(conn.info.server_version == 160015, conn.info.server_version)
    facts = stock(conn)
    cache, records, evidence, snapshots = {}, [], [], []
    explicit.write_text('{"tables":[]}')
    for index, (sql, *_) in enumerate(CASES + GUARDS):
        result, canonical = typed(binary, sql)
        obs = []
        for text in (sql, canonical):
            command = observe(conn, text, cache)
            select = text[text.index("SELECT "):].rstrip(";").removesuffix(" WITH DATA").removesuffix(" WITH NO DATA")
            child = observe(conn, select, cache)
            obs.append([command, child])
            reply, replay = typed(binary, text)
            require(reply == result and replay == canonical, (text, reply, result))
            snapshot, normalized = typed(binary, text, explicit)
            if index < 16:
                from check_initial_standalone_destinations_cli import confirm
                snapshot = confirm(snapshot, result)
            if index in (16, 17, 18):
                snapshot = transitions.confirm(snapshot, "00000")
            require(snapshot["status"] == "unsupported" and normalized == canonical and
                    snapshot["staticContract"]["kind"] == "destination-prerequisites" and
                    snapshot["staticContract"]["obligations"] and
                    "symbolicPopulation" not in snapshot, (text, snapshot))
            snapshots.append(snapshot)
            if index < len(CASES):
                require(command == {"status": "described", "parameters": [], "columns": []}
                        and child["status"] == "described" and child["parameters"] == [], (text, command, child))
                plan = expected(CASES[index], child["columns"])
                require(reply["profile"] == PROFILE and reply["status"] == "valid" and
                        reply["evidence"] == "declarative-derivation" and reply["typePrecision"] == "exact" and
                        reply["outputColumns"] == reply["outputCollations"] == [] and reply["externalConditions"]
                        and reply["catalogUnchanged"] is False and "outputMaterializationState" not in reply and
                        reply["symbolicPopulation"] == plan, (text, reply, plan))
                evidence.append(plan)
            else:
                _, state, earlier = GUARDS[index - len(CASES)]
                require(command.get("sqlstate", "00000") == child.get("sqlstate", "00000") == state and
                        command["status"] == child["status"] == ("described" if state == "00000" else "prepare_error"),
                        (text, command, child))
                require(reply["profile"] != PROFILE and "symbolicPopulation" not in reply, (text, reply))
                if earlier is None:
                    from check_initial_destination_analysis_cli import CASES as analyzed
                    code = dict(analyzed)[sql]
                    require(reply["profile"] == "sqlean-pg16-initial-destination-analysis-v0.1" and
                            (reply["status"] == "valid" if code in ("00000", "describe") else
                             reply["status"] == "invalid" and reply["diagnostic"]["code"] == "postgresql." + code),
                            (text, reply))
                else:
                    require(reply["status"] == "valid" and reply["profile"] == earlier, (text, reply))
            require(direct(binary, "contract", text) == reply, (text, reply))
            checked = dict(reply, assurance="executable")
            if result["status"] == "valid":
                checked.update(status="checked", typePrecision="family", evidence="checker-acceptance")
            elif result["status"] == "invalid":
                checked.update(status="rejected")
            require(direct(binary, "checked", text) == checked, (text, checked))
        require(obs[0] == obs[1], (sql, canonical, obs))
        records.append([sql, canonical, obs[0]])
    require(digest(records) == "e2b21adcac215669457cd3218d510b0d11b14e9cde6010087950d40d67bac927", ("PostgreSQL observations changed", digest(records)))
    earlier = [{k: v for k, v in s.items() if k != "staticContract"} for s in snapshots]
    require(digest(earlier) == "758073cec45e36d14fa85a213bf52264f3d8f700522ef136cdeabb3a9514331a",
            ("Supplied schema judgments changed", digest(earlier)))
    require(digest(snapshots) == "82be8d03b23b0550da6e5319dcedd31fb8272aa8f58981e1bef8da2daa4bca58",
            ("Supplied schema behavior changed", digest(snapshots)))
    require(digest(evidence) == "cc8cd4e2cd53135a09a8594a2048dd7b138cebe8c22b07496b8d17033202c863",
            ("Symbolic terms changed", digest(evidence)))
    return dict(symbolic=len(CASES), guards=len(GUARDS), spellings=len(snapshots), facts_sha256=digest(facts),
                native_sha256=digest(records), symbolic_sha256=digest(evidence), explicit_sha256=digest(snapshots))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    binary_sha = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as conn:
        report = check(conn, args.binary, Path(tmp) / "empty.json")
    require(binary_sha == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "Binary changed")
    print(json.dumps(dict(binary_sha256=binary_sha, **report), sort_keys=True))


if __name__ == "__main__":
    main()
