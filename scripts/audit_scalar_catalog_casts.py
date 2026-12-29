#!/usr/bin/env python3
"""Inventory single-position implicit casts in the generated PostgreSQL 16.15 scalar catalog.

Change one argument at a time, or replace subsets of arguments with untyped
NULL. A competing declaration may win or make the call ambiguous. Ask the
server to analyze the view, never to read it.
"""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_exact_builtins_cli as exact
import generate_postgresql_scalar_catalog as catalog
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

SOURCES = "74e9902b54bdcef2392a9edc5e213a00bb2b0d40b1b3cf359fd4021bae0ce28d"
SYNTAX = "b69574b1d60be6b80256b9611a47b5f6bac0fa29176b2336eba93089c7f69e34"
NATIVE = "9eaa83ce41129afeca70e53da5c90515711309c7817e14359d2b67ad44f9c131"
NULL_SOURCES = "9a8fde002881b4fbb35084a0b63534c8beaefc253884540c2dbc04c44afc3b14"
NULL_SYNTAX = "e3359f2c85534a223b4e5401b859b0e42f90313b49e4275a398b7ff4883528d2"
NULL_NATIVE = "057d4807d3595d1625422f321ccda8bc57749bc02cf84ed281ca4a37d2614ef9"


def inputs(db):
    facts = catalog.selected()
    require(db.info.server_version == 160015 and catalog.GENERATED.read_text() == catalog.render(facts),
            "wrong source or server")
    edges = db.execute("""
        SELECT a.typname,b.typname,c.castmethod FROM pg_cast c JOIN pg_type a ON a.oid=c.castsource
        JOIN pg_type b ON b.oid=c.casttarget WHERE c.castcontext='i' AND c.castsource<>c.casttarget
        AND a.typname=ANY(%s) AND b.typname=ANY(%s) ORDER BY a.typname,b.typname""",
                       (sorted(catalog.LEAN_TYPE), sorted(catalog.LEAN_TYPE))).fetchall()
    vectors = {}
    for fact in facts:
        for i, target in enumerate(fact.inputs):
            for source, dest, _ in edges:
                if target == dest:
                    args = (*fact.inputs[:i], source, *fact.inputs[i + 1:])
                    vectors.setdefault((fact.name, args), []).append((fact.oid, i))
    cases = []
    for (name, args), origins in sorted(vectors.items()):
        for marked in (False, True):
            operands = [f"CAST(NULL AS {exact.SQL_TYPES.get(t, t.upper())})" for t in args]
            if marked:
                operands[-1] = "VARIADIC " + operands[-1]
            sql = f"SELECT pg_catalog.{name}({', '.join(operands)}) AS v"
            cases.append((name, args, origins, marked, sql))
    return edges, cases


def null_inputs():
    # An empty field marks an untyped operand. Several declarations may
    # give the same query after type erasure. Count each spelling once.
    vectors = {(f.name, tuple(t if k else "" for t, k in zip(f.inputs, known, strict=True)))
               for f in catalog.selected() for known in product((True, False), repeat=len(f.inputs))
               if not all(known)}
    for name, args in sorted(vectors):
        for marked in (False, True):
            operands = [f"CAST(NULL AS {exact.SQL_TYPES.get(t, t.upper())})" if t else "NULL" for t in args]
            if marked:
                operands[-1] = "VARIADIC " + operands[-1]
            yield name, args, marked, f"SELECT pg_catalog.{name}({', '.join(operands)}) AS v"


def observe(db, sql):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute("CREATE TEMP VIEW scalar_cast_inventory AS " + sql)
        except psycopg.Error as exc:
            require(exc.sqlstate in {"42725", "42883"}, (sql, exc.sqlstate))
            return exc.sqlstate, None, None, None, None
        result, = db.execute("""
            SELECT substring(r.ev_action::text FROM ':funcid ([0-9]+)')::integer,
                   t.typname,a.atttypmod,c.collname FROM pg_rewrite r
            JOIN pg_attribute a ON a.attrelid=r.ev_class JOIN pg_type t ON t.oid=a.atttypid
            LEFT JOIN pg_collation c ON c.oid=a.attcollation
            WHERE r.ev_class='pg_temp.scalar_cast_inventory'::regclass AND r.rulename='_RETURN'
              AND a.attnum>0 AND NOT a.attisdropped AND a.attname='v'""").fetchall()
        require(result[0] and result[2] == -1, (sql, result))
        return ("00000", *result)


def classify(report, observation):
    status = report["status"]
    code = report.get("diagnostic", {}).get("code")
    state, _, typ, _, coll = observation
    if status == "unsupported":
        return "deferred", code
    if state != "00000":
        if status != "invalid":
            return "disagreement", "accepted"
        return ("matched", "invalid") if code == "postgresql." + state else ("diagnostic", code)
    if status != "valid":
        return "disagreement", code
    columns = report.get("outputColumns", [])
    if len(columns) != 1 or columns[0]["name"] != "v" or columns[0]["type"] != exact.LABELS.get(typ, typ):
        return "disagreement", "descriptor"
    if report.get("outputCollations") != [coll]:
        return "disagreement", "collation"
    return "matched", "valid"


def audit(binary, bins, path, index=None, nulls=False):
    h = digest(binary)
    with local_cluster(bins) as db:
        edges, cases = inputs(db)
        size, expected, trees, native = 6122, SOURCES, SYNTAX, NATIVE
        if nulls:
            edges, cases = [], list(null_inputs())
            size, expected, trees, native = 6878, NULL_SOURCES, NULL_SYNTAX, NULL_NATIVE
        texts = [sql for *_, sql in cases]
        require(len(set(texts)) == len(texts) == size and fingerprint(cases) == expected,
                "different catalog cast population")
        initial = typed(binary, path, texts, None)
        syntax = [(r["ast"], r["canonical"]) for r in initial]
        require(fingerprint(syntax) == trees, "different AST or rendering")
        observations = []
        for sql, (_, rendered) in zip(texts, syntax, strict=True):
            obs = observe(db, sql)
            require(obs == observe(db, rendered), ("native spelling drift", sql))
            observations.append(obs)
        require(fingerprint(observations) == native, "changed PostgreSQL observations")
    profiles = {}
    statuses = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = initial if schema is None else typed(binary, path, texts, schema)
        printed = typed(binary, path, [r["canonical"] for r in rows], schema)
        counts, groups, pending = Counter(), Counter(), []
        statuses[mode] = []
        for item, obs, a, b, target in zip(cases, observations, rows, printed, syntax, strict=True):
            name, *_, marked, sql = item
            require((a["ast"], a["canonical"]) == (b["ast"], b["canonical"]) == target,
                    ("tree or rendering drift", sql))
            outcome = classify(a["static"], obs)
            require(outcome == classify(b["static"], obs), ("static spelling drift", sql))
            counts[outcome[0]] += 1
            statuses[mode].append("/".join(outcome))
            groups[("marked" if marked else "ordinary") + "/" + "/".join(outcome)] += 1
            if outcome[0] == "deferred":
                pending.append((name, sql))
        profiles[mode] = dict(counts=counts, detail=groups, deferredNames=len({n for n, _ in pending}),
                              deferredSha256=fingerprint([sql for _, sql in pending]),
                              sourceSha256=fingerprint([r["static"] for r in rows]),
                              canonicalSha256=fingerprint([r["static"] for r in printed]))
    lines = ["sql\tstate\tfunctionOid\tresult\ttypmod\tcollation\tfresh\texplicit"]
    for sql, obs, a, b in zip(texts, observations, statuses["fresh"], statuses["explicit"], strict=True):
        lines.append("\t".join("" if x is None else str(x) for x in (sql, *obs, a, b)))
    if index:
        index.write_text("\n".join(lines) + "\n")
    require(h == digest(binary), "parser changed")
    return dict(binarySha256=h, serverVersion=160015, postgresSha256=digest(bins / "postgres"),
                driverSha256=digest(Path(__file__)), catalogSha256=digest(catalog.GENERATED),
                programs=len(cases), names=len({n for n, *_ in cases}), casts=edges, casesSha256=fingerprint(cases),
                syntaxSha256=fingerprint(syntax), nativeSha256=fingerprint(observations),
                native=Counter(o[0] for o in observations), indexLinesSha256=fingerprint(lines), profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--index", type=Path)
    parser.add_argument("--nulls", action="store_true", help="erase every nonempty subset of declared input types")
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = audit(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json",
                       opts.index, opts.nulls)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for mode, data in report["profiles"].items():
        print(report["programs"], mode, data["counts"], data["detail"])
