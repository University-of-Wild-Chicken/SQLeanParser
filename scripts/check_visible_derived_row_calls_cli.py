#!/usr/bin/env python3
"""Resolve derived VALUES rows as nominal arguments on PostgreSQL 16.15.

Check the chosen function and the positional row conversion in pg_rewrite.
Only the pinned, side-effect-free score calls reach PL/pgSQL first use.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_visible_row_notation import observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_bodies_cli import body_contract
from check_visible_nominal_fields_cli import COLUMNS, TABLES, sources
from check_visible_row_bodies_cli import observe_program, verify as verify_body, wrappers
from check_visible_row_calls_cli import PATHS, ROW, catalog, definitions
from check_visible_row_fields_cli import verify as verify_query
from check_visible_variadic_cli import TYPES

PRIOR = "90b21773db1e626f067585e4ab4a9a8f1ac37894a683076392a5e8fe20f5f199"
SOURCES = "13430b50c17af536871e81ba8399ec27e1b532d66754f206adf459e063c087a2"
SYNTAX = {
    "query": "c94fea42c3d3ea363ae5783006047f43fa672b21c7b41e31df4f8667dd218611",
    "body": "3dc31161b88c11e367f83912285724c8b005ca3452462dda147235211adfe7ca",
}
BEFORE = {
    "query": "8a6925a2975d9af719c87168f3ffd3e9594a3191c9b544bc851d34682b9e667b",
    "body": "36ab27131ccbf237ae15a00c2ef7b9d9ddcf59fd9717a4d4a355a43827bbda6b",
}
NATIVE = "1978aa88ee1831f089b38937c5be7a6d5a40bd2cbb2b71c0d766d6f5a5e3d40c"

SHAPES = {
    "ok": "(1,true,'a','b')",
    "short": "(1)",
    "long": "(1,true,'a','b',2)",
    "integerFlag": "(1,2,'a','b')",
    "integerText": "(1,true,2,'b')",
    "nullInteger": "(NULL,true,'a','b')",
    "nullText": "(1,true,NULL,NULL),(2,false,NULL,NULL)",
}
FORMS = ["score(v)", "public.score(v)", "score(v.*)", "public.score(v.*)", "v.score"]


def inputs():
    ddl = list(definitions())
    tables = [dict(name=n, schema="public", exposeUnqualified=True,
                   columns=[dict(name=c, type=t, nullable=True) for c, t in COLUMNS]) for n in TABLES]
    queries = [(f, s) for f in FORMS for s in SHAPES]
    queries.extend((expr, shape) for expr in (
        "hidden.score(v)", "adjusted(v)", "alt.pack(v.*)", "pack(v)", "price(v.*)", "weight(v)", "v.weight",
        "split(v)", "public.split(v)", "v.split", "public.log_row(v)", "frame(v)", "public.score(v.*)::text",
    ) for shape in ("ok", "short"))
    items = []
    for expr, shape in queries:
        sql = f"SELECT {expr} FROM (VALUES {SHAPES[shape]}) AS v(i)"
        items.append(("query", expr, shape, sql))
        if expr == "public.score(v.*)::text":
            items.extend((kind, expr, shape, body) for kind, body in wrappers(sql, True))
    return ddl, tables, items


def replay(binary, snapshot, schema, group, items):
    rows = typed(binary, snapshot, [sql for _, _, _, sql in items], schema)
    # Guard the canonical SQL as well as the original fixtures before
    # either reaches the disposable cluster, especially DO and first use.
    require(fingerprint([(a["ast"], a["canonical"]) for a in rows]) == SYNTAX[group], "changed derived syntax")
    canonical = typed(binary, snapshot, [a["canonical"] for a in rows], schema)
    for (_, _, _, sql), a, b in zip(items, rows, canonical, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical"))
                and body_contract(a["static"]) == body_contract(b["static"]), ("round trip", sql))
    return list(zip(rows, canonical, strict=True))


def reason(expr):
    if expr.startswith("v."):
        return "whole_row_function"
    return "pg_scalar_operands" if ".*" in expr else "function_signature"


def witness(db, sql, columns, row_oid, function_oid, types):
    # A coerced record expands to field variables in source order.
    # The resulting ROWEXPR carries the target row type's OID.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW bound_row AS " + sql)
        tree, = db.execute("""SELECT ev_action::text FROM pg_catalog.pg_rewrite
            WHERE ev_class='pg_temp.bound_row'::regclass AND rulename='_RETURN'""").fetchone()
        oid, collation = db.execute("""
            SELECT a.atttypid, c.collname FROM pg_catalog.pg_attribute a
              LEFT JOIN pg_catalog.pg_collation c ON c.oid=a.attcollation
             WHERE a.attrelid='pg_temp.bound_row'::regclass AND a.attnum=1""").fetchone()
    term = tree.rpartition(":targetList ")[2].partition(":override")[0]
    fields = [(int(n), int(t)) for n, t in re.findall(r":varattno (\d+) :vartype (\d+)", term)]
    require(f"{{FUNCEXPR :funcid {function_oid} " in term and "{ROWEXPR " in term
            and f":row_typeid {row_oid} :row_format 2 " in term
            and fields == list(enumerate(types, 1)), (sql, term))
    (label, result), = columns
    require(result == oid and collation == ("default" if oid == 25 else None), (sql, columns, oid, collation))
    return [(label, oid, collation)]


def binding(expr, types, path, facts):
    field = expr.startswith("v.")
    head = expr.split("(")[0]
    name = head.split(".")[-1]
    schema = head.partition(".")[0] if "." in head and not field else None
    evidence = dict(qualifier="v", name=name, searchPath=path, recordInputs=[TYPES[t] for t in types])
    if not field:
        evidence.update(callSchema=schema, argument="star" if ".*" in expr else "row")
    # Candidates with different table identities are ambiguous before
    # PostgreSQL tries any field conversion. A tie within one identity
    # instead records the common effective signature.
    candidates = {oid: f for oid, f in facts.items() if f["name"] == name}
    if name == "weight":
        require(len({f["inputs"][0] for f in candidates.values()}) == len(candidates) == 2, candidates)
        return None, dict(evidence, candidates=2), "42703" if field else "42725"
    ns = schema or next(s for s in path if any(f["schema"] == s for f in candidates.values()))
    candidates = {oid: f for oid, f in candidates.items() if f["schema"] == ns}
    fixed = {oid: f for oid, f in candidates.items() if not f["variadic"]}
    candidates = fixed or candidates
    if len(candidates) > 1:
        require(name == "split" and len(candidates) == 2 and all(f["omittedDefaults"] == 1
                and f["inputs"][0] == ROW for f in candidates.values()), candidates)
        return None, dict(evidence, schema=ns, candidates=2, kind="ambiguous", inputs=[ROW]), (
            "42703" if field else "42725")
    (oid, fact), = candidates.items()
    state = "42809" if fact["kind"] != "function" else "00000" if types == [23, 16, 25, 25] else "42846"
    return oid, {**fact, **evidence}, state


def verify(kind, expr, state, fact, output, row, contract, checked):
    require(any("literal VALUES" in c for c in contract.get("externalConditions", []))
            and not {"visibleRowProjections", "visibleRowCoercions"}.intersection(contract),
            (row["source"], contract))
    if kind != "query":
        verify_body(kind, (state, [], [fact]), row, contract, checked)
        return
    require(row["static"] == contract, (expr, contract))
    rows = [fact]
    if "kind" not in fact:
        require(contract.get("visibleAmbiguity") == checked.get("visibleAmbiguity") == fact, (expr, contract))
        contract, checked = ({k: v for k, v in doc.items() if k != "visibleAmbiguity"} for doc in (contract, checked))
        rows = []
    verify_query("rowValues", dict(sqlstate=state, calls=[], rowFields=rows, columns=output),
                 (row["static"], contract, checked))


def install(db, path, schema, group):
    relations = schema["tables"]
    for t in relations:
        db.execute("CREATE TABLE public." + t["name"] + " (" +
                   ", ".join(f"{n} {ty}" for n, ty in COLUMNS) + ")")
    for statement in schema["routineRegistry"]["definitions"]:
        db.execute(statement)
    ids = sources(db, relations)
    row_oid = ids["measurements"]
    if group == "query":
        return row_oid, catalog(db, path, ids)
    # The body fixtures install just their single, side-effect-free callee.
    oid, = db.execute("""SELECT oid FROM pg_catalog.pg_proc
        WHERE oid = 'public.score(public.measurements)'::regprocedure
          AND prorettype=23 AND prokind='f' AND NOT proretset
          AND provariadic=0 AND pronargdefaults=0""").fetchone()
    return row_oid, {oid: dict(name="score", schema="public", searchPath=path, stockOid=None, inputs=[ROW],
                               kind="function", result="integer", variadic=False)}


def compare(db, binary, snapshot, item, rows, path, types, row_oid, facts, native, reports):
    kind, expr, _, source = item
    oid, fact, state = binding(expr, types, path, facts)
    pair = []
    for row, sql in zip(rows, (source, rows[0]["canonical"]), strict=True):
        output = []
        if kind == "query":
            status, columns = observe(db, sql)
            require(status == state, (sql, status, state))
            if state == "00000":
                output = witness(db, sql, columns, row_oid, oid, types)
            native.append((state, fact, output))
        else:
            expected = ("00000", state) if kind.startswith("plpgsql") else (state, None)
            result = observe_program(db, kind, sql)
            require(result == expected, (sql, result, expected))
            native.append((kind, result))
        contract = direct(binary, snapshot, sql, "contract")
        checked = direct(binary, snapshot, sql, "checked")
        verify(kind, expr, state, fact, output, row, contract, checked)
        pair.append((contract, checked))
        reports.append((row["static"], contract, checked))
    require(pair[0] == pair[1], ("assurance round trip", source))
    return state


def run(binary, bins, snapshot, prior):
    start = digest(binary)
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    ddl, tables, items = inputs()
    require(fingerprint([ddl, tables, items, PATHS]) == SOURCES and len({p[-1] for p in items}) == len(items),
            "derived row source changes")
    native, reports = [], []
    stages, reasons, states = Counter(), Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "expected PostgreSQL 16.15 with body validation")
        db.execute("CREATE SCHEMA alt")
        db.execute("CREATE SCHEMA hidden")
        for search in PATHS.values():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = search if "pg_catalog" in search else ["pg_catalog", *search]
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), path)
            vectors = {}
            for label, shape in SHAPES.items():
                status, columns = observe(db, f"SELECT v.* FROM (VALUES {shape}) AS v(i)")
                require(status == "00000", (shape, status))
                vectors[label] = [t for _, t in columns]
            for group in ("query", "body"):
                # Body validation uses only the installed score function.
                programs = [it for it in items if (it[0] == "query") == (group == "query")]
                routines = ddl if group == "query" else ddl[:1]
                relations = tables if group == "query" else tables[:1]
                schema = dict(tables=relations, routineRegistry=dict(searchPath=search, definitions=routines))
                if prior:
                    previous = replay(prior, snapshot, schema, group, programs)
                    require(fingerprint([(a["static"], b["static"]) for a, b in previous]) == BEFORE[group],
                            "predecessor changed")
                    for (_, expr, _, sql), (old, _) in zip(programs, previous, strict=True):
                        doc = body_contract(old["static"])
                        require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == reason(expr), sql)
                pairs = replay(binary, snapshot, schema, group, programs)
                with db.transaction(force_rollback=True):
                    row_oid, facts = install(db, path, schema, group)
                    for item, rows in zip(programs, pairs, strict=True):
                        kind, expr, shape, _ = item
                        state = compare(db, binary, snapshot, item, rows, path, vectors[shape], row_oid, facts,
                                        native, reports)
                        states[state] += 1
                        stages[kind + "/" + state] += 1
                        reasons[reason(expr)] += 1
    require(fingerprint(native) == NATIVE, ("native observations changed", fingerprint(native)))
    require(states == {"00000": 52, "42846": 82, "42725": 10, "42809": 8, "42703": 6}, states)
    require(reasons == {"function_signature": 60, "pg_scalar_operands": 76, "whole_row_function": 22}, reasons)
    require(digest(binary) == start and (not prior or digest(prior) == PRIOR), "binary changed")
    total = len(items) * len(PATHS)
    return dict(serverVersion=160015, binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                postgresSha256=digest(bins / "postgres"), sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                priorReportsSha256=BEFORE, nativeSha256=NATIVE, reportsSha256=fingerprint(reports),
                contexts=total, programs=len(items), priorDeferred=total, priorReasons=reasons, stages=stages,
                resolvedStates=states, resolvedValid=states["00000"], resolvedInvalid=total - states["00000"],
                deferred=0, typedChecks=2*total, assuranceChecks=4*total, nativeChecks=2*total,
                viewChecks=2*stages["query/00000"], descriptorChecks=len(SHAPES)*len(PATHS))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--prior-binary", type=Path)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "schema.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "derived row contexts", report["resolvedStates"])
