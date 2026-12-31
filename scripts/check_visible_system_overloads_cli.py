#!/usr/bin/env python3
"""Exercise same-name signatures, shadowed casts and polymorphic results.

The first fourteen contexts are the unsupported controls of the previous
system-column survey. For the remaining calls, vary the competing schema
order independently of the declared parameter types.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE

PRIOR = matrix.PRIOR
LABELS = calls.RESULTS | {16: "bool", 1082: "date", 1028: "oid[]"}
ATTRS = tuple(calls.TYPES)
PATHS = (["public", "r2"], ["r2", "public", "pg_catalog"], ["r2"])
CASES = [
    ("tid", "VARIADIC tid[]"),
    ("tid, integer DEFAULT 1", "VARIADIC tid[]"),
    ("tid", "tid, integer DEFAULT 1"),
    ("tid", "tid, integer DEFAULT 1", "anyelement"),
    ("anyelement", "anyelement, integer DEFAULT 1"),
    ("anyelement", "anycompatible"),
    ("anyelement", "anynonarray"),
    ("anyelement", "tid"),
    ("oid", "regclass", "regtype"),
    ("regclass", "regtype"),
    ("regclass", "anyelement"),
    ("regclass", "regclass, integer DEFAULT 1"),
    ("xid", "VARIADIC xid[]"),
    ("cid", "VARIADIC cid[]"),
    ("oid", "VARIADIC oid[]"),
    ("anyelement", "VARIADIC anyarray"),
    ("anycompatible", "VARIADIC anycompatiblearray"),
]


def batches(table):
    def group(label, definitions, search, queries, shadow=None):
        tables = [dict(table, exposeUnqualified="public" in search)]
        if shadow:
            tables.append(dict(table, name=shadow, columns=table["columns"][:1]))
        context = dict(tables=tables, routineRegistry=dict(searchPath=search, definitions=definitions))
        return label, context, queries

    base = ["CREATE FUNCTION public.abs(integer) RETURNS integer LANGUAGE SQL AS $$ SELECT 1 $$",
            "CREATE FUNCTION public.abs(public.measurements) RETURNS text LANGUAGE SQL AS $$ SELECT 'x'::text $$"]
    yield group("previous", base, ["public"],
                ["SELECT abs(tableoid) AS v FROM public.measurements AS tableoid",
                 "SELECT public.abs(ctid) AS v FROM public.measurements AS ctid"])
    for sig, attr in (("tid", "ctid"), ("cid", "cmin"), ("xid, integer DEFAULT 1", "xmin"),
                      ("VARIADIC tid[]", "ctid"), ("anyelement", "ctid"), ("anycompatible", "xmin")):
        ddl = f"CREATE FUNCTION public.abs({sig}) RETURNS boolean LANGUAGE SQL AS $$ SELECT true $$"
        yield group("previous", base + [ddl], ["public"],
                    [f"SELECT abs({attr}) AS v FROM public.measurements AS {attr}"])
    for name in ("text", "tid"):
        queries = [f"SELECT {name}(ctid) AS v FROM public.measurements AS ctid"]
        yield group("previous", [], ["public", "pg_catalog"], queries, name)
        ddl = f"CREATE FUNCTION public.{name}(tid) RETURNS boolean LANGUAGE SQL AS $$ SELECT true $$"
        for search in (["public"], ["public", "pg_catalog"]):
            yield group("previous", [ddl], search, queries)

    def projections(name):
        return [f"SELECT {prefix}{name}(m.{attr}) AS v FROM public.measurements AS m"
                for attr in ATTRS for prefix in ("", "public.", "r2.")]

    for cluster in CASES:
        defs = [f"CREATE FUNCTION public.f({sig}) RETURNS {result} LANGUAGE SQL AS $$ SELECT NULL::{result} $$"
                for sig, result in zip(cluster, ("boolean", "integer", "text"))]
        defs.append(f"CREATE FUNCTION r2.f({cluster[-1]}) RETURNS date LANGUAGE SQL AS $$ SELECT NULL::date $$")
        for search in PATHS:
            yield group("competing", defs, search, projections("f"))

    for sig, result in (("anyelement", "anyelement"), ("anyelement", "anyarray"),
                        ("anynonarray", "anyelement"), ("anycompatible", "anycompatible"),
                        ("anycompatible", "anycompatiblearray"), ("VARIADIC anyarray", "anyarray"),
                        ("VARIADIC anycompatiblearray", "anycompatiblearray")):
        ddl = f"CREATE FUNCTION public.echo_id({sig}) RETURNS {result} LANGUAGE SQL AS $$ SELECT NULL::{result} $$"
        yield group("polymorphic", [ddl], PATHS[0], projections("echo_id"))
    for sig in ("tid", "cid", "oid", "regprocedure", "anyelement", "VARIADIC xid[]"):
        ddl = f"CREATE PROCEDURE public.log_id({sig}) LANGUAGE SQL AS $$ SELECT 1 $$"
        yield group("procedure", [ddl], PATHS[0], projections("log_id"))


def replay(binary, path, inventory):
    rows = []
    for _, context, queries in inventory:
        rows.extend(calls.replay(binary, path, context, queries))
    return rows


def native(db, inventory, rows):
    results = []
    for _, ctx, queries in inventory:
        with db.transaction(force_rollback=True):
            for table in ctx["tables"][1:]:
                db.execute(f"CREATE TABLE public.{table['name']}(i integer)")
            registry = ctx["routineRegistry"]
            for ddl in registry["definitions"]:
                db.execute(ddl)
            db.execute("SET LOCAL search_path TO " + ", ".join(registry["searchPath"]))
            visible, = db.execute("SELECT pg_catalog.pg_table_is_visible('public.measurements'::regclass)").fetchone()
            require(visible == ctx["tables"][0]["exposeUnqualified"], "table visibility changed")
            signatures = {oid: (schema, name, inputs, variadic, output) for oid, schema, name, inputs, variadic, output
                          in db.execute("""
                SELECT p.oid, n.nspname, p.proname, p.proargtypes::oid[], p.provariadic, p.prorettype
                  FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_namespace n ON p.pronamespace=n.oid
                 WHERE n.nspname IN ('public','r2')""")}
            for source in queries:
                row = rows[len(results)]
                observation = calls.observe(db, source)
                require(source == row["source"] and observation == calls.observe(db, row["canonical"]), source)
                state, fields = observation
                selected = None
                if state == "00000":
                    for sql in (source, row["canonical"]):
                        with db.transaction(force_rollback=True):
                            db.execute("CREATE TEMP VIEW observed AS " + sql)
                            tree, = db.execute("""
                                SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
                                WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
                            oid, = re.findall(r":funcid (\d+) ", tree)
                            signature = signatures[int(oid)]
                            require(selected is None or signature == selected, source)
                            selected = signature
                results.append((state, fields, selected))
    return results


SOURCES = "9d30adde3e0c5f8cf74a7af4bfb0ec3afa57ef267974420cbf7629e71972d66f"
SYNTAX = "081cea45446f06f31506c7869e4fe327d3d7a3d1028e976ed5e9417efd882dfb"
BEFORE = "fcd60f6c60aab9d123ffc5e1e049e7b8d9f64cd5c8d2353a3c3608f55507d65f"
NATIVE = "f3166eca53ecf10c974a635a1310fabc9e32bc0a3978333d5d5b8742abc71d70"
RETAINED = "372435966abc240eadd594b50b47b1e6e160e69daa7eb2f1c41fe57ac51fd9c4"
REASONS = {"whole_row_function": 1120, "function_signature": 7, "system_column": 7}


def retained(label, context, source):
    # The earlier checker could exclude disjoint xid or oid declarations
    # for unqualified calls on system types with no outgoing implicit cast.
    if label not in ("competing", "procedure"):
        return False
    match = re.fullmatch(r"SELECT (?:log_id|f)\(m\.(\w+)\) AS v FROM public.measurements AS m", source)
    if not match or match[1] == "tableoid":
        return False
    definitions = context["routineRegistry"]["definitions"]
    if "(VARIADIC xid[])" in definitions[-1]:
        return calls.TYPES[match[1]] != "xid"
    return "(VARIADIC oid[])" in definitions[-1] or "log_id(oid)" in definitions[-1]


def verify(row, value):
    state, fields, selected = value
    sql, report = row["source"], row["static"]
    require(report["profile"] == PROFILE and report["visibleRoutines"] == [], (sql, report))
    if state == "00000":
        (label, result), = fields
        ns, name, inputs, expanded, output = selected
        require(report["status"] == "valid" and report["typePrecision"] == "exact"
                and report["outputColumns"] == [dict(name=label, type=LABELS[result], nullable=True)]
                and report["outputCollations"] == ["default" if result == 25 else None], (sql, value, report))
        entry, = report["visibleSystemCalls"]
        require(entry["schema"] == ns and entry["name"] == name and entry["kind"] == "function"
                and entry["declaredInputs"] == inputs and entry["inputOid"] == (expanded or inputs[0])
                and entry["declaredResultOid"] == output and entry["resultOid"] == result
                and entry["variadic"] == bool(expanded) and entry["omittedDefaults"] == len(inputs)-1
                and entry["stockOid"] is None and not entry["returnsSet"], (sql, value, entry))
    else:
        require(report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in report, (sql, state, report))
        if state == "42725":
            conflict = report["visibleAmbiguity"]
            require(conflict["candidates"] == len(conflict["candidateInputOids"]) == 2
                    and "visibleSystemCalls" not in report, report)
        elif state == "42809":
            entry, = report["visibleSystemCalls"]
            require(entry["kind"] == "procedure" and entry["schema"] == "public", report)
        else:
            require(state == "42883" and "visibleMissing" in report and "visibleSystemCalls" not in report, report)


def check(binary, bins, path, prior):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "wrong predecessor")
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "requires PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        db.execute("CREATE SCHEMA r2")
        table = calls.table_snapshot(db)
        inventory = list(batches(table))
        require(fingerprint(inventory) == SOURCES, "changed registry or source")
        old = replay(prior, path, inventory) if prior else None
        rows = replay(binary, path, inventory)
        require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "changed syntax")
        values = native(db, inventory, rows)
        require(fingerprint(values) == NATIVE, "native observation drift")
        # The same qualified reference is unresolved if neither an installed
        # object nor the effective path establishes schema existence.
        _, empty, _ = inventory[0]
        source = "SELECT r2.echo_id(m.ctid) AS v FROM public.measurements AS m"
        guard, = calls.replay(binary, path, empty, [source])
        require(guard["static"]["status"] == "unsupported" and calls.observe(db, source)[0] == "42883", guard)
        with db.transaction(force_rollback=True):
            db.execute("DROP SCHEMA r2")
            require(calls.observe(db, source)[0] == "3F000", source)

    kept, pending, checks = [], [], []
    states, same, groups = Counter(), Counter(), Counter()
    for label, ctx, queries in inventory:
        path.write_text(json.dumps(ctx))
        for source in queries:
            i = sum(groups.values())
            row, value = rows[i], values[i]
            groups[label] += 1
            require(row["source"] == source, source)
            verify(row, value)
            if retained(label, ctx, source):
                same[value[0]] += 1
                kept.append((i, row["static"]))
                if prior:
                    require(old[i]["static"] == row["static"], source)
            else:
                states[value[0]] += 1
                if prior:
                    pending.append(old[i]["static"])
            # Check both CLI tiers on every previous control and each
            # distinct selection, failure code and argument per registry.
            checks.append(source)
            matrix.tiers(binary, path, row)
    if prior:
        require(fingerprint([r["static"] for r in old]) == BEFORE
                and all(r["status"] == "unsupported" for r in pending)
                and Counter(r["diagnostic"]["code"] for r in pending) == REASONS, "predecessor drift")
    require(fingerprint(kept) == RETAINED and len(kept) == 32 and groups["previous"] == 14
            and sum(states.values()) == sum(REASONS.values()), "previous partition changed")
    require(digest(binary) == start and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, retainedReportsSha256=RETAINED,
                reportsSha256=fingerprint([r["static"] for r in rows]), table=table,
                contexts=len(rows), distinctSources=len(set(checks)), groups=groups, priorReasons=REASONS,
                resolvedStates=states, retainedStates=same, deferred=0, typedChecks=2*len(rows),
                nativeChecks=2*len(rows), viewChecks=2*states["00000"], assuranceChecks=4*len(checks),
                unwitnessedSchema=["42883", "3F000"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = check(args.binary, args.local_bin, Path(tmp) / "context.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["contexts"], "overload contexts,", result["resolvedStates"], "new decisions")
