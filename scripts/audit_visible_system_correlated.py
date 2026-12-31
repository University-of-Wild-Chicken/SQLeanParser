#!/usr/bin/env python3
"""Survey a fixed overlapping sample of correlated predicates on PostgreSQL 16.15.

This is a separate diagnostic inventory, not an addition to the coverage
population. Each group's zero-based indices select specific entries from
inventory(table) for follow-up. A decision must agree with native Parse and
Describe on both spellings. Unsupported results remain in the report.
"""
import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_correlated_cli as direct
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

SOURCES = "2b5c61ec6bb9e247dfce80b3e28c47843c9796f13066c6cd3834393e826a39d2"
CONTEXTS = "4224707254ec542989e796af37cd989dcd8e34910d1b1785e7a5f663a05e6a67"
NATIVE = "d28fe6c41ba082cc6ee88a6e9d05352b3381548bf9d6046213bef8efc2cdb084"

A, B = "public.measurements AS a", "public.measurements AS b"
OUTER = (A, f"{A}, {B}", f"{A} CROSS JOIN {B}", f"({A} JOIN {B} USING(i)) AS a",
         f"{A} LEFT JOIN {B} ON a.i=b.i", f"{A} JOIN {B} USING (i) AS k",
         f"{A}, (SELECT 1 AS ctid) AS d", f"{A} NATURAL JOIN {B}")
INNER = ("", f" FROM {B}", f" FROM {A}", " FROM (SELECT 1 AS ctid) AS a", " FROM (SELECT 1 AS i) AS a",
         " FROM (SELECT 1 AS j) AS d", " FROM (SELECT 1 AS i) AS ctid")
ARGUMENTS = ("ctid", "a.ctid", "d.ctid", "b.ctid", "k.ctid", "u.ctid")
CALLS = ("sys_score({})", "sys_score({})::text", "public.sys_score({})", "nosuchfun({})",
         "pg_catalog.quote_literal({})", "pg_catalog.pg_typeof({})", "pg_catalog.count({})", "abs({})")


def programs():
    for source, local, arg, call in product(OUTER, INNER, ARGUMENTS, CALLS):
        yield call, arg, f"SELECT EXISTS (SELECT 1{local} WHERE {call.format(arg)}) FROM {source}"


def batches(table):
    items = list(programs())
    for schema, ctx, _ in direct.batches(table):
        yield schema, ctx, items


def inventory(table):
    for _, ctx, items in batches(table):
        for _, _, sql in items:
            yield ctx, sql


def check(sql, native, printed, doc):
    state, columns = native
    require(native == printed, ("canonical Parse/Describe changed", sql, native, printed))
    require(columns == ([("exists", 16)] if state == "00000" else []), ("unexpected descriptor", sql, native))
    status = doc["status"]
    code = doc.get("diagnostic", {}).get("code")
    if status == "valid":
        require(state == "00000" and code is None
                and doc["outputColumns"] == [dict(name="exists", type="bool", nullable=False)],
                ("unsafe acceptance or output mismatch", sql, native, doc))
    else:
        require(status in ("unsupported", "invalid") and code and doc["evidence"] == "none"
                and "outputColumns" not in doc, ("unexpected failure report", sql, doc))
        if status == "invalid":
            # The basic checker has a named diagnostic for a nonboolean
            # predicate. No other generic diagnostic stands in for a SQLSTATE.
            expected = "42804" if code == "predicate_type" else code.removeprefix("postgresql.")
            require(state != "00000" and (code == "predicate_type" or code.startswith("postgresql."))
                    and expected == state, ("unsafe rejection", sql, native, doc))
    return status, code


def audit(binary, bins):
    start, pg = digest(binary), digest(bins / "postgres")
    inputs, native, syntax, reports = [], [], [], []
    decided, deferred, reasons = Counter(), Counter(), Counter()
    by_path, by_callee, by_call = {}, Counter(), Counter()
    unresolved = defaultdict(list)
    with TemporaryDirectory() as tmp, calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table, _, _ = direct.setup(db)
        for schema, ctx, items in batches(table):
            db.execute("SET LOCAL search_path TO " + schema)
            effective, = db.execute("SELECT current_schemas(true)").fetchone()
            require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                    and calls.table_snapshot(db) == ctx["tables"][0], ("changed registry", schema, effective))
            counts = by_path[schema] = dict(statuses=Counter(), decidedStates=Counter(), deferredStates=Counter(),
                                            reasons=Counter(), diagnostics=Counter())
            catalog = Path(tmp) / f"{schema}.json"
            for offset in range(0, len(items), 112):
                chunk = items[offset:offset+112]
                # replay requires identical AST, canonical text and static
                # report when the printed SQL is fed back through the CLI.
                rows = calls.replay(binary, catalog, ctx, [q for _, _, q in chunk])
                for (call, arg, sql), row in zip(chunk, rows, strict=True):
                    observed = calls.observe(db, sql)
                    printed = calls.observe(db, row["canonical"])
                    status, code = check(sql, observed, printed, row["static"])
                    state = observed[0]
                    counts["statuses"][status] += 1
                    if code:
                        counts["diagnostics"][code] += 1
                    if status == "unsupported":
                        callee = call.partition("(")[0]
                        deferred[state] += 1
                        reasons[code] += 1
                        by_callee[callee] += 1
                        by_call[call] += 1
                        unresolved[code, state, callee].append(len(inputs))
                        counts["deferredStates"][state] += 1
                        counts["reasons"][code] += 1
                    else:
                        decided[state] += 1
                        counts["decidedStates"][state] += 1
                    ident = key(ctx, sql)
                    inputs.append((ident, schema, call, arg, sql))
                    native.append(observed)
                    syntax.append((row["ast"], row["canonical"]))
                    reports.append((ident, status, code, fingerprint(row["static"])))
    ids = {r[0] for r in inputs}
    unique = len({r[4] for r in inputs})
    hashes = fingerprint(inputs), fingerprint(sorted(ids)), fingerprint(native)
    require(len(ids) == len(inputs) == 5376 and unique == 2688 and hashes == (SOURCES, CONTEXTS, NATIVE),
            ("changed correlated survey", len(ids), unique, hashes))
    groups = []
    for (reason, state, callee), indices in sorted(unresolved.items()):
        ident, schema, _, _, sql = inputs[indices[0]]
        groups.append(dict(reason=reason, sqlstate=state, callee=callee, contexts=len(indices), indices=indices,
                           example=dict(context=ident, searchPath=[schema], sql=sql)))
    pending = sorted(inputs[i][0] for group in groups for i in group["indices"])
    require(len(pending) == len(set(pending)) == sum(deferred.values()) == sum(reasons.values())
            == sum(by_callee.values()) == sum(by_call.values()) == len(ids) - sum(decided.values()),
            "inconsistent deferred counts")
    require(start == digest(binary) and pg == digest(bins / "postgres"), "changed executable during survey")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, driverSha256=digest(Path(__file__)),
                correlatedDriverSha256=digest(Path(direct.__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                supplemental=True, contexts=len(ids), contextsSha256=CONTEXTS, distinctSources=unique,
                sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=fingerprint(syntax),
                canonicalSha256=fingerprint([q for _, q in syntax]), reportsSha256=fingerprint(reports),
                typedChecks=2*len(ids), nativeChecks=2*len(ids), canonicalStateDifferences=0,
                nativeStates=decided + deferred, decided=sum(decided.values()), decidedStates=decided,
                deferred=len(pending), deferredStates=deferred, deferredContextsSha256=fingerprint(pending),
                reasons=reasons, deferredByCallee=by_callee, deferredByCall=by_call, deferredGroups=groups,
                bySearchPath=by_path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = audit(args.binary, args.local_bin)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "supplemental correlated contexts,", result["decided"], "decided,",
          result["deferred"], "deferred")
