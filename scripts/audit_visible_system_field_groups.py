#!/usr/bin/env python3
"""Survey PostgreSQL 16.15 grouping and field notation under two routine paths.

This supplemental sample shares 40 contexts with the field-notation replay.
Keep these counts separate from the coverage population. The zero-based
indices in deferredGroups refer to inventory(table). The optional prior
binary independently verifies the frozen cohorts without changing the report.
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

import audit_visible_system_field_notation as base
import check_visible_system_correlated_notation_cli as notation
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

PRIOR = "fd9025ce31eacc03af0362ff374c24d1af4dd02c9335b7e6a550d0231421c7ab"
BEFORE = "086025e96274a6da45a74befe165a87ba0ecd0acf341ea10abdb5cb350698340"
CONTEXTS = "6860a6d4e635fc556291d8cd169321177f0cdb76a32758d0f80c09d6378b6ca0"
SOURCES = "09e17f279574f3c2f7074c0affb830641fba77cb41d2a47d98e70c090442fea3"
NATIVE = "f4b41dcb75065007bec03c5ffa67d718c0dd7b008c19768c5641c5e7d5db0820"
SYNTAX = "724f3e043e88fcdb0a8092b7f04e2c50fe8311072ab2a3dd4fa8b71032b4c726"
CANONICAL = "b45b99d4f6c04d547b1b52ceb2307586b1508d0ba525003a9d6e6d486bd94c5a"
PREVIOUS_IDS = "71e31a7702f17dc49772fe1f94714cb2af67122b5cb722bf3e293196642b6a9b"
OPEN_IDS = "ea589f93b8685dfaf151bc80969dfb2cffd1eeda3701896a3cb267ac8a8d385c"
RETAINED = {"00000": 179, "42702": 139, "42703": 101, "42804": 45, "42883": 42, "42P01": 16}
OPEN = {"00000": 488, "42803": 298, "42703": 100, "42702": 72, "42P01": 16, "42804": 12, "42883": 12}
REASONS = {"function_signature": 484, "whole_row_function": 165, "system_column": 108, "aggregate": 86,
           "correlated_exists": 66, "aggregate_order": 42, "relation_source": 32, "subquery_correlation": 15}
TYPES = base.TYPES | {27: "tid", 1700: "numeric"}
GENERIC = {
    ("column_binding", "Column 'ctid' must resolve to exactly one visible binding"): "42702",
    ("column_binding", "Column 'ctid' has no visible binding"): "42703",
    ("predicate_type", "WHERE requires a Boolean expression"): "42804",
    ("join_predicate_type", "JOIN ON requires a Boolean expression"): "42804",
    ("relation_reference", "No visible relation has this qualified name"): "42P01",
}
RELATIONS = {
    "integer": "(SELECT 1 AS ctid) AS d",
    "record": "(SELECT 1 AS d) AS d",
    "renamed": "(SELECT 1 AS i) AS d(ctid)",
    "duplicate": "(SELECT 1 AS ctid,2 AS ctid) AS d",
    "text": "(SELECT 'x' AS ctid) AS d",
    "null": "(SELECT NULL AS ctid) AS d",
    "boolean": "(SELECT true AS ctid) AS d",
    "numeric": "(SELECT 2.5 AS ctid) AS d",
}


class Case(NamedTuple):
    source: str
    group: str
    clause: str
    sql: str


def shapes():
    src = base.scopes.SRC
    score = "public.sys_score(d.ctid)"
    agg = "pg_catalog.count(d.ctid)"
    outer = "EXISTS (SELECT 1 WHERE public.sys_score(src.ctid))"
    local = f"EXISTS (SELECT 1 FROM {base.scopes.REF} WHERE public.sys_score(ref.ctid))"
    for label, relation in RELATIONS.items():
        joined = src + " CROSS JOIN " + relation
        for group, expr in (("count", agg), ("bare_count", "count(ctid)"), ("regular", score),
                            ("abs", "abs(d.ctid)"), ("type", "pg_catalog.pg_typeof(d.ctid)")):
            target = f"SELECT {expr} AS v FROM {joined}"
            for clause, sql in (
                ("bare", f"SELECT {expr} AS v FROM {relation}"),
                ("normal", target),
                ("text", f"SELECT {expr}::text AS v FROM {joined}"),
                ("order", target + " ORDER BY v"),
                ("sort_agg", target + " ORDER BY " + agg),
                ("target_agg", f"SELECT {agg} AS n, {expr} AS v FROM {joined}"),
                ("target_flag", f"SELECT src.flag AS flag, {expr} AS v FROM {joined}"),
                ("target_hidden", f"SELECT src.ctid AS tag, {expr} AS v FROM {joined}"),
                ("target_row", f"SELECT {score} AS x, {expr} AS v FROM {joined}"),
                ("where", f"SELECT 1 AS v FROM {joined} WHERE {expr}"),
                ("on", f"SELECT 1 AS v FROM {src} JOIN {relation} ON {expr}"),
                ("count_where", f"SELECT {agg} AS v FROM {joined} WHERE {expr}"),
                ("order_call", f"SELECT {agg} AS v FROM {joined} ORDER BY {expr}"),
                ("target_outer", f"SELECT {expr} AS v, {outer} AS w FROM {joined}"),
                ("target_local", f"SELECT {expr} AS v, {local} AS w FROM {joined}"),
                ("count_filter", target + " WHERE " + outer),
                ("sort_outer", target + " ORDER BY " + outer),
                ("sibling", target + " WHERE src.xyz"),
            ):
                yield Case(label, group, clause, sql)

    # A failed lookup can consult a different range table entry for a
    # hint. PostgreSQL treats aliases of joined inputs differently here.
    empty = "(SELECT 1 AS i) AS s"
    for dup in ("ctid", "xyz"):
        repeated = f"(SELECT 1 AS {dup}, 2 AS {dup}) d"
        join = f"(public.measurements AS t CROSS JOIN public.measurements AS m) AS j({dup},{dup})"
        for label, relation in (
            ("before", f"{repeated}, {empty}"),
            ("nested", f"({repeated} CROSS JOIN {src}) AS j, {empty}"),
            ("after", f"{empty}, {repeated}"),
            ("alias", f"{join}, {empty}"),
        ):
            for kind, miss in (("ref", "s.ctid"), ("unknown", "t.ctid"), ("xyz", "s.xyz")):
                for head in (f"SELECT public.sys_score({miss})",
                             f"SELECT EXISTS (SELECT 1 WHERE public.sys_score({miss}))",
                             "SELECT public.sys_score(s.ctid)"):
                    where = " WHERE s.xyz" if head.endswith("(s.ctid)") else ""
                    yield Case(label, "hints", kind, f"{head} AS v FROM {relation}{where}")


def programs():
    # Keep the first appearance of each spelling. COUNT as both the
    # target and sort key, and some hint controls, arise in two positions.
    seen = set()
    for case in shapes():
        if case.sql not in seen:
            seen.add(case.sql)
            yield case


def batches(table):
    cases = list(programs())
    for schema, ctx, _ in base.batches(table):
        yield schema, ctx, cases


def inventory(table):
    for _, ctx, cases in batches(table):
        for case in cases:
            yield ctx, case.sql


def retained(case, schema):
    """The prior cohort is determined by input shape, independently of today's output."""
    src, group, clause, sql = case
    stock = schema == "pg_catalog"
    if group == "hints":
        if src == "alias":
            return clause in ("ref", "unknown")
        return src in ("before", "after") and clause == "unknown" and "EXISTS" not in sql
    if src == "duplicate":
        if group == "bare_count":
            return clause in ("bare", "target_agg", "target_row", "count_where", "order_call")
        return clause != "target_hidden" and (group != "abs" or stock)
    if src == "record":
        if group == "bare_count":
            if stock:
                return clause not in ("target_hidden", "on")
            return clause not in ("target_agg", "target_hidden", "on", "count_where", "order_call")
        if stock:
            return clause not in ("bare", "target_hidden")
        return group != "count" and clause not in ("bare", "sort_agg", "target_agg", "where",
                                                   "on", "count_where", "order_call")
    if group == "count":
        return clause in ("bare", "normal", "order", "sort_agg", "target_agg")
    if group == "bare_count":
        return clause in ("bare", "on")
    if group == "type" or (group == "abs" and stock):
        if group == "abs" and src in ("text", "boolean", "null"):
            return clause not in ("target_agg", "target_hidden", "target_row", "order_call")
        return clause in ("bare", "normal", "text", "order", "target_flag", "where", "on", "count_where")
    return False


def check(case, doc, native):
    state, columns = native
    status = doc["status"]
    diagnostic = doc.get("diagnostic", {})
    code = diagnostic.get("code")
    require(doc["assurance"] == "declarative", (case, doc))
    if status == "valid":
        require(state == "00000" and not diagnostic and doc["catalogUnchanged"] and doc["typePrecision"] == "exact"
                and doc["evidence"] == "declarative-derivation"
                and [(c["name"], c["type"]) for c in doc["outputColumns"]] == [(n, TYPES[t]) for n, t in columns],
                ("wrong acceptance or descriptor", case, native, doc))
    else:
        require(status in ("unsupported", "invalid") and code and doc["evidence"] == "none"
                and "outputColumns" not in doc, ("unexpected failure report", case, doc))
        if status == "invalid":
            generic = GENERIC.get((code, diagnostic.get("message")))
            require(state != "00000" and (code == "postgresql." + state or generic == state),
                    ("wrong rejection", case, native, diagnostic))
    return status, code


def audit(binary, bins, prior=None):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected field grouping predecessor")
    inputs, native, syntax, reports, before = [], [], [], [], []
    kept, pending, resolved, open_ids = [], [], [], []
    preserved, gains, deferred, reasons, prior_reasons = (Counter() for _ in range(5))
    statuses, diagnostics, by_clause, by_call = (Counter() for _ in range(4))
    paths, unresolved = {}, defaultdict(list)
    with TemporaryDirectory() as tmp, calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table = notation.setup(db)
        notation.install(db)
        other = {key(ctx, sql) for ctx, sql in base.inventory(table)}
        for schema, ctx, cases in batches(table):
            db.execute("SET LOCAL search_path TO " + schema)
            effective, = db.execute("SELECT current_schemas(true)").fetchone()
            require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                    and calls.table_snapshot(db) == ctx["tables"][0], ("changed fixture", schema, effective))
            counts = paths[schema] = dict(statuses=Counter(), nativeStates=Counter(), diagnostics=Counter())
            catalog = Path(tmp) / f"{schema}.json"
            for offset in range(0, len(cases), 72):
                chunk = cases[offset:offset+72]
                texts = [case.sql for case in chunk]
                rows = calls.replay(binary, catalog, ctx, texts)
                old = calls.replay(prior, catalog, ctx, texts) if prior else None
                for i, (case, row) in enumerate(zip(chunk, rows, strict=True)):
                    source, printed = [calls.observe(db, q) for q in (case.sql, row["canonical"])]
                    state, columns = source
                    require(source == printed and (bool(columns) == (state == "00000")),
                            ("changed PostgreSQL Parse/Describe", case, source, printed))
                    ident = key(ctx, case.sql)
                    earlier = retained(case, schema)
                    if old:
                        prev = old[i]
                        status, code = check(case, prev["static"], source)
                        require(earlier == (status != "unsupported") and row["ast"] == prev["ast"]
                                and row["canonical"] == prev["canonical"], ("changed predecessor", case, schema))
                        before.append((ident, status, code, fingerprint(prev["static"])))
                        if not earlier:
                            prior_reasons[code] += 1
                    status, code = check(case, row["static"], source)
                    if earlier:
                        require(status != "unsupported", ("lost earlier decision", schema, case))
                        preserved[state] += 1
                        kept.append(ident)
                    else:
                        pending.append(ident)
                        if status == "unsupported":
                            deferred[state] += 1
                            reasons[code] += 1
                            by_clause[case.clause] += 1
                            by_call[case.group] += 1
                            open_ids.append(ident)
                            unresolved[case.group, case.clause, code, state].append(len(inputs))
                        else:
                            gains[state] += 1
                            resolved.append(ident)
                    statuses[status] += 1
                    counts["statuses"][status] += 1
                    counts["nativeStates"][state] += 1
                    if code:
                        counts["diagnostics"][code] += 1
                    if status == "invalid":
                        diagnostics[code] += 1
                    inputs.append((ident, schema, case.group, case.clause, case.sql))
                    native.append(source)
                    syntax.append((row["ast"], row["canonical"]))
                    reports.append((ident, status, code, fingerprint(row["static"])))
    ids = sorted(kept + pending)
    size, distinct = len(inputs), len({entry[-1] for entry in inputs})
    hashes = tuple(map(fingerprint, [ids, inputs, native, syntax, [q for _, q in syntax]]))
    require(size == len(set(ids)) == 1520 and distinct == 760
            and hashes == (CONTEXTS, SOURCES, NATIVE, SYNTAX, CANONICAL), ("changed field grouping survey", hashes))
    require(fingerprint(sorted(kept)) == PREVIOUS_IDS and fingerprint(sorted(pending)) == OPEN_IDS
            and preserved == RETAINED and gains + deferred == OPEN and len(other.intersection(kept)) == 29
            and len(other.intersection(pending)) == 11, ("changed prior cohort", preserved, gains, deferred))
    require(not prior or (fingerprint(before) == BEFORE and prior_reasons == REASONS),
            ("changed earlier reports", fingerprint(before), prior_reasons))
    groups = []
    for (group, clause, reason, state), indices in sorted(unresolved.items()):
        ident, schema, _, _, sql = inputs[indices[0]]
        groups.append(dict(group=group, clause=clause, reason=reason, sqlstate=state, contexts=len(indices),
                           indices=indices, example=dict(context=ident, searchPath=[schema], sql=sql)))
    require(sorted(inputs[i][0] for group in groups for i in group["indices"]) == sorted(open_ids)
            and len(open_ids) == sum(deferred.values()) == sum(reasons.values()) == statuses["unsupported"]
            and set(pending) == set(resolved) | set(open_ids), "incomplete residual inventory")
    require(start == digest(binary) and pg == digest(bins / "postgres") and (not prior or digest(prior) == PRIOR),
            "changed executable during audit")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), fieldNotationDriverSha256=digest(Path(base.__file__)),
                notationDriverSha256=digest(Path(notation.__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                supplemental=True, contexts=size, distinctSources=distinct, contextsSha256=CONTEXTS,
                sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, canonicalSha256=CANONICAL, nativeSha256=NATIVE, reportsSha256=fingerprint(reports),
                typedChecks=2*size, nativeChecks=2*size, canonicalStateDifferences=0, statuses=statuses,
                priorReportsSha256=BEFORE, priorReasons=REASONS, priorDeferred=len(pending), priorDeferredStates=OPEN,
                priorDeferredContextsSha256=OPEN_IDS, retained=len(kept), retainedStates=preserved,
                retainedContextsSha256=PREVIOUS_IDS, resolved=len(resolved), resolvedStates=gains,
                resolvedContextsSha256=fingerprint(sorted(resolved)), nativeStates=preserved + gains + deferred,
                decided=len(kept)+len(resolved), decidedStates=preserved + gains, rejectionDiagnostics=diagnostics,
                deferred=len(open_ids), deferredStates=deferred, deferredContextsSha256=fingerprint(sorted(open_ids)),
                reasons=reasons, deferredGroups=groups, deferredByClause=by_clause, deferredByCall=by_call,
                fieldNotationOverlap=dict(contexts=len(other.intersection(ids)), retained=len(other.intersection(kept)),
                                          resolved=len(other.intersection(resolved)),
                                          deferred=len(other.intersection(open_ids))),
                bySearchPath=paths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = audit(args.binary, args.local_bin, args.prior_binary)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["contexts"], "supplemental field-group contexts,", result["retained"], "retained,",
          result["resolved"], "newly decided,", result["deferred"], "deferred")
