#!/usr/bin/env python3
"""Replay the 1,536 PostgreSQL 16.15 field-notation inputs from the archived audit.

Require exact SQLSTATEs for every rejection. The 11 generic duplicate-column
errors are previous decisions, even when the new report adds a binding trace.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_field_notation as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_correlated_notation_cli as notation
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE, ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-correlated-calls/system-field-notation.json"
BASE_SHA = "7b8595d98d4174b060328339ab4e8fc758c3b3bd4ee70d280c40fa0b37798a4b"
PRIOR = "fd9025ce31eacc03af0362ff374c24d1af4dd02c9335b7e6a550d0231421c7ab"
BEFORE = "cf4feb2c6befb0c391e32426bc64a4636323abb04277616d41783f79d71e54a1"
SYNTAX = "d7ca58157ee91732200cfcc830a72bfd8ebeda658d3e7b32e790e1ce8b53f83e"
BINDINGS = "1233f83d60004dc0c8a0e8806e569f82cdcf338a5dd5b4990a531eb9bc42e3a8"
ARGUMENTS = "dda71db9cae366ed4db85c6ce13d524f0a01d2e57f0aafc8175377acc37e9532"
RETAINED_IDS = "1d086967b6051f7ffe1b4984c17653a89733438fbf193646efcb96c31978b2ca"
RETAINED_REPORTS = "f40ebabaa8dcffab1cc0f7c8c744c48fac7027e66bef8230601461a4bf5b2527"
CONTEXTS, SOURCES, NATIVE, PENDING_IDS = survey.CONTEXTS, survey.SOURCES, survey.NATIVE, survey.PENDING
STATES, RESOLVED, REASONS = survey.STATES, survey.OPEN, survey.REASONS
RETAINED = Counter(STATES) - Counter(RESOLVED)
ENRICHED = {"42702": 11}
programs, batches, inventory = survey.programs, survey.batches, survey.inventory


@cache
def baseline():
    require(digest(BASE) == BASE_SHA, "changed field-notation audit")
    base = json.loads(BASE.read_bytes())
    require(base["serverVersion"] == 160015 and base["binarySha256"] == PRIOR
            and base["driverSha256"] == digest(Path(survey.__file__))
            and base["notationDriverSha256"] == digest(Path(notation.__file__))
            and base["scopeDriverSha256"] == digest(Path(survey.scopes.__file__))
            and base["sharedDriverSha256"] == digest(Path(calls.__file__))
            and base["matrixDriverSha256"] == digest(Path(matrix.__file__))
            and base["contextsSha256"] == CONTEXTS and base["sourcesSha256"] == SOURCES
            and base["deferredContextsSha256"] == PENDING_IDS and base["reportsSha256"] == BEFORE
            and base["syntaxSha256"] == SYNTAX and base["nativeSha256"] == NATIVE
            and base["bindingsSha256"] == BINDINGS and base["reasons"] == REASONS
            and base["deferredStates"] == RESOLVED and base["decidedStates"] == RETAINED,
            "mixed field-notation artifacts")
    pending = {i: group for group in base["deferredGroups"] for i in group["indices"]}
    require(len(pending) == base["deferred"] == 276 and all(0 <= i < 1536 for i in pending),
            "changed deferred indices")
    return base, pending


def is_retained(index):
    return index not in baseline()[1]


def state(schema, case):
    """Lookup, then overload selection, then aggregate placement and predicate type."""
    _, attno, oid = survey.DERIVED[case.source]
    if attno is None:
        return "42702"
    if case.argument == "ctid":
        if attno and case.form == "outerList":
            return "42702"
        if not attno:
            if case.form == "localList":
                return "42702"
            if case.form not in ("local", "outerList", "intermediate"):
                return "42703"
    elif not attno and schema != "public":
        # The computed field ctid(d) must be visible before the outer call.
        return "42703"
    direct = case.form == "direct"
    if case.routine == "pg_catalog.count":
        if direct:
            return "00000"
        # COUNT belongs to the query level of its Var. The only outer
        # filter is in the filter form. A local source sits in a WHERE.
        _, field, _, _ = survey.variable(case)
        if case.form == "filter" or (field != -1 and case.form in ("local", "localList", "intermediate")):
            return "42803"
        return "42804"
    if case.routine in ("pg_catalog.quote_literal", "pg_catalog.pg_typeof") or (case.routine == "abs" and oid == 23):
        return "00000" if direct else "42804"
    return "00000" if schema == "public" or case.routine == "public.sys_score" else "42883"


def prior_report(index, case, doc):
    """Restore only the exact historical diagnostic for the 11 enriched rejections."""
    if not is_retained(index):
        return None
    if case.source != "duplicate":
        return doc
    require(case.form == "direct" and case.argument == "d.ctid", ("changed earlier ambiguity", case))
    profile = "sqlean-pg16-aggregate-v0.1" if case.routine == "pg_catalog.count" else "sqlean-basic-select-v0.37"
    diagnostic = dict(code="column_binding", message="Column 'ctid' must resolve to exactly one visible binding")
    return dict(assurance="declarative", status="invalid", profile=profile, evidence="none", diagnostic=diagnostic)


def check_prior(case, ident, native, row, old, group, previous):
    doc = old["static"]
    status, code = survey.check(case, doc, native[0])
    require(row["ast"] == old["ast"] and row["canonical"] == old["canonical"]
            and (status == "unsupported") == (group is not None)
            and (code == group["reason"] if group else doc == previous),
            ("changed predecessor syntax or decision", case, doc, previous))
    return ident, status, code, fingerprint(doc)


def evidence(row, expected):
    doc = row["static"]
    visible = {k: v for k, v in doc.items() if k.startswith("visible")}
    require(doc["profile"] == notation.PROFILE and doc["assurance"] == "declarative"
            and doc.get("externalConditions") and visible == dict(visibleRoutines=[], **expected),
            ("wrong argument or overload", row["source"], expected, doc))


def direct_success(db, schema, case, row, native, apps):
    """A visible direct call has a concrete output descriptor and an ordered trace."""
    require(case.form == "direct", case)
    var = survey.variable(case)
    facts = survey.expected_calls(schema, case, var)
    output = facts[-1]["resultOid"]
    count = 1 if output == 20 else 2
    left, right = [survey.view(db, sql, apps, var, facts, output, count) for sql in (case.sql, row["canonical"])]
    require(native == ("00000", [("v", output)]) and left == right and (output != 20 or left == [(2,)]),
            ("changed direct call", case, native, left, right))
    doc = row["static"]
    evidence(row, dict(visibleArgumentCalls=facts))
    require(doc["status"] == "valid" and "diagnostic" not in doc and doc["evidence"] == "declarative-derivation"
            and doc["catalogUnchanged"] and doc["typePrecision"] == "exact"
            and doc["outputColumns"] == [dict(name="v", type=survey.TYPES[output], nullable=output in (16, 25))]
            and doc["outputCollations"] == ["default" if output == 25 else None],
            ("changed direct descriptor", case, native, doc))
    return var, facts, output, count


def missing_argument(db, schema, case, row, apps):
    # Remove only the missing outer function. The argument must still
    # resolve to the same field, even when ctid is written without d.
    require(schema == "pg_catalog" and case.routine in ("abs", "sys_score"), (schema, case))
    var = survey.variable(case)
    _, attno, oid, depth = var
    require(attno > 0 and depth == 0, ("unexpected missing argument", case))
    for sql in (case.sql, row["canonical"]):
        probe, n = re.subn(r'^SELECT "?(?:abs|sys_score)"?\(([^()]+)\) AS ', r'SELECT \1 AS ', sql)
        require(n == 1, ("cannot isolate missing argument", sql))
        survey.view(db, probe, apps, var, [], oid, 2)
    return dict(visibleMissing=dict(name=case.routine, callSchema=None, searchPath=["pg_catalog"],
                                    argumentKind="column", argumentOid=oid, columnName="ctid",
                                    relationAlias="d", correlationDepth=0, variadicNotation=False))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected field-notation predecessor")
    base, pending = baseline()
    inputs, syntax, native, reports, before, bindings, checks = [], [], [], [], [], [], []
    new, keep, previous, argument_views = [], [], [], []
    resolved, retained, enriched, by_call, groups = (Counter() for _ in range(5))
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table = notation.setup(db)
        apps = notation.install(db)
        for schema, ctx, cases in batches(table):
            db.execute("SET LOCAL search_path TO " + schema)
            effective, = db.execute("SELECT current_schemas(true)").fetchone()
            require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                    and calls.table_snapshot(db) == ctx["tables"][0], ("changed registry", schema))
            catalog = tmp / f"{schema}.json"
            for offset in range(0, len(cases), 96):
                chunk = cases[offset:offset+96]
                texts = [case.sql for case in chunk]
                rows = calls.replay(binary, catalog, ctx, texts)
                old = calls.replay(prior, catalog, ctx, texts) if prior else None
                for j, (case, row) in enumerate(zip(chunk, rows, strict=True)):
                    index = len(inputs)
                    ident = key(ctx, case.sql)
                    doc = row["static"]
                    group = pending.get(index)
                    prior_doc = prior_report(index, case, doc)
                    code = state(schema, case)
                    observed = calls.observe(db, case.sql)
                    require(observed == calls.observe(db, row["canonical"]) and observed[0] == code,
                            ("changed native result", schema, case, observed, code))
                    status, failure = survey.check(case, doc, code)
                    require((status == "valid" if code == "00000" else
                             status == "invalid" and observed[1] == [] and failure == "postgresql." + code),
                            ("missing decision or precise diagnostic", schema, case, doc))
                    if old:
                        before.append(check_prior(case, ident, observed, row, old[j], group, prior_doc))
                    if group:
                        require(group["sqlstate"] == code and group["category"] == survey.category(case),
                                ("changed deferral group", index, case, group))
                        resolved[code] += 1
                        by_call[case.routine] += 1
                        groups[group["category"]] += 1
                        new.append(ident)
                    else:
                        retained[code] += 1
                        previous.append(prior_doc)
                        keep.append(ident)
                        if prior_doc != doc:
                            enriched[code] += 1
                    if code == "00000":
                        observe = direct_success if group else survey.success
                        bindings.append((ident, observe(db, schema, case, row, observed, apps)))
                    elif code == "42883" and case.form == "direct":
                        witness = missing_argument(db, schema, case, row, apps)
                        argument_views.append((ident, witness))
                        if group:
                            evidence(row, witness)
                    elif case.source == "duplicate":
                        evidence(row, {})
                    if group or prior_doc != doc:
                        checks.append((catalog, row))
                    inputs.append((ident, schema, *case))
                    syntax.append((row["ast"], row["canonical"]))
                    reports.append(doc)
                    native.append(observed)
    size = len(inputs)
    ids = sorted(keep + new)
    sources = len({r[-1] for r in inputs})
    require(size == len(ids) == len(set(ids)) == 1536 and sources == 768
            and fingerprint(ids) == CONTEXTS and fingerprint(inputs) == SOURCES
            and fingerprint(sorted(keep)) == RETAINED_IDS and fingerprint(sorted(new)) == PENDING_IDS,
            "changed field-notation inputs")
    hashes = tuple(map(fingerprint, [native, syntax, bindings, argument_views]))
    require(hashes == (NATIVE, SYNTAX, BINDINGS, ARGUMENTS) and len(bindings) == 405 and len(argument_views) == 14,
            ("changed native or typed observations", hashes, len(bindings), len(argument_views)))
    require(retained == RETAINED and resolved == RESOLVED and enriched == ENRICHED
            and by_call == base["deferredByCall"] and groups == base["deferredByCategory"]
            and fingerprint(previous) == RETAINED_REPORTS and (not prior or fingerprint(before) == BEFORE)
            and len(checks) == len(new) + sum(enriched.values()),
            ("changed previous decisions", retained, resolved, enriched, fingerprint(previous), fingerprint(before)))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg and (not prior or digest(prior) == PRIOR)
            and digest(BASE) == BASE_SHA, "changed parser or baseline during field-notation replay")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), baselineSha256=BASE_SHA, surveyDriverSha256=base["driverSha256"],
                notationDriverSha256=base["notationDriverSha256"], scopeDriverSha256=base["scopeDriverSha256"],
                sharedDriverSha256=base["sharedDriverSha256"], matrixDriverSha256=base["matrixDriverSha256"],
                contexts=size, distinctSources=sources, contextsSha256=CONTEXTS, sourcesSha256=SOURCES,
                retainedContextsSha256=RETAINED_IDS, resolvedContextsSha256=PENDING_IDS, nativeSha256=NATIVE,
                syntaxSha256=SYNTAX, bindingsSha256=BINDINGS, argumentViewsSha256=ARGUMENTS,
                priorReportsSha256=BEFORE, retainedReportsSha256=RETAINED_REPORTS, reportsSha256=fingerprint(reports),
                priorReasons=REASONS, nativeStates=resolved+retained, resolvedStates=resolved, retainedStates=retained,
                resolvedByCall=by_call, resolvedByCategory=groups, enriched=sum(enriched.values()),
                enrichedStates=enriched,
                deferred=0, canonicalStateDifferences=0, priorCanonicalStateDifferences=base["canonicalStateDifferences"],
                typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*len(checks), viewChecks=2*len(bindings),
                argumentViewChecks=2*len(argument_views), rowChecks=2*len(bindings))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "field-notation contexts,", sum(result["resolvedStates"].values()),
          "new decisions,", result["enriched"], "sharper diagnostics")
