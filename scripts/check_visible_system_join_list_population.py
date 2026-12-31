#!/usr/bin/env python3
"""Recount FROM lists in direct queries and routine bodies against the explicit joins."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_join_population as previous
import check_visible_system_join_list_bodies_cli as bodies
import check_visible_system_join_lists_cli as lists
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key
from check_visible_system_argument_population import read

CONTEXTS = "873cbf910aea806303e531a9d0a992708add8a38e2a2190f78c6c5e316fa56d2"
SOURCES = "257744120c7ee3ff81d48cf99295024ab5fd377b25d838bd4fd5120b1892af26"
CONTROLS = "73425b906021f76f6423bc2540ba738e4e5fc3d6f18f01669cf9be964152618d"
RETAINED = "0c8ae463b52af5953bbbb0d6ba57f61dd4847a75def0ee3f9c383e8caedf50ef"
MIXED_RETAINED = "978d7125966309630d2f8e6a1c23551704ce2a26cdbf98f47f21179b59c280d1"


def check_controls(table, doc, base, boundary, primary, population):
    # These probes were separate from the explicit joins. Exactly the
    # formerly deferred commas are now part of the direct replay.
    ctx, = [c for sig, c, _ in lists.joins.batches(table)
            if sig == "anyelement" and c["routineRegistry"]["searchPath"] == ["public"]]
    probes = [(label, key(ctx, sql)) for attr in lists.calls.TYPES
              for label, sql, _, _ in lists.survey.joins.scope_programs(attr)]
    ids = {k for _, k in probes}
    included = {k for label, k in probes if label == "comma"}
    require(len(probes) == len(ids) == boundary["contexts"] == 18
            and fingerprint(sorted(ids)) == boundary["contextsSha256"]
            and boundary["deferredStates"] == {"42702": 6} and boundary["canonicalStateDifferences"] == 6
            and len(included) == boundary["deferred"] == 6 and included == ids & primary == ids & population
            and sorted(included) == base["scopeControlIds"] == doc["scopeControlIds"]
            and fingerprint(sorted(included)) == CONTROLS and base["additionalContexts"] == len(primary - included),
            "changed scope controls or duplicate comma cases")
    return sorted(included)


def check_driver(driver, doc, base, binary):
    require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == base["postgresSha256"]
            and doc["binarySha256"] == binary and doc["priorBinarySha256"] == driver.PRIOR == lists.PRIOR
            and doc["driverSha256"] == digest(Path(driver.__file__))
            and doc["matrixDriverSha256"] == digest(Path(lists.matrix.__file__))
            and doc["surveyDriverSha256"] == base["driverSha256"]
            and doc["joinDriverSha256"] == digest(Path(lists.joins.__file__)),
            (driver.__name__, "mixed replay artifacts"))


def check_direct(table, doc, base, mixed):
    programs = lists.mixed_programs if mixed else lists.survey.programs
    inputs = [(key(ctx, sql), schema, attr, label, sql)
              for schema, ctx, items in lists.batches(table, programs) for attr, label, sql in items]
    retained, resolved, forms, kept = Counter(), Counter(), {}, []
    for ident, schema, _, label, _ in inputs:
        state = lists.ERRORS.get(label, "00000" if schema == "public" else "42883")
        if label in ("on", "qualified", "validOn", "outside"):
            retained[state] += 1
            kept.append(ident)
        else:
            resolved[state] += 1
        forms.setdefault(label, Counter())["valid" if state == "00000" else "invalid"] += 1
    states = resolved + retained
    reasons = {"system_column": 72} if mixed else lists.REASONS
    require(doc["contexts"] == len(inputs) == (96 if mixed else 168)
            and doc["distinctSources"] == (48 if mixed else 84)
            and len(kept) == 24 and fingerprint(sorted(kept)) == (MIXED_RETAINED if mixed else RETAINED)
            and states == doc["nativeStates"] == (lists.MIXED_STATES if mixed else lists.STATES)
            and doc["priorReasons"] == reasons and sum(reasons.values()) == sum(resolved.values())
            and doc["sourcesSha256"] == fingerprint(inputs) == (lists.MIXED_SOURCES if mixed else lists.SOURCES)
            and doc["nativeSha256"] == (lists.MIXED_NATIVE if mixed else lists.NATIVE)
            and doc["syntaxSha256"] == (lists.MIXED_SYNTAX if mixed else lists.SYNTAX)
            and doc["bindingsSha256"] == (lists.MIXED_BINDINGS if mixed else lists.BINDINGS)
            and doc["viewsSha256"] == (lists.MIXED_VIEWS if mixed else lists.VIEWS)
            and doc["priorReportsSha256"] == (lists.MIXED_BEFORE if mixed else base["reportsSha256"]),
            ("changed join-list evidence", mixed))
    require(doc["byForm"] == forms and doc["innerCallChecks"] == 12
            and doc["viewChecks"] == 2 * states["00000"] and doc["qualifiedViewChecks"] == 2 * states["42883"]
            and doc["rowChecks"] == doc["viewChecks"] + doc["qualifiedViewChecks"]
            and doc["priorCanonicalStateDifferences"] == (48 if mixed else 120),
            ("changed form or stored-view counts", mixed))
    if not mixed:
        require(doc["baselineSha256"] == lists.BASE_SHA and doc["contextsSha256"] == base["contextsSha256"]
                and doc["sharedDriverSha256"] == digest(Path(lists.calls.__file__))
                and resolved == base["deferredStates"] and retained == base["decidedStates"]
                and doc["syntaxSha256"] != base["syntaxSha256"], "changed survey decisions")
    return [(k, sql) for k, _, _, _, sql in inputs], resolved, retained


def check_bodies(table, doc):
    require(doc["joinBodyDriverSha256"] == digest(Path(bodies.joined.__file__))
            and doc["bodyDriverSha256"] == digest(Path(bodies.joined.bodies.__file__))
            and doc["stockBodyDriverSha256"] == digest(Path(bodies.joined.bodies.stock.__file__))
            and doc["groupingBodyDriverSha256"] == digest(Path(bodies.grouped.__file__))
            and doc["sourcesSha256"] == bodies.SOURCES == fingerprint(list(bodies.inventory(table)))
            and doc["bindingsSha256"] == bodies.BINDINGS and doc["viewsSha256"] == bodies.VIEWS
            and doc["syntaxSha256"] == bodies.SYNTAX and doc["nativeSha256"] == bodies.NATIVE
            and doc["priorReportsSha256"] == bodies.BEFORE and doc["priorReasons"] == bodies.REASONS
            and doc["priorSyntaxSha256"] == bodies.PRIOR_SYNTAX != bodies.SYNTAX
            and doc["priorNativeSha256"] == bodies.PRIOR_NATIVE != bodies.NATIVE, "changed join-list body evidence")
    # Registration succeeds even when a PL/pgSQL routine fails on use.
    # A DO block executes its PERFORM immediately.
    rows, stages, native, states, shifts = [], Counter(), Counter(), Counter(), Counter()
    for ctx, items in bodies.inventory(table):
        public = "public" in ctx["routineRegistry"]["searchPath"]
        for _, label, kind, sql in items:
            rows.append((key(ctx, sql), sql))
            state = "42702" if label in bodies.AMBIGUOUS else "42703" if label in bodies.HIDDEN else (
                "00000" if public else "42883")
            if state != "42703":
                shifts[state + "->42703"] += 1
            states[state] += 1
            stages[kind + "/" + state] += 1
            if kind.startswith("plpgsql"):
                native["plpgsql-creation/00000"] += 2
                native["plpgsql-first-use/" + state] += 2
            else:
                native[("do/" if kind == "do" else "sql-creation/") + state] += 2
    require(sum(bodies.REASONS.values()) == len(rows) == 1296 and doc["distinctSources"] == 648
            and doc["descriptorChecks"] == 144 and doc["viewChecks"] == 72 and states == bodies.STATES
            and doc["stages"] == stages and len(stages) == 36 and doc["nativeStages"] == native
            and doc["priorCanonicalChecks"] == len(rows) and doc["priorCanonicalShifts"] == shifts == bodies.SHIFTS
            and doc["priorCanonicalStateDifferences"] == sum(shifts.values()) == 972
            and doc["priorConflictingAstGroups"] == 216 and doc["conflictingAstGroups"] == 0,
            "changed join-list body stage or printing outcomes")
    return rows, states, Counter()


def replay_reports(binary, table, direct, embedded):
    """Independently match a live candidate to the three archived report hashes."""
    require(digest(binary) == direct["binarySha256"], "wrong replay binary")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "registry.json"
        for programs, doc in ((lists.survey.programs, direct), (lists.mixed_programs, direct["mixedInputs"])):
            reports = []
            for _, ctx, items in lists.batches(table, programs):
                rows = lists.calls.replay(binary, path, ctx, [sql for _, _, sql in items])
                reports.extend(r["static"] for r in rows)
            require(fingerprint(reports) == doc["reportsSha256"], ("changed SELECT reports", programs.__name__))
        # The body driver exercised both direct tiers. Recover the expected
        # checked contract from each typed script result without invoking
        # thousands of single-statement CLI processes a second time.
        reports = []
        for ctx, items in bodies.inventory(table):
            for pair in bodies.replay(binary, path, ctx, items):
                for row in pair:
                    contract = bodies.body_contract(row["static"])
                    if contract["status"] == "valid":
                        checked = dict(contract, status="checked", assurance="executable",
                                       typePrecision="family", evidence="checker-acceptance")
                    else:
                        require(contract["status"] == "invalid", row["source"])
                        checked = dict(contract, status="rejected", assurance="executable")
                    if "creationAssurance" in contract:
                        checked["creationAssurance"] = dict(contract["creationAssurance"], assurance="executable")
                    reports.append((row["static"], contract, checked))
        require(fingerprint(reports) == embedded["reportsSha256"], "changed routine body reports")
    require(digest(binary) == direct["binarySha256"], "replay binary changed")


def inventory_and_counts(folder, binary=None):
    predecessor = lists.BASE.parent
    require(digest(lists.BASE) == lists.BASE_SHA, "join-list baseline changed")
    old, old_sql, summary = previous.inventory_and_counts(predecessor)
    require(summary == read(predecessor, "population") and len(old) == 186735, "predecessor totals changed")
    base = read(predecessor, "system-join-lists")
    reasons = Counter(entry["code"] for forms in base["bySearchPath"].values()
                      for entry in forms.values() if entry["status"] == "unsupported" for _ in lists.calls.TYPES)
    require(base["driverSha256"] == digest(Path(lists.survey.__file__))
            and base["binarySha256"] == lists.PRIOR == read(predecessor, "visible-system-joins")["binarySha256"]
            and base["serverVersion"] == 160015 and base["sourcesSha256"] == lists.SOURCES
            and base["nativeSha256"] == lists.NATIVE and reasons == lists.REASONS
            and base["contexts"] == 168 and base["deferred"] == 144 and base["canonicalStateDifferences"] == 120,
            "changed join-list survey")
    table, = read(lists.survey.joins.grouped.BASE.parent, "visible-system-row-calls")["context"]["tables"]
    direct = read(folder, "visible-system-join-lists")
    embedded = read(folder, "visible-system-join-list-bodies")
    current = direct["binarySha256"]
    require(current != lists.PRIOR and re.fullmatch("[0-9a-f]{64}", current), "expected a new parser")
    check_driver(lists, direct, base, current)
    check_driver(bodies, embedded, base, current)
    seen, texts, groups, primary = set(), set(), {}, set()
    resolved, retained = Counter(), Counter()
    shifts = 0
    for name, doc, (rows, new, same) in (
        ("visible-system-join-lists", direct, check_direct(table, direct, base, False)),
        ("visible-system-join-lists-mixed", direct["mixedInputs"], check_direct(table, direct["mixedInputs"], base, True)),
        ("visible-system-join-list-bodies", embedded, check_bodies(table, embedded)),
    ):
        ids = {ident for ident, _ in rows}
        sources = {sql for _, sql in rows}
        size = len(ids)
        key_hash = fingerprint(sorted(ids))
        require(size == len(rows) == doc["contexts"] == sum(new.values()) + sum(same.values())
                and doc["contextsSha256"] == key_hash and len(sources) == doc["distinctSources"]
                and ids.isdisjoint(old | seen) and doc["resolvedStates"] == new and doc.get("retainedStates", {}) == same
                and doc["nativeChecks"] == doc["typedChecks"] == 2 * size and doc["assuranceChecks"] == 4 * size
                and doc["deferred"] == doc["canonicalStateDifferences"] == 0
                and re.fullmatch("[0-9a-f]{64}", doc["reportsSha256"]) and doc["reportsSha256"] != doc["priorReportsSha256"],
                (name, "duplicate inputs or changed checks"))
        if doc is direct:
            primary = ids
        groups[name] = dict(contexts=size, contextsSha256=key_hash, distinctSources=len(sources),
                            resolvedStates=new, retainedStates=same)
        seen.update(ids)
        texts.update(sources)
        resolved.update(new)
        retained.update(same)
        shifts += doc["priorCanonicalStateDifferences"]
    require(len(seen) == 1560 and fingerprint(sorted(seen)) == CONTEXTS and len(texts) == 780
            and fingerprint(sorted(texts)) == SOURCES and texts.isdisjoint(old_sql)
            and sum(resolved.values()) == 1512 and sum(retained.values()) == 48 and shifts == 1140,
            "changed join-list population")
    overlap = check_controls(table, direct, base, summary["separateScopeControls"], primary, old | seen)
    if binary:
        replay_reports(binary, table, direct, embedded)
    reports = fingerprint([d["reportsSha256"] for d in (direct, direct["mixedInputs"], embedded)])
    prior = summary["combined"]
    combined = dict(contexts=len(old | seen), distinctSources=len(old_sql | texts),
                    resolved=prior["resolved"] + sum(resolved.values()), retained=prior["retained"] + sum(retained.values()),
                    resolvedStates=Counter(prior["resolvedStates"]) + resolved)
    require(combined["contexts"] == combined["resolved"] + combined["retained"]
            and sum(combined["resolvedStates"].values()) == combined["resolved"], "combined replay changed")
    return old | seen, old_sql | texts, dict(
        contexts=len(seen), contextsSha256=CONTEXTS, distinctSources=len(texts), groups=groups,
        resolved=sum(resolved.values()), resolvedStates=resolved, retained=sum(retained.values()), retainedStates=retained,
        deferred=0, combined=combined, reportsSha256=reports,
        priorCanonicalStateDifferences=shifts, canonicalStateDifferences=0,
        includedScopeControls=len(overlap), scopeControlIds=overlap,
        **{name: value for name, value in summary.items() if name.startswith("separate")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--binary", type=Path, help="recompute report hashes using this parser")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = inventory_and_counts(args.reports, args.binary)[2]
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "join-list contexts,", result["resolved"], "new,", result["retained"], "retained")
