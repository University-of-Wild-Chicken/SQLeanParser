#!/usr/bin/env python3
"""Replay PostgreSQL 16 callers as standalone statements with an installed SQL routine.

Keep source locations and generated companions separate. Two pairs of caller
lines repeat exactly the same query under the same definition. Check every
occurrence, but count each registry and SQL text only once in the inventory.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_polymorphic_search_path_cli as source
from audit_polymorphic_target_callers import reports
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import COLLATABLE, TIERS, TYPES, schema
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance, observe


INPUTS = "73cd472d9a958976522576f15b72a4b3e6273dba02f263bc1ad4b079a332d5eb"
CONTEXTS = "d709948c05d4eeb6a486ae3c46d805bbe8f42578ed9ca8fb33a4328b89b28e17"
LOCATIONS = "553a31794110b5289f7cc43a3266ea453afb575245241037f77e26d3f259e1db"
SYNTAX = "2eea7874908e2036a55feee66b84b4c4e0c08b1a0585a5b709bd9086480e18d4"
NATIVE = source.RESULTS
DESCRIPTORS = "e11d025afa78bebe97fba773bf22963b656862ba997b05d6ec8a7f81abe4cce9"
# Lookup reports from the separate declaration-with-caller replay.
LOOKUPS = "8a2b7210f1d511cf7542b0d019dcaa2b9f114ea07bcf88b3f0dd35ced4fb8931"
PRIOR_BINARY = "5ea57e7ac1bb2fabac83227c69d86b72a8c0f31700ebabde9c7e7ab98b5f462b"
PRIOR = "cb43bdeb2872f52fab91567e56992a7532c0669a5bb38de481969dda1396d331"
RETAINED = "5c1887b48824c3f29fc2413f1c360cda7abc40266e4676a81f2ecd344e05dc6c"
# Half-open intervals over the pinned occurrence order. These establish the
# change counts only. PostgreSQL supplies the expected types and SQLSTATEs.
DEFERRED = {i for a, b in [(0, 1), (3, 7), (14, 15), (32, 38), (40, 43), (55, 76), (82, 89),
                            (90, 91), (92, 100), (101, 102), (103, 108), (163, 164), (167, 168), (182, 188)]
            for i in range(a, b)}


def inputs(cases):
    pairs = [(schema(c[3]), c[5]) for c in cases]
    keys = {fingerprint(pair) for pair in pairs}
    require(len(cases) == 188 and len(keys) == 186 and fingerprint(cases) == source.INPUTS
            and fingerprint(pairs) == INPUTS and fingerprint(sorted(keys)) == CONTEXTS, "changed caller inventory")
    return pairs


def programs(binary):
    return inputs(list(source.corpus(binary)))


def locations(cases, pairs):
    rows = source.population(json.loads(source.BASE.read_bytes()), "sql")
    result = [dict(source=rows[c[0]]["source"], definitionLine=rows[c[0]]["line"], callerLine=c[1] or None,
                   contextSha256=fingerprint(pair)) for c, pair in zip(cases, pairs, strict=True)]
    require(fingerprint(result) == LOCATIONS, "changed source locations")
    return result


def replay(args, root, entry):
    index, (catalog, query) = entry
    path = root / f"caller-{index}.json"
    first, left, right = reports(args.binary, path, catalog, query)
    printed = first["canonical"]
    again, contract, checked = reports(args.binary, path, catalog, printed)
    require(again["canonical"] == printed and first["ast"] == again["ast"] and
            (left, right) == (contract, checked), ("different rendered result", query, printed))
    before = []
    if args.prior_binary:
        before = [assurance(args.prior_binary, sql, tier, path)
                  for sql in (query, printed) for tier in ("contract", "checked")]
        require((before[0]["status"] == "unsupported") == (index in DEFERRED), ("changed prior decision", query))
    return [printed, fingerprint(first["ast"])], [left, right, contract, checked], before


def describe(db, definition, query):
    """Preserve typmods and allow procedures without any result fields."""
    from psycopg.pq import DiagnosticField, ExecStatus
    with db.transaction(force_rollback=True):
        db.execute(definition, prepare=False)
        parsed = db.pgconn.prepare(b"", query.encode())
        if parsed.status == ExecStatus.FATAL_ERROR:
            return parsed.error_field(DiagnosticField.SQLSTATE).decode(), None
        require(parsed.status == ExecStatus.COMMAND_OK, (query, parsed.status))
        result = db.pgconn.describe_prepared(b"")
        require(result.status == ExecStatus.COMMAND_OK, (query, result.status))
        return "00000", [[result.fname(i).decode(), db.execute(
            "SELECT format_type(%s::oid,%s)", (result.ftype(i), result.fmod(i))).fetchone()[0]]
            for i in range(result.nfields)]


def native(db, definition, query):
    parsed, fields = describe(db, definition, query)
    observed = observe(db, definition, query)
    state = observed["sqlstate"]
    if parsed != "00000":
        require(state == parsed, ("different binding error", query, parsed, state))
        phase = "parse"
    elif state == "00000":
        phase = "success"
    else:
        # Both array_to_set definitions expose a point field at Parse time.
        # Only the non-strict definition is checked for inlining by the planner.
        require(state == "42P13", ("unexpected post-analysis error", query, observed))
        plan = observe(db, definition, "EXPLAIN " + query)
        require(plan["sqlstate"] in ("00000", state), (query, plan))
        phase = "plan" if plan["sqlstate"] == state else "execute"
    return [state, observed.get("fields"), observed.get("rows")], [parsed, fields], phase


def columns(fields):
    return [[c["name"], TYPES.get(c["type"], c["type"])] for c in fields]


def verify(case, pair, observation):
    i, line, _, _, name, query = case
    left, right = pair[:2]
    (state, _, _), (_, fields), phase = observation
    detail = (i, line, query, observation, left)
    require(left["externalConditions"] and {k: v for k, v in left.items() if k not in TIERS} ==
            {k: v for k, v in right.items() if k not in TIERS}, detail)
    slot, = left["targetList"]["targets"] if "targetList" in left else [left]
    lookup = slot["routineLookup"]
    require(lookup["name"] == name and lookup["schema"] == "public" and
            lookup["searchPath"] == ["pg_catalog", "public"] and f'"public"."{name}"(' in lookup["qualifiedCall"]
            and slot["namedCall"], detail)
    if state == "00000":
        require((left["status"], right["status"]) == ("valid", "checked") and
                left["evidence"] == "declarative-derivation" and right["evidence"] == "checker-acceptance"
                and left["typePrecision"] == "exact" and right["typePrecision"] == "family"
                and slot["namedCall"]["stage"] == "bound" and columns(left["outputColumns"]) == fields
                and left["outputCollations"] == ["default" if t in COLLATABLE else None for _, t in fields], detail)
        require(("procedureCall" in left) if query.startswith("CALL") else left["catalogUnchanged"], detail)
    else:
        require((left["status"], right["status"]) == ("invalid", "rejected") and
                left["evidence"] == right["evidence"] == "none" and "outputColumns" not in left
                and left["diagnostic"]["code"] == "postgresql." + state, detail)
        if phase != "parse":
            require(phase == {(73, 542): "execute", (74, 557): "plan"}.get((i, line)) and
                    columns(left["recordCall"]["visibleColumns"]) == fields and
                    left["recordMismatch"] == dict(index=0, source="integer", target="point", sqlstate=state), detail)
    return lookup


def controls(binary, path, cases):
    count = 0
    for i, line, _, stored, _, query in cases:
        if (i, line) not in {(53, 665), (57, 942), (73, 542)}:
            continue
        duplicate, hidden = schema(stored), schema(stored)
        duplicate["routineRegistry"]["definitions"].append(stored)
        hidden["routineRegistry"]["searchPath"] = ["pg_catalog"]
        for catalog in (duplicate, hidden, dict(schema(stored), routineNamedCall=query)):
            _, left, right = reports(binary, path, catalog, query)
            require(left["status"] == "unsupported" and right["status"] == "rejected" and all(
                doc["evidence"] == "none" and not ({"targetList", "routineLookup", "namedCall"} & doc.keys())
                for doc in (left, right)), ("unexpected registry selection", query, left, right))
            count += 1
    require(count == 9, "missing controls")
    return count


def run(args, root):
    parser, server = digest(args.binary), digest(args.local_bin / "postgres")
    require(not args.prior_binary or digest(args.prior_binary) == PRIOR_BINARY, "wrong predecessor")
    cases = list(source.corpus(args.binary))
    pairs = inputs(cases)
    sites = locations(cases, pairs)
    boundaries = controls(args.binary, root / "control.json", cases)
    syntax, lookups, observations, descriptors, hashes, before, retained = [], [], [], [], [], [], []
    decisions, occurrences, phases, cohorts = {}, Counter(), Counter(), {"source": Counter(), "generated": Counter()}
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        db.execute("SET search_path TO public")
        require(db.info.server_version == 160015 and db.execute("SELECT current_schemas(true)").fetchone()[0]
                == ["pg_catalog", "public"], "expected PostgreSQL 16.15 with pg_catalog before public")
        replays = pool.map(lambda entry: replay(args, root, entry), enumerate(pairs))
        for j, (case, location, data) in enumerate(zip(cases, sites, replays, strict=True)):
            _, line, forms, stored, _, query = case
            tree, docs, prior = data
            outcome = native(db, forms[0], query)
            require(outcome == native(db, stored, tree[0]), ("changed native caller", query, tree[0]))
            lookups.append(verify(case, docs, outcome))
            observation, descriptor, phase = outcome
            syntax.append(tree)
            observations.append(observation)
            descriptors.append(descriptor)
            hashes.append(fingerprint(docs))
            before.append(prior)
            if j not in DEFERRED:
                retained.append([j, docs])
            change = ("resolved" if j in DEFERRED else "retained") + docs[0]["status"].capitalize()
            occurrences[change] += 1
            phases[phase] += 1
            cohorts["source" if line else "generated"][change] += 1
            decision = dict(sqlstate=observation[0], change=change, phase=phase, reportsSha256=hashes[-1])
            key = location["contextSha256"]
            require(decisions.setdefault(key, decision) == decision, ("different repeated caller", query))
        require(not db.execute("SELECT 1 FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall(),
                "unexpected persistent installation")
    require(fingerprint(observations) == NATIVE and fingerprint(descriptors) == DESCRIPTORS, "changed native results")
    require(fingerprint(syntax) == SYNTAX and fingerprint(lookups) == LOOKUPS, "changed syntax or routine selection")
    require(fingerprint(retained) == RETAINED and (not args.prior_binary or fingerprint(before) == PRIOR),
            "different predecessor reports")
    counts = Counter(v["change"] for v in decisions.values())
    require(counts == dict(resolvedValid=60, resolvedInvalid=6, retainedValid=87, retainedInvalid=33)
            and occurrences == counts + Counter(retainedValid=2) and cohorts["generated"] == {"resolvedValid": 29}
            and phases == dict(success=149, parse=37, plan=1, execute=1), (counts, occurrences, cohorts, phases))
    require(digest(args.binary) == parser and digest(args.local_bin / "postgres") == server and
            (not args.prior_binary or digest(args.prior_binary) == PRIOR_BINARY), "executables changed")
    states = Counter(v["sqlstate"] for v in decisions.values())
    return dict(binarySha256=parser, postgresSha256=server, serverVersion=160015,
                driverSha256=digest(Path(__file__)), generatorSha256=digest(Path(source.__file__)),
                priorBinarySha256=PRIOR_BINARY, priorSha256=PRIOR, retainedSha256=RETAINED,
                inputsSha256=INPUTS, contextsSha256=CONTEXTS, locationsSha256=LOCATIONS, locations=sites,
                nativeSha256=NATIVE, descriptorsSha256=DESCRIPTORS, syntaxSha256=SYNTAX, lookupsSha256=LOOKUPS,
                reportsSha256=fingerprint(hashes), contexts=len(decisions), distinctSources=len({q for _, q in pairs}),
                installations=len({c[3] for c in cases}), occurrences=len(cases), occurrenceCounts=occurrences,
                occurrenceStates=Counter(x[0] for x in observations), occurrencePhases=phases, cohorts=cohorts,
                decisions=decisions, boundaryControls=boundaries, counts=counts, sqlstates=states, staticStates=states,
                resolvedStates=Counter(v["sqlstate"] for v in decisions.values() if v["change"].startswith("resolved")))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--report-json", type=Path)
    cli.add_argument("--jobs", type=int, default=3)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Installed source calls", result["occurrences"], "occurrences", result["contexts"],
          "distinct contexts", result["counts"], result["occurrencePhases"])
