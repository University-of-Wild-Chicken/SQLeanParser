#!/usr/bin/env python3
"""Count unique standalone SQL inputs with exactly their supplied routine registries.

Invocation checks submitted together with CREATE use a separate API
contract. Keep them outside the standalone population. Every driver
must agree on parser and PostgreSQL binaries and on the input inventory.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_polymorphic_target_callers as upstream
import check_registered_invocations_cli as invocations
import check_registered_polymorphic_callers_cli as generated
import check_registered_ranges_cli as ranges
import check_registered_sql_targets_cli as targets
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def programs(binary, tmp):
    def public(entries):
        return [(dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[s])), q)
                for s, q, _ in entries]

    groups = {}
    sql = list(targets.programs(binary))
    groups["sqlTargets"] = public(sql)
    sets = ranges.programs(binary)
    groups["ranges"] = public([row for rows in sets.values() for row in rows])
    pairs = invocations.corpus.reviewed(binary, tmp)
    groups["invocations"] = [(dict(tables=[], routineRegistry=p["registry"]), p[key])
                             for p in pairs for key in ("query", "qualified")]
    batch = list(generated.cases())
    groups["generated"] = [(generated.inputs(binary, c)[0], c["caller"]) for c in batch]
    user = list(upstream.programs())
    groups["upstream"] = public([(upstream.installed_definition(binary, c)[1], c["caller"], None)
                                 for c in user])
    return groups, dict(sqlTargets=fingerprint([(s, q) for s, q, _ in sql]),
                        ranges=fingerprint([(s, q) for rows in sets.values() for s, q, _ in rows]),
                        invocations=fingerprint(pairs), generated=fingerprint(batch), upstream=fingerprint(user))


def distinct(groups):
    seen, sql, summaries = {}, set(), {}
    for name, rows in groups.items():
        keys = {fingerprint([schema, q]): q for schema, q in rows}
        overlap = Counter(seen[key] for key in keys if key in seen)
        for key, text in keys.items():
            seen.setdefault(key, name)
            sql.add(text)
        summaries[name] = dict(occurrences=len(rows), contexts=len(keys), earlierGroups=overlap,
                               distinctSources=len(set(keys.values())), contextsSha256=fingerprint(sorted(keys)))
    return dict(contexts=len(seen), distinctSources=len(sql), contextsSha256=fingerprint(sorted(seen)),
                groups=summaries)


DRIVERS = {
    "sqlTargets": (targets, "registered-sql-targets"),
    "ranges": (ranges, "registered-ranges"),
    "invocations": (invocations, "registered-invocations"),
    "generated": (generated, "registered-polymorphic-callers"),
    "upstream": (upstream, "polymorphic-target-callers"),
}


def validate(binary, pg, reports, counts, inputs):
    require(counts["contextsSha256"] == "6322fafbac4b81322114b84cc984e231690dde01446a6b43a2e8f3aaab3c0c9d"
            and counts["groups"]["upstream"]["earlierGroups"] == {"sqlTargets": 3}
            and counts["distinctSources"] == 1937, ("changed catalog/query inventory", counts))
    for key, (module, name) in DRIVERS.items():
        doc = reports[key]
        require(doc["binarySha256"] == binary and doc["postgresSha256"] == pg and
                doc["driverSha256"] == digest(Path(module.__file__)) and doc["serverVersion"] == 160015,
                ("inconsistent executable or driver", name))
        metric = {"upstream": "pairs", "generated": "pairs"}.get(key, "contexts")
        require(doc[metric] == counts["groups"][key]["contexts"] and
                doc["callsSha256" if key == "invocations" else "inputsSha256"] == inputs[key],
                ("different standalone population", name))
    require(reports["invocations"]["contextsSha256"] == counts["groups"]["invocations"]["contextsSha256"]
            and reports["invocations"]["nativeSha256"] == invocations.corpus.NATIVE, "different invocations")
    require(reports["ranges"]["nativeSha256"] == ranges.NATIVE and
            reports["sqlTargets"]["nativeSha256"] == targets.NATIVE and
            reports["generated"]["nativeSha256"] == generated.NATIVE, "changed native results")
    require(reports["upstream"]["standalone"] == reports["upstream"]["invocation"] == {"valid": 6}
            and reports["upstream"]["registeredSpellings"] == 12
            and reports["upstream"]["registrationControls"] == 14, "upstream caller remained open")
    states = Counter(reports["sqlTargets"]["sqlstates"])
    states.update(reports["ranges"]["sqlstates"])
    states.update(reports["invocations"]["resolvedStates"])
    extra = reports["generated"]
    # Two well-typed PL/pgSQL calls overflow at execution. Count their
    # static decisions separately from those execution observations.
    require(extra["standalone"] == {"valid": 70, "invalid": 60} and
            extra["staticallyValidWithExecutionError"] == {"22003": 2}, "changed execution-only errors")
    generated_states = Counter(extra["nativeStates"])
    require(generated_states.pop("22003") == 2, "wrong overflow count")
    generated_states["00000"] += 2
    states.update(generated_states)
    # Three SQL examples also appear in the SQL target cohort. The remaining
    # upstream callers are independently checked, successful PL/pgSQL calls.
    overlap = counts["groups"]["upstream"]["earlierGroups"]
    states["00000"] += reports["upstream"]["standalone"]["valid"] - sum(overlap.values())
    require(sum(states.values()) == counts["contexts"] == 2467 and states == {
        "00000": 1383, "22P02": 2, "42601": 144, "42701": 38, "42704": 8, "42804": 124,
        "42883": 604, "42P01": 2, "42P10": 82, "42P13": 77, "42P16": 2, "54023": 1,
    }, ("incorrect population", states))
    return dict(counts, valid=states["00000"], invalid=counts["contexts"] - states["00000"],
                staticStates=states, binarySha256=binary, postgresSha256=pg, serverVersion=160015,
                driverSha256=digest(Path(__file__)), inputsSha256=inputs,
                reportsSha256={name: fingerprint(reports[key]) for key, (_, name) in DRIVERS.items()})


def run(args, tmp):
    binary = digest(args.binary)
    groups, inputs = programs(args.binary, tmp)
    counts = distinct(groups)
    require(digest(args.binary) == binary, "parser changed during enumeration")
    reports = {k: json.loads((args.reports / (name + ".json")).read_bytes()) for k, (_, name) in DRIVERS.items()}
    upstream_pairs = [(d["routineRegistry"]["definitions"][0], q) for d, q in groups["upstream"]]
    require([(row["installed"], row["caller"]) for row in reports["upstream"]["findings"]] == upstream_pairs,
            "different upstream installation")
    return validate(binary, digest(args.local_bin / "postgres"), reports, counts, inputs)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--reports", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder) / "input.json")
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Distinct standalone callers", result["contexts"], "valid", result["valid"], "invalid", result["invalid"])
