#!/usr/bin/env python3
"""Compare SQL programs, cast projections and collation controls on two executables."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_scalar_coercion_calls as screen
import check_collated_cast_inputs_cli as collated
import check_format_coercions_cli as formats
import check_scalar_cast_paths_cli as paths
import check_trig_coercions_cli as trig
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR = "e54e0d547ddacb2c1a89864e056c653f26d353299b0aa44c16827cd34dced8e7"
SOURCES = "d88b1d9c94d4fbce07d0f3a7facabe327d52ca9b63d88ee5337a069994f0c85a"
SYNTAX = "9f430e378702a1c81bb2f67c350bf9c09ee4faeb727dd39964332471299bb455"
PENDING = "6f733fb514ef20b9aab67d2bb7347dd4ef5f2ad84655d36fd6ad398b2f04b969"
DECISIONS = "5567ecbc19d53d992269cac774c6240cc876698134b5efb00990d9060573da29"
BEFORE = {
    ("fresh", "source"): "940d962f6b5e3a1703d0399e28cbbe88c79fbd357320913604e428c434c12ba6",
    ("fresh", "canonical"): "572342f5a2cfe73a20cd46e7738dc917f4d3abeb7e786a999e535bebe3c574a9",
    ("explicit", "source"): "21b8a340cf594a7a302fb63c1fac13a4077bd38b73fb69bb7d090ae8fc134e58",
    ("explicit", "canonical"): "f0a9bc64920d4165c43326b851a7a180ab3ae4f7547f8f31c5eb07853f5f3ad3",
}


def population():
    kinds, shared = {}, {}
    for module, count in ((screen, 192), (formats, 1280), (trig, 2576)):
        items = list(module.cases())
        current = {sql: kind for *_, kind, sql in items}
        overlap = current.keys() & kinds.keys()
        require(len(items) == len(current) == count and all(current[q] == kinds[q] for q in overlap),
                ("program or context changed", module.__name__))
        shared[module.__name__] = len(overlap)
        kinds.update(current)
    require(list(shared.values()) == [0, 96, 96] and len(kinds) == 3856 and
            fingerprint(sorted(kinds)) == SOURCES, "coercion sample changed")
    return kinds, shared


def decision(value):
    return value["status"], value.get("diagnostic", {}).get("code", "")


def compare(kinds, before, after):
    pending, decisions = [], []
    results, codes = Counter(), Counter()
    for sql, a, b in zip(sorted(kinds), before, after, strict=True):
        kind = kinds[sql]
        body = kind.startswith("plpgsql")
        if body:
            require(a["status"] == b["status"] == "valid" and a == dict(b, bodyAssurance=a["bodyAssurance"]),
                    ("registration drift", sql))
            a, b = a["bodyAssurance"], b["bodyAssurance"]
        if kind == "do":
            require(a["inlineCompilation"] == b["inlineCompilation"], ("compilation drift", sql))
        old, new = decision(a), decision(b)
        decisions.append((old, new))
        require(new[0] in ("valid", "invalid"), ("deferred", sql))
        if old[0] == "unsupported":
            pending.append(sql)
            codes[new[1] or "00000"] += 1
            results["/".join(("body" if body else "statement", old[1], new[0]))] += 1
        elif a == b:
            results["unchanged"] += 1
        elif old == new:
            require(kind == "select" and a.get("externalConditions") and
                    all(a.get(k) == b.get(k) for k in ("outputColumns", "outputCollations", "typePrecision")),
                    ("changed descriptor", sql, a, b))
            results["evidence"] += 1
        else:
            require("to_date(" in sql and old == ("invalid", "function_signature")
                    and new == ("invalid", "postgresql.42883"), ("unexpected change", sql, a, b))
            results["diagnostic"] += 1
    require(len(pending) == 2359 and fingerprint(pending) == PENDING and fingerprint(decisions) == DECISIONS,
            "different deferred inputs, verdicts or SQLSTATEs")
    return dict(transitions=results, newDecisions=codes, priorReportsSha256=fingerprint(before),
                reportsSha256=fingerprint(after), decisionsSha256=DECISIONS)


def cast_population(kinds):
    # Reuse the exact pg_type vectors whose selected function OIDs are
    # checked by the native cast driver. A source occurs once per cohort.
    require(digest(paths.FIXTURE) == paths.SELECTIONS, "cast fixture changed")
    with paths.FIXTURE.open() as stream:
        vectors = [(r["name"], r["arguments"].split(",")) for r in csv.DictReader(stream, delimiter="\t")]
    casts = [q for *_, q in paths.cases(vectors)]
    controls = list(collated.cases())
    queries = [r.sql for r in controls]
    require(fingerprint(casts) == paths.SOURCES and fingerprint(controls) == collated.SOURCES,
            "cast sources changed")
    all_sql = set(kinds).union(casts, queries)
    require(len(all_sql) == len(kinds) + len(casts) + len(queries) == 5244, "overlapping sources")
    return casts, controls, fingerprint(sorted(all_sql))


def compare_projections(prior, binary, path, mode, schema, casts, controls):
    before_collated = {
        "fresh": "edea7b36748d677c4bd81e78a084bc9f6793e04649a14ae1766a6fb1809f4c6a",
        "explicit": "bdeb2138e073fe6b96595a3762e993b241cc96e95eed98a354c4576face650cf",
    }
    results = {}
    for name, forms, syntax, earlier in (
            ("casts", casts, paths.SYNTAX, paths.BEFORE[mode]),
            ("collations", [r.sql for r in controls], collated.SYNTAX, before_collated[mode])):
        for spelling in ("source", "canonical"):
            left, right = [typed(exe, path, forms, schema) for exe in (prior, binary)]
            for rows in (left, right):
                require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == syntax,
                        ("changed projection syntax", name, mode, spelling))
            old, new = [[r["static"] for r in rows] for rows in (left, right)]
            require(fingerprint(old) == earlier, ("prior projections changed", name, mode, spelling))
            counts = Counter()
            corrected = []
            for i, (a, b) in enumerate(zip(old, new, strict=True)):
                counts[a["status"] + "/" + b["status"]] += 1
                if name == "collations":
                    case = controls[i]
                    status = "unsupported" if case.pending else "valid" if case.state == "00000" else "invalid"
                    require(b["status"] == status, (case, b))
                    if status == "invalid":
                        require(b["diagnostic"]["code"] == "postgresql." + case.state, (case, b))
                        if a["status"] == "valid":
                            corrected.append(dict(sql=case.sql, sqlstate=case.state))
                elif a["status"] == "unsupported":
                    require(b["status"] == "valid", (forms[i], b))
                else:
                    require(decision(a) == decision(b), ("lost projection", forms[i]))
                if a["status"] == b["status"] == "valid":
                    require(all(a[k] == b[k] for k in ("outputColumns", "outputCollations")),
                            ("changed output", forms[i]))
            report = dict(priorReportsSha256=earlier, reportsSha256=fingerprint(new),
                          transitions=counts, corrected=corrected)
            require(results.setdefault(name, report) == report, ("projection spelling drift", mode, name))
            forms = [r["canonical"] for r in left]
    require(len(results["collations"]["corrected"]) == 5, "changed collated input corrections")
    return results


def audit(binary, prior, path):
    start = digest(binary)
    require(digest(prior) == PRIOR, "wrong prior binary")
    kinds, shared = population()
    casts, controls, union_hash = cast_population(kinds)
    profiles, projections = {}, {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        forms = sorted(kinds)
        profiles[mode] = {}
        for spelling in ("source", "canonical"):
            before, after = [typed(exe, path, forms, schema) for exe in (prior, binary)]
            for rows in (before, after):
                require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX,
                        ("syntax drift", mode, spelling))
            old = [r["static"] for r in before]
            require(fingerprint(old) == BEFORE[mode, spelling], ("prior drift", mode, spelling))
            profiles[mode][spelling] = compare(kinds, old, [r["static"] for r in after])
            forms = [r["canonical"] for r in before]
        projected = compare_projections(prior, binary, path, mode, schema, casts, controls)
        resolved = sum(profiles[mode]["source"]["newDecisions"].values())
        resolved += sum(entry["transitions"]["unsupported/" + verdict]
                        for entry in projected.values() for verdict in ("valid", "invalid"))
        require(resolved == (3530 if mode == "fresh" else 2943), ("new decisions", mode, resolved))
        projections[mode] = dict(newDecisionsAcrossSuites=resolved, **projected)
    require(digest(binary) == start and digest(prior) == PRIOR, "changed parser during replay")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (screen, formats, trig, paths, collated)},
                disjointSources=len(kinds) + len(casts) + len(controls), unionSha256=union_hash, projections=projections,
                uniqueSources=len(kinds), sharedWithEarlierSuites=shared, profiles=profiles, sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, priorPendingSha256=PENDING)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        result = audit(args.binary, args.prior_binary, Path(temp) / "schema.json")
    args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["uniqueSources"], "programs", result["profiles"]["fresh"]["source"]["transitions"])
