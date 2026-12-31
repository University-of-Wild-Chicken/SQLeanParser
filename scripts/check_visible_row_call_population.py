#!/usr/bin/env python3
"""Check the explicit row-call reports and their overlap with the 44-name pilot."""
import argparse
from collections import Counter
import json
from pathlib import Path

import audit_visible_row_call_names as sweep
import check_visible_row_call_bodies_cli as bodies
import check_visible_row_calls_cli as queries
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


# The previously deferred controls now have stricter live assertions. An
# archived implementation is valid only for the exact report and manifest
# recorded at that checkpoint. Never accept it for a fresh binary.
ARCHIVES = {
    "35af111cc7c6689a42d72e60b23cf18908c10e777856691163d10a5e229616c3",
    "952ef1aca77db768c90fee78c5f00359d0eca02a0679938e1f206188a04cc01c",
    "e4bff00002343ed8b3f73132725197cf0ad6e879949ed4da9a9375ed7a1c0fad",
    "0bd40482adf904079bcbba7f60aed4c444a0aef4ff95a23188a8fb33e96672e5",
}


def driver_matches(folder, report, module):
    driver = Path(module.__file__)
    if report["driverSha256"] == digest(driver):
        return True
    manifest = folder / "verification.json"
    if not manifest.is_file() or digest(manifest) not in ARCHIVES:
        return False
    archive = json.loads(manifest.read_bytes())
    name = driver.stem.removeprefix("check_").removesuffix("_cli").replace("_", "-") + ".json"
    path = folder / name
    return (report["binarySha256"] == archive["binarySha256"]
            and report["driverSha256"] == archive["implementation"].get("scripts/" + driver.name)
            and digest(path) == archive["artifacts"].get(name) and report == json.loads(path.read_bytes()))


def check(folder):
    def read(key):
        return json.loads((folder / (key + ".json")).read_bytes())

    before, after = read("row-call-before"), read("row-call-after")
    query, body = read("visible-row-calls"), read("visible-row-call-bodies")
    base = json.loads(sweep.BASE.read_bytes())
    require(digest(sweep.BASE) == sweep.BASE_SHA and before["prior"] and not after["prior"]
            and before["binarySha256"] == base["binarySha256"] == queries.PRIOR == bodies.PRIOR
            and after["binarySha256"] != queries.PRIOR, "wrong predecessor or baseline")
    _, names = sweep.projection_names()
    inputs, texts, contexts = set(), set(), set()

    def add(sql, tables, ddl, paths):
        texts.add(sql)
        key = fingerprint((sql, tables, sorted(ddl)))
        inputs.add(key)
        for path in paths.values():
            effective = path if "pg_catalog" in path else ["pg_catalog", *path]
            ctx = fingerprint((key, effective))
            require(ctx not in contexts, ("duplicate call context", sql, path))
            contexts.add(ctx)

    def verify(report, module, n):
        require(report["binarySha256"] == (queries.PRIOR if report is before else after["binarySha256"])
                and driver_matches(folder, report, module)
                and report["postgresSha256"] == base["postgresSha256"] and report["serverVersion"] == 160015
                and report["contexts"] == n and report["programs"] * 2 == n
                and report["typedChecks"] == report["nativeChecks"] == n * 2,
                ("different inputs or incomplete run", module.__name__))

    groups = [base["names"]] + [names[i:i+48] for i in range(len(base["names"]), len(names), 48)]
    require(sum(groups, []) == names, "pilot names must be included exactly once")
    total = len(names) * len(sweep.KINDS) * len(sweep.PATHS) * len(sweep.FORMS)
    for report in (before, after):
        verify(report, sweep, total)
        require(report["names"] == len(names) and report["namesSha256"] == fingerprint(names)
                and report["paths"] == sweep.PATHS and report["baselineSha256"] == sweep.BASE_SHA
                and report["viewChecks"] == 2 * total and report["sampleContexts"] == base["contexts"],
                "incorrect name inventory")
    prior = Counter()
    for form in sweep.FORMS:
        batches = [[r for name in group for r in sweep.programs(name, form)] for group in groups]
        for batch in batches:
            for _, sql, ddl in batch:
                add(sql, [base["table"]], ddl, sweep.PATHS)
        for mode in sweep.PATHS:
            old, new = (doc["profiles"][mode][form] for doc in (before, after))
            pilot = base["profiles"][mode][form]
            require(old["sourcesSha256"] == new["sourcesSha256"] == fingerprint(list(map(fingerprint, batches)))
                    and old["sample"]["reportsSha256"] == pilot["reportsSha256"]
                    and old["sample"]["outcomes"] == pilot["reasons"], (mode, form, "prior mismatch"))
            for key in ("syntaxSha256", "nativeSha256"):
                require(old[key] == new[key] and old["sample"][key] == new["sample"][key] == pilot[key],
                        (mode, form, key))
            require(new["outcomes"] == dict.fromkeys(sweep.KINDS, len(names))
                    and new["sample"]["outcomes"] == dict.fromkeys(sweep.KINDS, len(groups[0]))
                    and sum(old["outcomes"].values()) == len(names)*len(sweep.KINDS),
                    (mode, form, "incomplete transitions"))
            prior.update(old["outcomes"])
    require(len(contexts) == total and sum(prior.values()) == total, "name total")

    cases = {k: sql for k, sql, _, _ in queries.cases()} | {k: sql for k, (sql, _) in queries.DEFERRED.items()}
    tables = [dict(name=name, schema="public", exposeUnqualified=True,
                   columns=[dict(name=n, type=t, nullable=True) for n, t in queries.COLUMNS]) for name in queries.TABLES]
    ddl = list(queries.definitions())
    require(query["tables"] == tables and query["registryDefinitions"] == ddl and query["statements"] == cases
            and fingerprint([ddl, tables, list(queries.cases()), queries.DEFERRED]) == queries.SOURCES,
            "changed query controls")
    for sql in cases.values():
        add(sql, tables, ddl, queries.PATHS)
    verify(query, queries, len(cases)*len(queries.PATHS))
    items = [(form, variant, kind, sql, ddl) for form, variant, _, text, ddl in bodies.cases()
             for kind, sql in bodies.wrappers(text, True)]
    require(fingerprint([base["table"], items]) == bodies.SOURCES, "changed body controls")
    for _, _, _, sql, ddl in items:
        add(sql, [base["table"]], ddl, bodies.PATHS)
    verify(body, bodies, len(items)*len(bodies.PATHS))
    for doc, module in ((query, queries), (body, bodies)):
        require(doc["priorBinarySha256"] == queries.PRIOR and doc["sourcesSha256"] == module.SOURCES
                and doc["syntaxSha256"] == module.SYNTAX and doc["assuranceChecks"] == 4 * doc["contexts"]
                and doc["priorDeferred"] == doc["resolvedValid"] + doc["resolvedInvalid"] + doc["deferred"],
                ("control receipts", module.__name__))
    by_stage = Counter()
    by_state = Counter()
    for key, count in body["stages"].items():
        stage, state = key.split("/")
        by_stage[stage] += count
        by_state[state] += count
    expected = Counter(kind for _, _, kind, _, _ in items for _path in bodies.PATHS)
    require(by_state == body["states"] and by_stage == expected, "body stage totals")
    states = Counter({"00000": total}) + Counter(query["resolvedStates"]) + by_state
    resolved, retained, deferred = sum(states.values()), query["retainedValid"], query["deferred"]
    require(len(contexts) == resolved + retained + deferred and body["deferred"] == 0
            and len(inputs) * 2 == len(contexts), "inconsistent context totals")
    return dict(programs=len(inputs), distinctSources=len(texts), contexts=len(contexts),
                resolved=resolved, resolvedStates=states, retained=retained, deferred=deferred,
                names=len(names), nameContexts=total, namePriorReasons=prior, includedPilot=base["contexts"],
                queryControls=query["contexts"], bodyControls=body["contexts"], bodyStages=body["stages"],
                contextsSha256=fingerprint(sorted(contexts)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reports", type=Path, required=True)
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    summary = check(args.reports)
    if args.report_json:
        args.report_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(summary["contexts"], "contexts,", summary["resolved"], "resolved,", summary["deferred"], "still deferred")
