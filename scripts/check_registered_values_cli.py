#!/usr/bin/env python3
"""Check installed SQL function calls over derived VALUES on PostgreSQL 16.15.

The submitted statement here is SELECT. The two declaration drivers supply
the same query as an invocation alongside CREATE. Reuse their pinned inputs,
independent VALUES observations and checks of individual row bindings.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_installed_queries_cli as installed
import check_polymorphic_mixed_values_cli as mixed
import check_polymorphic_values_cli as uniform
import installed_query_native as reference
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_source_calls import digest as bytes_digest, encoded
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_registered_ranges_cli import installation, normalize
from check_sql_polymorphic_families_cli import assurance, observe


INPUTS = "95a6a326c0b55f3b68e757292177c0b53d08185bda9c34458c7a297c1df8a210"
CONTEXTS = "61aaeac8f5305f67e97f308254958e716b99b40c2a179b4b1cd9ed135cdabeeb"
NATIVE = "05d13624dc627e875ffe27ff2eafb6276dd7255a6393b46909df43a01d291f27"
# Full namedCall reports from the corresponding CREATE plus caller checks.
BINDINGS = "625fcb50efdaf7faaba6e92167fd2f372bf20dd5decaeaa4e3721227201341a8"
PRIOR_BINARY = "5ea57e7ac1bb2fabac83227c69d86b72a8c0f31700ebabde9c7e7ab98b5f462b"
PRIOR = "17bf79fa22735f5143e9dc181e286a1aa1932a5f2ada9aba2434bd10cb4169f5"
RETAINED = "7a93cefeaa896f189066c017e93c5cd912e0277424f5b0f93b7f1516b91e4670"
# The existing SELECT diagnostic is less specific than a PostgreSQL SQLSTATE.
# Pin both independently, including the two kinds of common-type error.
EARLY = {
    "missing": ("column_binding", "42703"),
    "qualifier": ("relation_reference", "42P01"),
    "category": ("values_common_type", "42804"),
    "coercion": ("values_common_type", "42846"),
}


def programs(binary):
    cases, inputs = [], defaultdict(list)
    for index, forms, proc in uniform.declarations(binary):
        stored = installation(forms[1], proc)
        for group, generate in (("uniform", uniform.queries), ("mixed", mixed.mixed)):
            for kind, query in generate(index, proc):
                inputs[group].append([index, *forms, kind, query])
                cases.append(dict(group=group, kind=kind, definition=forms[0], installed=stored,
                                  caller=query, proc=proc))
    for group, module in (("uniform", uniform), ("mixed", mixed)):
        require(bytes_digest(encoded(inputs[group])) == module.PAIRS, ("changed VALUES callers", group))
    keys = {fingerprint([installed.schema(c["installed"]), c["caller"]]) for c in cases}
    require(len(cases) == len(keys) == 410 and fingerprint(sorted(keys)) == CONTEXTS and
            fingerprint([[c["group"], c["kind"], c["installed"], c["caller"]] for c in cases]) == INPUTS,
            "changed installed VALUES inventory")
    return cases


def replay(args, cases, batch):
    path, indices = batch
    original = [cases[i]["caller"] for i in indices]
    items = installed.typed(args.binary, path, original)
    rendered = [item["canonical"] for item in items]
    again = installed.typed(args.binary, path, rendered)
    results = []
    for i, sql, canonical, item, back in zip(indices, original, rendered, items, again, strict=True):
        case = cases[i]
        require(item["ast"] == back["ast"] and back["canonical"] == canonical, ("typed round trip", sql))

        def normal(doc, text):
            if case["kind"] in EARLY:
                return doc
            return normalize(doc, text, canonical, case["proc"]["name"])

        forms = (sql, canonical)
        pairs, before = [], []
        for form, statement in zip(forms, (item, back), strict=True):
            pair = [assurance(args.binary, form, tier, path) for tier in ("contract", "checked")]
            require(normal(statement["static"], form.removesuffix(";")) == normal(pair[0], form),
                    ("typed and contract interfaces differ", form))
            pairs.append(pair)
            if args.prior_binary:
                before.append([assurance(args.prior_binary, form, tier, path) for tier in ("contract", "checked")])
        for left, right in zip(*pairs, strict=True):
            require(normal(left, sql) == normal(right, canonical), ("different rendered result", sql))
        results.append((i, [canonical, fingerprint(item["ast"])], pairs, before))
    return results


def verify(case, pair, result, relation):
    query, kind, proc = case["caller"], case["kind"], case["proc"]
    left, right = pair
    state = result["sqlstate"]
    require(relation["sqlstate"] == {"category": "42804", "coercion": "42846"}.get(kind, "00000"),
            ("different VALUES projection", query, relation))
    if kind in EARLY:
        require((left["diagnostic"]["code"], state) == EARLY[kind] and result["phase"] == "parse"
                and (left["status"], right["status"]) == ("invalid", "rejected")
                and all(doc["evidence"] == "none" and "namedCall" not in doc for doc in pair),
                ("changed earlier error", query, pair, result))
        return "retainedInvalid"
    installed.verify(left, right, result, query)
    if case["group"] == "uniform":
        uniform.check_result(proc, query, kind, result, relation, left)
    else:
        mixed.verify(kind, proc, query, result, relation, left)
    if left.get("routineBodySkipped"):
        require(left["strictOnNullInput"] and proc["strict"] and state == "00000", ("strict call", query, left))
    if state == "00000":
        return "resolvedValid"
    expected = "plan" if kind in ("operator", "strict", "strictPlan") else "parse"
    require(state == "42883" and result["phase"] == expected, ("unexpected failure", query, result))
    return "resolvedInvalid"


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(not args.prior_binary or digest(args.prior_binary) == PRIOR_BINARY, "wrong previous executable")
    cases = programs(args.binary)
    size = len(cases)
    syntax, reports, before, native = [[None] * size for _ in range(4)]
    counts, groups, states, resolved = Counter(), defaultdict(Counter), Counter(), Counter()
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        def chunk(batch):
            return replay(args, cases, batch)

        for batch in pool.map(chunk, installed.batches(cases, root)):
            for i, parsed, pairs, previous in batch:
                case = cases[i]
                syntax[i], reports[i], before[i] = parsed, pairs, previous
                result = reference.native(db, case, parsed[0])
                source = "SELECT * FROM " + case["caller"].split(" FROM ", 1)[1]
                observed = observe(db, case["definition"], source)
                relation = {k: observed.get(k) for k in ("sqlstate", "fields", "rows")}
                native[i] = [result, relation]
                category = verify(case, pairs[0], result, relation)
                counts[category] += 1
                groups[case["group"]][category] += 1
                states[result["sqlstate"]] += 1
                if case["kind"] not in EARLY:
                    resolved[result["sqlstate"]] += 1
        require(not db.execute("SELECT 1 FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall(),
                "unexpected persistent installation")
    retained = [[i, reports[i]] for i, case in enumerate(cases) if case["kind"] in EARLY]
    bindings = [reports[i][0][0]["namedCall"] for i, case in enumerate(cases) if case["kind"] not in EARLY]
    require(fingerprint(retained) == RETAINED, "changed reports for previously rejected queries")
    require(fingerprint(bindings) == BINDINGS, ("changed invocation bindings", fingerprint(bindings)))
    require(fingerprint(native) == NATIVE, ("different PostgreSQL observations", fingerprint(native)))
    if args.prior_binary:
        require(fingerprint(before) == PRIOR and digest(args.prior_binary) == PRIOR_BINARY, "changed baseline")
        for i, case in enumerate(cases):
            if case["kind"] in EARLY:
                require(before[i] == reports[i], ("changed prior error", case["caller"]))
            else:
                require(all(pair[0]["status"] == "unsupported" for pair in before[i]),
                        ("previously decided", case["caller"]))
    require(counts == dict(resolvedValid=355, resolvedInvalid=22, retainedInvalid=33), counts)
    skipped = sum(bool(p[0][0].get("routineBodySkipped")) for p in reports)
    planning = sum(bool(p[0][0].get("routineBodyPlanning")) for p in reports)
    require((skipped, planning) == (12, 2), ("different strict invocation behavior", skipped, planning))
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return dict(binarySha256=binary, postgresSha256=pg, serverVersion=160015,
                driverSha256=digest(Path(__file__)), referenceSha256=digest(Path(reference.__file__)),
                priorBinarySha256=PRIOR_BINARY, priorSha256=PRIOR, retainedSha256=RETAINED,
                inputsSha256=INPUTS, contextsSha256=CONTEXTS, nativeSha256=NATIVE, bindingsSha256=BINDINGS,
                syntaxSha256=fingerprint(syntax), reportsSha256=fingerprint(reports), contexts=size,
                distinctSources=len({c["caller"] for c in cases}), installations=len({c["installed"] for c in cases}),
                counts=counts, cohorts=groups, sqlstates=states, resolvedStates=resolved,
                errorPhase=Counter(r["phase"] for r, _ in native if r["phase"]),
                rowBindings=sum(len(b.get("rowBindings", [])) for b in bindings),
                skipped=skipped, strictPlanning=planning,
                nativeChecks=2 * size, relationChecks=size, typedChecks=2 * size, assuranceChecks=4 * size)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Installed VALUES queries", result["contexts"], result["counts"], result["errorPhase"])
