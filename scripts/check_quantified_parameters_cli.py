#!/usr/bin/env python3
"""Compare numbered array expressions with PostgreSQL 16.15 Parse and Describe."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_arrays_cli import compare
from check_session_parameters_cli import observe, paired, tiers

PRIOR = "1774aa23ff5143a374d96a178dffdfbad82dae61e6e878868b00e0f2cd5f40f8"
PAIRS = "71b2f97081261e121e91a1afc60808a0b502478e97b5601d9f07c0f30f3e9d68"
NATIVE = "b6739b01c9ba5f7818b95a33f52b43c01375a9465473f793285679612117bbec"
BEFORE = {"fresh": "4b6f923486699162843e3ffd80853686f3ea6392d35589460f19a544dd40b9ab",
          "explicit": "c1ed6719c156d1d4026e2c8472d19be1dc0a7b78b3c8a221a26761cc1555e3ff"}
RICHER = "34da33f68abb87d439e49e7c59cd4782c2a867ed28bba97a12b29a3a6a4db073"


def quantified():
    left = ["$1", "$2", "$1::int", "$2::text", "$1::oid", "$1::name", "$1::boolean", "42",
            "current_database()", "current_user", "current_schemas($1)", "pg_my_temp_schema()",
            "current_setting($1)", "ARRAY[1]", "true", "'x'", "NULL", "1::bigint"]
    right = ["$1", "$2", "ARRAY[$1]", "ARRAY[$2,1]", "$1::int[]", "$2::name[]", "$2::bigint[]",
             "$2::oid[]", "$1::bool[]", "$1::text[]", "ARRAY[$2, current_user]", "ARRAY[true]",
             "ARRAY[$1]::name[]", "ARRAY[]", "ARRAY[1::bigint]", "current_schemas($2)",
             "current_schemas(true)", "current_setting($1)", "1", "NULL", "'{1,2}'", "'bad'", "ARRAY[1,true]"]
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            if "$" in x+y:
                for k, op in enumerate(("=", "<>", "<", ">", "<=", ">=")):
                    quantifier = ("ANY", "SOME", "ALL")[(i + j + k) % 3]
                    yield f"SELECT {x} {op} {quantifier}({y}) AS v"


def constructors():
    for t in ("name", "int", "text", "oid", "bigint", "bool"):
        for a in (f"$1::{t}[]", f"ARRAY[$1]::{t}[]", f"ARRAY[ARRAY[$1],ARRAY[$2]]::{t}[]"):
            yield f"SELECT {a} AS a"
            for b in ("$1", "$2", "$3", "ARRAY[$2]", "ARRAY[1]", "ARRAY[true]", "ARRAY[NULL]",
                      "ARRAY[$1,1]", "ARRAY[$2]::text[]", "NULL", "'{{a}}'", "'{1}'", "'bad'"):
                for op in ("@>", "<@", "&&", "=", "<", "<>", ">", "<=", ">="):
                    yield f"SELECT {a} {op} {b} AS v"
    for x in ("$1", "$2", "ARRAY[$1]", "ARRAY[ARRAY[$1]]", "ARRAY[$2,$1]"):
        for y in ("$2", "$1::int", "ARRAY['abc']", "ARRAY[true]", "NULL"):
            for op in ("@>", "<@", "&&"):
                yield f"SELECT {x} {op} {y} AS v"


def closed():
    for expr in ("ARRAY[current_user::text]", "ARRAY[1]", "ARRAY['a']::name[]", "ARRAY[true]",
                 "ARRAY[]::oid[]", "current_schemas(true)::text[]", "ARRAY['x']::oid[]", "ARRAY[true,1]",
                 "ARRAY[1::bigint]", "ARRAY[pg_my_temp_schema()]", "ARRAY[1]::oid[]"):
        for stem in ("pg_collation_for({})", "COLLATION FOR ({})", "current_setting({})",
                     "pg_my_temp_schema() = ANY({})", "current_user <> ALL({})",
                     "pg_my_temp_schema() = ANY(ARRAY[1]), {}", "current_schemas(true) @> {}"):
            yield "SELECT " + stem.format(expr) + " AS v"


def earlier(report):
    """Recover exactly the reports pinned on the previous executable."""
    if "sessionParameters" not in report:
        return report
    diag = report["priorDiagnostic"]
    code = diag["code"]
    require(code in {"function_signature", "cast_type", "type_catalog_missing", "parameter_binding",
                     "pg_scalar_operands"}, diag)
    profile = "sqlean-pg16-catalog-cast-v0.1" if code == "type_catalog_missing" else "sqlean-basic-select-v0.37"
    old = dict(assurance="declarative", diagnostic=diag, evidence="none", profile=profile,
               status="invalid" if code == "parameter_binding" else "unsupported")
    if "staticContract" in report:
        old["staticContract"] = report["staticContract"]
    return old


def classify(report, native, sql):
    if "sessionParameters" in report:
        return compare(report, native, sql)
    # The closed controls reached a judgment before entering this rule.
    state, params, fields = native
    require(not params and "$" not in sql, sql)
    if state == "00000":
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and [(c["name"], c["type"]) for c in report["outputColumns"]] ==
                [(name, {16: "bool", 25: "text"}[oid]) for name, oid in fields], (sql, report, native))
        return "descriptor"
    require(report["status"] == "invalid" and "outputColumns" not in report, (sql, report))
    code = report["diagnostic"]["code"]
    if code == "postgresql." + state:
        return "sqlstate"
    expected = {"json_containment_signature": "42883", "quantified_comparison_signature": "42883",
                "array_constructor_type": "42804"}
    require(expected.get(code) == state, (sql, report, native))
    return "generic"


def verify(binary, path, pairs, native, mode, schema):
    reports = paired(binary, path, [s for pair in pairs for s in pair], schema)[::2]
    prior = [earlier(doc) for doc in reports]
    require(fingerprint(prior) == BEFORE[mode], ("earlier report drift", mode))
    changes, outcomes, samples = Counter(), Counter(), {}
    for i, ((sql, _), doc, old, obs) in enumerate(zip(pairs, reports, prior, native, strict=True)):
        outcomes[classify(doc, obs, sql)] += 1
        if doc == old:
            changes["unchanged"] += 1
            continue
        reason = "deferred" if old["status"] == "unsupported" else "binding"
        changes[reason + "/" + doc["status"]] += 1
        # Cover each observed SQLSTATE and prior diagnostic in both tiers.
        samples.setdefault((old["diagnostic"]["code"], obs[0]), i)
    require(outcomes == dict(descriptor=1452, sqlstate=2809, generic=13), outcomes)
    require(changes == {"binding/valid": 1236, "binding/invalid": 2337, "deferred/valid": 208,
                        "deferred/invalid": 471, "unchanged": 22}, changes)
    checks = 0
    for i in samples.values():
        for sql in pairs[i]:
            tiers(binary, path if schema else None, sql, reports[i])
            checks += 2
    return dict(reportsSha256=fingerprint(reports), priorReportsSha256=fingerprint(prior),
                changes=changes, comparisons=outcomes, assuranceChecks=checks)


def inventory_controls(binary, path, db):
    """Two standalone literals from the main and additional inventories."""
    cases = {
        "SELECT ARRAY[$1]": ([25], [("array", 1009)]),
        "SELECT $1,ARRAY[$2]": ([25, 25], [("?column?", 25), ("array", 1009)]),
    }
    forms, observations = [], []
    for sql, row in zip(cases, typed(binary, path, list(cases), None), strict=True):
        for form in (sql, row["canonical"]):
            native = observe(db, form)
            require(native == ("00000", *cases[sql]), ("inventory descriptor", form))
            forms.append(form)
            observations.append(native)
    for schema in (None, {"tables": []}):
        reports = paired(binary, path, forms, schema)
        require(fingerprint([earlier(r) for r in reports[::2]]) ==
                "12205c478b68d6b985bcb7c1955c0ba4b3108d03b1ba6a9d67229fa8ecdf20bf",
                "inventory binding errors changed")
        for form, report, native in zip(forms, reports, observations, strict=True):
            require(compare(report, native, form) == "descriptor", form)
            tiers(binary, path if schema else None, form, report)
    return dict(descriptions=cases, nativeParseAttempts=len(forms), assuranceChecks=4 * len(forms))


def run(opts, path):
    binary = opts.binary.resolve()
    start = digest(binary)
    groups = {"quantified": list(quantified()), "constructors": list(constructors()), "closed": list(closed())}
    queries = [sql for cases in groups.values() for sql in cases]
    require(len(queries) == len(set(queries)) == 4274, "query population changed")
    docs = typed(binary, path, queries, None)
    pairs = [(sql, row["canonical"]) for sql, row in zip(queries, docs, strict=True)]
    del docs
    require(fingerprint(pairs) == PAIRS, "query spelling drift")
    with local_cluster(opts.local_bin.resolve()) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        results = [observe(db, form) for pair in pairs for form in pair]
        controls = inventory_controls(binary, path, db)
    native = results[::2]
    require(native == results[1::2] and fingerprint(native) == NATIVE, "Parse or Describe drift")
    profiles = {mode: verify(binary, path, pairs, native, mode, schema)
                for mode, schema in [("fresh", None), ("explicit", {"tables": []})]}
    richer = [row["static"] for row in typed(binary, path, queries, dict(tables=[], rawModeVariables=["v"]))]
    require(fingerprint(richer) == RICHER and digest(binary) == start, "richer context or binary changed")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                postgresSha256=digest(opts.local_bin / "postgres"), serverVersion=160015,
                groups={k: len(v) for k, v in groups.items()}, pairs=len(pairs), pairsSha256=PAIRS,
                nativeParseAttempts=len(results), nativeSha256=NATIVE, states=Counter(r[0] for r in native),
                assuranceChecks=sum(p["assuranceChecks"] for p in profiles.values()),
                richerReports=len(richer), richerSha256=RICHER, profiles=profiles, inventoryControls=controls)


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as folder:
        report = run(args, Path(folder) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "array query pairs,", report["assuranceChecks"], "direct checks")
