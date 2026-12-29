#!/usr/bin/env python3
"""Verify predicate signatures with complete declared parameter vectors."""
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct, observe

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/declared-prior.tsv"
INVENTORY = "244276efc48d7e972fd6c4b2b24a695d4ee8dfef78e037a1806069ef69b939c4"
PRIOR = "1774aa23ff5143a374d96a178dffdfbad82dae61e6e878868b00e0f2cd5f40f8"
BEFORE = "879e99e1c12c3d379a809888515d9908c39e38b7e6cf62b201a5aa93a767d7d1"
CASES = "742a307708be33eb5d350dce116198867b3253d1d556deeaa72b7c34b4be7e81"
NATIVE = "c860ca05fb26cef5b7dc3b618a912fe692b84eba82c13690825e25f0338ec8ba"


def examples():
    from itertools import product

    types = dict(bool=16, int=23, bigint=20, name=19, text=25, oid=26)
    arrays = dict(zip(types, [1000, 1007, 1016, 1003, 1009, 1028]))
    for x, y in product(types, repeat=2):
        for op in ("@>", "<@", "&&"):
            yield f"SELECT $1 {op} $2 AS v", f"{x}[],{y}[]", [arrays[x], arrays[y]]
        for op in ("= ANY", "<> ALL", "< SOME", ">= ALL"):
            yield f"SELECT $1 {op}($2) AS v", f"{x},{y}[]", [types[x], arrays[y]]
    for op in ("@>", "<@", "&&"):
        for x, n in [("jsonb", 3802), ("int4range", 3904), ("tsquery", 3615), ("int4multirange", 4451)]:
            yield f"SELECT $1 {op} $2 AS v", f"{x},{x}", [n, n]


def declared():
    for sql, types, oids in examples():
        yield sql, types, oids
        if "oid" in types:
            yield sql, types.replace("oid", "pg_catalog.oid"), oids
    for t, oid in [("oid", 26), ("oid[]", 1028)]:
        for scope in ("", "pg_catalog."):
            yield "SELECT $1 AS v", scope + t, [oid]
    for op in ("=", "<>", ">", "<", "<=", ">="):
        for x, n in [("int", 23), ("bigint", 20)]:
            for scope in ("", "pg_catalog."):
                yield f"SELECT $1 {op} $2 AS v", scope + "oid," + x, [26, n]


def check_result(doc, tier, native, oids):
    state, params, columns = native
    contract = tier == "contract"
    if state == "00000":
        require(doc["status"] == ("valid" if contract else "checked") and params == oids
                and doc["catalogUnchanged"], (doc, native, oids))
        require(doc["evidence"] == ("declarative-derivation" if contract else "checker-acceptance"), doc)
        labels = {16: "bool", 26: "oid", 1028: "oid[]", 3615: "tsquery"}
        if doc["profile"] == "sqlean-expanded-v0":
            labels.update({26: '"pg_catalog"."oid"', 1028: '"pg_catalog"."oid"[]',
                           3615: '"pg_catalog"."tsquery"'})
        require([(c["name"], c["type"]) for c in doc["outputColumns"]] ==
                [(label, labels[t]) for label, t in columns], (doc, native))
    else:
        require(state == "42883" and doc["status"] == ("invalid" if contract else "rejected")
                and "outputColumns" not in doc and doc["evidence"] == "none", (doc, native))
        if "sessionParameters" in doc:
            require(doc["diagnostic"]["code"] == "postgresql." + state, doc)
    if "sessionParameters" in doc:
        require(doc["sessionParameters"] == dict(suppliedOids=oids, parameterOids=params,
                fields=[dict(name=label, typeOid=t) for label, t in columns]), doc)


def exclusions(binary, path, forms):
    # A user schema may define a different oid. Extra metadata prevents
    # the closed pg_catalog assumption. A declared list cannot grow.
    checks = 0
    path.write_text(json.dumps(dict(tables=[], rawModeVariables=["v"])))
    for types, schema in [("private.oid[],private.oid[]", None), ("oid[]", None), ("oid[],oid[]", path)]:
        for query in forms:
            for tier in ("contract", "checked"):
                report = direct(binary, schema, query, tier, types)
                require("sessionParameters" not in report and report["status"] ==
                        ("unsupported" if tier == "contract" else "rejected"), (query, types, report))
                checks += 1
    return checks


def run(opts, path):
    binary = opts.binary.resolve()
    start = digest(binary)
    cases = list(declared())
    require(fingerprint(cases) == CASES and digest(BASE) == INVENTORY, "declared vector inventory changed")
    with BASE.open() as stream:
        prior = list(csv.DictReader(stream, delimiter="\t"))
    sources = list(dict.fromkeys(q for q, _, _ in cases))
    docs = typed(binary, path, sources, None)
    canonical = [row["canonical"] for row in docs]
    for a, b in zip(docs, typed(binary, path, canonical, None), strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], "predicate spelling drift")
    rendered = dict(zip(sources, canonical, strict=True))
    with local_cluster(opts.local_bin.resolve()) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        native = [observe(db, q, ids) for q, _, ids in cases]
        require(native == [observe(db, rendered[q], ids) for q, _, ids in cases]
                and fingerprint(native) == NATIVE, "prepared query drift")
    path.write_text('{"tables":[]}')
    transitions = {"contract": Counter(), "checked": Counter()}
    reports = []
    for (sql, types, ids), obs, old in zip(cases, native, prior, strict=True):
        require((sha(sql), types) == (old["sqlSha256"], old["types"]), (sql, types, old))
        pair = []
        for tier in transitions:
            results = [direct(binary, schema, form, tier, types)
                       for form in (sql, rendered[sql]) for schema in (None, path)]
            first = results[0]
            require(all(first == r for r in results), (sql, types, results))
            check_result(first, tier, obs, ids)
            transition = old[tier] + "/" + first["status"]
            if fingerprint(first) == old[tier + "Sha256"]:
                transition = "unchanged"
            transitions[tier][transition] += 1
            pair.append(first)
        reports.append(pair)
    require(transitions["contract"] == {"unsupported/invalid": 54, "unsupported/valid": 40,
            "invalid/valid": 8, "unchanged": 267}, transitions)
    require(transitions["checked"] == {"rejected/checked": 122, "rejected/rejected": 54,
            "unchanged": 193}, transitions)
    controls = exclusions(binary, path, (sources[0], rendered[sources[0]]))
    require(digest(binary) == start, "executable changed")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                postgresSha256=digest(opts.local_bin / "postgres"), serverVersion=160015, sourceQueries=len(sources),
                vectors=len(cases), casesSha256=CASES, inventorySha256=INVENTORY, nativeParseAttempts=2 * len(cases),
                nativeSha256=NATIVE, states=Counter(o[0] for o in native), assuranceChecks=8 * len(cases),
                controls=controls, reportsSha256=fingerprint(reports), priorReportsSha256=BEFORE,
                transitions=transitions)


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as folder:
        report = run(args, Path(folder) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["vectors"], "declared vectors,", report["assuranceChecks"], "direct checks,", report["controls"], "guards")
