#!/usr/bin/env python3
"""Verify catalog query literals against PostgreSQL 16.15 Parse and Describe.

The original SQL and its canonical rendering are both pinned before Parse.
The corpus includes Python templates. Send their bytes unchanged to libpq,
without substitution, Bind or Execute. The application catalog is a control
for preservation of supplied metadata, separate from the native comparison.
"""
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_cli_literal_contexts import sources
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance
from scalar_coercion_evidence import reviewed as reviewed_coercion

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-statement-contexts"
INDEX = "c3f124a4f98685dce625ad70ff2c690392d80b355bc2a3fab3407c913868ce09"
DEFERRED = "f1c5642fc26881bcf375dfcf34626ab9b3d6081ae1c7c014fe0d6a9cdb083f17"
NATIVE = "b28cb3366c46b30dcc68189b1569d9ff4c209fd2dd5ec532c43e0aa1b71b1af9"
COMMA_QUERY = "e2b0c260a1b71acc66638b439fbc64f8c3d4891d89b8657c8d114430e9e7628a"
COMMA_TREE = "eef24cb8390102b98d2445655435cbf28d42fe38754293a0f302b8e5e9157883"
MODES = {"fresh": None, "explicit": {"tables": []},
         "application": {"tables": [dict(name="witness_1", columns=[dict(name="i", type="int")])]}}
RETAINED = {
    "fresh": (2, "e21f249b5a87395dd555581df811518e1527b553a45cc77ab45828df8014d7f5"),
    "explicit": (150, "9161f05974d04e295de1c03533a3c00bcefc7e09fcec1e6bd11fdd7ee5ee840d"),
    "application": (219, "24122bcc4a445b6b7b86e097668a8a3ad8b084b64f4baeec955cb2f3b914d5d9"),
}
OBLIGATIONS = {
    "fresh": (217, "ff5d7aa8b02294e905691cb5ec874572edb8861dcc924be61ca0c29487e0f404"),
    "explicit": (69, "aafba1ae4c829073af9a65294ccff4bb0aefb44f8313d106af613f1d3e71e004"),
}
REASON = "system_catalog_snapshot"
PROFILE = "sqlean-pg16-initial-catalog-select-v0.1"
OIDS = {"bool": 16, '"char"': 18, "name": 19, "bigint": 20, "smallint": 21, "int32": 23, "text": 25,
        "oid": 26, "oidvector": 30, "json": 114, "integer[]": 1007, "text[]": 1009, "bigint[]": 1016,
        "oid[]": 1028, "aclitem[]": 1034, "jsonb": 3802}


def reviewed():
    index, deferred = BASE / "literal-contexts.tsv", BASE / "literal-contexts-deferred.tsv"
    require(digest(index) == INDEX and digest(deferred) == DEFERRED, "changed catalog query inventory")
    scripts, raw = sources(index)
    lookup = {sha(q): q for q in scripts}
    with deferred.open() as stream:
        rows = [r for r in csv.DictReader(stream, delimiter="\t")
                if REASON in (r["freshReason"], r["explicitReason"])]
    texts = [lookup[r["sqlSha256"]] for r in rows]
    require(len(rows) == len(set(texts)) == 219 and sum("%s" in q for q in texts) == 163,
            "changed catalog query population")
    for text, row in zip(texts, rows, strict=True):
        require(row["syntax"] == "typed" and row["ordinal"] == "1" and raw[text] == "00000|1"
                and row["sqlSha256"] == row["statementSha256"] == sha(text), row)
    return rows, texts


def historical_cross(rendering):
    clause = 'FROM "pg_proc", "pg_type"'
    require(rendering.count(clause) == 1, ("changed catalog FROM list", rendering))
    return rendering.replace(clause, 'FROM ("pg_proc" CROSS JOIN "pg_type")')


def paired(binary, path, schema, rows, texts):
    left = typed(binary, path, texts, schema)
    canonical = [item["canonical"] for item in left]
    right = typed(binary, path, canonical, schema)
    for row, q, c, a, b in zip(rows, texts, canonical, left, right, strict=True):
        key = row["sqlSha256"]
        spelling, tree = c, a["ast"]
        if key == COMMA_QUERY:
            # Only the join condition changed from none to comma. Pin the new
            # tree and replay the explicit join against both historical hashes.
            require(fingerprint(tree) == COMMA_TREE, ("changed FROM list tree", key))
            spelling = historical_cross(c)
            cross, = typed(binary, path, [spelling], schema)
            require(cross["canonical"] == spelling and cross["static"] == a["static"],
                    ("changed explicit join", key))
            tree = cross["ast"]
        require(a["source"] == q and b["source"] == c.removesuffix(";") and b["canonical"] == c
                and sha(spelling) == row["canonicalSha256"], ("changed spelling", key))
        require(set(a["ast"]) == {"query"} and fingerprint(tree) == row["astSha256"]
                and a["ast"] == b["ast"], ("changed typed query", key))
        require(a["static"] == b["static"], ("static rendering drift", key, a["static"], b["static"]))
    return canonical, [item["static"] for item in left]


def describe(handle, text):
    from psycopg import pq
    parsed = handle.prepare(b"", text.encode())
    if parsed.status != pq.ExecStatus.COMMAND_OK:
        require(parsed.status == pq.ExecStatus.FATAL_ERROR, ("unexpected Parse status", parsed.status))
        return [parsed.error_field(pq.DiagnosticField.SQLSTATE).decode(), []]
    metadata = handle.describe_prepared(b"")
    require(metadata.status == pq.ExecStatus.COMMAND_OK and metadata.nparams == 0 and metadata.nfields > 0,
            ("unexpected Describe result", sha(text)))
    return ["00000", [[metadata.fname(i).decode(), metadata.ftype(i)] for i in range(metadata.nfields)]]


def native(bins, texts, canonical):
    results = []
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        for text, rendering in zip(texts, canonical, strict=True):
            observation = describe(db.pgconn, text)
            require(observation == describe(db.pgconn, rendering), ("native rendering drift", sha(text)))
            if sha(text) == COMMA_QUERY:
                require(observation == describe(db.pgconn, historical_cross(rendering)) == ["42883", []],
                        ("native explicit join drift", COMMA_QUERY))
            results.append([sha(text), observation])
    require(fingerprint(results) == NATIVE, "native SQLSTATE or descriptor drift")
    return results


def compare(mode, key, doc, observation):
    state, fields = observation
    require(doc["assurance"] == "declarative" and doc["externalConditions"], (key, doc))
    # Binding pg_class.relname to starts_with(text, text) now resolves
    # directly. Preserve the original obligation in the historical digest.
    prior = "fd95f8b7e9919a074cc6489c9bc50a6770361beb614bddad97fd465b0f79300b"
    if state == "00000" and reviewed_coercion("literal", key, mode, ("valid", ""), prior, fingerprint(doc)):
        require("catalogQueryContext" not in doc and "priorDiagnostic" not in doc
                and fields == [["?column?", 16]] * 4, (key, doc, observation))
        obligation = dict(code=REASON, message="Supply all stock system relation fields, effective visibility, "
                          "and an unshadowed pg_catalog function environment")
    else:
        require(doc["profile"] == PROFILE and doc["catalogQueryContext"] is True
                and doc["priorDiagnostic"]["code"] == REASON, (key, doc))
        obligation = doc["priorDiagnostic"]
    if state != "00000":
        require(doc["status"] == "invalid" and doc["evidence"] == "none" and "outputColumns" not in doc
                and doc["diagnostic"]["code"] == "postgresql." + state, (key, doc, observation))
    else:
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["typePrecision"] == "exact" and doc["catalogUnchanged"] and "diagnostic" not in doc,
                (key, doc, observation))
        projection = [[col["name"], OIDS.get(col["type"])] for col in doc["outputColumns"]]
        require(projection == fields and len(doc["outputCollations"]) == len(fields),
                ("descriptor mismatch", key, doc, observation))
    return obligation


def direct(binary, path, spellings, doc):
    checked = dict(doc, assurance="executable", status="rejected")
    if path is None and "priorDiagnostic" in doc:
        # On the fresh catalog the expanded checker used this specific
        # message even when the contract requested explicit stock fields.
        checked["priorDiagnostic"] = dict(code=REASON, message="The query needs a complete stock catalog derivation")
    if doc["status"] == "valid":
        checked.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    for text in spellings:
        for tier, expected in (("contract", doc), ("checked", checked)):
            actual = assurance(binary, text, tier, path)
            require(actual == expected, ("direct assurance drift", sha(text), tier, expected, actual))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows, texts = reviewed()
    counts, decisions, checks, resolved = {}, [], 0, set()
    observed = None
    for mode, schema in MODES.items():
        canon, reports = paired(binary, path, schema, rows, texts)
        if observed is None:
            observed = native(args.local_bin, texts, canon)
        retained, obligations = [], []
        outcomes = Counter()
        for row, text, rendering, doc, (key, result) in zip(rows, texts, canon, reports, observed, strict=True):
            require(key == row["sqlSha256"], ("misaligned profile", mode, key))
            decisions.append([mode, key, doc])
            if row.get(mode + "Reason") != REASON:
                retained.append([key, doc])
                continue
            require(row[mode] == "unsupported", (key, mode))
            require(doc["status"] in ("valid", "invalid"), ("catalog query regressed", mode, key, doc))
            obligations.append([key, compare(mode, key, doc, result)])
            resolved.add(key)
            outcomes[result[0]] += 1
            direct(binary, path if schema else None, (text, rendering), doc)
            checks += 4
        require((len(retained), fingerprint(retained)) == RETAINED[mode], ("changed prior results", mode))
        counts[mode] = dict(retained=len(retained), resolved=sum(outcomes.values()), states=outcomes)
        if mode in OBLIGATIONS:
            require((len(obligations), fingerprint(obligations)) == OBLIGATIONS[mode],
                    ("changed catalog obligations", mode))
    require(before == digest(binary) and checks == 4 * (217 + 69) and len(resolved) == len(rows), counts)
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), indexSha256=INDEX, deferredSha256=DEFERRED,
                nativeSha256=NATIVE, nativeStates=Counter(o[0] for _, o in observed), decisionsSha256=fingerprint(decisions),
                pairs=len(rows), templates=sum("%s" in q for q in texts), resolvedTexts=len(resolved),
                profiles=counts, assuranceChecks=checks)


if __name__ == "__main__":
    options = arguments()
    with TemporaryDirectory(prefix="sqlean-catalog-parameters-") as directory:
        report = run(options, Path(directory) / "schema.json")
    if options.report_json:
        options.report_json.parent.mkdir(parents=True, exist_ok=True)
        options.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "PostgreSQL query pairs,", report["resolvedTexts"], "newly decided texts,",
          report["assuranceChecks"], "assurance checks")
