#!/usr/bin/env python3
"""Check the previously open query judgments with a private PostgreSQL 16.15 server.

The server receives only reviewed SQL using Parse and Describe. The two
initial catalog profiles share this oracle for newly discharged obligations.
The application catalog has a separate frozen preservation check.
"""
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_cli_literal_contexts import CARDINALITY_DIRECT, RANGE_CALL, RANGE_LOOKUP
from audit_deferred_query_inputs import BASE, DEFERRED, INPUTS
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import sha, fingerprint
from scalar_coercion_evidence import reviewed as reviewed_coercion
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

NATIVE = "b3a4c1542206d25f30f5b513936c01254844506d8519250851accaa4cb5703d5"
PROFILE = "sqlean-pg16-stock-query-analysis-v0.1"
MODES = {"fresh": None, "explicit": {"tables": []},
         "rich": {"tables": [dict(name="witness_1", columns=[dict(name="i", type="int")])]}}
PRIOR = {
    "fresh": (40, "36faf82fbbb04e2412962752f990cf76ecb9026d072bdbbaec23a4cc87bb775b"),
    "explicit": (12, "ab0a541d56e9272e775b9d28c728a9ca20ec2d0e44198085690b930d53b93556"),
    "rich": (134, "9580f229bb34f2aea86a2430dfd5bb3082556fed3a7faf29ab1291036adf3888"),
}
OPEN = {
    "fresh": (94, "6ce4567f8b8049f9bd442baa0c1d1226e2082ed443443e764a6ecc5d714a8a06"),
    "explicit": (122, "e6f872df205d8bccaca2f83db4efacd06e66a2cf88e1f4809844b345bbbc60c0"),
}
PRIVILEGE_DIAGNOSTICS = "d37f4119e47873ce5c25ee2fd7617088af1df02c2b6c39d6253e72939a437274"
ENCODING_CALL = sha("SELECT pg_char_to_encoding(current_setting('server_encoding'))") + ":1"
ENCODING_BEFORE = {
    "fresh": "fc210dccdeb9898b777c0e98d90ac15a9f713844d497b0ef52c0295c90d6d317",
    "explicit": "4092c01d032160db411e7e28a41b4d94dc7feeff9d11ec147fff1d42edbb9cc1",
}
SHADOW_CALLS = {sha(f"SELECT pl_shadow('{x}'::pg_catalog.text);ROLLBACK") + ":1" for x in ("12", "bad")}
SHADOW_BEFORE = "d8f0bf2ad05d742445f3620ff273856527af4a248627270c706db691f7f9fd61"
# The direct rejection, the previous open diagnostic and the full
# application-catalog report before the corresponding signature rule.
ARRAY_ARGUMENTS = {
    sha("SELECT cardinality(1)") + ":1": (
        CARDINALITY_DIRECT,
        "These arguments require inference outside the exact built-in signature profile",
        "fa1147dae20c7127f58d5b5f185b04db80cd8124465a9877f7520a026a152bd9"),
    sha("SELECT array_cat(ARRAY[1],ARRAY['a'])") + ":1": (
        "8f47c9985812f42329f68c9412c5c788b75469e6555237363a497f41f0abaf30",
        "User-defined functions and other built-ins require a separate signature profile",
        "b3f36ede81d0b760327504bfe495a78cfcdda7e16d0c10ea561908b7076bd0d4"),
    # The integer array and boolean element fail before lookup of f.
    sha("SELECT f(array_append(ARRAY[a],b)) FROM (VALUES (1,TRUE)) v(a,b)") + ":1": (
        "8f47c9985812f42329f68c9412c5c788b75469e6555237363a497f41f0abaf30",
        "These arguments require inference outside the exact built-in signature profile",
        "fa1147dae20c7127f58d5b5f185b04db80cd8124465a9877f7520a026a152bd9"),
}
OIDS = {"bool": 16, "name": 19, "bigint": 20, "int32": 23, "text": 25, "oid": 26, "pg_class": 83,
        "json": 114, "xml": 142, "circle": 718, "smallint[]": 1005, "integer[]": 1007, "text[]": 1009,
        "double precision[]": 1022, "regprocedure": 2202, "regclass": 2205, "regtype": 2206,
        "regnamespace": 4089}


def population():
    path = BASE / "remaining-queries.json"
    pending = BASE / "literal-contexts-deferred.tsv"
    require(digest(path) == NATIVE and digest(pending) == DEFERRED, "changed native query observations")
    records = json.loads(path.read_bytes())["records"]
    with pending.open() as stream:
        rows = {f"{r['sqlSha256']}:{r['ordinal']}": r for r in csv.DictReader(stream, delimiter="\t")}
    keys = [(r["occurrence"], r["source"], r["canonical"]) for r in records]
    require(len(records) == 134 and fingerprint(keys) == INPUTS, "unreviewed statement text or ordinal")
    for key, sql, canonical in keys:
        row = rows[key]
        require(row["statementSha256"] == sha(sql) and row["canonicalSha256"] == sha(canonical), key)
    return records, rows


def observe(bins, records):
    with local_cluster(bins) as db:
        for r in records:
            state = r["sqlstate"]
            fields = [tuple(c) for c in r["fields"]]
            for sql in (r["source"], r["canonical"]):
                observed = describe(db, sql)
                require(observed == (state, fields), ("native drift", r["occurrence"], observed, state, fields))


def compare(doc, prior, r):
    state = r["sqlstate"]
    key = r["occurrence"]
    analysis = doc["queryAnalysis"]
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative" and doc["externalConditions"]
            and doc["priorDiagnostic"]["code"] == prior, (key, doc))
    require(analysis["rule"] in {"registry-input", "stock-call", "expression-input", "grouped-projection"}
            and analysis["fields"] == [dict(name=n, typeOid=t) for n, t in r["fields"]], (key, analysis))
    if state == "00000":
        require(analysis["sqlstate"] is None and doc["status"] == "valid" and "diagnostic" not in doc
                and doc["typePrecision"] == "exact" and doc["evidence"] == "declarative-derivation"
                and doc["catalogUnchanged"] and len(doc["outputCollations"]) == len(r["fields"]), (key, doc))
        fields = [[c["name"], OIDS[c["type"]]] for c in doc["outputColumns"]]
        require(fields == r["fields"], (key, fields, r["fields"]))
    else:
        require(analysis["sqlstate"] == state and doc["status"] == "invalid" and doc["evidence"] == "none"
                and "outputColumns" not in doc and doc["diagnostic"]["code"] == "postgresql." + state, (key, doc))


def direct(binary, path, doc, r, privileges):
    checked = dict(doc, assurance="executable", status="rejected")
    if doc["status"] == "valid":
        checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    # Two explicit privilege calls reached a different prerequisite in
    # executable mode. Pin that diagnostic independently of the new rule.
    prior = doc.get("staticContract", {})
    if path and prior.get("path") in (["has_database_privilege"], ["has_table_privilege"]):
        checked.pop("staticContract")
        checked["priorDiagnostic"] = dict(code="function_signature",
                                          message="Privilege inquiry arguments need additional analysis")
        privileges.append([r["occurrence"], checked["priorDiagnostic"]])
    for sql in (r["source"], r["canonical"]):
        for tier, want in (("contract", doc), ("checked", checked)):
            got = assurance(binary, sql, tier, path)
            require(got == want, ("assurance mismatch", r["occurrence"], tier, got, want))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    records, rows = population()
    observe(args.local_bin, records)
    profiles, decisions, resolved, privileges = {}, [], set(), []
    for mode, schema in MODES.items():
        left, right = [typed(binary, path, [r[form] for r in records], schema)
                       for form in ("source", "canonical")]
        obligations, retained = [], []
        states, rules = Counter(), Counter()
        for r, a, b in zip(records, left, right, strict=True):
            key = r["occurrence"]
            row = rows[key]
            require(a["source"] == r["source"] and a["canonical"] == b["canonical"] == r["canonical"]
                    and a["ast"] == b["ast"] and fingerprint(a["ast"]) == row["astSha256"]
                    and a["static"] == b["static"], ("statement drift", mode, key))
            doc = a["static"]
            decisions.append([mode, key, doc])
            if key == ENCODING_CALL:
                # current_setting returns TEXT, implicitly accepted by the
                # NAME parameter even with a supplied application table.
                prior = dict(code="function_signature",
                             message="These arguments require inference outside the exact built-in signature profile")
                require(r["sqlstate"] == "00000" and r["fields"] == [["pg_char_to_encoding", 23]]
                        and doc == dict(profile="sqlean-basic-select-v0.37", assurance="declarative", status="valid",
                                        evidence="declarative-derivation", catalogUnchanged=True, typePrecision="exact",
                                        outputCollations=[None], outputColumns=[
                                            dict(name="pg_char_to_encoding", type="int32", nullable=True)]),
                        (mode, key, doc))
                if mode == "rich":
                    # Reconstruct the old application report for the frozen digest.
                    retained.append([key, dict(profile=doc["profile"], assurance="declarative", status="unsupported",
                                               evidence="none", diagnostic=prior)])
                else:
                    require(row[mode + "Reason"] == prior["code"] and
                            reviewed_coercion("literal", key.split(":")[0], mode, (doc["status"], ""),
                                              ENCODING_BEFORE[mode], fingerprint(doc)), (mode, key, doc))
                direct(binary, path if schema else None, doc, r, privileges)
                obligations.append([key, prior])
                resolved.add(key)
                states[r["sqlstate"]] += 1
                rules["scalar-coercion"] += 1
                continue
            if key in ARRAY_ARGUMENTS:
                # A non-array or incompatible array element types fail even
                # with the supplied table. Preserve both historical digests.
                current, message, previous = ARRAY_ARGUMENTS[key]
                prior = dict(code="function_signature", message=message)
                require(fingerprint(doc) == current and doc["status"] == "invalid"
                        and doc["diagnostic"]["code"] == "postgresql.42883"
                        and r["sqlstate"] == "42883" and not r["fields"], (mode, key, doc))
                if mode == "rich":
                    original = dict(doc, status="unsupported", diagnostic=prior)
                    require(fingerprint(original) == previous, (mode, key, original))
                    retained.append([key, original])
                else:
                    require(row[mode + "Reason"] == prior["code"], (mode, key, row))
                direct(binary, path if schema else None, doc, r, privileges)
                obligations.append([key, prior])
                resolved.add(key)
                states[r["sqlstate"]] += 1
                rules["array-argument"] += 1
                continue
            # The cast resolves before lookup of the absent function. With
            # an application table the visible routine list remains open.
            if key in SHADOW_CALLS:
                prior = dict(code="cast_type", message="Cast target is outside the concrete PostgreSQL scalar profile")
                if mode == "rich":
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "function_signature"
                            and fingerprint(doc) == "b3f36ede81d0b760327504bfe495a78cfcdda7e16d0c10ea561908b7076bd0d4",
                            (mode, key, doc))
                    retained.append([key, dict(doc, diagnostic=prior)])
                    continue
                require(r["sqlstate"] == "42883" and not r["fields"] and row[mode + "Reason"] == prior["code"]
                        and reviewed_coercion("literal", key.split(":")[0], mode,
                                              (doc["status"], doc["diagnostic"]["code"]),
                                              SHADOW_BEFORE, fingerprint(doc)), (mode, key, doc))
                direct(binary, path if schema else None, doc, r, privileges)
                obligations.append([key, prior])
                resolved.add(key)
                states[r["sqlstate"]] += 1
                rules["name-lookup"] += 1
                continue
            if key == RANGE_CALL + ":1":
                # The range argument now converts before the name lookup.
                # Rebuild the old literal obligation for the frozen digests.
                prior = dict(code="literal_input", message="This spelling requires additional PostgreSQL type input rules")
                if mode == "rich":
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "function_signature"
                            and fingerprint(doc) == "b3f36ede81d0b760327504bfe495a78cfcdda7e16d0c10ea561908b7076bd0d4",
                            (mode, key, doc))
                    retained.append([key, dict(doc, diagnostic=prior)])
                    continue
                require(fingerprint(doc) == RANGE_LOOKUP[mode] and doc["status"] == "invalid"
                        and doc["diagnostic"]["code"] == "postgresql.42883" and r["sqlstate"] == "42883"
                        and not r["fields"] and row[mode + "Reason"] == prior["code"], (mode, key, doc))
                direct(binary, path if schema else None, doc, r, privileges)
                obligations.append([key, prior])
                resolved.add(key)
                states[r["sqlstate"]] += 1
                rules["name-lookup"] += 1
                continue
            if mode == "rich" or row[mode] != "unsupported":
                retained.append([key, doc])
                continue
            compare(doc, row[mode + "Reason"], r)
            direct(binary, path if schema else None, doc, r, privileges)
            obligations.append([key, doc["priorDiagnostic"]])
            resolved.add(key)
            states[r["sqlstate"]] += 1
            rules[doc["queryAnalysis"]["rule"]] += 1
        require((len(retained), fingerprint(retained)) == PRIOR[mode], ("retained report drift", mode))
        if mode in OPEN:
            require((len(obligations), fingerprint(obligations)) == OPEN[mode], ("changed obligations", mode))
        profiles[mode] = dict(retained=len(records) - len(obligations), resolved=len(obligations),
                              states=states, rules=rules)
    require(fingerprint(privileges) == PRIVILEGE_DIAGNOSTICS, "privilege prerequisite drift")
    require(len(resolved) == 134 and digest(binary) == before, "incomplete replay or parser changed")
    return dict(binarySha256=before, serverVersion=160015, postgresSha256=digest(args.local_bin / "postgres"),
                driverSha256=digest(Path(__file__)), nativeSha256=NATIVE, deferredSha256=DEFERRED,
                inputsSha256=INPUTS, decisionsSha256=fingerprint(decisions), pairs=len(records),
                profiles=profiles, assuranceChecks=4 * sum(g["resolved"] for g in profiles.values()))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "query pairs,", report["assuranceChecks"], "direct checks")
