#!/usr/bin/env python3
"""Describe closed row comparisons on PostgreSQL 16.15 in both spellings."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_relation_audit_cli import state
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_record_inputs_cli import INVALID, VALID, inventory

REVIEWED = "6163054f0195f0056c7fd5a62e5d1fb5293526f99d2da960417a53142af5ca58"
NATIVE = "51507cf25b1a1a0eb86becb58489b1446b0426a3e8d1b3a33b045c7781c01e99"
FRESH = "34c5639d441c90823aa2b447b096323fce499bfbd681d46b13418da3515e47a5"
PRIOR = "57d1733e62dc99760ef6183fa7a9103afd4c68e8ce27344c45e6e71278268c91"


def cases():
    pairs = [(VALID[i], "00000") for i in (5, 6, 7, 47, 48)]
    pairs.extend(INVALID[i] for i in (35, *range(37, 45)))
    require(len(set(q for q, _ in pairs)) == 14, "changed row controls")
    return sorted(pairs)


def review(binary, path, pairs):
    docs = typed(binary, path, [q for q, _ in pairs], None)
    forms = [(q, r["canonical"], fingerprint(r["ast"])) for (q, _), r in zip(pairs, docs, strict=True)]
    require(fingerprint(forms) == REVIEWED, ("review record pairs", fingerprint(forms)))
    require(fingerprint([r["static"] for r in docs]) == FRESH, "changed fresh record judgment")
    return docs


def native(bins, pairs, docs):
    records = []
    with local_cluster(bins.resolve()) as db:
        db.execute("SET default_transaction_read_only=on")
        inventory(db)
        cache = {}
        for (text, expected), doc in zip(pairs, docs, strict=True):
            # Parse and Describe only. The Boolean result may be NULL and
            # the descriptor does not expose its static nullability bound.
            a, b = (observe(db, sql, cache) for sql in (text, doc["canonical"]))
            require(a == b and state(a) == expected, (text, a, b, expected))
            before = doc["static"]
            if expected == "00000":
                column, = before["outputColumns"]
                require(a["status"] == "described" and a["parameters"] == [] and
                        a["columns"] == [[column["name"], "boolean"]] and column["type"] == "bool" and
                        before["catalogUnchanged"] and before["outputCollations"] == [None], (text, a, before))
            else:
                require(a["status"] == "prepare_error" and
                        before["diagnostic"]["code"] == "postgresql." + expected, (text, a, before))
            records.append(a)
    return records


def prior(result, fresh, rule, code):
    payload = {k: v for k, v in result.items() if k not in ("priorDiagnostic", "controlRecord")}
    require(payload == fresh and result["externalConditions"] and result["profile"] == "sqlean-pg16-record-v0.1"
            and result["controlRecord"] == dict(rule=rule, sqlstate=None if code == "00000" else code),
            (result, fresh))
    reason = "distinct_composite" if rule == "distinct" else "record_comparison"
    require(result["priorDiagnostic"]["code"] == reason, (reason, result))
    return dict(status="unsupported", assurance="declarative", evidence="none",
                diagnostic=result["priorDiagnostic"], profile="sqlean-basic-select-v0.37")


def run(binary, bins, path):
    before = digest(binary)
    pairs = cases()
    docs = review(binary, path, pairs)
    records = native(bins, pairs, docs)
    require(fingerprint(records) == NATIVE, ("native descriptions changed", fingerprint(records)))
    texts = [q for q, _ in pairs]
    left = typed(binary, path, texts, {"tables": []})
    right = typed(binary, path, [r["canonical"] for r in docs], dict(tables=[], rawModeVariables=[]))
    historical, rules = [], Counter()
    for (text, code), init, a, b in zip(pairs, docs, left, right, strict=True):
        require(a["ast"] == b["ast"] == init["ast"] and a["canonical"] == b["canonical"] == init["canonical"]
                and a["static"] == b["static"], ("record round trip", text))
        item, = a["ast"]["query"]["query"]["body"]["select"]["items"]
        rule = {"distinctFrom": "distinct", "between": "bounds", "inList": "membership"}[item["expr"]["constructor"]]
        rules[rule] += 1
        result = a["static"]
        historical.append(prior(result, init["static"], rule, code))
        if code == "00000":
            require(result["outputColumns"][0]["nullable"] == (rule != "distinct"), result)
        checked = dict(result, assurance="executable", status="checked" if code == "00000" else "rejected")
        if code == "00000":
            checked.update(typePrecision="family", evidence="checker-acceptance")
        for sql in (text, a["canonical"]):
            for tier, expected in (("contract", result), ("checked", checked)):
                answer = assurance(binary, sql, tier, path)
                require(answer == expected, (sql, tier, answer, expected))
    require(fingerprint(historical) == PRIOR, ("changed pending obligations", fingerprint(historical)))
    for schema in (dict(tables=[], rawModeVariables=["custom"]),
                   dict(tables=[dict(name="items", schema="public", columns=[dict(name="x", type="int")])])):
        retained = [r["static"] for r in typed(binary, path, texts, schema)]
        require(retained == historical, ("richer catalog", schema, retained))
    require(before == digest(binary), "changed parser during replay")
    return dict(binarySha256=before, postgresSha256=digest(bins / "postgres"), serverVersion=160015,
                pairs=len(pairs), reviewedSha256=REVIEWED, nativeSha256=NATIVE, priorSha256=PRIOR,
                freshSha256=FRESH, parseDescribeChecks=2 * len(pairs), assuranceChecks=4 * len(pairs),
                suppliedChecks=2 * len(pairs), counts=Counter(state(r) for r in records), rules=rules)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Stock record checks passed", json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
