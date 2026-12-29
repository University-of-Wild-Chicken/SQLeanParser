#!/usr/bin/env python3
"""Keep registration errors, open calls and typed PL/pgSQL premises separate.

Replay the exact 56 declarations in the explicit-catalog gate. Execute only
the two hash-pinned SELECT INTO blocks in rollback-only catalog variations.
"""
import argparse
from collections import Counter
import json
from pathlib import Path

import check_plpgsql_delayed_compilation_cli as delayed
from check_initial_pl_bodies_cli import ARGUMENT_SITES, stock_caller
from plpgsql_installed_context import SITES as INSTALLED
from check_assurance_cli import EXE, ROOT
from check_initial_routine_options_cli import typed
from check_plpgsql_catalog_bodies_cli import INDEPENDENT, PL, digest, encoded
from check_plpgsql_source_bodies import complete_definitions
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PAIRS = "7889333aee8a892d2fc53c28bd5a4a9da5ed21af3f0203e4e61bc91b4426b3ac"
COUNTS = {"signature": 3, "input-binding": 12, "row-entry": 18, "slice-entry": 1,
          "domain-entry": 5, "local-entry": 11, "dynamic-row": 1, "trigger-append": 1,
          "trigger-lookup": 1, "trigger-end": 1, "extension-conflict": 1, "cursor-binding": 1}
SITES = {"plpgsql_install_inventory": "extension-conflict", "plpgsql_row_type": "dynamic-row",
         "plpgsql_field_assignment": "trigger-append", "plpgsql_type_reference": "trigger-lookup",
         "routine_plpgsql_fallthrough": "trigger-end", "plpgsql_cursor_binding": "cursor-binding",
         "plpgsql_local_type": "local-entry"}


def inventory(binary):
    _, _, definitions = complete_definitions([])
    pairs, models = {}, {}
    for (source, _, line, sql), *_ in definitions:
        key = source, line
        if key not in INDEPENDENT:
            continue
        a = typed(binary, sql)
        b = typed(binary, a["canonical"])
        require(key not in pairs and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], key)
        pairs[key] = [sql, a["canonical"]]
        models[key] = (a["static"], b["static"])
    fingerprint = digest(encoded([[*k, *v] for k, v in pairs.items()]))
    require(fingerprint == PAIRS and pairs.keys() == INDEPENDENT.keys(), ("source drift", fingerprint))
    return pairs, models


def record(key, outer):
    body = delayed.prior_entry(key, stock_caller(outer["bodyAssurance"]))
    fact = INDEPENDENT[key]
    reason = body["diagnostic"]["code"]
    require(outer["status"] == "invalid" and body["status"] == "unsupported" and
            encoded(body["independentBody"]) == encoded(fact), key)
    require(("installedBody" in outer["bodyAssurance"]) == (key in INSTALLED), ("installed body", key))
    proof = body["staticContract"]
    kind = proof["kind"]
    require(("signatureEntry" in outer["bodyAssurance"]) == (kind == "signature"), ("signature entry", key))
    require(("argumentEntry" in outer["bodyAssurance"]) == (key in ARGUMENT_SITES), ("argument entry", key))
    require(("compositeReturn" in outer["bodyAssurance"]) == (kind == "row-entry"), ("composite entry", key))
    require(proof["stage"] and proof["conditions"] and proof["obligations"]
            and proof.get("invocation", "unresolved") == "unresolved", (key, proof))
    if reason == "routine_signature":
        require(kind in {"input-binding", "signature"}, (key, proof))
    elif reason == "routine_plpgsql_arguments":
        require(kind in {"domain-entry", "slice-entry", "row-entry"}, (key, proof))
    else:
        require(SITES[reason] == kind, (key, proof))
    if kind == "local-entry":
        require(proof["missingType"] == fact.get("requiresType", fact.get("requiresDomain", fact.get("requiresComposite"))), key)
        if "checkedValues" in fact:
            xs = fact["checkedValues"]
            index = next((i for i, v in enumerate(xs, 1) if v == 0), None)
            require(xs == proof["checks"] and proof["failedWrite"] == index
                    and proof["baseOid"] == (1007 if fact["array"] else 23) and proof["error"] == "23514", key)
        elif "selectWidths" in fact:
            require(proof["selectWidths"] == fact["selectWidths"] and proof["error"] == "42804", key)
        elif "key" in fact:
            require((proof["key"], proof["value"]) == (fact["key"], fact["value"]), key)
        elif "index" in proof:
            require((proof["baseOid"], proof["index"]) ==
                    ((1007, 2) if fact["ordered"] else (1231, 1)), key)
        else:
            require(proof["error"] == "22P02", key)
    if kind in ("trigger-end", "cursor-binding", "extension-conflict"):
        require(proof["error"] == fact["sqlstate"], key)
    if kind == "trigger-append":
        require((proof["field"], proof["suffix"]) == (fact["field"], fact["append"]), key)
    if kind == "trigger-lookup":
        require(proof["relation"] == fact["relation"] and proof["maxLength"] == fact["maxLength"]
                and [proof["parent"], proof["key"], proof["limit"]] == fact["lookup"]
                and proof["label"] == fact["fields"][-1], key)
    if kind == "dynamic-row":
        require(proof["requiredSite"] == fact["requiresSite"] and proof["addedRows"] == 1
                and proof["notices"] == len(fact["emptyNotices"]) == 3, key)
    return dict(source=key[0], line=key[1], registration=outer["diagnostic"]["code"],
                invocation=reason, contract=proof)


def exercise(db, pairs):
    import psycopg
    n = 0
    for line, widths in [(2686, [2, 3]), (2696, [1])]:
        for strict in [True, False]:
            for width in (1, 2, 3):
                expected = "42804" if strict and any(x != width for x in widths) else "00000"
                for text in pairs[PL, line]:
                    with db.transaction(force_rollback=True):
                        db.execute("SET LOCAL plpgsql.extra_errors = " +
                                   ("'strict_multi_assignment'" if strict else "'none'"))
                        db.execute("CREATE TABLE test_01 (" + ",".join(f"c{i} int" for i in range(width)) + ")")
                        try:
                            with db.transaction():
                                db.execute(text)
                            code = "00000"
                        except psycopg.Error as exc:
                            code = exc.sqlstate
                        require(code == expected, (line, width, strict, code, expected))
                        n += 1
    return n


def main():
    import psycopg
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-bin", required=True, type=Path)
    p.add_argument("--binary", default=EXE, type=Path)
    p.add_argument("--report-json", default=ROOT / ".lake/plpgsql-entry-contracts.json", type=Path)
    args = p.parse_args()
    sha = digest(args.binary.read_bytes())
    pairs, models = inventory(args.binary)
    rows = []
    for key, (a, b) in models.items():
        left = record(key, a)
        require(encoded(left) == encoded(record(key, b)), ("different certificate", key))
        rows.append(dict(**left, sqlSha256=digest(pairs[key][0].encode()),
                         canonicalSha256=digest(pairs[key][1].encode())))
    counts = Counter(row["contract"]["kind"] for row in rows)
    require(counts == COUNTS, counts)
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                                                 dbname="postgres", autocommit=True) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        n = exercise(db, pairs)
    require(n == 24 and sha == digest(args.binary.read_bytes()), "incomplete validation")
    data = dict(parserSha256=sha, pairsSha256=PAIRS, serverVersion=160015, counts=counts,
                nativeAssignments=n, definitions=rows)
    args.report_json.write_text(json.dumps(data, sort_keys=True) + "\n")
    print("56 PL/pgSQL contracts in both spellings and 24 width/mode observations passed", counts)


if __name__ == "__main__":
    main()
