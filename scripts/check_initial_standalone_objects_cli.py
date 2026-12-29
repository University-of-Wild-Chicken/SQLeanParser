#!/usr/bin/env python3
"""Independent stock-object decisions under an explicit empty table catalog.

Pin the complete source, canonical and AST inventories before using a
disposable PostgreSQL 16.15 cluster. Ordinary DDL runs in forced rollback.
The two concurrent index drops get Parse/Describe only, with ordinary
rollback-safe counterparts for the system-protection lookup. CALL is
checked at Parse, before arguments could be bound or executed.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

REVIEWED = "f47e646a9129198e01375788ec8106246242fbfca45ce6abaaa4d6a4d5aaf38a"
PRIOR = "ddeb17605661c8b1ca6a43e1f05204153b1a9177e0eb60bdc2358341a5e89e24"
NATIVE = "66416f2fa1f211e05a16f17cdf6645aed451e0cbc6d1db3926e67f3023c6157c"


def cases():
    from check_initial_stock_actions_cli import CASES as actions
    from check_initial_ownership_cli import CASES as owners
    from check_initial_cast_inputs_cli import CASES as casts
    from check_initial_privilege_controls_cli import CASES as privileges
    from check_initial_catalog_inputs_cli import CASES as catalog
    from check_initial_call_arguments_cli import EARLY as calls
    from check_initial_objects_cli import ADDITIONAL_DECISIONS, CASES as objects
    from check_initial_database_options_cli import CASES as options

    selected = [actions[i] for i in (
        6, 7, 8, 9, 10, 14, 15, 16, 17, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36,
        49, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 96, 97, 98, 99)]
    selected += [owners[i] for i in (
        0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 34)]
    more = [casts[i] for i in (0, 2, 5, 6, 7, 8, 9, 13, 14, 15, 16)]
    more += [privileges[i] for i in (1, 13, 15, 16)]
    more += [catalog[i] for i in (1, 4, 8, 18, 37, 41, 46, 47)]
    more += [calls[5], ADDITIONAL_DECISIONS[2], objects[19][1:], options[16], options[29],
             ("DROP FUNCTION testschema.foo()", "3F000")]
    selected.extend((s, state, None) for s, state in more)
    require(len(selected) == len({q for q, _, _ in selected}) == 94, "stock object inputs changed")
    return sorted(selected)


def review(binary, schema):
    inputs = cases()
    fresh = typed(binary, schema, [q for q, _, _ in inputs], None)
    forms = [(q, row["canonical"], fingerprint(row["ast"]))
             for (q, _, _), row in zip(inputs, fresh, strict=True)]
    require(fingerprint(forms) == REVIEWED, ("review command spellings and ASTs", fingerprint(forms)))
    return inputs, fresh


def observe(conn, sql, address):
    from check_initial_call_arguments_cli import describe
    from check_initial_catalog_inputs_cli import observe as conversion
    from check_initial_ownership_cli import run as ownership
    from check_initial_stock_actions_cli import observe as action

    if sql.startswith("CALL "):
        return describe(conn, sql), "parse", None
    if sql.startswith(("ALTER ", "DROP INDEX CONCURRENTLY ", "DROP EXTENSION ", "DROP COLLATION ")):
        return ownership(conn, sql, address)
    if sql.startswith("CREATE CONVERSION "):
        return conversion(conn, sql)
    if sql.startswith("DROP TRANSFORM "):
        with conn.transaction(force_rollback=True):
            for step in range(2):
                require(conn.execute("SELECT NOT EXISTS(TABLE pg_transform)").fetchone() == (True,),
                        ("transform inventory", step))
                if not step:
                    conn.execute(sql, prepare=False)
        return "00000", "rollback", dict(detail="", kind="absent", name="", skipped=True)
    state, site, effect = action(conn, sql, address, None)
    if state == "00000" and sql.startswith("CREATE CAST "):
        effect = {"cast": {"row": effect["cast"]}}
    return state, site, effect


def observations(bins, inputs, fresh):
    from check_initial_ownership_cli import inventory
    records = []
    with local_cluster(bins.resolve()) as conn:
        inventory(conn)
        for (source, code, address), item in zip(inputs, fresh, strict=True):
            a, b = (observe(conn, text, address) for text in (source, item["canonical"]))
            require(a == b and a[0] == code, (source, code, a, b))
            records.append(a)
        inventory(conn)
    require(fingerprint(records) == NATIVE, ("changed PostgreSQL observations", fingerprint(records)))
    return records


def restore(reply, state, checked=False, fresh=None):
    """Validate the conditional decision, then recover the old obligation."""
    require("standaloneObjects" in reply, ("missing conditional object decision", state, reply))
    proof = reply["standaloneObjects"]
    require(proof["rule"] and reply["externalConditions"] and (proof["sqlstate"] or "00000") == state
            and reply["assurance"] == ("executable" if checked else "declarative"), (state, reply))
    if state == "00000":
        require(reply["status"] == ("checked" if checked else "valid") and
                reply["evidence"] == ("checker-acceptance" if checked else "declarative-derivation") and
                reply["outputColumns"] == reply["outputCollations"] == [] and "diagnostic" not in reply and
                proof["effectKey"] in ("outputInitialChange", "outputInitialDescription", "outputInitialObject"),
                (state, reply))
        effect = proof["effect"]
        same = (effect.get("skipped", False) or
                ("owner" in effect and effect["owner"]["before"] == effect["owner"]["after"]) or
                ("address" in effect and effect["before"] == effect["after"]))
        require(reply["catalogUnchanged"] == same, (effect, reply))
        if fresh is not None:
            require(fresh[proof["effectKey"]] == effect and fresh.get("catalogUnchanged", False) == same,
                    (fresh, reply))
    else:
        require(reply["status"] == ("rejected" if checked else "invalid") and reply["evidence"] == "none"
                and reply["diagnostic"]["code"] == "postgresql." + state
                and "effect" not in proof and "outputColumns" not in reply, (state, reply))
        if fresh is not None:
            require(fresh["diagnostic"]["code"] == reply["diagnostic"]["code"], (fresh, reply))
    if proof["rule"] == "inferred-call":
        require(state == "42883" and proof["parameterOids"] == [23], proof)
    original = dict(assurance="declarative", status="unsupported", evidence="none",
                    profile=reply["profile"], diagnostic=proof["priorDiagnostic"])
    if "staticContract" in reply:
        original["staticContract"] = reply["staticContract"]
    return original


def check(binary, bins, schema):
    before = digest(binary)
    inputs, fresh = review(binary, schema)
    native = observations(bins, inputs, fresh)
    sources = [q for q, _, _ in inputs]
    left = typed(binary, schema, sources, {"tables": []})
    right = typed(binary, schema, [r["canonical"] for r in fresh], {"tables": []})
    pending, counts = [], Counter()
    for source, a, b, init, (state, _, effect) in zip(sources, left, right, fresh, native, strict=True):
        require(a["canonical"] == b["canonical"] == init["canonical"] and a["ast"] == b["ast"] == init["ast"]
                and a["static"] == b["static"], ("unstable rendering", source))
        result = a["static"]
        prior = restore(result, state, fresh=init["static"])
        pending.append(prior)
        proof = result["standaloneObjects"]
        counts[proof["rule"]] += 1
        require(proof.get("effect") == effect, ("catalog delta", source, proof, effect))
        for text in (source, a["canonical"]):
            require(assurance(binary, text, "contract", schema) == result, ("contract", text))
            checked = assurance(binary, text, "checked", schema)
            require(restore(checked, state, checked=True, fresh=init["static"]) == prior
                    and checked["standaloneObjects"] == proof, (text, result, checked))
    require(fingerprint(pending) == PRIOR, ("changed symbolic prerequisites", fingerprint(pending)))
    # Neither explicit user relations nor an installed procedure registry
    # allow inferring that all user objects are absent.
    for extra, pin in (
        (dict(tables=[dict(name="user_data", columns=[dict(name="id", type="int")])]), PRIOR),
        (dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[
            "CREATE PROCEDURE public.widen(bigint) LANGUAGE SQL AS 'SELECT 1'"])),
         "a0d4c0df3806641eaefa50b2abd92c79a86acc604c5c03a3948030d69fe162d1"),
    ):
        retained = [row["static"] for row in typed(binary, schema, sources, extra)]
        require(fingerprint(retained) == pin, ("changed supplied catalog", extra, fingerprint(retained)))
    require(digest(binary) == before, "binary changed during verification")
    return dict(binarySha256=before, postgresql="16.15", reviewedSha256=REVIEWED, priorSha256=PRIOR,
                nativeSha256=NATIVE, statements=len(inputs), forms=2*len(inputs), assuranceChecks=4*len(inputs),
                suppliedChecks=2*len(inputs), rules=counts, counts=Counter(code for code, _, _ in native),
                obligations=sum("staticContract" in p for p in pending),
                unchanged=sum(row["static"].get("catalogUnchanged", False) for row in left),
                passiveConcurrentPairs=sum(q.startswith("DROP INDEX CONCURRENTLY ") for q in sources),
                parseOnlyPairs=sum(q.startswith("CALL ") for q in sources))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = check(args.binary, args.local_bin, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Standalone object comparisons passed", json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
