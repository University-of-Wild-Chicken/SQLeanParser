#!/usr/bin/env python3
"""Check PostgreSQL 16.15 cast and transform controls against an isolated stock catalog.

Only register reviewed casts and transforms, then roll back without
calling the registered functions. Compare both SQL spellings, both
assurance tiers and the earlier symbolic and supplied-catalog reports.
"""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_conversion_cli import PROFILE, normalized, snapshot_query
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PAIRS = "111e8497fe10b8ae63edff13820be8266a89d5b9a515830c4ba1ad243bccf8bf"
TREES = "6666da8193f4967921c32c0c707a107540367ac184bc6d3d4932de0edf2037c4"
PRIOR = ["5804bbaa824e95127d91e9b165cbe884a000b59a6a2d4a3dc5f0804378295bf3",
         "2a66f3569336a6a530cfb125ca27e03da837e13998dc1713a429526589660d63"]
INVENTORY = "c60f7116257b697b80e0b9f151a8bc7d6504f34c03e2f25693d78a4ee4dfbafb"
PSEUDO = "05048aedfa4cae4fce4e573988061f6ba997f0243c0707811db5c98e1457c7e7"
PSEUDO_FORMS = "419e7c657164bad9ef49bed375a509a3fbb8271c672b00c7f3a2a168b6622469"
NATIVE = "119f05650f79719e81a5d59464aba1eccb9ec6a96b95862bfd80bd71a31b1ec0"
TYPES = ["name", "int4", "int8", "text", "_int4", "varchar", "internal", "void", "missing"]
ROUTINES = ["sum", "count", "row_number", "hashvarlena", "varchar_support", "length", "absent", "authorization"]
# Positions in check_conversion_pairs_cli.CONTROLS. The other fourteen
# compact reports retain their catalog-independent refutations.
COMPACT = {
    1: "42809", 2: "42809", 11: "42P17", 13: "42809", 14: "42809", 15: "42883", 17: "42883",
    20: "00000", 21: "00000", 28: "00000", 29: "00000", 32: "42P17", 46: "00000", 47: "00000",
    54: "42704", 55: "42704", 56: "42704",
}


def sources():
    from check_conversion_cli import CASES as casts
    from check_conversion_identities_cli import CASES as identities
    from check_conversion_pairs_cli import CONTROLS, SETUP

    rows = [casts[i][1] for i in (4, 15, 16, 31, 35)]
    rows += [identities[i][0] for i in (8, 9, 11, 12, 14, 15, 16)]
    rows += [CONTROLS[i] for i in (*COMPACT, 10, 12, 16, 18, 19, 33, 42, 43, 44, 45, 48, 51, 52, 53)]
    rows.append(SETUP["reverse"][-1])
    require(len(rows) == len(set(rows)) == 44, "control set changed")
    return sorted(rows)


def snapshot(db):
    return snapshot_query(lambda sql: db.execute(sql).fetchone()[0], TYPES, ROUTINES)


def projection(rows):
    """Project only the visible schemas and type names the Lean rule can address."""
    return dict(rows, usableSchemas=rows["searchPath"],
                closedTypes=[r["name"] for r in rows["types"]],
                closedFunctions=list(dict.fromkeys([r["name"] for r in rows["functions"]] +
                                                   ["absent", "authorization"])))


def observe(db, sql, before):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql, prepare=False)
        except psycopg.Error as error:
            return (error.sqlstate, error.diag.message_primary), None
        after = snapshot(db)
        delta = [r for k in ("transforms", "casts") for r in after[k] if r not in before[k]]
        return ("00000", delta), projection(after)


def pseudo_types(db, binary, path, before):
    rows = db.execute("SELECT oid,typname FROM pg_type WHERE typtype='p' ORDER BY oid").fetchall()
    require(len(rows) == 26 and fingerprint(rows) == PSEUDO, rows)
    controls = [f'CREATE TRANSFORM FOR pg_catalog."{n}" LANGUAGE missing (FROM SQL WITH FUNCTION absent)'
                for _, n in rows]
    # The language is also absent. The type check must win, even for _record.
    for mode in (None, {"tables": []}):
        docs = typed(binary, path, controls, mode)
        pairs = list(zip(controls, [d["canonical"] for d in docs], strict=True))
        require(fingerprint(pairs) == PSEUDO_FORMS, "changed pseudo-type forms")
        rendered = typed(binary, path, [b for _, b in pairs], mode)
        for (sql, other), doc, again in zip(pairs, docs, rendered, strict=True):
            static = doc["static"]
            require(doc["ast"] == again["ast"] and static == again["static"] and other == again["canonical"]
                    and static["status"] == "invalid" and static["diagnostic"]["code"] == "postgresql.42809",
                    (sql, static))
            if mode is None:
                native, _ = observe(db, sql, before)
                require(native[0] == "42809" and "pseudo-type" in native[1] and
                        observe(db, other, before) == (native, None), (sql, native))
    return len(rows)


def previous(row, state):
    """Check the conditional proof before reconstructing the original conversion obligation."""
    proof = row["controlConversion"]
    code = None if state == "00000" else state
    require(row["externalConditions"] and row["assurance"] == "declarative" and row["profile"] == PROFILE
            and row["priorDiagnostic"]["code"] == "conversion.catalog" and proof["sqlstate"] == code, row)
    if code:
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                and row["evidence"] == "none" and proof["rule"] in ("refutation", "lookup")
                and proof.get("after") is None and "outputColumns" not in row, row)
    else:
        require(row["status"] == "valid" and row["evidence"] == "declarative-derivation"
                and row["outputColumns"] == row["outputCollations"] == [] and "diagnostic" not in row
                and proof["rule"] in ("registration", "skipped")
                and row.get("catalogUnchanged", False) == (proof["rule"] == "skipped"), row)
    old = dict(assurance="declarative", diagnostic=row["priorDiagnostic"],
               evidence="none", profile=PROFILE, status="unsupported")
    if "staticContract" in row:
        old["staticContract"] = row["staticContract"]
    return old


def history(i, mode, doc, state):
    if "controlConversion" in doc:
        prior = previous(doc, state)
        require(("staticContract" in prior) == bool(mode), (i, prior))
        return prior
    if not mode and i in (37, 38):
        # Prior fresh lookup reported a missing language for void before
        # checking its type kind, or left it undecided with plpgsql.
        require(state == "42809" and doc["diagnostic"]["code"] == "postgresql.42809"
                and doc["status"] == "invalid" and doc["externalConditions"], (i, doc))
        if i == 37:
            return dict(doc, diagnostic=dict(doc["diagnostic"], code="postgresql.42704"))
        return dict(assurance="declarative", diagnostic=dict(code="conversion.catalog",
                    message="Supply closed named type, function and dependency inventories"),
                    evidence="none", profile=PROFILE, status="unsupported")
    if not mode:
        require(doc.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql." + state, (i, doc))
    return doc


def tiers(binary, schema, spellings, row):
    for text in spellings:
        require(assurance(binary, text, "contract", schema) == row, ("declarative drift", text))
        checked = dict(row, assurance="executable", status="rejected")
        if row["status"] == "valid":
            checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
        require(assurance(binary, text, "checked", schema) == checked, ("executable drift", text))


def replay(args, path):
    from check_conversion_pairs_cli import CONTROLS

    commands = sources()
    first = typed(args.binary, path, commands, None)
    rendered = [doc["canonical"] for doc in first]
    pairs = list(zip(commands, rendered, strict=True))
    require(fingerprint(pairs) == PAIRS and fingerprint([d["ast"] for d in first]) == TREES,
            "unreviewed spelling or AST")
    with local_cluster(args.local_bin) as db:
        require(db.execute("SHOW server_version_num").fetchone() == ("160015",), "PostgreSQL version")
        original = snapshot(db)
        require(fingerprint(original) == INVENTORY, ("stock schema changed", fingerprint(original)))
        before = projection(original)
        pseudo = pseudo_types(db, args.binary, path, original)
        observations = []
        for a, b in pairs:
            row = observe(db, a, original)
            require(row == observe(db, b, original), ("native rendering", a))
            observations.append(row)
        require(snapshot(db) == original, "conversion rollback")
    require(fingerprint([r[0] for r in observations]) == NATIVE, "changed PostgreSQL outcomes")
    observed = {q: outcome[0][0] for q, outcome in zip(commands, observations, strict=True)}
    require({i: observed[CONTROLS[i]] for i in COMPACT} == COMPACT, "stock conversion precedence")
    records = [dict(sqlSha256=sha(a), canonicalSha256=sha(b), sqlstate=o[0][0])
               for (a, b), o in zip(pairs, observations, strict=True)]
    replayed = {}
    counts = {}
    for mode, schema in enumerate((None, {"tables": []})):
        left = typed(args.binary, path, commands, schema) if mode else first
        right = typed(args.binary, path, rendered, schema)
        prior, rules = [], Counter()
        label = "compact" if mode else "fresh"
        for i, (a, b, pair, result, rec) in enumerate(zip(left, right, pairs, observations, records, strict=True), 1):
            require(a["canonical"] == b["canonical"] == pair[1] and a["ast"] == b["ast"] == first[i-1]["ast"]
                    and a["static"] == b["static"], ("rendering", i))
            row = a["static"]
            (state, _), after = result
            old = history(i, mode, row, state)
            prior.append(old)
            if old["status"] == "unsupported":
                require(row["status"] == ("valid" if state == "00000" else "invalid"), (i, label, row))
                proof = row.get("controlConversion", {})
                rule = proof.get("rule", "type-kind")
                rules[rule] += 1
                if rule in ("registration", "refutation"):
                    predicted = normalized(deepcopy(proof["after"])) if proof["after"] is not None else None
                    require(proof["before"] == before and predicted == after, ("projected delta", i, label, proof))
                    replayed[pair[0]] = result
                elif rule == "skipped":
                    require(after == before, ("unexpected cast removal", i))
                tiers(args.binary, path if mode else None, pair, row)
            rec[label] = dict(prior=old["status"], status=row["status"], staticSha256=fingerprint(row))
        require(fingerprint(prior) == PRIOR[mode], ("earlier conversion obligations changed", label, fingerprint(prior)))
        counts[label] = rules
    require([sum(c.values()) for c in counts.values()] == [26, 30], counts)
    # The identical inventory must be accepted by the ordinary checker.
    supplied = typed(args.binary, path, list(replayed), dict(tables=[], conversionState=before))
    for doc, ((state, _), after) in zip(supplied, replayed.values(), strict=True):
        row = doc["static"]
        require("controlConversion" not in row and row["status"] == ("valid" if after else "invalid")
                and row.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql." + state,
                ("supplied conversion state", row))
        if after:
            require(normalized(row["outputConversionState"]) == after, "explicit conversion successor")
    for schema, pin in (
        (dict(tables=[dict(name="t", columns=[dict(name="i", type="int")])]), PRIOR[1]),
        (dict(tables=[], conversionState={}), "7403694430e1fcac00a5f153fd94a71d77ab23f27c51b5fba2f7b91a96f76a16"),
        (dict(tables=[], rawModeVariables=["v"]), "8e8fdea41b3f0ebd0abf1784df1ac96fcf268ef96b8a5b814444557fad68dedc"),
    ):
        docs = typed(args.binary, path, commands, schema)
        require(fingerprint([r["static"] for r in docs]) == pin, ("supplied context changed", schema))
    return dict(records=records, resolved=counts, pseudoTypes=pseudo, explicitReplay=len(supplied))


def main():
    args = arguments()
    binary = digest(args.binary)
    with TemporaryDirectory() as tmp:
        report = replay(args, Path(tmp) / "schema.json")
    require(binary == digest(args.binary), "binary changed during replay")
    report.update(serverVersion=160015, inputs=44, pairsSha256=PAIRS, nativeSha256=NATIVE,
                  oldReports=PRIOR, inventorySha256=INVENTORY, binarySha256=binary,
                  driverSha256=digest(Path(__file__)), postgresSha256=digest(args.local_bin / "postgres"))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Verified 44 cast/transform pairs and 26 pseudo-type controls.", report["resolved"])


if __name__ == "__main__":
    main()
