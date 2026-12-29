#!/usr/bin/env python3
"""Replay standalone PostgreSQL 16.15 address controls in a disposable cluster.

Each native command starts in the stock database and rolls back before
the next command. No renamed routine or language handler is invoked.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_control_conversions_cli import tiers
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_object_owner_cli import catalog_row
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PAIRS = "a37b1a3ddb14796345f170859af885b63a146b7fb6abad9e90add51b79404a26"
TREES = "7526fa36052c1fc99bfd1aac7198b8fabcac1a89e069d7662a617d2d269fe76e"
PRIOR = ["f114c8dc536c7c019cffa0268986b91e2d12bbf3213a4eb4a7880ea33c144649",
         "e0fc0058d5a42c95557c802c0cf5c835c9bb4b37d242883f5687656048985438"]
SUPPLIED = ["65c9089a066a616ed1fb57b1f5b50dbbae15e9f9d742c8b75dc537611e312005",
            "6dc1e209badbc3e6c647c6324d0cc536f046896e7a9bb1f983fec107e0a84ddb"]
NATIVE = "e1e546be2ea0ed20ca4d488f475855f2bd2345d0c583bc81e7e2067f49066d4b"
INVENTORY = "f926a7f761a3a04c446e51fadb22b3b33e4b191f98dca40d3e5490286dd1a42a"


def sources():
    from check_address_production_pairs_cli import CONTROLS
    from check_alter_object_cli import CASES
    from check_conversion_pairs_cli import ADAPTER, FORWARD, LANGUAGE, REVERSE
    from check_partial_moves_cli import EXTRA as moves
    from check_rename_lookup_cli import EXTRA as renames

    rows = [CONTROLS["table"][i][0] for i in (31, 32)] + [CONTROLS["domain"][2][0]]
    rows += [CASES[i][1] for i in (0, 18, 19, 20, 21, 22, 30)]
    rows += LANGUAGE + FORWARD + REVERSE + ADAPTER[2:4]
    rows += [moves[i] for i in (4, 6, 7, 16, 17)]
    rows += [renames[i][2] for i in (10, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24)]
    require(len(set(rows)) == len(rows) == 33, "address controls changed")
    return sorted(rows)


def snapshot(db):
    # Read the rows by address, so a rename cannot hide the successor.
    parts = [
        catalog_row("pg_type", "typname", "typowner", "oid=2281", ns="typnamespace", acl="typacl",
                    kind="typtype", array_oid="nullif(typarray,0)", password="false"),
        catalog_row("pg_proc", "proname", "proowner", "oid IN (456,3097)", ns="pronamespace",
                    acl="proacl", kind="prokind", args="proargtypes::oid[]", password="false"),
        catalog_row("pg_language", "lanname", "lanowner", "oid=13666", acl="lanacl", password="false"),
    ]
    objects = [r[0] for r in db.execute(" UNION ALL ".join(parts)).fetchall()]
    objects.sort(key=lambda o: (o["catalog"], o["oid"]), reverse=True)
    # Dependencies of the language include the extension membership and
    # supporting handler OIDs. The address must survive the spelling change.
    dependencies = db.execute("""
        SELECT classid, objid, objsubid, refclassid, refobjid, refobjsubid, deptype
        FROM pg_depend WHERE objid IN (456,3097,13666) OR refobjid IN (456,3097,13666)
        ORDER BY 1,2,3,4,5,6,7""").fetchall()
    extension = db.execute("SELECT oid,extname,extowner,extnamespace,extrelocatable FROM pg_extension").fetchall()
    require(extension == [(13662, "plpgsql", 10, 11, False)], extension)
    require(db.execute("SELECT current_schemas(true), pg_my_temp_schema(),"
                       " NOT EXISTS (SELECT FROM pg_class WHERE oid>=16384)").fetchone()
            == (["pg_catalog", "public"], 0, True), "nonempty relation inventory")
    return objects, dependencies, extension


def observe(db, sql, before):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql, prepare=False)
        except psycopg.Error as error:
            return (error.sqlstate, error.diag.message_primary), None
        after = snapshot(db)
        require(before[1:] == after[1:], ("dependency changed", sql))
        delta = [(old, new) for old, new in zip(before[0], after[0], strict=True) if old != new]
        if not delta:
            return ("00000", None), None
        require(len(delta) == 1 and delta[0][1] == dict(delta[0][0], name=delta[0][1]["name"]),
                ("expected a single renamed address", sql, delta))
        return ("00000", None), (delta[0][1], after[0])


def projection(objects, catalog):
    if catalog == "pg_language":
        return [o for o in objects if o["catalog"] == catalog]
    return sorted((o for o in objects if o["catalog"] in ("pg_proc", "pg_type")),
                  key=lambda o: (o["catalog"] == "pg_proc", o["oid"]))


def previous(row, outcome, initial, rules):
    (state, _), change = outcome
    valid = state == "00000"
    require(row["status"] == ("valid" if valid else "invalid") and row["externalConditions"]
            and row.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql." + state, row)
    proof = row.get("controlAddress")
    if proof is None:
        return row
    rule = proof["rule"]
    rules[rule] += 1
    require(proof["sqlstate"] == (None if valid else state) and row["assurance"] == "declarative", row)
    if valid:
        require(row["outputColumns"] == row["outputCollations"] == [] and "diagnostic" not in row
                and row["evidence"] == "declarative-derivation"
                and row.get("catalogUnchanged", False) == (change is None), row)
        if change:
            renamed, objects = change
            cat = renamed["catalog"]
            require(rule == "rename" and (proof["catalog"], proof["oid"]) == (cat, renamed["oid"])
                    and proof["before"]["owners"]["objects"] == projection(initial[0], cat)
                    and proof["after"] == dict(objects=projection(objects, cat), members=[]), proof)
        else:
            require(rule == "skipped", proof)
    else:
        require(row["evidence"] == "none" and "outputColumns" not in row and "after" not in proof, row)
        if rule == "destination":
            require((proof["catalog"], proof["oid"], state) == ("pg_extension", 13662, "3F000"), proof)
        elif rule == "crossDatabase":
            require(state == "0A000", proof)
        elif rule == "membership":
            require(state == "55000", proof)
        else:
            require(rule == "lookup", proof)
    old = dict(assurance="declarative", diagnostic=row["priorDiagnostic"],
               evidence="none", profile=row["profile"], status="unsupported")
    if "staticContract" in row:
        old["staticContract"] = row["staticContract"]
    return old


def replay(args, path):
    commands = sources()
    first = typed(args.binary, path, commands, None)
    rendered = [r["canonical"] for r in first]
    pairs = list(zip(commands, rendered, strict=True))
    require(fingerprint(pairs) == PAIRS and fingerprint([d["ast"] for d in first]) == TREES,
            "unreviewed SQL or AST")
    observations = []
    with local_cluster(args.local_bin) as db:
        initial = snapshot(db)
        require(fingerprint(initial) == INVENTORY, ("stock address inventory", fingerprint(initial)))
        for a, b in pairs:
            native = observe(db, a, initial)
            require(native == observe(db, b, initial), ("native rendering", a))
            observations.append(native)
        require(snapshot(db) == initial, "address rollback")
    require(fingerprint([r[0] for r in observations]) == NATIVE, "PostgreSQL diagnostics changed")
    records = [dict(sqlSha256=sha(a), canonicalSha256=sha(b), sqlstate=o[0][0])
               for (a, b), o in zip(pairs, observations, strict=True)]
    counts, replayed = {}, {}
    for mode, schema in enumerate((None, {"tables": []})):
        left = typed(args.binary, path, commands, schema) if mode else first
        right = typed(args.binary, path, rendered, schema)
        prior, rules = [], Counter()
        label = "compact" if mode else "fresh"
        for i, (a, b, pair, result, rec) in enumerate(zip(left, right, pairs, observations, records, strict=True)):
            require(a["canonical"] == b["canonical"] == pair[1] and a["ast"] == b["ast"] == first[i]["ast"]
                    and a["static"] == b["static"], ("rendering", pair))
            row = a["static"]
            old = previous(row, result, initial, rules)
            prior.append(old)
            tiers(args.binary, path if mode else None, pair, row)
            if result[1]:
                replayed[pair] = row["controlAddress"]
            rec[label] = dict(prior=old["status"], status=row["status"], staticSha256=fingerprint(row))
        require(fingerprint(prior) == PRIOR[mode], ("old address obligations changed", label, fingerprint(prior)))
        counts[label] = rules
    common = dict(rename=5, destination=1, crossDatabase=1)
    require(counts == dict(fresh=dict(common, membership=1), compact=dict(common, lookup=15, skipped=10)), counts)
    for pair, proof in replayed.items():
        explicit = typed(args.binary, path, pair, dict(tables=[], renameState=proof["before"]))
        for doc in explicit:
            row = doc["static"]
            require(row["status"] == "valid" and "controlAddress" not in row and
                    row["outputRenameCatalog"] == proof["after"], ("supplied rename state", pair, row))
    for schema, pin in zip((dict(tables=[dict(name="q", columns=[dict(name="k", type="int")])]),
                            dict(tables=[], rawModeVariables=["x"])), SUPPLIED, strict=True):
        docs = typed(args.binary, path, commands, schema)
        require(fingerprint([r["static"] for r in docs]) == pin, ("supplied context changed", schema))
    return dict(records=records, resolved=counts, explicitReplay=len(replayed))


def main():
    args = arguments()
    binary = digest(args.binary)
    with TemporaryDirectory() as tmp:
        report = replay(args, Path(tmp) / "schema.json")
    require(binary == digest(args.binary), "binary changed during replay")
    report.update(serverVersion=160015, inputs=33, pairsSha256=PAIRS, nativeSha256=NATIVE,
                  oldReports=PRIOR, suppliedReports=SUPPLIED, inventorySha256=INVENTORY, binarySha256=binary,
                  driverSha256=digest(Path(__file__)), postgresSha256=digest(args.local_bin / "postgres"))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Verified 33 address pairs including five OID-preserving renames.", report["resolved"])


if __name__ == "__main__":
    main()
