#!/usr/bin/env python3
"""Compare detached registrations and local missing targets on PostgreSQL 16.15.

The potentially connecting request is exclusively a local admission check.
It is never passed to SQL execution. The three CREATE SUBSCRIPTION pairs
are pinned separately from that guard and must explicitly disable connect.
"""
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_replication_transitions_cli import catalog
from check_stock_publisher_entry_cli import previous as prior_request
from check_sql_polymorphic_families_cli import assurance

PROFILE = "sqlean-pg16-stock-publisher-analysis-v0.1"
BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-27-relation-commands/open-statements.json"
INPUTS = "164e8a9c9bb4d7fed6db4e70883900baa74d40bc2de5789ce06e20953836487a"
REQUEST = "9d39797bddb72ee94631643b0fdd081ec3bc46b9317203ef8012cd7dc6ff54ae"
PRIOR = {
    "fresh": "0c80d745a6d9d56f2030cb5611bd731430c5c7ff197caa3fa7a97f30e9554a8e",
    "explicit": "a1e2b7f533ec37de12caa09d9f5e3e65f3bcffa0137ab95842bed3c6e3e7d6e6",
    "rich": "44dad6ac812fe8d63e7dd05cd514b25d29e257e08529a39ba2c4a98adf9f0b77",
}
PROFILES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["v"]}}
RULES = {"subscriptionCreate": ("detached-subscription", "00000"),
         "subscriptionOptions": ("subscription-options", "42704"),
         "subscriptionConnection": ("subscription-connection", "42704"),
         "publicationMembers": ("publication-lookup", "42704"),
         "publicationCreate": ("publication-relation", "42P01")}
DETACHED = re.compile(
    r"""CREATE SUBSCRIPTION "?[a-z_]+"? CONNECTION '(host=a port=1|port=65536|password=synthetic_only)' """
    r"""PUBLICATION "?[a-z_]+"? WITH \((?:connect=false|"connect" = 'false')\);?""")


def population():
    rows = [r for r in json.loads(BASE.read_bytes())["records"] if r["kind"] == "replicationDDL"]
    require(len(rows) == 8 and fingerprint(rows) == INPUTS, "unreviewed replication statements")
    for row in rows:
        require(sha(row["source"]) == row["statementSha256"] and set(row["open"].values()) ==
                {"replication.catalog"}, "replication fingerprint drift")
    return rows


def inventory(db):
    source = (ROOT / "SQLean/InitialCatalog/Types.lean").read_text()
    names = set(json.loads(source.split("def informationSchemaNames : List String :=", 1)[1].split("]", 1)[0] + "]"))
    rows = db.execute("""SELECT c.relname, t.typname FROM pg_class c LEFT JOIN pg_type t ON
        t.oid=c.reltype AND t.typnamespace=c.relnamespace AND t.typrelid=c.oid
        WHERE c.relnamespace='information_schema'::regnamespace ORDER BY c.relname COLLATE "C" """).fetchall()
    require(len(rows) == 69 and all(r == t and r in names for r, t in rows), "information_schema drift")
    return fingerprint(rows)


def observe(db, text, operation, args):
    require(operation in RULES and catalog(db, None) == dict(publications=[], subscriptions=[]),
            "local empty catalog required")
    require(db.execute("SELECT pg_my_temp_schema(), current_schemas(true)").fetchone()
            == (0, ["pg_catalog", "public"]), "changed lookup path")
    keys = []
    if operation == "subscriptionCreate":
        match = DETACHED.fullmatch(text)
        require(match and args["connection"] == match[1] and
                args["options"] == [dict(name="connect", value="false", integer=False)], "detachment required")
        keys = [word.split("=", 1)[0] for word in match[1].split(" ")]
    else:
        # Neither ALTER command can find a local target. CREATE is
        # permitted in this branch only for the reviewed publication.
        require(text.startswith(("ALTER SUBSCRIPTION ", "ALTER PUBLICATION ", "CREATE PUBLICATION "))
                and ";" not in text.removesuffix(";"), "unexpected command")
    with db.transaction(force_rollback=True):
        try:
            db.execute(text)
        except psycopg.Error as exc:
            return dict(sqlstate=exc.sqlstate, source=exc.diag.source_function, effect=None, connectionKeys=[])
        require(operation == "subscriptionCreate", "unexpected successful command")
        # Also checks the exact stored connection, absence of worker
        # processes, no remote slot and the local origin, without printing values.
        after = catalog(db, args["connection"])
        sub, = after["subscriptions"]
        require(not after["publications"], "unexpected publication")
        return dict(sqlstate="00000", source=None, effect=sub, connectionKeys=keys)


def previous(report, observation):
    fact = report["publisherAnalysis"]
    state = observation["sqlstate"]
    require(report["profile"] == PROFILE and report["assurance"] == "declarative" and
            report["priorDiagnostic"]["code"] == "replication.catalog" and
            RULES[observation["operation"]] == (fact["rule"], state) and
            all(fact[k] == observation[k] for k in ("sqlstate", "effect", "connectionKeys")),
            "local replication decision differs")
    conditions = " ".join(report["externalConditions"])
    require("libpq 16" in conditions and "stock information_schema" in conditions and
            "no remote slot" in conditions, "stock conditions omitted")
    if state == "00000":
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation" and
                report["catalogUnchanged"] is False and "diagnostic" not in report, "registration evidence")
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none" and
                report["diagnostic"]["code"] == "postgresql." + state and "catalogUnchanged" not in report,
                "local lookup evidence")
    old = dict(assurance="declarative", diagnostic=report["priorDiagnostic"], evidence="none",
               profile="sqlean-pg16-logical-replication-v0.1", status="unsupported")
    if "staticContract" in report:
        old["staticContract"] = report["staticContract"]
    return old


def direct(binary, path, row, report):
    checked = dict(report, assurance="executable", status="rejected")
    if report["status"] == "valid":
        checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    for text in (row["source"], row["canonical"]):
        for tier, expected in (("contract", report), ("checked", checked)):
            value = assurance(binary, text, tier, path)
            require(value == expected, (row["statementSha256"], tier))


def paired(binary, path, schema, rows):
    first = typed(binary, path, [r["source"] for r in rows], schema)
    second = typed(binary, path, [r["canonical"] for r in rows], schema)
    for row, a, b in zip(rows, first, second, strict=True):
        require(a["canonical"] == b["canonical"] == row["canonical"] and a["ast"] == b["ast"]
                and fingerprint(a["ast"]) == row["astSha256"] and a["static"] == b["static"], row["statementSha256"])
        require(not any(value in json.dumps(a["static"]) for value in
                        ("synthetic_only", "host=a", "host=other", "port=65536", "dbname=missing")),
                "connection value in static evidence")
    return first


def native(db, rows, items):
    records = {}
    for row, item in zip(rows, items, strict=True):
        key = row["statementSha256"]
        if key == REQUEST:
            continue
        (op, args), = item["ast"]["replicationDDL"]["command"].items()
        left = observe(db, row["source"], op, args)
        right = observe(db, row["canonical"], op, args)
        require(left == right and RULES[op][1] == left["sqlstate"], (key, left, right))
        records[key] = dict(operation=op, **left)
    require(len(records) == 7 and catalog(db, None) == dict(publications=[], subscriptions=[]),
            "native count or rollback drift")
    return records


def main():
    args = arguments()
    before = digest(args.binary)
    rows = population()
    decisions, profiles = [], {}
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "schema.json"
        stock = inventory(db)
        for mode, schema in PROFILES.items():
            items = paired(args.binary, path, schema, rows)
            if mode == "fresh":
                observations = native(db, rows, items)
            prior, counts, requests = [], Counter(), 0
            for row, item in zip(rows, items, strict=True):
                key, report = row["statementSha256"], item["static"]
                decisions.append([mode, key, report])
                if key == REQUEST and mode != "rich":
                    prior.append(prior_request(report, schema is not None))
                    direct(args.binary, path if schema else None, row, report)
                    requests += 1
                    continue
                if mode + ".outer" not in row["open"]:
                    require("publisherAnalysis" not in report, (key, mode))
                    if mode == "rich":
                        require(report["status"] == "unsupported", (key, mode))
                    prior.append(report)
                    continue
                prior.append(previous(report, observations[key]))
                direct(args.binary, path if schema else None, row, report)
                counts[observations[key]["sqlstate"]] += 1
            require(fingerprint(prior) == PRIOR[mode], (mode, fingerprint(prior)))
            profiles[mode] = dict(resolved=sum(counts.values()) + requests,
                                  retained=len(rows) - sum(counts.values()) - requests,
                                  publisherRequests=requests, states=counts)
    checks = 4 * sum(p["resolved"] for p in profiles.values())
    require(checks == 52 and digest(args.binary) == before, "tier count or executable changed")
    report = dict(binarySha256=before, driverSha256=digest(Path(__file__)), inputsSha256=INPUTS,
                  postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                  pairs=len(rows), nativePairs=len(observations), localAdmissionPair=REQUEST,
                  inventorySha256=stock, assuranceChecks=checks, profiles=profiles,
                  decisionsSha256=fingerprint(decisions), native=observations)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"{len(rows)} replication pairs, {len(observations)} native pairs, {checks} direct checks")


if __name__ == "__main__":
    main()
