#!/usr/bin/env python3
"""Check conditional CREATE SUBSCRIPTION admission without contacting a publisher.

The corpus statement goes only to the local SQLean parser. PostgreSQL receives
separate fixed controls with no credentials. Neither a publisher nor an
executable catalog transition is inferred from successful admission.
"""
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
from check_sql_polymorphic_families_cli import assurance

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-28-routine-entry/open-statements.json"
INPUT = "4d91918d9f53347f231552e9c075390c2c3f18411299eeb1f6f81bcf50e12c93"
PRIOR = "06bda1bde4539506846116e923fcd10c80d22d6a1e4cd957fbc1a026c15157ca"
PREREQUISITES = "7c7cf8527f3b4b10aa32e5e8a85929b3cdcea72d4a52da6356a9198882e5be22"
MODES = {"fresh": None, "explicit": {"tables": []}, "compact": {"tables": [], "rawModeVariables": []}}
OBLIGATION = dict(status="required", connectionKeys=["dbname", "password"], publisherContacted=False,
                  catalogCertified=False,
                  remaining=["transport", "authentication", "publication-lookup", "remote-slot", "synchronization"])


def population():
    row, = [r for r in json.loads(BASE.read_bytes())["records"] if r["kind"] == "replicationDDL"]
    require(fingerprint(row) == INPUT and row["statementSha256"] == sha(row["source"]) and
            row["open"] == {"fresh.outer": "replication.catalog", "explicit.outer": "replication.catalog"},
            "unreviewed subscription request")
    return row


def local_controls(bins):
    """Only static SQL literals below reach the server. Nothing here accepts a witness as input."""
    import psycopg
    from psycopg.conninfo import conninfo_to_dict
    from check_initial_replication_cli import initial

    # PQconninfoParse only, using unrelated local keyword tokens in both orders.
    for pair in ("dbname=lexer_only password=token1", "password=token1 dbname=lexer_only"):
        require(conninfo_to_dict(pair) == {"dbname": "lexer_only", "password": "token1"},
                "keyword parse mismatch")
    with local_cluster(bins) as db:
        before = initial(db)
        require(db.execute("SHOW listen_addresses").fetchone() == ("",), "private cluster required")
        # The default create_slot transaction guard precedes connection
        # parsing. An intentionally malformed keyword prevents any possible
        # publisher connection independently of that transaction guard.
        try:
            with db.transaction(force_rollback=True):
                db.execute("CREATE SUBSCRIPTION guard_probe CONNECTION 'invalid_keyword' PUBLICATION probe_pub")
        except psycopg.Error as exc:
            require(exc.sqlstate == "25001", ("default startup guard", exc.sqlstate))
        else:
            raise AssertionError("default guard did not reject the command")
        require(initial(db) == before, "transaction guard changed replication state")
        with db.transaction(force_rollback=True):
            db.execute("CREATE SUBSCRIPTION detached_probe CONNECTION '' PUBLICATION probe_pub "
                       "WITH (connect=false,slot_name=NONE)")
            control = db.execute("""SELECT subname,subenabled,subbinary,subrunasowner,subpublications,
                    subslotname,subconninfo='',NOT EXISTS (TABLE pg_replication_slots),
                    NOT EXISTS (SELECT FROM pg_stat_subscription WHERE pid IS NOT NULL)
                FROM pg_subscription""").fetchall()
            require(control == [("detached_probe", False, False, False, ["probe_pub"], None, True, True, True)],
                    "disconnected defaults drift")
        require(initial(db) == before, "detached setup escaped rollback")
        return before, dict(initialSha256=fingerprint(before), transactionGuard="25001", offlineKeywordOrders=2,
                            clientLibpqVersion=psycopg.pq.version(), detachedSlotless=True,
                            publisherContacted=False, witnessExecuted=False)


def previous(report, compact):
    """Require the explicit outstanding obligation before recovering the old report."""
    expected = dict(subscription="demo", publications=["remote"], connectionKey="dbname", port=None,
                    enabled=True, createSlot=True, slotName="demo", copyData=True, binary=False, runAsOwner=False)
    require(report["profile"] == "sqlean-pg16-subscription-admission-v0.1" and
            report["status"] == "valid" and report["assurance"] == "declarative" and
            report["evidence"] == "declarative-derivation" and report["stage"] == "publisher-connection" and
            report["subscriptionRequest"] == expected and report["publisherObligation"] == OBLIGATION and
            "catalogUnchanged" not in report and "outputReplicationState" not in report and
            "replicationTransition" not in report and "publisherAnalysis" not in report and
            "diagnostic" not in report and "sqlstate" not in report, "expected a local publisher request only")
    require(any("outside a transaction block" in c for c in report["externalConditions"]) and
            any("publisher" in c and "can fail" in c for c in report["externalConditions"]),
            "missing execution conditions")
    old = dict(assurance="declarative", diagnostic=report["priorDiagnostic"], evidence="none",
               profile="sqlean-pg16-logical-replication-v0.1", status="unsupported")
    if "staticContract" in report:
        old["staticContract"] = report["staticContract"]
    require(fingerprint(old) == (PREREQUISITES if compact else PRIOR), "changed prior obligation")
    return old


def paired(binary, path, schema, row):
    texts = [row["source"], row["canonical"]]
    a, b = typed(binary, path, texts, schema)
    require(a["canonical"] == b["canonical"] == row["canonical"] and a["ast"] == b["ast"] and
            fingerprint(a["ast"]) == row["astSha256"] and a["static"] == b["static"], "entry rendering")
    report = a["static"]
    require("synthetic_only" not in json.dumps(report) and "dbname=" not in json.dumps(report),
            "connection value in static evidence")
    return report


def direct(binary, schema, row, report):
    checked = dict(report, assurance="executable", status="checked", evidence="checker-acceptance",
                   typePrecision="family")
    for text in (row["source"], row["canonical"]):
        for tier, expected in (("contract", report), ("checked", checked)):
            require(assurance(binary, text, tier, schema) == expected, ("publisher tier mismatch", tier))


def variants(binary, path, schema, expected):
    # No variant reaches PostgreSQL. Changing the database and password
    # together must not change any part of the public static judgment.
    good = ["dbname=another1 password=marker_1", "password=marker_2 dbname=another2"]
    other = ["dbname=x password=a password=b", "dbname=x host=test password=y", "password=z",
             "dbname=x password=", "dbname=x password=a port=1", "service=test password=y"]
    texts = [f"CREATE SUBSCRIPTION demo CONNECTION '{s}' PUBLICATION remote" for s in good + other]
    for i, item in enumerate(typed(binary, path, texts, schema)):
        if i < len(good):
            require(item["static"] == expected, "credential-dependent evidence")
        else:
            require("publisherObligation" not in item["static"], "unverified connection syntax")
    return len(texts)


def main():
    args = arguments()
    before = digest(args.binary)
    row = population()
    inventory, controls = local_controls(args.local_bin)
    reports, variants_count = {}, 0
    with TemporaryDirectory() as temp:
        path = Path(temp) / "schema.json"
        for mode, schema in MODES.items():
            result = paired(args.binary, path, schema, row)
            previous(result, schema is not None)
            direct(args.binary, path if schema else None, row, result)
            variants_count += variants(args.binary, path, schema, result)
            reports[mode] = result
        for env in (dict(tables=[], rawModeVariables=["v"]), dict(tables=[], extra=True)):
            richer = paired(args.binary, path, env, row)
            require(fingerprint(richer) == PRIOR, "application environment replaced by stock assumptions")
        supplied = paired(args.binary, path, dict(tables=[], replicationState={}), row)
        require(fingerprint(supplied) == "ec3343227884cd8761fda85a4ae2b3d387ee4810ad828044045a8e358ea09cbe",
                "malformed supplied catalog ignored")
        explicit = paired(args.binary, path, dict(tables=[], replicationState=inventory), row)
        require(explicit["status"] == "unsupported" and explicit["diagnostic"]["code"] == "replication.scope"
                and fingerprint(explicit) == "e59cb177574a7bdcd216850171676250ec4d204021f2fa2a3b90e6c7c6250c68",
                "explicit catalog transition lost its publisher precondition")
    require(digest(args.binary) == before, "changed executable")
    report = dict(binarySha256=before, driverSha256=digest(Path(__file__)), inputsSha256=INPUT,
                  postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                  pairs=1, nativeWitnessPairs=0, resolvedProfiles=["fresh", "explicit"],
                  assuranceChecks=4 * len(MODES), staticVariants=variants_count, suppliedControls=4,
                  decisionsSha256=fingerprint(reports), stage="publisher-connection", controls=controls,
                  publisherObligation=OBLIGATION)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("1 conditional subscription pair, 12 direct checks, publisher obligation retained")


if __name__ == "__main__":
    main()
