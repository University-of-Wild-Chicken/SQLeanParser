#!/usr/bin/env python3
"""Conditional stock CTAS decisions for the explicit empty table inventory.

Only the pinned rollback group runs in a disposable PostgreSQL 16.15 database.
A separate Parse/Describe group covers the replication-slot reader, oversized
repeat and symbolic populations. Five CLI-only spellings use the reviewed
blank-table siblings from check_initial_destinations_cli.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_domain_production_pairs_cli import typed
from check_initial_catalog_inputs_cli import CASES as CATALOG
from check_initial_database_transitions_cli import local_cluster
from check_initial_destination_analysis_cli import CASES as ANALYSIS, descriptor
from check_initial_destinations_cli import CASES as DESTINATIONS, initial
from check_initial_extension_opclass_cli import arguments
from check_initial_query_children_cli import RESOLVED
from check_initial_routine_options_cli import assurance
from check_initial_series_population_cli import CASES as SYMBOLIC, expected, stock
import check_initial_transfer_cli as transfer
from check_materialization_transitions_cli import previous
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PAIRS = "8a8451ba3da85d48af6c65a4df1c23da38a7fa3383949ed6ff97b0799cb75219"
ASTS = "d43c1122bde6003bbbbd468ffc4903508ac22a760c76c36a05e882dfc8bfb894"
FRESH = "0289009fcb5f38be7a6bfabc423333a1cfde45674b7eb2f1c2c21b0572649164"
PRIOR = "910ec96f6d253e033ce93d6ba1ae6cefd027e96850a6dba0d4023f3be636a685"
NATIVE = "b6e89d608f6470f45dfb0a59c6a73ad78e0be54fbf809c6594301f81bed03804"


def cases():
    rows = []
    for i, (sql, state) in enumerate(ANALYSIS):
        if i not in (2, 6, 16, 44, 45, 47):
            rows.append((sql, state, "describe" if state == "describe" else "rollback"))
    for i in [1, *range(3, 20), 23, 24, 36, *range(50, 72)]:
        _, sql, state = DESTINATIONS[i]
        rows.append((sql, state, "rollback"))
    for i in [19, 55, 56]:
        sql, state = CATALOG[i]
        rows.append((sql, state, "rollback"))
    rows += [(sql, "00000", "symbolic") for sql, *_ in SYMBOLIC]
    rows += [(sql.removesuffix(";"), state, "sibling") for sql, state in RESOLVED[2:]]
    rows += [(transfer.QUERY_CASES[8][1], "00000", "source")]
    rows += [(transfer.CASES[21][1], "3F000", "rollback")]
    rows += [(transfer.EXPLAIN_CASES[i][0], "3F000", "rollback") for i in (5, 7)]
    rows += [(transfer.LITERAL_BOUNDARIES[11][0], "42704", "rollback")]
    return sorted(rows)


def reviewed(binary, path):
    rows = cases()
    texts = [sql for sql, _, _ in rows]
    original = typed(binary, path, texts, None)
    pairs = [(sql, doc["canonical"], state, route)
             for (sql, state, route), doc in zip(rows, original, strict=True)]
    require(len(set(texts)) == 107 and fingerprint(pairs) == PAIRS, "unreviewed command or spelling")
    require(fingerprint([doc["ast"] for doc in original]) == ASTS and
            fingerprint([doc["static"] for doc in original]) == FRESH, "AST or fresh contract changed")
    return pairs, original


def described(db, sql, route, text):
    # Neither the command nor its SELECT may be bound or executed.
    query = text[text.index("SELECT "):].rstrip(";").removesuffix(" WITH DATA")
    result = observe(db, text, {})
    child = observe(db, query, {})
    require(result == dict(status="described", parameters=[], columns=[]) and
            child["status"] == "described" and not child["parameters"], (text, result, child))
    cols = child["columns"]
    if route == "symbolic":
        case, = [r for r in SYMBOLIC if r[0] == sql]
        return dict(symbolicPopulation=expected(case, cols))
    if route == "source":
        require(cols == [["lsn", "pg_lsn"], ["xid", "xid"], ["data", "text"]], cols)
        return dict(describedSource=dict(name="described_slot", temporary=False, columns=cols, attributes=None))
    require(route == "describe" and cols == [["p", "text"]], (route, cols))
    return dict(destinationDescriptor=dict(
        schema="public", name="trial", withData=True,
        fields=[dict(name="p", sqlType="text", modifier=-1, collation="default")]))


def rollback(db, text):
    import psycopg
    require(text.startswith(("CREATE TABLE ", "CREATE MATERIALIZED VIEW ", "EXPLAIN ")) and
            all(s not in text for s in ("pg_logical_slot", "1073741824", "zero_grid")), text)
    try:
        with db.transaction(force_rollback=True):
            cur = db.execute(text)
            table = descriptor(db, not text.rstrip(";").endswith("WITH NO DATA"))
            require(table is not None, ("missing destination", text))
            if text.startswith("EXPLAIN "):
                require([(c.name, c.type_code) for c in cur.description] == [("QUERY PLAN", 25)], text)
                return dict(explainedDestination=table)
            return dict(destinationDescriptor=table)
    except psycopg.Error as exc:
        return dict(sqlstate=exc.sqlstate)


def native(bins, pairs):
    require(fingerprint(pairs) == PAIRS, "unreviewed PostgreSQL probes")
    results = {}
    with local_cluster(bins) as db:
        initial(db)
        stock(db)
        for sql, canonical, state, route in pairs:
            if route == "sibling":
                continue
            observations = []
            for text in (sql, canonical):
                obs = rollback(db, text) if route == "rollback" else described(db, sql, route, text)
                require(obs.get("sqlstate", "00000") == ("00000" if state == "describe" else state),
                        (text, obs, state))
                observations.append(obs)
            require(observations[0] == observations[1], (sql, canonical, observations))
            results[sql] = observations[0]
            require(db.execute(transfer.EMPTY).fetchone() == (True,), "destination escaped rollback")
        initial(db)
    for sql, canonical, state, route in pairs:
        if route == "sibling":
            peer = sql.replace("zero_grid", "blank", 1)
            require((peer, canonical.replace("zero_grid", "blank", 1), state, "rollback") in pairs
                    and results[peer] == dict(sqlstate=state), (sql, peer))
            results[sql] = results[peer]
    return results


def confirm(compact, fresh):
    """Check the new evidence before reconstructing the previous compact report."""
    prior = previous(compact)
    marker = compact["standaloneDestination"]
    require(compact["priorDiagnostic"] == prior["diagnostic"] and
            prior["staticContract"]["kind"] == "destination-prerequisites" and compact["externalConditions"] and
            "outputMaterializationState" not in compact and "outputTablePlacement" not in compact,
            ("bad compact destination", compact))
    fields = {"externalConditions", "standaloneDestination", "priorDiagnostic", "staticContract"}
    require({k: v for k, v in compact.items() if k not in fields} ==
            {k: v for k, v in fresh.items() if k != "externalConditions"}, ("fresh mismatch", compact, fresh))
    code = fresh.get("diagnostic", {}).get("code")
    if code:
        scope = "rejection"
        if fresh.get("refutation") == "initial-query-child":
            rule = "regrole"
        elif fresh["profile"] == transfer.PROFILE:
            rule = "namespace" if code == "postgresql.3F000" else "transfer"
        else:
            rule = "analysis"
    elif "symbolicPopulation" in fresh:
        scope, rule = "symbolic-population", "series"
    elif "describedSource" in fresh:
        scope, rule = "source-descriptor", "source"
    else:
        scope = "destination-descriptor"
        rule = "explain" if "explainedDestination" in fresh else "analysis"
    require(marker == dict(scope=scope, rule=rule, sqlstate=code and code.removeprefix("postgresql.")),
            (marker, fresh))
    return prior


def check(args, path):
    pairs, fresh = reviewed(args.binary, path)
    results = native(args.local_bin, pairs)
    require(fingerprint(results) == NATIVE, ("native observations changed", fingerprint(results)))
    texts, canonical, _, _ = zip(*pairs, strict=True)
    inputs = typed(args.binary, path, texts, {"tables": []})
    printed = typed(args.binary, path, canonical, {"tables": [], "rawModeVariables": []})
    path.write_text('{"tables":[]}')
    prior, records = [], []
    for i, (sql, form, state, route) in enumerate(pairs):
        a, b = inputs[i], printed[i]
        doc, obs = a["static"], results[sql]
        require(a["ast"] == b["ast"] == fresh[i]["ast"] and a["canonical"] == b["canonical"] == form and
                doc == b["static"], ("rendering drift", sql, form))
        prior.append(confirm(doc, fresh[i]["static"]))
        if "sqlstate" in obs:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state, (sql, doc))
        else:
            require(doc["status"] == "valid" and all(doc[k] == v for k, v in obs.items()), (sql, obs, doc))
        checked = dict(doc, assurance="executable", status="rejected")
        if doc["status"] == "valid":
            checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
        for text in (sql, form):
            require(assurance(args.binary, text, "contract", path) == doc and
                    assurance(args.binary, text, "checked", path) == checked, ("tier mismatch", text, doc))
        records.append(dict(sqlSha256=sha(sql), canonicalSha256=sha(form), observed=route, native=obs,
                            status=doc["status"], evidence=doc["standaloneDestination"],
                            staticSha256=fingerprint(doc)))
    require(fingerprint(prior) == PRIOR, "changed original prerequisite contract or diagnostic")
    for schema in ({"tables": [], "rawModeVariables": ["v"]},
                   {"tables": [{"name": "q", "columns": [{"name": "id", "type": "int"}]}]}):
        for row in typed(args.binary, path, texts, schema):
            require("standaloneDestination" not in row["static"], ("overrode explicit state", row))
    return records


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = check(args, Path(tmp) / "empty.json")
    report = dict(serverVersion=160015, pairsSha256=PAIRS, astSha256=ASTS, nativeSha256=NATIVE,
                  freshSha256=FRESH, priorSha256=PRIOR, driverSha256=digest(Path(__file__)),
                  binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                  counts=Counter(r["evidence"]["scope"] for r in records),
                  routes=Counter(r["observed"] for r in records), records=records)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"Verified {len(records)} standalone destination pairs. {dict(report['counts'])}")


if __name__ == "__main__":
    main()
