#!/usr/bin/env python3
"""Compare standalone CREATE TABLE decisions and physical catalog effects with PostgreSQL 16.15.

Only reviewed source and canonical DDL are executed. Each statement
runs in its own rolled-back transaction on a private bootstrap cluster.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PROFILE = "sqlean-pg16-stock-table-analysis-v0.1"
BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-27-routine-analysis/open-statements.json"
INPUTS = "b62def97e270b9539ab291955a6a30ec59d0c044320df6dd772027d3927cc61a"
# Full prior reports, including prerequisite contracts in the explicit profile.
PRIOR = {
    "fresh": "96deffeb46c9b5b81fb93764646529cbe5eaa8fc0aa7be04192ced0f9b54a48d",
    "explicit": "6b55587f737d551ce619448ce100a6a6f413efc9a991c5f4a8b7f09d03491178",
    "rich": "53fbff5a22a74c4f4e386046b35a8a4853a18375c869fce525f263ed08518c3e",
}
PROFILES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["v"]}}
RULES = {
    "inherit-catalog": "00000", "like-catalog": "00000", "coalesced-key": "00000",
    "temporary-shadow": "00000", "duplicate-column": "42701", "target-namespace": "3F000",
    "column-collation": "42704", "key-column": "42703", "exclusion-family": "42809",
    "index-name": "42P07", "reference-namespace": "3F000", "system-reference": "42501",
}


def population():
    rows = [r for r in json.loads(BASE.read_bytes())["records"] if r["kind"] == "createTable"]
    require(len(rows) == 15 and fingerprint(rows) == INPUTS, "unreviewed table statements")
    for row in rows:
        require(sha(row["source"]) == row["statementSha256"] and
                set(row["open"].values()) == {"ddl_shape"}, row)
    return rows


def attributes(db, oid):
    attrs = db.execute("""SELECT attname, atttypid, attnotnull, attcollation, attislocal, attinhcount
        FROM pg_catalog.pg_attribute WHERE attrelid=%s AND attnum>0 AND NOT attisdropped ORDER BY attnum""", (oid,))
    return [dict(name=name, typeOid=ty, notNull=required, collationOid=coll,
                 isLocal=local, inheritanceCount=count)
            for name, ty, required, coll, local, count in attrs]


def effect(db, copied):
    relations = db.execute("""SELECT c.oid, CASE WHEN c.relnamespace=pg_my_temp_schema()
        THEN 'pg_temp' ELSE n.nspname END, c.relname, c.relpersistence
        FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n ON n.oid=c.relnamespace
        WHERE c.relkind='r' AND (n.nspname='public' OR n.oid=pg_my_temp_schema())""").fetchall()
    require(len(relations) == 1, relations)
    oid, schema, name, persistence = relations[0]
    parents = db.execute("""SELECT p.relname, p.relnamespace='pg_catalog'::regnamespace
        FROM pg_catalog.pg_inherits i JOIN pg_catalog.pg_class p ON p.oid=i.inhparent WHERE i.inhrelid=%s""", (oid,)).fetchall()
    require(len(parents) <= 1 and all(stock for _, stock in parents), parents)
    indexes = db.execute("""SELECT rel.relname, c.conname, c.contype, a.attname,
        i.indisprimary, i.indisunique, i.indnatts, c.conkey
        FROM pg_catalog.pg_index i JOIN pg_catalog.pg_class rel ON rel.oid=i.indexrelid
        LEFT JOIN pg_catalog.pg_constraint c ON c.conindid=i.indexrelid AND c.conrelid=i.indrelid
        LEFT JOIN pg_catalog.pg_attribute a ON a.attrelid=i.indrelid AND a.attnum=i.indkey[0]
        WHERE i.indrelid=%s ORDER BY i.indexrelid""", (oid,)).fetchall()
    keys = []
    for index, constraint, kind, column, primary, unique, count, numbers in indexes:
        require(index == constraint and kind == "p" and count == len(numbers) == 1, indexes)
        keys.append(dict(name=constraint, column=column, primary=primary, unique=unique))
    require(db.execute("SELECT count(*) FROM pg_catalog.pg_constraint WHERE conrelid=%s", (oid,)).fetchone()
            == (len(keys),), keys)
    cols = attributes(db, oid)
    if copied:
        origin, = db.execute("""SELECT oid FROM pg_catalog.pg_class
            WHERE relname=%s AND relnamespace='pg_catalog'::regnamespace""", (copied,)).fetchone()
        require(not parents and cols == attributes(db, origin), (name, copied))
    return dict(schema=schema, name=name, persistence=persistence, columns=cols, keys=keys,
                parent=parents[0][0] if parents else None, copiedFrom=copied)


def observe(db, text, copied):
    require(db.execute("SELECT pg_my_temp_schema(), current_schemas(true)").fetchone()
            == (0, ["pg_catalog", "public"]), "changed starting search path")
    with db.transaction(force_rollback=True):
        try:
            db.execute(text)
        except psycopg.Error as exc:
            return dict(sqlstate=exc.sqlstate, effect=None, source=exc.diag.source_function)
        return dict(sqlstate="00000", effect=effect(db, copied), source=None)


def previous(report, state, rule):
    """Check one new conditional decision before comparing the original obligation."""
    fact = report["tableAnalysis"]
    require(report["profile"] == PROFILE and report["assurance"] == "declarative" and
            report["priorDiagnostic"]["code"] == "ddl_shape" and RULES[rule] == state and
            fact["rule"] == rule and fact["sqlstate"] == state, report)
    conditions = " ".join(report["externalConditions"])
    require("empty public schema" in conditions and "No temporary namespace" in conditions and
            "bootstrap owner" in conditions, report)
    if state == "00000":
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation" and
                report["catalogUnchanged"] is False and "diagnostic" not in report and
                fact["effect"]["columns"], report)
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none" and
                report["diagnostic"]["code"] == "postgresql." + state and fact["effect"] is None and
                "catalogUnchanged" not in report, report)
    old = dict(assurance="declarative", diagnostic=report["priorDiagnostic"], evidence="none",
               profile="sqlean-pg16-table-ddl-v0.1", status="unsupported")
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
            require(value == expected, (text, tier, value, expected))


def paired(binary, path, schema, rows):
    first = typed(binary, path, [r["source"] for r in rows], schema)
    second = typed(binary, path, [r["canonical"] for r in rows], schema)
    for row, a, b in zip(rows, first, second, strict=True):
        require(a["canonical"] == b["canonical"] == row["canonical"] and a["ast"] == b["ast"]
                and fingerprint(a["ast"]) == row["astSha256"] and a["static"] == b["static"], row)
    return first


def native(db, rows, items):
    records = []
    for row, item in zip(rows, items, strict=True):
        like = item["ast"]["createTable"]["create"]["options"]["likeTable"]
        copied = like[0]["name"] if like else None
        left = observe(db, row["source"], copied)
        right = observe(db, row["canonical"], copied)
        require(left == right, (row, left, right))
        records.append(dict(statementSha256=row["statementSha256"], **left))
    return records


def main():
    args = arguments()
    before = digest(args.binary)
    rows = population()
    decisions, profiles, rules = [], {}, set()
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "schema.json"
        for mode, schema in PROFILES.items():
            items = paired(args.binary, path, schema, rows)
            if mode == "fresh":
                observations = native(db, rows, items)
            prior, counts = [], Counter()
            for row, item, observed in zip(rows, items, observations, strict=True):
                state, report = observed["sqlstate"], item["static"]
                decisions.append([mode, row["statementSha256"], report])
                if mode + ".outer" not in row["open"]:
                    require("tableAnalysis" not in report, report)
                    prior.append(report)
                    continue
                analysis = report["tableAnalysis"]
                rule = analysis["rule"]
                prior.append(previous(report, state, rule))
                require(analysis["effect"] == observed["effect"], (row, observed, analysis))
                direct(args.binary, path if schema else None, row, report)
                counts[state] += 1
                rules.add(rule)
            require(fingerprint(prior) == PRIOR[mode], (mode, fingerprint(prior)))
            profiles[mode] = dict(resolved=sum(counts.values()), retained=len(rows) - sum(counts.values()),
                                  states=counts)
    require(rules == RULES.keys() and digest(args.binary) == before, (rules, before))
    checks = 4 * sum(p["resolved"] for p in profiles.values())
    require(checks == 104, checks)
    report = dict(binarySha256=before, driverSha256=digest(Path(__file__)), inputsSha256=INPUTS,
                  postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                  pairs=len(rows), assuranceChecks=checks, profiles=profiles,
                  decisionsSha256=fingerprint(decisions), native=observations)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"{len(rows)} table pairs, {checks} direct checks, {len(rules)} rules")


if __name__ == "__main__":
    main()
