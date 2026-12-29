#!/usr/bin/env python3
"""Replay namespace-dependent utility decisions in private PostgreSQL 16.15.

Only execute reviewed source/canonical pairs. Roll back each statement and
compare stored domain and array types, collation errors and physical relation
identities. Supply independent catalog evidence to test precedence separately.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_collation_version_cli import READ
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_initial_utility_environment_cli import LOCAL
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

CASES = [LOCAL[i] for i in (3, 4, 31, 9, 13, 14, 28)] + [
    ('ALTER COLLATION "default" REFRESH VERSION', "XX000"),
    ('ALTER COLLATION postgres.absent_ns."default" REFRESH VERSION', "3F000"),
    ("ALTER INDEX ALL IN TABLESPACE pg_default OWNED BY CURRENT_USER SET TABLESPACE pg_default NOWAIT", "00000"),
    ("ALTER MATERIALIZED VIEW ALL IN TABLESPACE pg_default OWNED BY sqlean_test SET TABLESPACE pg_default", "00000"),
    ("ALTER TABLE ALL IN TABLESPACE pg_default OWNED BY pg_read_all_data, sqlean_test SET TABLESPACE pg_default", "00000"),
    ("CREATE DOMAIN pg_catalog.short_label AS varchar(17)", "00000"),
    ("CREATE DOMAIN pg_catalog.decimal_amount AS numeric(6,2)", "00000"),
    ("CREATE DOMAIN pg_catalog.id_array AS int[]", "00000"),
    ("CREATE DOMAIN pg_catalog.qualified_key AS pg_catalog.int4", "00000"),
    ("CREATE DOMAIN pg_catalog.open_domain AS absent_base", "42704"),
    ("CREATE DOMAIN pg_catalog.int4 AS absent_base", "42710"),
]
REVIEWED = "4ef2bfe0b42e3675a78e847e69220359fea486866bb41cda69c1f8db0e05a2d7"
PRIOR = {
    "refreshCollation": ("collation", "collation_version.state", "collation-version-prerequisites"),
    "relationAlteration": ("tablespace", "relation_alter.catalog", "relation-alter-prerequisites"),
    "typeDefinition": ("domain", "type_definition.catalog", "type-prerequisites"),
    "writtenDomain": ("domain", "domain.catalog", "type-prerequisites"),
}


def pairs(binary, path):
    source = [q for q, _ in CASES]
    first = typed(binary, path, source, None)
    second = typed(binary, path, [r["canonical"] for r in first], None)
    reviewed = []
    for (sql, state), a, b in zip(CASES, first, second, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], ("round trip", sql))
        kind, = a["ast"]
        require(kind in PRIOR, ("unexpected AST", sql, kind))
        reviewed.append((sql, a["canonical"], kind, state))
    require(fingerprint(reviewed) == REVIEWED, ("review utility pairs", fingerprint(reviewed)))
    return reviewed


def domain(db):
    row, = db.execute("""SELECT jsonb_build_object(
        'name',d.typname,'base',b.typname,'modifier',d.typtypmod,'dimensions',d.typndims,
        'collation',c.collname,'owner',pg_get_userbyid(d.typowner),'notNull',d.typnotnull,
        'array',a.typname,'arrayKind',a.typtype)
        FROM pg_type d JOIN pg_type b ON b.oid=d.typbasetype
        JOIN pg_type a ON a.oid=d.typarray AND a.typelem=d.oid AND a.typnamespace=d.typnamespace
        LEFT JOIN pg_collation c ON c.oid=d.typcollation
        WHERE d.typnamespace='pg_catalog'::regnamespace AND d.typtype='d'
        AND d.oid>=16384 AND b.typnamespace=d.typnamespace AND d.typdefault IS NULL
        AND a.typcollation=d.typcollation""").fetchone()
    return row


def observe(db, sql, category):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            if category == "tablespace":
                # The identity proof is independent of the resident relations.
                db.execute("CREATE TABLE resident(i integer)")
                db.execute("CREATE INDEX resident_index ON resident(i)")
                db.execute("CREATE MATERIALIZED VIEW resident_view AS SELECT * FROM resident")
                inventory = "SELECT oid,reltablespace,relfilenode FROM pg_class ORDER BY oid"
                before = db.execute(inventory).fetchall()
                db.execute(sql)
                require(before == db.execute(inventory).fetchall(), ("physical move", sql))
                return dict(state="00000", moved=0)
            db.execute(sql)
            require(category == "domain", ("unexpected refresh", sql))
            stored = domain(db)
            try:
                with db.transaction(force_rollback=True):
                    db.execute(sql)
            except psycopg.Error as exc:
                require(exc.sqlstate == "42710", ("repeated domain creation", sql, exc))
                return dict(state="00000", domain=stored, repeated=exc.sqlstate)
            raise AssertionError(("accepted repeated domain creation", sql))
    except psycopg.Error as exc:
        return dict(state=exc.sqlstate, site=exc.diag.source_function)


def native(bins, reviewed):
    with local_cluster(bins) as db:
        require(db.execute("""SELECT current_schemas(true)=ARRAY['pg_catalog','public']::name[]
            AND pg_my_temp_schema()=0 AND current_setting('allow_system_table_mods')='off'
            AND (SELECT dattablespace=(SELECT oid FROM pg_tablespace WHERE spcname='pg_default')
                 FROM pg_database WHERE datname=current_database())""").fetchone() == (True,),
                "unexpected stock namespaces")
        require(db.execute("""SELECT collname,collprovider,collencoding,pg_get_userbyid(collowner)
            FROM pg_collation WHERE oid=100 AND collnamespace='pg_catalog'::regnamespace""").fetchone()
                == ("default", "d", -1, "sqlean_test"), "default collation changed")
        answers = []
        for source, canonical, kind, expected in reviewed:
            a, b = (observe(db, q, PRIOR[kind][0]) for q in (source, canonical))
            require(a == b and a["state"] == expected, (source, canonical, expected, a, b))
            answers.append(a)
        # A visible cv.plain reverses the standalone namespace miss.
        with db.transaction(force_rollback=True):
            db.execute("CREATE SCHEMA cv")
            db.execute("CREATE COLLATION cv.plain(provider=libc,locale='C')")
            rows, = db.execute(READ).fetchone()
            db.execute(reviewed[0][0])
            require(db.execute(READ).fetchone() == (rows,), "unexpected provider version")
    return answers, rows


# Exact (diagnostic, symbolic contract) pairs before specialization.
PENDING = "5454d95cd7fcff1722f65eb3043c62dc4f8de864ea396647aa00ccda56c7588b"


def compare_domain(after, record):
    row, = after["domains"]
    supplied, array = after["types"][-2:]
    require(row["id"] == supplied["id"] == dict(schema="pg_catalog", name=record["name"])
            and row["base"] == dict(schema="pg_catalog", name=record["base"])
            and supplied["array"] == array["id"] == dict(schema="pg_catalog", name=record["array"])
            and array["kind"] == record["arrayKind"] and supplied["kind"] == "d"
            and supplied["collation"] == array["collation"] == row["collation"]
            and (row["collation"] or {}).get("name") == record["collation"]
            and all(row[k] == record[k] for k in ("dimensions", "modifier", "owner", "notNull"))
            and row["defaultValue"] is None and row["constraints"] == row["expressionChecks"] == [],
            (row, supplied, array, record))


def compare(doc, expected, kind, sql, fresh, tier):
    category, diagnostic, contract = PRIOR[kind]
    success = expected["state"] == "00000"
    good, bad = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
    require(doc["status"] == (good if success else bad) and doc["externalConditions"]
            and doc["staticContract"]["kind"] == contract, (sql, tier, doc))
    facts = doc["utilityNamespace"]
    require(facts["kind"] == category and (facts["sqlstate"] or "00000") == expected["state"]
            and facts["priorDiagnostic"]["code"] == diagnostic, (sql, tier, facts))
    if success:
        require(doc["outputColumns"] == doc["outputCollations"] == []
                and doc["catalogUnchanged"] is (category == "tablespace"), (sql, doc))
    else:
        require(fresh["diagnostic"]["code"] == doc["diagnostic"]["code"] == "postgresql." + expected["state"]
                and facts.get("after") is None and "outputDomainState" not in doc, (sql, doc))
    if category == "collation":
        require(facts["oid"] == (100 if expected["state"] == "XX000" else None)
                and facts["database"] == "postgres", facts)
    elif category == "tablespace":
        require(facts["source"] == facts["target"] == "pg_default" and facts["moved"] == expected["moved"]
                and facts["nowait"] == doc["staticContract"]["nowait"]
                and facts["ownerCount"] == doc["staticContract"]["ownerCount"], facts)
    elif success:
        require(facts["after"] == fresh["outputDomainState"], ("domain successor changed", sql))
        compare_domain(facts["after"], expected["domain"])


def overrides(binary, path, rows, reviewed, observations, compact):
    collation = dict(database="postgres", encoding="UTF8", superuser=True, ownedRoles=["sqlean_test"],
                     schemas=["cv", "pg_catalog"], usable=["cv", "pg_catalog"], searchPath=["pg_catalog", "cv"],
                     collations=rows)
    relation = dict(database="postgres", schemas=[], usableSchemas=[], searchPath=[], closedNames=[], relations=[],
                    tablespaces=["pg_default", "pg_global"], writableSpaces=["pg_default"], defaultSpace="pg_default",
                    methods=[], superuser=True)
    states = [(0, dict(collationVersionState=collation), "00000"),
              (3, dict(relationAlterState=relation), "00000")]
    for i, observed in enumerate(observations):
        if "domain" in observed:
            after = compact[2*i]["static"]["utilityNamespace"]["after"]
            states.append((i, dict(domainState=after), observed["repeated"]))
    for index, extra, wanted in states:
        for item in typed(binary, path, reviewed[index][:2], dict(tables=[], **extra)):
            result = item["static"]
            require("utilityNamespace" not in result, ("supplied catalog replaced", result))
            if wanted != "00000":
                require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + wanted,
                        ("domain successor was not consumed", result))
            elif index == 0:
                require(result["status"] == "valid" and result["outputCollationVersionState"] == collation, result)
            else:
                require(result["status"] == "valid" and result["outputRelationAlterState"] ==
                        dict(relation, relationships=None), result)
    other = {"tables": [{"name": "occupied", "columns": [{"name": "i", "type": "int"}]}]}
    for item in typed(binary, path, [q for q, *_ in reviewed], other):
        require("utilityNamespace" not in item["static"], ("nonempty catalog replaced", item["source"]))
    return 2 * len(states) + len(reviewed)


def check(binary, bins, path):
    reviewed = pairs(binary, path)
    observations, collations = native(bins, reviewed)
    texts = [sql for q, rendered, *_ in reviewed for sql in (q, rendered)]
    fresh = typed(binary, path, texts, None)
    compact = typed(binary, path, texts, {"tables": []})
    pending = []
    for i, (sql, a, b) in enumerate(zip(texts, fresh, compact, strict=True)):
        kind = reviewed[i // 2][2]
        expected = observations[i // 2]
        direct, specialized = a["static"], b["static"]
        require(direct["status"] == specialized["status"], (sql, direct["status"], specialized["status"]))
        compare(specialized, expected, kind, sql, direct, "contract")
        pending.append((specialized["utilityNamespace"]["priorDiagnostic"], specialized["staticContract"]))
        for tier in ("contract", "checked"):
            result = assurance(binary, sql, tier, path)
            compare(result, expected, kind, sql, direct, tier)
            require(result["staticContract"] == specialized["staticContract"]
                    and result["utilityNamespace"] == specialized["utilityNamespace"], (sql, tier))
    require(fingerprint(pending) == PENDING, ("symbolic utility controls changed", fingerprint(pending)))
    supplied = overrides(binary, path, collations, reviewed, observations, compact)
    return dict(postgresql="16.15", binarySha256=digest(binary), reviewedSha256=REVIEWED,
                symbolicSha256=PENDING, statements=len(reviewed), forms=len(texts), assuranceChecks=2*len(texts),
                counts=Counter(r["state"] for r in observations), suppliedChecks=supplied,
                observations=[dict(sqlSha256=sha(pair[0]), **row)
                              for pair, row in zip(reviewed, observations, strict=True)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        report = check(args.binary, args.local_bin, Path(directory) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Utility namespace checks passed", json.dumps({k: v for k, v in report.items() if k != "observations"},
                                                     sort_keys=True))


if __name__ == "__main__":
    main()
