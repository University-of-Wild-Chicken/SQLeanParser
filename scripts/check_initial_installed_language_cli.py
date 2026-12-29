#!/usr/bin/env python3
"""Replay installed PL/pgSQL language DDL against an isolated PostgreSQL 16.15."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from audit_postgresql_extension_statements import inventory
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PAIRS = "5e410d86bb06b274b36b8745c84304f71eff1b3961484dc8908f16650dc665d1"
SOURCE = "plpgsql--1.0.sql"
CONTROLS = [
    ("42710", "CREATE LANGUAGE plpgsql HANDLER plpgsql_call_handler;"),
    ("42883", "CREATE LANGUAGE plpgsql HANDLER plpgsql_call_handler VALIDATOR int4in;"),
    ("42883", "CREATE LANGUAGE plpgsql HANDLER plpgsql_call_handler INLINE plpgsql_validator;"),
    ("00000", "CREATE OR REPLACE TRUSTED LANGUAGE plpgsql HANDLER plpgsql_call_handler;"),
    ("00000", "CREATE OR REPLACE LANGUAGE plpgsql HANDLER plpgsql_call_handler;"),
    ("00000", "CREATE OR REPLACE TRUSTED LANGUAGE plpgsql HANDLER pg_catalog.plpgsql_call_handler "
              "INLINE pg_catalog.plpgsql_inline_handler VALIDATOR pg_catalog.plpgsql_validator;"),
    ("00000", "COMMENT ON LANGUAGE plpgsql IS NULL;"),
    ("00000", "COMMENT ON LANGUAGE plpgsql IS '';"),
    ("00000", "COMMENT ON LANGUAGE sql IS 'x';"),
    ("00000", "COMMENT ON LANGUAGE internal IS NULL;"),
    ("00000", "COMMENT ON LANGUAGE c IS 'x';"),
]
PROCS = [(42, "int4in", [2275], 23), (13663, "plpgsql_call_handler", [], 2280),
         (13664, "plpgsql_inline_handler", [2281], 2278), (13665, "plpgsql_validator", [26], 2278)]


def pairs(bins, binary, path):
    rows = [r for r in inventory(bins)[1] if r["source"] == SOURCE and r["line"] in (12, 20)]
    require([r["ordinal"] for r in rows] == [4, 6], rows)
    cases = [dict(source=SOURCE, ordinal=r["ordinal"], line=r["line"], control=None, sqlstate=state)
             for r, state in zip(rows, ("42710", "00000"), strict=True)]
    cases.extend(dict(source=None, ordinal=None, line=None, control=i, sqlstate=state)
                 for i, (state, _) in enumerate(CONTROLS))
    sqls = [r["sql"] for r in rows] + [sql for _, sql in CONTROLS]
    first = typed(binary, path, sqls, None)
    texts = list(zip(sqls, [d["canonical"] for d in first], strict=True))
    require(fingerprint(texts) == PAIRS, ("language pair drift", fingerprint(texts)))
    return cases, first, texts


def snapshot(db, name, comment):
    oid, owner, trust, procedural, call, inline, validator, acl, description = db.execute("""
        SELECT oid::int, pg_get_userbyid(lanowner), lanpltrusted, lanispl, lanplcallfoid::int,
               laninline::int, lanvalidator::int, lanacl, obj_description(oid, 'pg_language')
        FROM pg_language WHERE lanname=%s""", (name,)).fetchone()
    if comment:
        return oid, description
    return oid, dict(name=name, owner=owner, trusted=trust, procedural=procedural, call=call,
                     inlineFn=inline, validator=validator, acl=acl)


def native(bins, cases, first, texts):
    with local_cluster(bins) as db:
        rows = db.execute("""
            SELECT oid::int, proname, proargtypes::oid[]::int[], prorettype::int
            FROM pg_proc WHERE proname::text = ANY(%s) AND pronamespace='pg_catalog'::regnamespace
            AND prokind='f' AND NOT proretset ORDER BY oid""", ([p[1] for p in PROCS],)).fetchall()
        require(rows == PROCS, rows)
        for case, doc, pair in zip(cases, first, texts, strict=True):
            comment = "catalogObject" in doc["ast"]
            if comment:
                name, = doc["ast"]["catalogObject"]["cmd"]["comment"]["target"]["named"]["path"]
                facts = dict(kind="description", name=name, catalog="pg_language", subId=0)
            else:
                name = doc["ast"]["handlerDDL"]["cmd"]["language"]["name"]
                facts = dict(kind="language", name=name)
            oid, before = snapshot(db, name, comment)
            if comment:
                facts["oid"] = oid
            after = []
            for sql in pair:
                try:
                    with db.transaction(force_rollback=True):
                        db.execute(sql)
                        current, value = snapshot(db, name, comment)
                        require(current == oid, sql)
                        state = "00000"
                except psycopg.Error as exc:
                    state, value = exc.sqlstate, None
                require(state == case["sqlstate"] and snapshot(db, name, comment) == (oid, before), (sql, state))
                after.append(value)
            require(after[0] == after[1], (pair, after))
            facts.update(before=before, after=after[0])
            case.update(sqlSha256=sha(pair[0]), canonicalSha256=sha(pair[1]), facts=facts)


def judgment(result, case, tier, compact):
    facts = case["facts"]
    language = facts["kind"] == "language"
    valid = case["sqlstate"] == "00000"
    status = ("valid" if valid else "invalid") if tier == "contract" else ("checked" if valid else "rejected")
    prior = (dict(code="handler.catalog", message="Supply exact handler signatures and the registered catalogs")
             if language else dict(code="object_address.catalog",
                                   message="Supply closed object names, OIDs, ownership and current catalog entries"))
    profile = "sqlean-pg16-handler-ddl-v0.1" if language else "sqlean-pg16-object-comment-v0.1"
    require(result["status"] == status and result["externalConditions"] and result["profile"] == profile
            and result.get("initialLanguage") == dict(facts, priorDiagnostic=prior)
            and ("staticContract" in result) == compact, (case, result))
    if valid:
        evidence = "declarative-derivation" if tier == "contract" else "checker-acceptance"
        require(result["evidence"] == evidence and result["outputColumns"] == []
                and result["catalogUnchanged"] == (facts["before"] == facts["after"]), (case, result))
        if language:
            rows = result["outputHandlerState"]["languages"]
            require([r for r in rows if r["name"] == facts["name"]] == [facts["after"]], (case, rows))
    else:
        require(result["evidence"] == "none" and result["diagnostic"]["code"] == "postgresql." + case["sqlstate"]
                and "outputHandlerState" not in result and "outputColumns" not in result, (case, result))


def replay(binary, bins, path):
    cases, first, texts = pairs(bins, binary, path)
    native(bins, cases, first, texts)
    require(fingerprint(cases) == "00463f1c53a31e9f98324e5bfb672b09aa63c8fb58d7a280fa3f1f9de58fc275",
            ("native language drift", fingerprint(cases)))
    for schema in (None, {"tables": []}):
        context = path if schema else None
        for form in (0, 1):
            sqls = [pair[form] for pair in texts]
            docs = typed(binary, path, sqls, schema)
            for sql, a, b, case in zip(sqls, first, docs, cases, strict=True):
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
                judgment(b["static"], case, "contract", bool(schema))
                require(assurance(binary, sql, "contract", context) == b["static"], ("standalone differs", sql))
                judgment(assurance(binary, sql, "checked", context), case, "checked", bool(schema))
    sample = [pair[0] for pair in texts[:2]]
    for schema in (dict(tables=[], handlerState={}), dict(tables=[], catalogObjects={}),
                   dict(tables=[dict(name="other", schema="public", columns=[])])):
        for sql, doc in zip(sample, typed(binary, path, sample, schema), strict=True):
            require("initialLanguage" not in doc["static"], (schema, sql))
            for tier in ("contract", "checked"):
                require("initialLanguage" not in assurance(binary, sql, tier, path), (schema, sql, tier))
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    bins = args.local_bin.resolve()
    inputs = [args.binary, bins / "postgres", Path(__file__)]
    stamps = list(map(digest, inputs))
    with TemporaryDirectory() as tmp:
        cases = replay(args.binary, bins, Path(tmp) / "tables.json")
    require(stamps == list(map(digest, inputs)), "changed language inputs")
    report = dict(binarySha256=stamps[0], postgresSha256=stamps[1], driverSha256=stamps[2],
                  serverVersion=160015, source=SOURCE, inputs=2, controls=len(CONTROLS), procs=PROCS,
                  pairsSha256=PAIRS, nativeSha256=fingerprint(cases), records=cases)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"Verified two standalone PL/pgSQL installation statements and {len(CONTROLS)} controls "
          "against PostgreSQL 16.15 in both spellings, profiles and assurance levels.")


if __name__ == "__main__":
    main()
