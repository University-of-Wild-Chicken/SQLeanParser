#!/usr/bin/env python3
"""Compare isolated PostgreSQL 16.15 UPDATE rule registrations on pg_settings."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha, sources
from check_postgresql_grammar_cli import require

SOURCE = "system_views.sql"
EMPTY = {"tables": []}
PAIRS = "de6ecf294d4fd3f44ca5f104694c12f6f9f35c53a3fd2da1df6e50ded2bd3fbc"
NATIVE = "ee24a64511dd46ff0e17a08aa6115d18722956d4dc2e505a8e47ad98ccdfc121"
CATALOG = "e6fa1c40359bc93c9b4c458088da590083871518ead00c7e0357c4aa0d5aeef7"
ACTION = " WHERE new.name = old.name DO SELECT set_config(old.name, new.setting, 'f');"
UPDATE = " AS ON UPDATE TO pg_settings"
NEW = "CREATE RULE new_rule" + UPDATE
EXISTING = "CREATE RULE pg_settings_u" + UPDATE
CONTROLS = [
    NEW + " DO INSTEAD NOTHING;",
    "CREATE RULE fresh AS ON UPDATE TO pg_catalog.pg_settings" + ACTION,
    "CREATE OR REPLACE RULE pg_settings_u" + UPDATE + ACTION,
    "CREATE OR REPLACE RULE pg_settings_n" + UPDATE + " DO NOTHING;",
    NEW + " WHERE old.sourceline = new.sourceline DO NOTHING;",
    NEW + " WHERE old.pending_restart = new.pending_restart DO INSTEAD NOTHING;",
    NEW + " DO SELECT pg_catalog.set_config(new.name, old.setting, true) AS applied;",
    NEW + " DO SELECT set_config(old.context, new.category, 'on');",
    EXISTING + " WHERE new.bad = old.name DO NOTHING;",
    EXISTING + " DO SELECT set_config(old.name, new.bad, 'f');",
    EXISTING + " DO SELECT set_config(old.name, new.setting, 'x');",
]


def pairs(binary, bins, path):
    rows = [(r["line"], r["sql"]) for r in sources(bins)
            if r["source"] == SOURCE and r["line"] in (590, 595)]
    require(len(rows) == 2, rows)
    rows.extend((-i, q) for i, q in enumerate(CONTROLS, 1))
    first = typed(binary, path, [q for _, q in rows], None)
    texts = [(i, q, x["canonical"]) for (i, q), x in zip(rows, first, strict=True)]
    require(fingerprint(texts) == PAIRS, ("changed SQL", fingerprint(texts)))
    return texts, first


def catalog(db):
    return dict(relation=db.execute("""
        SELECT oid::int,relkind,relowner::int,relhasrules,relhassubclass,relispartition,
               current_schemas(true)::text,current_setting('allow_system_table_mods')
        FROM pg_class WHERE oid='pg_settings'::regclass AND relnamespace=11""").fetchone(),
                fields=db.execute("""
        SELECT attname,atttypid::int,attcollation::int,attisdropped FROM pg_attribute
        WHERE attrelid='pg_settings'::regclass AND attnum>0 ORDER BY attnum""").fetchall(),
                function=db.execute("""
        SELECT oid::int,proargtypes::text,prorettype::int,proretset FROM pg_proc
        WHERE proname='set_config' AND pronamespace=11""").fetchall(),
                operators=db.execute("""
        SELECT oid::int,oprleft::int,oprresult::int FROM pg_operator WHERE oprnamespace=11
        AND oprname='=' AND oprleft=oprright AND oprleft IN (16,23,25) ORDER BY oid""").fetchall())


def snapshot(db):
    rows = db.execute("""
        SELECT rulename,ev_type,is_instead,ev_qual::text<>'<>',ev_enabled,
               pg_get_ruledef(oid,false) FROM pg_rewrite
        WHERE ev_class='pg_settings'::regclass ORDER BY rulename COLLATE "C" """).fetchall()
    return [dict(schema="pg_catalog", relation="pg_settings", name=n,
                 event={"1": "SELECT", "2": "UPDATE"}[event], instead=i,
                 qualified=qualified, enabled=enabled, ruleSha256=sha(definition))
            for n, event, i, qualified, enabled, definition in rows]


def observe(db, sql):
    with db.transaction(force_rollback=True):
        code = None
        try:
            with db.transaction():
                db.execute(sql)
        except psycopg.Error as exc:
            code = exc.sqlstate
            require(code in ("42710", "42703", "22P02"), (sql, code, exc))
        return dict(sqlstate=code, after=snapshot(db))


def native(bins, texts):
    with local_cluster(bins) as db:
        base = dict(catalog=catalog(db), before=snapshot(db))
        require(fingerprint(base) == CATALOG, ("changed rule catalog", fingerprint(base)))
        records = []
        for i, sql, canonical in texts:
            left, right = observe(db, sql), observe(db, canonical)
            require(left == right, (i, left, right))
            require(snapshot(db) == base["before"], ("rule rollback", i))
            records.append(dict(line=i if i > 0 else None, control=-i if i < 0 else None,
                                sqlSha256=sha(sql), canonicalSha256=sha(canonical), **left))
        require(catalog(db) == base["catalog"], "changed catalog after rollback")
    require(fingerprint(records) == NATIVE, ("changed registrations", fingerprint(records)))
    return base, records


def projection(rows):
    return [{k: v for k, v in r.items() if k != "ruleSha256"} for r in rows]


def analysis(index):
    # This independent list refers to the pinned pg_operator and pg_proc rows.
    if index in (-9, -10, -11):
        return None
    op = {590: 98, -2: 98, -3: 98, -5: 96, -6: 91}.get(index)
    calls = []
    if index in (590, -2, -3, -7, -8):
        calls.append(dict(oid=2078, isLocal=index in (-7, -8),
                          output="applied" if index == -7 else "set_config"))
    return dict(operatorOid=op, calls=calls)


def judgment(key, result, cmd, base, record, explicit, tier):
    code = record["sqlstate"]
    expected = ("invalid" if code else "valid") if tier == "contract" else ("rejected" if code else "checked")
    require(result["status"] == expected and result["externalConditions"], (key, result))
    if code:
        require(result["diagnostic"]["code"] == "postgresql." + code
                and result["evidence"] == "none" and "outputColumns" not in result, (key, result))
    else:
        evidence = "declarative-derivation" if tier == "contract" else "checker-acceptance"
        require(result["evidence"] == evidence and result["outputColumns"] == []
                and result["catalogUnchanged"] is False, (key, result))
    claim = dict(result["initialSettingsRule"])
    prior = claim.pop("priorDiagnostic")
    require(prior["code"] == "rule.catalog" and prior["message"], (key, prior))
    if explicit:
        previous = result["staticContract"]
        require(previous["kind"] == "rule-prerequisites" and previous["status"] == "unsupported"
                and previous["name"] == cmd["name"] and previous["obligations"], (key, previous))
    else:
        require("staticContract" not in result, (key, result))
    claim["after"] = sorted(claim["after"], key=lambda r: r["name"])
    target = dict(schema="pg_catalog", name="pg_settings", kind="v", owned=True,
                  systemProtected=False, droppedAttributes=False)
    expected = dict(relationOid=base["catalog"]["relation"][0], target=target, name=cmd["name"],
                    analysis=analysis(key), sqlstate=code, before=projection(base["before"]),
                    after=projection(record["after"]))
    require(claim == expected, (key, claim, expected))


def boundaries(binary, path, sql):
    for schema in (dict(tables=[], ruleState={}),
                   dict(tables=[dict(name="pg_settings", schema="public", columns=[])])):
        item, = typed(binary, path, [sql], schema)
        require("initialSettingsRule" not in item["static"], item)
        for tier in ("contract", "checked"):
            require("initialSettingsRule" not in assurance(binary, sql, tier, path), tier)
    for query in ("CREATE RULE r AS ON DELETE TO pg_settings DO INSTEAD NOTHING;",
                  "CREATE RULE r AS ON UPDATE TO public.pg_settings DO INSTEAD NOTHING;",
                  NEW + " DO SELECT other(old.name,new.setting,true);",
                  NEW + " DO SELECT set_config(old.name,new.setting,false) WHERE false;"):
        for schema in (None, EMPTY):
            item, = typed(binary, path, [query], schema)
            require("initialSettingsRule" not in item["static"], query)


def replay(binary, bins, path):
    texts, first = pairs(binary, bins, path)
    base, records = native(bins, texts)
    for schema in (None, EMPTY):
        for form in (1, 2):
            entries = typed(binary, path, [t[form] for t in texts], schema)
            for text, a, b, observed in zip(texts, first, entries, records, strict=True):
                key = text[0]
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], key)
                for tier in ("contract", "checked"):
                    result = assurance(binary, text[form], tier, path if schema else None)
                    if tier == "contract":
                        require(result == b["static"], (key, result, b["static"]))
                    judgment(key, result, a["ast"]["rule"]["cmd"], base, observed, schema is not None, tier)
    boundaries(binary, path, texts[0][1])
    return base, records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres", Path(__file__)]
    hashes = [sha256(p.read_bytes()).hexdigest() for p in files]
    with TemporaryDirectory() as tmp:
        base, records = replay(args.binary, args.local_bin, Path(tmp) / "schema.json")
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in files], "changed inputs")
    counts = Counter(r["sqlstate"] or "00000" for r in records)
    require(counts == {"42710": 2, "42703": 2, "22P02": 1, "00000": 8}, counts)
    report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], driverSha256=hashes[2],
                  serverVersion=160015, source=SOURCE, inputs=2, controls=len(CONTROLS),
                  pairsSha256=PAIRS, catalogSha256=CATALOG, nativeSha256=NATIVE,
                  counts=counts, base=base, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PostgreSQL 16.15 verified both pg_settings rules and 11 controls in both spellings, "
          "profiles and assurance levels.")


if __name__ == "__main__":
    main()
