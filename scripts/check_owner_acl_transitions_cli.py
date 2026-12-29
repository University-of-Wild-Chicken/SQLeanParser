#!/usr/bin/env python3
"""PostgreSQL 16.15 object and attribute ACL transitions on partial owner catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

import check_address_production_pairs_cli as objects
import check_object_privilege_pairs_cli as grants
import check_partial_privileges_cli as owner
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired


COLUMNS = """
SELECT coalesce(json_agg(json_build_object(
  'oid',c.oid::bigint,'defaultAcl',c.relacl IS NULL,
  'columns',(SELECT json_agg(json_build_object('name',a.attname,
    'acl',(SELECT coalesce(json_agg(json_build_object(
      'grantor',pg_get_userbyid(g.grantor),
      'grantee',CASE WHEN g.grantee<>0 THEN pg_get_userbyid(g.grantee) END,
      'privilege',g.privilege_type,'grantable',g.is_grantable)
      ORDER BY g.grantor,g.grantee,g.privilege_type),'[]')
      FROM aclexplode(a.attacl) g))
    ORDER BY a.attnum) FROM pg_attribute a
    WHERE a.attrelid=c.oid AND NOT a.attisdropped)) ORDER BY c.oid),'[]')
FROM pg_class c WHERE c.relname IN ('witness_1','fresh') AND c.relkind IN ('r','S','p','m','f','v')
"""
TABLES = """
CREATE ROLE witness_1;
CREATE ROLE local_recipient;
CREATE TABLE witness_1(witness_1 integer, dropped integer, extra text);
ALTER TABLE witness_1 DROP COLUMN dropped;
CREATE TABLE fresh(witness_1 int, extra int);
"""
TABLE_SEED = grants.SEED + """;
GRANT SELECT (xmax,ctid) ON witness_1 TO witness_1 WITH GRANT OPTION;
GRANT ALL (extra) ON fresh TO PUBLIC;
GRANT UPDATE ON fresh TO local_recipient;
"""
SEQUENCES = """
CREATE ROLE witness_1;
CREATE ROLE local_recipient;
CREATE SEQUENCE witness_1;
CREATE SEQUENCE fresh;
"""
SEQUENCE_SEED = """
GRANT USAGE ON witness_1 TO witness_1;
GRANT SELECT (last_value,xmax) ON witness_1 TO witness_1 WITH GRANT OPTION;
GRANT SELECT ON fresh TO local_recipient WITH GRANT OPTION;
GRANT SELECT (is_called) ON fresh TO PUBLIC;
"""
MIXED = """
CREATE ROLE witness_1;
CREATE ROLE local_recipient;
CREATE TABLE witness_1(witness_1 int, extra int);
CREATE SEQUENCE fresh;
GRANT SELECT ON TABLE witness_1,fresh TO witness_1;
GRANT SELECT (xmin) ON TABLE witness_1,fresh TO local_recipient WITH GRANT OPTION;
"""
TYPES = """
CREATE ROLE witness_1;
CREATE ROLE local_recipient;
CREATE DOMAIN witness_1 AS int;
CREATE TYPE fresh AS ENUM ('blue','green');
GRANT USAGE ON DOMAIN witness_1 TO witness_1;
GRANT ALL ON TYPE fresh TO local_recipient WITH GRANT OPTION;
"""

VIEWS = """
CREATE ROLE witness_1;
CREATE ROLE local_recipient;
CREATE VIEW witness_1 AS SELECT 1 AS witness_1, 2 AS extra;
CREATE MATERIALIZED VIEW fresh AS SELECT 1 AS witness_1, 2 AS extra;
GRANT ALL (witness_1) ON witness_1 TO witness_1 WITH GRANT OPTION;
GRANT SELECT (xmax) ON fresh TO witness_1 WITH GRANT OPTION;
"""
VIEW_EDITS = [
    "GRANT SELECT (xmax) ON witness_1 TO witness_1",
    "GRANT SELECT (xmax) ON fresh TO witness_1",
    "GRANT SELECT (witness_1) ON witness_1,fresh TO PUBLIC",
    "GRANT ALL (extra) ON witness_1,fresh TO local_recipient WITH GRANT OPTION",
    "GRANT USAGE ON TABLE witness_1 TO PUBLIC",
    "GRANT SELECT,USAGE ON fresh TO PUBLIC WITH GRANT OPTION",
    "GRANT USAGE ON TABLE witness_1 TO missing",
    "REVOKE ALL ON witness_1,fresh FROM witness_1",
    "REVOKE GRANT OPTION FOR SELECT ON witness_1, fresh FROM witness_1",
    "REVOKE ALL (xmax) ON witness_1 FROM PUBLIC",
]
COMMON = [
    "GRANT SELECT ON witness_1, fresh TO witness_1, local_recipient WITH GRANT OPTION",
    "GRANT SELECT (ctid, xmin) ON witness_1,fresh TO PUBLIC",
    "GRANT ALL (ctid) ON witness_1,fresh TO witness_1 WITH GRANT OPTION",
    "GRANT SELECT (ctid) ON witness_1,witness_1 TO witness_1, PUBLIC",
    "GRANT SELECT, SELECT (tableoid) ON witness_1 TO local_recipient",
    "GRANT SELECT (dropped) ON witness_1 TO PUBLIC",
    "GRANT SELECT (missing) ON witness_1 TO PUBLIC WITH GRANT OPTION",
    "GRANT SELECT (missing) ON witness_1,missing TO missing",
    "GRANT SELECT (missing) ON witness_1 TO missing",
    "GRANT SELECT (missing) ON witness_1 TO missing GRANTED BY witness_1",
    "GRANT SELECT (xmin) ON witness_1 TO PUBLIC WITH GRANT OPTION",
    "GRANT SELECT ON witness_1 TO PUBLIC WITH GRANT OPTION",
    "GRANT SELECT (xmin) ON SEQUENCE witness_1 TO PUBLIC",
    "REVOKE GRANT OPTION FOR SELECT ON witness_1,fresh FROM local_recipient RESTRICT",
    "REVOKE SELECT ON witness_1,fresh FROM witness_1, local_recipient CASCADE",
    "REVOKE ALL ON witness_1, fresh, witness_1 FROM PUBLIC",
    "REVOKE ALL ON witness_1 FROM witness_1 CASCADE",
    "REVOKE ALL (xmax) ON witness_1 FROM witness_1",
    "REVOKE ALL ON TABLE public.fresh FROM local_recipient GRANTED BY SESSION_USER",
    "GRANT ALL ON public.witness_1, public.fresh TO local_recipient GRANTED BY CURRENT_USER",
]
TABLE_EDITS = [
    "GRANT SELECT (extra), UPDATE (witness_1), REFERENCES (extra) ON witness_1,fresh TO witness_1",
    "GRANT ALL (extra,witness_1) ON witness_1,fresh TO local_recipient WITH GRANT OPTION",
    "GRANT INSERT, UPDATE (ctid) ON witness_1 TO witness_1",
    "REVOKE SELECT, UPDATE (extra) ON witness_1 FROM witness_1",
    "REVOKE GRANT OPTION FOR ALL (extra,witness_1) ON witness_1 FROM CURRENT_ROLE",
    "REVOKE GRANT OPTION FOR UPDATE, SELECT (ctid) ON witness_1 FROM CURRENT_ROLE RESTRICT",
    "REVOKE GRANT OPTION FOR ALL ON witness_1 FROM witness_1 CASCADE",
    "REVOKE ALL (extra) ON fresh FROM PUBLIC",
]
SEQUENCE_EDITS = [
    "GRANT ALL (last_value, log_cnt, is_called) ON witness_1 TO PUBLIC",
    "GRANT SELECT (last_value) ON witness_1, fresh TO witness_1 WITH GRANT OPTION",
    "REVOKE GRANT OPTION FOR SELECT (last_value) ON witness_1 FROM witness_1",
    "REVOKE GRANT OPTION FOR SELECT ON SEQUENCE witness_1 FROM witness_1 CASCADE",
    "REVOKE SELECT ON SEQUENCE witness_1 FROM witness_1",
    "REVOKE SELECT ON TABLE fresh FROM PUBLIC",
    "GRANT USAGE, SELECT (xmax) ON witness_1 TO witness_1",
]
TYPE_EDITS = [
    "GRANT ALL ON TYPE witness_1, fresh TO PUBLIC",
    "GRANT USAGE ON TYPE witness_1, public.fresh TO witness_1 WITH GRANT OPTION",
    "REVOKE ALL ON TYPE witness_1, fresh FROM PUBLIC",
    "REVOKE GRANT OPTION FOR ALL ON TYPE fresh FROM local_recipient RESTRICT",
    "REVOKE ALL ON DOMAIN witness_1 FROM witness_1 CASCADE",
    "GRANT USAGE ON DOMAIN witness_1 TO PUBLIC WITH GRANT OPTION",
    "REVOKE ALL ON TYPE witness_1, witness_1 FROM local_recipient",
]
NO_COLUMNS = [
    "GRANT SELECT ON TABLE witness_1, fresh TO PUBLIC",
    "GRANT ALL ON TABLE witness_1, fresh TO local_recipient WITH GRANT OPTION",
    "REVOKE TRIGGER, DELETE ON TABLE witness_1,fresh FROM PUBLIC",
    "REVOKE GRANT OPTION FOR TRUNCATE ON TABLE witness_1 FROM CURRENT_ROLE",
    "GRANT SELECT ON witness_1 TO PUBLIC WITH GRANT OPTION",
]
SEQUENCE_PARTIAL = [
    "REVOKE USAGE ON SEQUENCE witness_1 FROM witness_1",
    "REVOKE UPDATE ON SEQUENCE witness_1 FROM PUBLIC",
    "REVOKE GRANT OPTION FOR USAGE ON SEQUENCE witness_1 FROM witness_1",
    "GRANT USAGE ON SEQUENCE witness_1,fresh TO CURRENT_ROLE",
    "GRANT SELECT (absent) ON witness_1 TO PUBLIC",
]
# Each digest covers every original SQL text, its canonical form and
# PostgreSQL SQLSTATE. The ACL post-state is checked independently.
REVIEWED = {
    "sequence-fields": "5e071d2f466f061d3fbecdc52d21f5bf872874efcd900ce6ca5ab7d52b133801",
    "relations": "2f15b70ddb742dda32407be142faf4fe3222f00934db0893112b4e190b71b408",
    "types": "051ff75b289d2481514fccf04dc266abb2f649ff95243a3f07e310433077ddf5",
    "mixed": "9b34b2765b6c5683a14ae02c98220b573d5a7e39f4aa5797d9ddb4bcc1cbf207",
    "views": "3e8d9846b970c6f59ad9eb868745c6ca3ca201df309f6930011d9b8f8fad845e",
    "default-table": "e04d5347dc77b54f6bc071b71d815ec92e16be88102a852a4dd42fb2f4ae6f5a",
    "seeded-table": "e04d5347dc77b54f6bc071b71d815ec92e16be88102a852a4dd42fb2f4ae6f5a",
    "default-sequence": "34da7ccf3f98696b522ccd6995bba297d2a0636581b4f057bb5e7e8071a3b127",
    "seeded-sequence": "34da7ccf3f98696b522ccd6995bba297d2a0636581b4f057bb5e7e8071a3b127",
}


def groups(binary, path):
    probes = grants.probes() + grants.probes(True)
    ids = [i for start, end in grants.RANGES for i in range(start, end+1)]
    src = [probes[i]["sql"] for i in ids]
    rendered, _ = paired(binary, path, {"tables": []}, src)
    require(objects.digest(list(zip(ids, src, rendered, strict=True))) == grants.REVIEWED, "grammar changed")
    relation = [q for q in src if any(f" ON {k}witness_1 " in q for k in ("", "TABLE ", "SEQUENCE "))]
    types = [q for q in src if " ON TYPE " in q or " ON DOMAIN " in q]
    fields = [q for q in relation if "( witness_1" in q]
    require(len(fields) == 8, fields)
    return [
        ("sequence-fields", SEQUENCES + SEQUENCE_SEED, False, fields + SEQUENCE_PARTIAL),
        ("relations", TABLES + TABLE_SEED, False, NO_COLUMNS),
        ("types", TYPES, False, types + TYPE_EDITS),
        ("mixed", MIXED, True, COMMON),
        ("views", VIEWS, True, VIEW_EDITS),
        ("default-table", TABLES, True, relation + COMMON + TABLE_EDITS),
        ("seeded-table", TABLES + TABLE_SEED, True, relation + COMMON + TABLE_EDITS),
        ("default-sequence", SEQUENCES, True, relation + COMMON + SEQUENCE_EDITS),
        ("seeded-sequence", SEQUENCES + SEQUENCE_SEED, True, relation + COMMON + SEQUENCE_EDITS),
    ]


def column_rows(rows):
    return [dict(r, columns=owner.normalized(r["columns"])) for r in rows]


def snapshot(db):
    return owner.normalized(objects.read(db, objects.OBJECTS)), column_rows(db.execute(COLUMNS).fetchone()[0])


def native(db, query):
    try:
        with db.transaction(force_rollback=True):
            db.execute(query, prepare=False)
            return "00000", snapshot(db)
    except psycopg.Error as err:
        return err.sqlstate, None


def check(args, path, db, label, with_columns, src):
    require(len(set(src)) == len(src), label)
    inventory = owner.acl_inventory(db)
    details, = db.execute(COLUMNS).fetchone()
    before = snapshot(db)
    forms, _ = paired(args.binary, path, {"tables": []}, src)
    expected = [native(db, q) for q in src]
    require(expected == [native(db, q) for q in forms], (label, "different native results"))
    states = [s for s, _ in expected]
    digest = objects.digest(list(zip(src, forms, states, strict=True)))
    require(digest == REVIEWED[label], (label, "review new PostgreSQL outcomes", digest))
    for key, env in owner.images(inventory, direct=True):
        if with_columns:
            env["relationAclColumns"] = details
        canonical, docs = paired(args.binary, path, env, src)
        require(canonical == forms, (label, key, "rendering"))
        seen = set()
        for q, c, doc, (code, successor) in zip(src, forms, docs, expected, strict=True):
            result = owner.issue(doc)
            if args.baseline:
                require(result == "deferred", (label, key, q, result))
                continue
            require(result == code, (label, key, q, code, result, doc.get("diagnostic")))
            if code == "00000":
                columns = column_rows(doc["outputRelationAclColumns"]) if with_columns else before[1]
                require((owner.normalized(doc["outputObjectOwners"]), columns) == successor,
                        (label, key, q, "object or attribute ACL mismatch"))
                require(doc.get("catalogUnchanged", False) == (before == successor),
                        (label, key, q, "catalog equality"))
            else:
                require(doc["refutation"] in ("privilege-lookup", "privilege-column", "privilege-public", "privilege-table"),
                        (label, key, q, doc))
            tier = code, doc.get("catalogUnchanged"), doc.get("refutation")
            if tier not in seen:
                for text in (q, c):
                    objects.checked_report(args.binary, path, text, doc)
                seen.add(tier)
    return Counter(states * 3)


def controls(args, path, db):
    with db.transaction(force_rollback=True):
        db.execute(TABLES)
        inventory = owner.acl_inventory(db)
        details, = db.execute(COLUMNS).fetchone()
        env = dict(tables=[], objectOwners=inventory, relationAclColumns=details)
        request = "GRANT SELECT (extra) ON witness_1 TO PUBLIC"
        probes = [(dict(tables=[], objectOwners=inventory), request),
                  (dict(env, extra=[]), request),
                  (dict(env, rawModeVariables=["v"]), request),
                  (dict(env, relationAclColumns=details + details), request),
                  (dict(env, relationAclColumns=[]), request)]
        for damage in ("oid", "columns", "defaultAcl", "duplicate", "grant", "unknown"):
            bad = deepcopy(env)
            rel = next(r for r in bad["relationAclColumns"] if r["oid"] == details[0]["oid"])
            if damage == "duplicate":
                rel["columns"].append(rel["columns"][0])
            elif damage == "grant":
                rel["columns"][0]["acl"] = [dict(grantor="gone", grantee=None, privilege="SELECT", grantable=True)]
            elif damage == "unknown":
                rel["unregistered"] = []
            else:
                rel[damage] = {"oid": 0, "columns": rel["columns"][1:], "defaultAcl": False}[damage]
            probes.append((bad, request))
        for bad, q in probes:
            _, rows = paired(args.binary, path, bad, [q])
            require(owner.issue(rows[0]) == "deferred", ("incomplete or conflicting column facts", q))
        uncertain = [
            "GRANT SELECT (extra) ON witness_1 TO unknown_user, missing",
            "GRANT SELECT (absent) ON witness_1,unregistered TO missing",
            "REVOKE SELECT ON witness_1 FROM witness_1 GRANTED BY unknown_user",
            "REVOKE SELECT ON ALL TABLES IN SCHEMA public FROM witness_1",
        ]
        _, rows = paired(args.binary, path, env, uncertain)
        require(all(owner.issue(row) == "deferred" for row in rows), "unknown first lookup")
        db.execute("""GRANT SELECT(witness_1) ON witness_1 TO witness_1 WITH GRANT OPTION;
            SET LOCAL ROLE witness_1;
            GRANT SELECT(witness_1) ON public.witness_1 TO local_recipient;
            RESET ROLE""")
        details, = db.execute(COLUMNS).fetchone()
        delegated = dict(tables=[], objectOwners=owner.acl_inventory(db), relationAclColumns=details)
        commands = [f"REVOKE SELECT ON witness_1 FROM witness_1 {mode}" for mode in ("RESTRICT", "CASCADE")]
        canonical, rows = paired(args.binary, path, delegated, commands)
        for q, c, row, code in zip(commands, canonical, rows, ["2BP01", "00000"], strict=True):
            require(owner.issue(row) == "deferred" and native(db, q) == native(db, c) and native(db, q)[0] == code,
                    ("delegated grant chain", q, code))
    return len(probes) + len(uncertain) + len(commands)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    total = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.prepare_threshold = None
        path = Path(tmp) / "inventory.json"
        require(controls(args, path, db) == 17, "ACL guards changed")
        for label, setup, with_columns, src in groups(args.binary, path):
            with db.transaction(force_rollback=True):
                db.execute(setup)
                total.update(check(args, path, db, label, with_columns, src))
    require(total == {"00000": 843, "0A000": 15, "0LP01": 57, "42703": 111, "42704": 18,
                      "42809": 24, "42P01": 15}, total)
    print("Owner ACL transitions", sum(total.values()), dict(sorted(total.items())))


if __name__ == "__main__":
    main()
