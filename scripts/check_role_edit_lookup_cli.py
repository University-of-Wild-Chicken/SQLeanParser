#!/usr/bin/env python3
"""Resolve role and object edits on a disposable PostgreSQL 16.15 catalog."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_object_alterations_cli import UNIQUE, attributes, inventory, snapshot
from check_initial_roles_cli import SNAP
from check_postgresql_grammar_cli import require
from raw_obligations import deferred
from transition_replay import execute, local_cluster, verdict

DIAGNOSTICS = (
    "role.catalog", "alter_object.state", "routine_property.state", "object_owner.catalog",
    "schema_move.catalog", "opfamily.catalog", "operator_object.catalog", "collation_version.state",
    "schema.environment", "statistics.catalog", "structured_type.coverage", "textsearch.catalog",
    "domain.catalog",
)
PAIRS = "08512648c5e459d9f50249665cdc9ba53e197e61f502529dc07ba1932d975b0b"
TREES = "4284a41c30d43ecbeccc60b39e434b8eaa8140dc1ddf5780ea5df25925968f70"
PRIOR = "299dca73206dbb13c8bfae4bdb7572f6c1bdc663cd16e7939faacff5210ab782"
NATIVE = "2ea8ac768619496552eb312017f6d2975e51916f13050f5979793a8886f9eb11"
CONTROLS = [
    'ALTER ROLE ALL IN DATABASE postgres SET SESSION AUTHORIZATION absent_user',
    'ALTER ROLE CURRENT_USER IN DATABASE postgres SET ROLE role_ab',
    "ALTER ROLE SESSION_USER SET SCHEMA 'abc'",
    "ALTER ROLE CURRENT_ROLE SET TIME ZONE 'UTC'",
    'ALTER USER CURRENT_USER SET XML OPTION CONTENT',
    'ALTER ROLE ALL SET SESSION AUTHORIZATION DEFAULT',
    'ALTER USER CURRENT_USER SET SESSION CHARACTERISTICS AS TRANSACTION READ ONLY',
    'ALTER ROLE ALL SET not_a_switch TO DEFAULT',
    'ALTER ROLE CURRENT_USER SET not_a_switch FROM CURRENT',
    "ALTER ROLE ALL SET NAMES 'UTF8'",
    "ALTER ROLE ALL SET NAMES 'no_such_encoding'",
    'ALTER GROUP SESSION_USER DROP USER SESSION_USER, CURRENT_USER',
    'ALTER GROUP SESSION_USER ADD USER CURRENT_USER, CURRENT_USER',
    'GRANT absent_group, absent_group TO SESSION_USER GRANTED BY SESSION_USER',
    'REVOKE absent_group, absent_group FROM SESSION_USER GRANTED BY SESSION_USER',
    'ALTER FUNCTION pg_catalog."right"(text, integer) CALLED ON NULL INPUT',
    'ALTER FUNCTION now() STRICT',
    'ALTER FUNCTION overlaps NO DEPENDS ON EXTENSION absent_dep',
    'ALTER PROCEDURE overlaps DEPENDS ON EXTENSION absent_dep',
    'ALTER AGGREGATE missing_agg(int ORDER BY bigint) SET SCHEMA unknown_schema',
    'ALTER AGGREGATE missing_agg(int ORDER BY bigint) OWNER TO CURRENT_USER',
    'ALTER OPERATOR + (int,bigint) SET (bad_key = NONE)',
    'ALTER OPERATOR ~ (bigint,int) SET (bad_key = NONE)',
    'DROP OPERATOR FAMILY remote_db.ns.op USING btree',
    'CREATE DOMAIN remote_db.ns.d bool',
    'CREATE SCHEMA AUTHORIZATION CURRENT_USER GRANT ALL ON absent_rel TO CURRENT_ROLE',
    'ALTER GROUP sqlean_test ADD USER CURRENT_ROLE, nonmember',
    'ALTER GROUP SESSION_USER ADD USER CURRENT_ROLE, nonmember',
]
EMPTY = {"tables": []}


def previous(row):
    if "roleEditLookup" not in row:
        return row
    prior = {k: row[k] for k in ("assurance", "profile", "staticContract") if k in row}
    return dict(prior, diagnostic=row["roleEditLookup"]["priorDiagnostic"],
                status="unsupported", evidence="none")


def reviewed(binary, path, baseline):
    fixtures = deferred(*DIAGNOSTICS)
    require(len(fixtures) == 62, len(fixtures))
    source = fixtures + [(f"control-{i}", q) for i, q in enumerate(CONTROLS)]
    texts = [q for _, q in source]
    docs = typed(binary, path, texts, EMPTY)
    pairs = [(i, q, d["canonical"]) for (i, q), d in zip(source, docs, strict=True)]
    rows = [doc["static"] for doc in docs]
    prior = [dict(sorted(previous(row).items())) for row in rows]
    require(digest(pairs) == PAIRS and digest([doc["ast"] for doc in docs]) == TREES,
            "unreviewed role or object edit")
    require(digest(prior[:len(fixtures)]) == PRIOR and
            all(r["status"] == "unsupported" and r["diagnostic"]["code"] in DIAGNOSTICS for r in prior),
            "earlier prerequisites changed")
    require(all(("roleEditLookup" in row) != baseline for row in rows),
            [t for t, r in zip(texts, rows, strict=True) if ("roleEditLookup" in r) == baseline])
    require(paired(binary, path, dict(EMPTY, rawModeVariables=[]), texts) ==
            ([f for _, _, f in pairs], rows), "empty raw variables changed the decisions")
    scoped = typed(binary, path, texts, dict(EMPTY, rawModeVariables=["bound"]))
    require(not any("roleEditLookup" in r["static"] for r in scoped), "inherited bootstrap assumptions")
    path.write_text(json.dumps(EMPTY))
    direct(binary, path, pairs, rows)
    return pairs, docs


def settings(db):
    rows = db.execute("""
        SELECT r.rolname, d.datname, s.setconfig
          FROM pg_db_role_setting s
          LEFT JOIN pg_roles r ON s.setrole = r.oid
          LEFT JOIN pg_database d ON s.setdatabase = d.oid
         ORDER BY s.setrole, s.setdatabase""").fetchall()
    return [dict(role=role, database=database, values=values) for role, database, values in rows]


def session(db):
    identity = db.execute("SELECT current_user, session_user, current_database()").fetchone()
    parameters = db.execute("SELECT name, setting FROM pg_settings ORDER BY name").fetchall()
    grants = db.execute("SELECT * FROM pg_auth_members ORDER BY oid").fetchall()
    return identity, parameters, grants


def observe(db, original, ast, query):
    before, procs = original
    with db.transaction(force_rollback=True):
        state = execute(db, query)
        rows = settings(db)
        after = snapshot(db)
        require(session(db) == before, ("session or role graph changed", query))
        change = None
        if state == "00000" and "routineProperties" in ast:
            cmd = ast["routineProperties"]["command"]
            name = cmd["identity"]["name"]
            oid, inputs, result = UNIQUE[name]
            strict = cmd["properties"][0]["strict"]["enabled"]
            require(after == {**procs, oid: dict(procs[oid], proisstrict=strict)}, query)
            change = dict(name=name, inputTypeOids=inputs, resultTypeOid=result,
                          before=attributes(procs[oid]), after=attributes(after[oid]))
        else:
            require(after == procs, ("pg_proc drift", query))
        if rows:
            require(state == "00000" and len(rows) == 1 and
                    "settings" in ast["roleDDL"]["command"]["edit"], (query, rows))
    require(not settings(db) and snapshot(db) == procs, ("rollback failed", query))
    return dict(state=state, settings=rows, change=change)


def inspect(row, native):
    state = native["state"]
    proof = row["roleEditLookup"]
    require(row["externalConditions"] and (proof["sqlstate"] or "00000") == state and
            verdict(state) == (row["status"], row.get("diagnostic", {}).get("code")), (row, native))
    if state == "00000":
        change = native["change"]
        unchanged = not native["settings"] and (not change or change["before"] == change["after"])
        require(row.get("catalogUnchanged") is unchanged and proof.get("change") == change and
                proof.get("settings", []) == native["settings"], (row, native))


def mixed_members(db, args, path, records):
    # The first member is the group itself. Both snapshots must still
    # report the later missing member before cycle detection.
    probes = records[-2:]
    require(all(r["native"]["state"] == "42704" for r in probes), probes)
    expected = "membership.cycle" if args.baseline else "postgresql.42704"
    for context in (None, db.execute(SNAP).fetchone()[0]):
        forms, rows = paired(args.binary, path, context, [r["sql"] for r in probes])
        for native, form, row in zip(probes, forms, rows, strict=True):
            require(native["canonical"] == form and "roleEditLookup" not in row and
                    row["status"] == "invalid" and row["diagnostic"]["code"] == expected, (form, row))
        if context is not None:
            direct(args.binary, path, [(r["id"], r["sql"], r["canonical"]) for r in probes], rows)


def occupied(db, binary, path, pairs):
    # The same SET commands follow a different path once a setting exists.
    seed = "ALTER ROLE ALL SET enable_seqscan TO off"
    _, (output,) = paired(binary, path, None, [seed])
    schema = output["outputCatalog"]
    prior = [{"role": None, "database": None, "values": ["enable_seqscan=off"]}]
    probes = [(i, q, f) for i, q, f in pairs if i in {"r1325", "r1326", "r1327", "r1336"}]
    require(len(probes) == 4, "changed occupied setting probes")
    forms, rows = paired(binary, path, schema, [q for _, q, _ in probes])
    with db.transaction(force_rollback=True):
        db.execute(seed)
        require(settings(db) == prior, "wrong seed state")
        for (label, source, form), rendered, row in zip(probes, forms, rows, strict=True):
            require(form == rendered and "roleEditLookup" not in row, (label, row))
            for sql in (source, form):
                require(execute(db, sql) == "42704" and settings(db) == prior, sql)
            if label in {"r1325", "r1326"}:
                require(verdict("42704") == (row["status"], row["diagnostic"]["code"]), row)
            else:
                require(row["status"] == "unsupported", row)
    require(not settings(db), "role setting persisted after rollback")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    records = []
    with TemporaryDirectory() as tmp:
        pairs, docs = reviewed(args.binary, Path(tmp) / "schema.json", args.baseline)
    with local_cluster(args.local_bin) as db:
        require(not settings(db), "nonempty initial pg_db_role_setting")
        original = session(db), inventory(db)
        for (i, query, form), doc in zip(pairs, docs, strict=True):
            native = observe(db, original, doc["ast"], query)
            require(native == observe(db, original, doc["ast"], form), ("native canonical drift", i))
            if not args.baseline:
                inspect(doc["static"], native)
            records.append(dict(id=i, sql=query, canonical=form, native=native))
        with TemporaryDirectory() as tmp:
            mixed_members(db, args, Path(tmp) / "schema.json", records)
            occupied(db, args.binary, Path(tmp) / "schema.json", pairs)
    live = digest([r["native"] for r in records])
    require(live == NATIVE, ("native role edit digest", live))
    require(sha256(args.binary.read_bytes()).hexdigest() == binary, "parser changed")
    result = dict(baseline=args.baseline, parserSha256=binary, postgres=160015, pairSha256=PAIRS,
                  treeSha256=TREES, priorSha256=PRIOR, nativeSha256=live, records=records[:62],
                  controls=records[62:])
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("62 role and object edits", dict(Counter(r["native"]["state"] for r in records[:62])),
          "and", len(CONTROLS), "controls")


if __name__ == "__main__":
    main()
