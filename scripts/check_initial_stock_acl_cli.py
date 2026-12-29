#!/usr/bin/env python3
"""Compare PostgreSQL 16.15's installed relation, column and routine grants with SQLean."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha, sources
from check_postgresql_grammar_cli import require


PAIRS = "8c8600aa6bc2c00776e1e6b733d42fd7533d6a1a5327700c1fa30bdf61eb5634"
CATALOG = "c78974b8a1fc58c6934f55fcd1a88a8d4d8408acb3adb602b885225b34414eea"
NATIVE = "7f4bad248e9ddd5081a32fb416275c7f66817ab4b6494ab03e9c0c4ee107b1b0"
# The prior explicit profile resolves 82 cases conditionally. Keep every
# such result and every explicit prerequisite, including on new judgments.
EXPLICIT = "957af019b6a38d3fef3932491efb590a5b2f9ab62b373d17147ab8dad1762ef8"
PREREQUISITES = "f308f51832dbbf7848529a039fdd1905b9a1e0b610d4a7a682898dbaa9ccf616"
DIAGNOSTICS = "ce229815b00bb1abc3e3b4189c703f4d21f781544d153026e262291a9a5e11aa"
CONTROLS = [
    'GRANT EXECUTE ON FUNCTION pg_catalog.pg_backup_start(text, boolean) TO pg_monitor;',
    'REVOKE EXECUTE ON FUNCTION pg_ls_tmpdir(oid), pg_catalog.pg_ls_tmpdir() FROM pg_monitor;',
    'GRANT EXECUTE ON FUNCTION pg_ls_tmpdir(oid), pg_catalog.pg_ls_tmpdir(oid) TO pg_monitor WITH GRANT OPTION;',
    'GRANT ALL ON ROUTINE pg_backup_stop TO PUBLIC;',
    'GRANT EXECUTE ON FUNCTION pg_switch_wal() TO PUBLIC WITH GRANT OPTION;',
    'GRANT SELECT ON FUNCTION pg_switch_wal() TO PUBLIC;',
    'REVOKE EXECUTE ON FUNCTION pg_ls_tmpdir FROM PUBLIC;',
    'REVOKE EXECUTE ON FUNCTION pg_ls_tmpdir(text) FROM PUBLIC;',
    'GRANT EXECUTE ON PROCEDURE pg_switch_wal() TO PUBLIC;',
    'GRANT EXECUTE ON FUNCTION pg_switch_wal() TO missing_role;',
    'GRANT SELECT ON pg_catalog.pg_shadow TO PUBLIC;',
    'REVOKE SELECT ON pg_settings, pg_catalog.pg_subscription FROM PUBLIC;',
    'REVOKE SELECT (subdbid, suborigin) ON pg_subscription FROM PUBLIC;',
    'GRANT SELECT (subconninfo) ON pg_subscription TO pg_monitor WITH GRANT OPTION;',
    'GRANT SELECT (subconninfo,subconninfo) ON pg_subscription TO PUBLIC;',
    'GRANT SELECT (missing) ON pg_subscription TO PUBLIC;',
    'GRANT SELECT ON pg_shadow TO PUBLIC WITH GRANT OPTION;',
    'GRANT SELECT ON pg_catalog.pg_shadow,pg_shadow TO pg_monitor;',
    'GRANT SELECT ON pg_shadow TO pg_monitor WITH GRANT OPTION;',
    'REVOKE SELECT ON pg_shmem_allocations FROM pg_read_all_stats;',
    'GRANT UPDATE ON pg_shadow TO pg_monitor;',
    'GRANT EXECUTE ON ROUTINE pg_ls_tmpdir(oid,text,bigint,timestamptz) TO PUBLIC;',
    'GRANT EXECUTE ON FUNCTION pg_ls_tmpdir(oid,text,bigint,timestamptz) TO PUBLIC;',
    'GRANT EXECUTE ON FUNCTION pg_ls_tmpdir(OUT missing_type) TO PUBLIC;',
    'GRANT SELECT ON pg_largeobject TO PUBLIC;',
    'REVOKE SELECT ON pg_catalog.pg_stat_activity FROM PUBLIC;',
    'REVOKE UPDATE ON pg_settings FROM PUBLIC;',
    'REVOKE GRANT OPTION FOR SELECT (suborigin) ON pg_subscription FROM PUBLIC;',
]


def pairs(binary, bins, path):
    # Exclude three role memberships and the already modeled EXECUTE
    # revocation on pg_log_backend_memory_contexts(integer).
    inputs = [r for r in sources(bins) if r["source"] in ("system_functions.sql", "system_views.sql")
              and r["sql"].startswith(("GRANT ", "REVOKE "))
              and not (r["source"] == "system_functions.sql" and r["line"] in (717, 745, 747, 749))]
    require(len(inputs) == 87, "unexpected stock privilege population")
    refs = [dict(source=r["source"], line=r["line"]) for r in inputs]
    refs.extend(dict(control=i+1) for i in range(len(CONTROLS)))
    original = [r["sql"] for r in inputs] + CONTROLS
    a = typed(binary, path, original, None)
    canonical = [x["canonical"] for x in a]
    texts = list(zip(original, canonical, strict=True))
    require(fingerprint(texts) == PAIRS, ("unreviewed stock grants", fingerprint(texts)))
    b = typed(binary, path, canonical, None)
    c = typed(binary, path, original, {"tables": []})
    d = typed(binary, path, canonical, {"tables": []})
    data = list(zip(refs, texts, a, b, c, d, strict=True))
    for ref, (_, rendered), x, y, u, v in data:
        require(x["ast"] == y["ast"] == u["ast"] == v["ast"] and
                y["canonical"] == u["canonical"] == v["canonical"] == rendered, ref)
        require(set(x["ast"]) == ({"objectPrivileges"} if " ON TABLE " in rendered
                                  else {"extendedPrivileges"}), ref)
    return data


def metadata(db):
    require(db.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[] AND pg_my_temp_schema()=0
          AND current_setting('server_encoding')='UTF8' AND current_user::regrole::oid=10
          AND NOT EXISTS (SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)
          AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
    """).fetchone() == (True,), "unexpected schema or bootstrap owner")
    tables = db.execute("""
        SELECT oid::int, relname, relkind, relowner::int, relacl::text FROM pg_class
        WHERE relnamespace=11 AND relkind IN ('r','v') ORDER BY oid
    """).fetchall()
    fields = db.execute("""
        SELECT attrelid::int, attnum, attname, attisdropped, attacl::text
        FROM pg_attribute JOIN pg_class ON pg_class.oid=attrelid
        WHERE relnamespace=11 AND relkind IN ('r','v') ORDER BY attrelid,attnum
    """).fetchall()
    routines = db.execute("""
        SELECT oid::int, proname, prokind, proowner::int, proargtypes::text,
               proallargtypes::text, proargmodes::text, proacl::text
        FROM pg_proc WHERE pronamespace=11 AND proname IN
          (SELECT proname FROM pg_proc WHERE pronamespace=11 AND proacl IS NOT NULL)
        ORDER BY oid
    """).fetchall()
    require(Counter(r[2] for r in tables) == {"r": 64, "v": 76} and len(routines) == 62
            and all(r[-1] for r in routines) and len(set(r[1] for r in routines)) == 51,
            "unexpected relation or routine inventory")
    digest = fingerprint([tables, fields, routines])
    require(digest == CATALOG, ("stock ACL metadata drift", digest))
    return [r[0] for r in routines]


def snapshot(db, oids):
    rows = db.execute("""
        WITH objects(kind,name,col,owner,acl) AS (
          SELECT 'table',relname::text,NULL::text,relowner,coalesce(relacl,acldefault('r',relowner))
          FROM pg_class WHERE relnamespace=11 AND relkind IN ('r','v')
          UNION ALL SELECT 'table',relname,attname,relowner,attacl
          FROM pg_class JOIN pg_attribute ON attrelid=pg_class.oid
          WHERE relnamespace=11 AND relkind IN ('r','v') AND cardinality(attacl)>0
          UNION ALL SELECT 'routine',oid::text,NULL,proowner,coalesce(proacl,acldefault('f',proowner))
          FROM pg_proc WHERE oid=ANY(%s)
        )
        SELECT kind,name,col,pg_get_userbyid(owner),owner=g.grantor,
               CASE WHEN g.grantee<>0 THEN pg_get_userbyid(g.grantee) END,
               lower(g.privilege_type),g.is_grantable
        FROM objects LEFT JOIN LATERAL aclexplode(acl) g ON true
    """, (oids,))
    result = {}
    for kind, name, col, owner, direct, grantee, right, option in rows:
        row = result.setdefault((kind, name, col),
                                dict(kind=kind, name=name, column=col, grantor=owner, rights=[]))
        if right is not None:
            require(direct, ("unexpected delegated grant", row))
            row["rights"].append(dict(grantee=grantee, privilege=right, grantable=option))
    return result


def ordered(rows):
    def key(row):
        return json.dumps(row, sort_keys=True)
    return sorted([dict(r, rights=sorted(r["rights"], key=key)) for r in rows], key=key)


def targets(db, ref, canonical):
    """Resolve only the hash-pinned spellings. Let PostgreSQL identify each overload."""
    kind, names = re.search(r" ON (TABLE|FUNCTION|ROUTINE) (.*?) (?:TO|FROM) ", canonical).groups()
    if kind == "TABLE":
        return {("table", name.split(".")[-1].strip('"')) for name in names.split(", ")}
    # regprocedure accepts input types only. ROUTINE can match the full
    # parameter list and FUNCTION skips OUT arguments during lookup.
    if ref.get("control") in (22, 24):
        names = "pg_ls_tmpdir(oid)" if ref["control"] == 22 else "pg_ls_tmpdir()"
    result = set()
    for target in re.split(r"(?<=\)), ", names):
        query = "SELECT %s::regprocedure::oid::text" if "(" in target else "SELECT %s::regproc::oid::text"
        oid, = db.execute(query, (target,)).fetchone()
        result.add(("routine", oid))
    return result


def observe(db, before, oids, ref, text, canonical):
    with db.transaction(force_rollback=True):
        code = None
        try:
            with db.transaction():
                db.execute(text, prepare=False)
        except psycopg.Error as exc:
            code = exc.sqlstate
            require(code, (ref, exc))
        selected = set() if code else targets(db, ref, canonical)
        require(all((kind, name, None) in before for kind, name in selected), (ref, selected))
        after = snapshot(db, oids)
        # Include all column entries at the affected relations and check
        # every unaffected object too. A failure leaves no partial edits.
        def subset(rows, matching):
            return ordered(v for k, v in rows.items() if (k[:2] in selected) == matching)
        require(subset(before, False) == subset(after, False), ("unexpected ACL mutation", ref))
        return dict(sqlstate=code, before=subset(before, True), after=subset(after, True))


def native(bins, data):
    records = []
    with local_cluster(bins) as db:
        oids = metadata(db)
        before = snapshot(db, oids)
        for ref, (original, rendered), *_ in data:
            left = observe(db, before, oids, ref, original, rendered)
            right = observe(db, before, oids, ref, rendered, rendered)
            require(left == right, (ref, left, right))
            records.append(dict(**ref, sqlSha256=sha(original), canonicalSha256=sha(rendered), **left))
        require(metadata(db) == oids and ordered(snapshot(db, oids).values()) == ordered(before.values()),
                "stock ACLs changed after rollback")
    require(fingerprint(records) == NATIVE, ("changed native grants", fingerprint(records)))
    return records


def conditional(ref, doc):
    # All supplied routine contracts except two controls already had
    # decisions with the empty table list. Never supersede them with stock facts.
    return "extendedPrivileges" in doc["ast"] and ref.get("control") not in (5, 24)


def check_result(result, doc, record, tier, explicit):
    checked = tier == "checked"
    good, bad = ("checked", "rejected") if checked else ("valid", "invalid")
    proof = "checker-acceptance" if checked else "declarative-derivation"
    require(result["assurance"] == ("executable" if checked else "declarative"), (record, result))
    if not checked:
        require(result == doc["static"], (record, doc["static"], result))
    require(result.get("staticContract") == doc["static"].get("staticContract") and
            ("staticContract" in result) == explicit, (record, result))
    if explicit and conditional(record, doc):
        # This is an abstract action on an input ACL, including a mask
        # rejection. It does not check for the existence of the grantee.
        invalid = record.get("control") == 6
        require("initialPrivileges" not in result and "outputInitialPrivileges" not in result
                and result["status"] == (bad if invalid else good)
                and result["evidence"] == ("none" if invalid else proof), (record, result))
        return
    code = record["sqlstate"]
    require(result["externalConditions"] and result["status"] == (bad if code else good)
            and result["evidence"] == ("none" if code else proof), (record, result))
    facts = result["initialPrivileges"]
    reason = "extended_privilege.catalog" if "extendedPrivileges" in doc["ast"] else "acl.state"
    require(facts["priorDiagnostic"]["code"] == reason and
            ordered(facts["before"]) == record["before"], (record, result))
    if code:
        require(result["diagnostic"]["code"] == "postgresql." + code
                and "outputInitialPrivileges" not in result and "outputColumns" not in result,
                (record, result))
    else:
        claim = result["outputInitialPrivileges"]
        require(ordered(claim["rows"]) == record["after"] and claim["templates"] == []
                and result["catalogUnchanged"] is (record["before"] == record["after"])
                and "diagnostic" not in result and result["outputColumns"] == [], (record, result))


def boundaries(binary, path, data):
    for field, kind in (("privilegeState", "objectPrivileges"),
                        ("routineDropState", "extendedPrivileges"),
                        ("extendedPrivilegeState", "extendedPrivileges")):
        texts = next(pair for _, pair, first, *_ in data if kind in first["ast"])
        for schema in ({"tables": [], field: {}},
                       {"tables": [{"name": "other", "schema": "public", "columns": []}]}):
            for text, item in zip(texts, typed(binary, path, texts, schema), strict=True):
                for result in (item["static"], assurance(binary, text, "contract", path),
                               assurance(binary, text, "checked", path)):
                    require("initialPrivileges" not in result and "outputInitialPrivileges" not in result,
                            (field, text, result))


def replay(binary, bins, path):
    data = pairs(binary, bins, path)
    records = native(bins, data)
    explicit = [(u["static"], v["static"]) for ref, _, _, _, u, v in data if conditional(ref, u)]
    require(len(explicit) == 82 and fingerprint(explicit) == EXPLICIT, "prior supplied decisions changed")
    prerequisites = [(u["static"]["staticContract"], v["static"]["staticContract"])
                     for _, _, _, _, u, v in data]
    require(fingerprint(prerequisites) == PREREQUISITES, "prior supplied prerequisites changed")
    previous = []
    for (ref, (original, canonical), a, b, c, d), record in zip(data, records, strict=True):
        for text, default, supplied in [(original, a, c), (canonical, b, d)]:
            for schema, doc in [(None, default), (path, supplied)]:
                for tier in ("contract", "checked"):
                    result = assurance(binary, text, tier, schema)
                    check_result(result, doc, record, tier, schema is not None)
        previous.append(a["static"]["initialPrivileges"]["priorDiagnostic"])
    require(fingerprint(previous) == DIAGNOSTICS, "prior privilege diagnostics changed")
    boundaries(binary, path, data)
    return records


INVENTORY = "6b983b3b72d275ec8807ee2d4122367e273b623c142edd044a196e71fbb87a98"
INVENTORY_ROWS = "dd9b61ca1774a380ff2852ed765798238674f3a49ac373904cb9296eeb86526b"


def inventory(binary, bins, path):
    """Visit every catalog relation and every overload carrying an explicit proacl."""
    with local_cluster(bins) as db:
        oids = metadata(db)
        before = snapshot(db, oids)
        tables = db.execute("""
            SELECT relname FROM pg_class WHERE relnamespace=11 AND relkind IN ('r','v') ORDER BY oid
        """).fetchall()
        routines = db.execute("""
            SELECT oid::text,oid::regprocedure::text FROM pg_proc WHERE oid=ANY(%s) ORDER BY pg_proc.oid
        """, (oids,)).fetchall()
        inputs = [("table", n, f"REVOKE SELECT ON TABLE pg_catalog.{n} FROM pg_monitor;")
                  for n, in tables]
        inputs.extend(("routine", oid, f"REVOKE EXECUTE ON FUNCTION pg_catalog.{sig} FROM pg_read_all_data;")
                      for oid, sig in routines)
        source = [q for _, _, q in inputs]
        first = typed(binary, path, source, None)
        canonical = [r["canonical"] for r in first]
        stamp = fingerprint(list(zip(inputs, canonical, strict=True)))
        require(stamp == INVENTORY, ("unreviewed inventory commands", stamp))
        second = typed(binary, path, canonical, None)
        # These revocations have distinct targets, no additions and no
        # preexisting grants to the named roles. The full projection after
        # each batch must equal the initial one, including column grants.
        for texts in (source, canonical):
            with db.transaction(force_rollback=True):
                for sql in texts:
                    db.execute(sql, prepare=False)
                require(ordered(snapshot(db, oids).values()) == ordered(before.values()),
                        "unexpected inventory edit")
        require(metadata(db) == oids, "changed stock metadata after inventory check")
    observations = []
    for (kind, name, sql), a, b in zip(inputs, first, second, strict=True):
        expected = ordered(v for k, v in before.items() if k[:2] == (kind, name))
        require(expected and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        observations.append(dict(before=expected, after=expected, sqlstate=None))
        for doc in (a, b):
            result = doc["static"]
            require(result["status"] == "valid" and result["evidence"] == "declarative-derivation"
                    and result["outputInitialPrivileges"]["templates"] == []
                    and ordered(result["outputInitialPrivileges"]["rows"]) == expected, (sql, result))
            # Four relations and routine 4543 use the earlier Access proof,
            # which reports only the resulting ACL.
            if name not in ("pg_proc", "pg_authid", "pg_description", "pg_attribute", "4543"):
                require(result["catalogUnchanged"] and
                        ordered(result["initialPrivileges"]["before"]) == expected, (sql, result))
    require(fingerprint(observations) == INVENTORY_ROWS, "unexpected stock inventory projection")
    return dict(relations=len(tables), routines=len(routines), pairsSha256=stamp,
                observationsSha256=INVENTORY_ROWS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binaries = (args.binary, args.local_bin / "postgres")
    hashes = [sha256(p.read_bytes()).hexdigest() for p in binaries]
    with TemporaryDirectory() as tmp:
        rows = replay(args.binary, args.local_bin, Path(tmp) / "empty.json")
        stock = inventory(args.binary, args.local_bin, Path(tmp) / "empty.json")
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in binaries], "changed binaries")
    setup = [r for r in rows if "line" in r]
    extra = [r for r in rows if "control" in r]
    counts = Counter(r["sqlstate"] or "00000" for r in extra)
    require(len(setup) == 87 and all(not r["sqlstate"] for r in setup)
            and Counter(r["before"][0]["kind"] for r in setup) == {"table": 16, "routine": 71}
            and [(r["source"], r["line"]) for r in setup if r["before"] != r["after"]]
            == [("system_views.sql", 1325)], "unexpected stock setup effects")
    require(counts == {"00000": 19, "0LP01": 3, "42883": 2, "42725": 1, "42809": 1,
                       "42704": 1, "42703": 1}, counts)
    report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], serverVersion=160015,
                  driverSha256=sha256(Path(__file__).read_bytes()).hexdigest(), pairsSha256=PAIRS,
                  catalogSha256=CATALOG, nativeSha256=NATIVE, explicitPriorSha256=EXPLICIT,
                  explicitPrerequisitesSha256=PREREQUISITES, priorDiagnosticsSha256=DIAGNOSTICS,
                  inputs={"00000": len(setup)}, controls=counts, inventory=stock, records=rows)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PostgreSQL 16.15 verified 87 installed grants and revokes and 28 controls in both spellings. "
          "Compared 140 relation and 62 routine ACLs. "
          "Checked stock ACL decisions and preserved conditional contracts at both assurance levels.")


if __name__ == "__main__":
    main()
