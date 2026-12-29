#!/usr/bin/env python3
"""Check which stock DDL decisions can also be made given only an empty table list."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_initial_catalog_inputs import population
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

INDICES = (
    54, 56, 176, 177, 178, 180, 189, 191, 223, 226, 376, 550, 552, 590, 595, 596, 598, 599,
    601, 602, 603, 610, 759, 913, 1091, 1092, 1093, 1279, 1281, 1282, 1668, 1682, 1683,
    1684, 1685, 1689, 1691, 1692, 1695, 1696, 1697, 1698, 1699, 1701, 1702, 1704, 1706,
    1707, 2070, 2071, 2107, 2108, 2740, 2765, 2766, 2767, 2768, 2770, 2771, 2772, 2773,
    2774, 2777,
)
PAIRS = "04b5740747ccda483a3383fe3b0245ebbb6e4855e48380abb9bd4a0ad468bd90"
PRIOR_COMPACT = "85aeb83d63768476522401e3fd31e1c3ffe05270eb114f0d3c8e8c74de4f1a3d"
PRIOR_DECIDED = "4e509f46c94c982af30f1b5e5194cb496ae380efd6c677330750cf0a19161c42"
NEW_FRESH = {176, 177, 178, 376, 759}


def previous(row, fresh, text):
    """Verify the new proof against the independently tested fresh report before replaying old pins."""
    if "standaloneDDL" not in row and "standaloneCallable" not in row:
        return row
    require(row["externalConditions"] and row["status"] in {"valid", "invalid", "checked", "rejected"},
            (text, row))
    if "standaloneDDL" in row:
        extra = {"standaloneDDL", "priorDiagnostic", "staticContract"}
        require({k: v for k, v in row.items() if k not in extra} ==
                {k: v for k, v in fresh.items() if k not in extra}, (text, row, fresh))
        proof = row["standaloneDDL"]
        state = row["diagnostic"]["code"].removeprefix("postgresql.") if "diagnostic" in row else None
        require(proof["rule"] and proof["sqlstate"] == state and
                (state is None) == (row["status"] in {"valid", "checked"}), (text, row))
    else:
        require(row == fresh and row["priorDiagnostic"]["code"] == "callable_definition.coverage",
                (text, row))
    code = row["priorDiagnostic"]["code"]
    profile = {
        "explain.creation_namespace": "explain", "truncate_namespace": "truncate",
        "query_materialization.coverage": "explain" if text.startswith("EXPLAIN ") else "query-materialization",
        "select_into.catalog": "select-into", "type_modifier_catalog": "type-modifiers",
        "type_definition.catalog": "type-definitions", "alter_system.catalog": "alter-system",
        "extension.catalog": "extension", "guc_catalog": "guc", "maintenance.catalog": "vacuum-analyze",
    }.get(code)
    old = dict(status="unsupported", assurance=row["assurance"], evidence="none",
               diagnostic=row["priorDiagnostic"], profile=f"sqlean-pg16-{profile}-v0.1" if profile else row["profile"])
    if "staticContract" in row:
        old["staticContract"] = row["staticContract"]
    return dict(sorted(old.items()))


def role_login(report):
    catalog = report["outputRoleRegistration"]["roleCatalog"]
    target, = (r for r in catalog["entries"] if r["name"] == "sqlean_test")
    require(report["status"] == "valid" and "LOGIN" in target["flags"] and
            not any("password" in k.lower() for k in target), "incorrect redacted role registration")


def native(db, pairs):
    """Execute only six reviewed pairs. Each spelling starts with the same catalog."""
    require(db.info.server_version == 160015, db.info.server_version)
    rows = db.execute("""
        SELECT oid, proname, proargtypes::text, prorettype, prokind, proretset,
               provolatile, proisstrict, proparallel FROM pg_proc
        WHERE proname IN ('date_mi','text_smaller') AND pronamespace=11 ORDER BY oid
    """).fetchall()
    require(rows == [(459, "text_smaller", "25 25", 25, "f", False, "i", True, "s"),
                     (1140, "date_mi", "1082 1082", 23, "f", False, "i", True, "s")], rows)
    operators = db.execute("""
        SELECT oid, oprname, oprleft, oprright, oprresult, oprcode::oid FROM pg_operator
        WHERE (oprname, oprleft, oprright) IN (('<',25,25),('<->',1082,1082))
    """).fetchall()
    require(operators == [(664, "<", 25, 25, 16, 740)], operators)
    for i in sorted(NEW_FRESH | {189}):
        for sql in pairs[i]:
            with db.transaction(force_rollback=True):
                db.execute(sql)
                if i == 376:
                    rows = db.execute("""
                        SELECT proname, proargtypes::text, prorettype, proparallel, aggtransfn::oid,
                               aggcombinefn::oid, aggtranstype, aggsortop::oid FROM pg_proc
                        JOIN pg_aggregate ON pg_proc.oid=aggfnoid WHERE pronamespace='public'::regnamespace
                    """).fetchall()
                    require(rows == [("min", "25", 25, "s", 459, 459, 25, 664)], rows)
                elif i == 759:
                    rows = db.execute("""
                        SELECT oprname, oprleft, oprright, oprresult, oprcode::oid, oprcom=oid
                        FROM pg_operator WHERE oprnamespace='public'::regnamespace
                    """).fetchall()
                    require(rows == [("<->", 1082, 1082, 23, 1140, True)], rows)
                else:
                    target = db.execute("""
                        SELECT current_user, rolcanlogin, rolpassword IS NULL
                        FROM pg_authid WHERE rolname=current_user
                    """)
                    require(target.fetchone() == ("sqlean_test", True, i == 177), "role registration")
    require(db.execute("""
        SELECT NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
           AND NOT EXISTS (SELECT FROM pg_operator WHERE oprnamespace='public'::regnamespace)
    """).fetchone() == (True,), "registration survived rollback")


def check_tiers(binary, sql, schema, report):
    require(assurance(binary, sql, "contract", schema) == report, "contract drift")
    checked = assurance(binary, sql, "checked", schema)
    projected = dict(report, assurance="executable", status="rejected")
    if report["status"] == "valid":
        projected.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    if projected.get("priorDiagnostic", {}).get("code") == "truncate_namespace":
        # The two existing TRUNCATE checkers have different prerequisite messages.
        require(checked["priorDiagnostic"]["code"] == "truncate_namespace", checked)
        projected["priorDiagnostic"] = checked["priorDiagnostic"]
    require(projected == checked, ("checked drift", sql[:22], projected.keys() ^ checked.keys()))


def replay(args, path):
    from check_initial_database_transitions_cli import local_cluster
    inputs = population()[0]
    source = [inputs[i] for i in INDICES]
    docs = typed(args.binary, path, source, None)
    rendered = [r["canonical"] for r in docs]
    pairs = list(zip(source, rendered, strict=True))
    require(fingerprint(pairs) == PAIRS, "changed DDL spellings")
    fresh = typed(args.binary, path, rendered, None)
    compact, again = [typed(args.binary, path, forms, {"tables": []}) for forms in (source, rendered)]
    prior, unchanged, records = [], [], []
    for j, (i, pair) in enumerate(zip(INDICES, pairs, strict=True)):
        for other in (fresh, compact, again):
            require(other[j]["ast"] == docs[j]["ast"] and other[j]["canonical"] == pair[1], i)
        default, row = docs[j]["static"], compact[j]["static"]
        require(default == fresh[j]["static"] and row == again[j]["static"], i)
        prior.append(previous(row, default, pair[0]))
        if i not in NEW_FRESH:
            unchanged.append(default)
        if i in {176, 177, 178, 189}:
            role_login(default)
            require(default["catalogUnchanged"] == (i == 177), "clearing an absent credential")
        if i == 376:
            require(default["standaloneCallable"] == dict(rule="text-sort", name="min", schema="public",
                    input=25, stateType=25, transition=459, combine=459, sortOperator=664, parallel="s"), i)
        if i == 759:
            require(default["standaloneCallable"] == dict(rule="date-difference", name="<->", schema="public",
                    operands=[1082, 1082], procedure=1140, result=23, selfCommutator=True), i)
        for form in pair:
            check_tiers(args.binary, form, None, default)
            check_tiers(args.binary, form, path, row)
        records.append(dict(index=i, sqlSha256=sha(pair[0]), canonicalSha256=sha(pair[1]),
                            astSha256=fingerprint(docs[j]["ast"]), prior=prior[-1]["status"],
                            compact=row["status"], fresh=default["status"],
                            rule=(row.get("standaloneDDL") or row.get("standaloneCallable") or {}).get("rule"),
                            sqlstate=row.get("diagnostic", {}).get("code", "").removeprefix("postgresql.") or None))
    require(fingerprint(prior) == PRIOR_COMPACT and fingerprint(unchanged) == PRIOR_DECIDED,
            ("prior evidence drift", fingerprint(prior), fingerprint(unchanged)))
    rich = {"tables": [{"name": "u", "columns": [{"name": "v", "type": "int"}]}]}
    for doc in typed(args.binary, path, source, rich):
        require(not doc["static"].keys() & {"standaloneDDL", "standaloneCallable", "outputRoleRegistration"},
                "rich input unexpectedly used standalone contract")
    with local_cluster(args.local_bin) as db:
        native(db, dict(zip(INDICES, pairs, strict=True)))
    return records


def main():
    from check_initial_extension_opclass_cli import arguments
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = replay(args, Path(tmp) / "schema.json")
    resolved = Counter(r["compact"] for r in records if r["prior"] == "unsupported")
    require(resolved == {"valid": 11, "invalid": 50}, resolved)
    summary = dict(inputs=len(records), resolvedCompact=dict(resolved), resolvedFresh=len(NEW_FRESH),
                   nativePairs=6, serverVersion=160015, binarySha256=digest(args.binary),
                   postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(dict(summary, records=records), sort_keys=True, indent=2) + "\n")
    print("PASS", summary)


if __name__ == "__main__":
    main()
