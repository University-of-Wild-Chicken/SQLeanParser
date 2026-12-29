#!/usr/bin/env python3
"""Compare Language routine grammar pairs against isolated PostgreSQL 16.15 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_production_pairs_cli import probes

IDS = [92, 3785, 3787, 3790, 3792, 3807, *range(3809, 3825), 4139]
PIN = "85783d82ddc87f5c66ff45cf1c82082cb81fa8b658109f0c8e78849f14e30d5d"
EXCLUDED = set(IDS) - {4139}
OUTCOMES = {
    "absent": "3e648531a3704cda48d3ca7f2471d146e3993c9f966221f4a5d1391eb60d0925",
    "inline": "126d6f51200f505602f715a8abed80e128184e6919820edd237a3f56aad79ebd",
    "no_inline": "5eb9114ebc123df2cff12b47f91e86d72af16142504d5556ed3c4ec1b02eab87",
    "observer": "638836487e16b79b0f273ddc9e8c814cc98c7ddeaed4a4599f2fa29beb06b987",
    "creator": "35a3d0929f005a2c5394f7140b13d753720a46c441effe086fcd9c575b346133"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed Language routine statements")


ALIASES = """CREATE TRUSTED LANGUAGE witness_1 HANDLER plpgsql_call_handler
        INLINE plpgsql_inline_handler VALIDATOR plpgsql_validator;
    CREATE TRUSTED LANGUAGE value_1 HANDLER plpgsql_call_handler
        INLINE plpgsql_inline_handler VALIDATOR plpgsql_validator"""
RESTRICT = """; CREATE ROLE reader; REVOKE USAGE ON LANGUAGE witness_1,plpgsql FROM public;"""
SCENARIOS = {
    "absent": "",
    "inline": ALIASES,
    "no_inline": "CREATE LANGUAGE witness_1 HANDLER plpgsql_call_handler",
    "observer": ALIASES + RESTRICT + " SET LOCAL ROLE reader",
    "creator": ALIASES + RESTRICT + " GRANT CREATE ON SCHEMA public TO reader; SET LOCAL ROLE reader",
}
GOOD_BLOCK = "DO 'BEGIN NULL; END' LANGUAGE witness_1"


def scenarios(db):
    for mode, setup in SCENARIOS.items():
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            if mode == "inline":
                db.execute(GOOD_BLOCK)
            yield mode, db


def inventory(db):
    state, = db.execute("""SELECT json_build_object('actor',current_user,'superuser',rolsuper,
        'creationSchema',current_schema(),'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY nspname),
        'createSchemas',ARRAY(SELECT nspname FROM pg_namespace
            WHERE has_schema_privilege(current_user,oid,'CREATE') ORDER BY nspname),
        'searchPath',current_schemas(true),'checkFunctionBodies',current_setting('check_function_bodies')::boolean,
        'plpgsqlValidator','pg_catalog.plpgsql_validator(oid)'::regprocedure::oid::bigint,
        'languages',(SELECT json_agg(json_build_object('name',lanname,'oid',oid::bigint,'trusted',lanpltrusted,
            'usage',has_language_privilege(current_user,oid,'USAGE'),'validator',lanvalidator::oid::bigint,
            'inlineHandler',laninline::oid::bigint) ORDER BY oid) FROM pg_language))
        FROM pg_roles WHERE rolname=current_user""").fetchone()
    state["closedLanguages"] = sorted({"witness_1", "value_1", *(l["name"] for l in state["languages"])})
    assert not db.execute("SELECT 1 FROM pg_proc WHERE proname='witness_1'").fetchall()
    state.update(types=[], existing=[], closedRoutines=["witness_1"], internalSymbols=[],
                 absentInternal=[], libraries=[], absentLibraries=[])
    return dict(tables=[], languageRoutineState=state)


def controls(mode, state):
    if mode == "inline":
        yield GOOD_BLOCK, state, "valid"
        text = "DO 'value_1' LANGUAGE witness_1"
        other = deepcopy(state)
        row, = [l for l in other["languageRoutineState"]["languages"] if l["name"] == "witness_1"]
        row["inlineHandler"] += 100000
        yield text, other, "unsupported"
        yield text, dict(tables=[], unrelated=[]), "unsupported"
        open_support = deepcopy(state)
        open_support["languageRoutineState"]["closedRoutines"] = []
        yield "CREATE FUNCTION witness_1() SUPPORT witness_1", open_support, "unsupported"


def observe(db, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", inventory(db)


def compact(i, item):
    doc = item["static"]
    contract = doc["staticContract"]
    assert contract["kind"] == "language-routine-prerequisites" and contract["conditions"]
    assert "languageRoutineState" in contract["obligations"] and "outputRoutine" not in doc
    if i in {92, 4139}:
        assert contract["operation"] == "do" and contract["options"] == item["ast"]["doOptions"]["options"]
        assert contract["effectiveLanguage"] == ("plpgsql" if i == 92 else "witness_1")
        assert "installed-inline-handler" in contract["obligations"]
    else:
        assert contract["operation"] == "register"
        assert contract["definition"] == item["ast"]["routineDeclaration"]["definition"]
        assert not contract["hasSource"] and not contract["inlineBody"]
    if i in EXCLUDED:
        assert doc["status"] == "invalid"
        assert doc["refutation"] == ("builtin-plpgsql-inline" if i == 92 else "all-language-registrations")
        code = "language_routine.block" if i == 92 else "language_routine.body"
        assert contract["obstruction"] == doc["diagnostic"]["code"] == code
    elif i == 4139:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42704"
        assert doc["externalConditions"] and doc["bodyLookup"]["rule"] == "language-lookup"
        assert contract["obstruction"] is None
    else:
        assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "language_routine.catalog"
        assert contract["obstruction"] is None


def compare(i, doc, observed):
    code, after = observed
    assert "staticContract" not in doc and "outputRoutine" not in doc
    assert code != "00000" and after is None and doc["status"] == "invalid", (i, code, doc)
    assert doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)


def run(path, db):
    catalog = probes() + probes(True)
    assert all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [r["canonical"] for r in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    authorize(pairs)
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, _), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a)
        checked_report(EXE, path, s, a["static"])
    fresh = typed(EXE, path, sql + canonical, None)
    successes = set()
    for mode, conn in scenarios(db):
        state = inventory(conn)
        for text, env, expected in controls(mode, state):
            item, = typed(EXE, path, [text], env)
            assert item["static"]["status"] == expected
        left = typed(EXE, path, sql, state)
        right = typed(EXE, path, canonical, state)
        results = []
        for n, ((i, s, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
            actual = observe(conn, s)
            assert actual == observe(conn, c) and a["static"] == b["static"], (mode, i)
            compare(i, a["static"], actual)
            if mode == "absent":
                for doc in (fresh[n]["static"], fresh[n+len(IDS)]["static"]):
                    assert doc["status"] == a["static"]["status"] and "staticContract" not in doc, (i, doc)
                    if actual[0] != "00000":
                        assert doc["diagnostic"]["code"] == "postgresql." + actual[0], (i, doc, actual)
            if i in {92, 3785, 3790, 3822, 3824, 4139}:
                checked_report(EXE, path, c, a["static"])
            if actual[0] == "00000":
                successes.add(i)
            results.append((i, actual[0]))
        assert inventory(conn) == state and digest(results) == OUTCOMES[mode], mode
        print("Language routine", mode, dict(Counter(code for _, code in results)))
    assert not successes, successes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()

