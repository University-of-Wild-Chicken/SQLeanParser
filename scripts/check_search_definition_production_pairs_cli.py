#!/usr/bin/env python3
"""Compare text search creation grammar pairs against isolated PostgreSQL 16.15 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_collation_search_definitions_cli import PATH, decode, snapshot
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_production_pairs_cli import probes

IDS = [329, 331, 2676, 2677, 2678, 2679]
PIN = "fefec18bc2057df89aad6eba7894cefd3e303888c790a12cd037ced8c80885ce"
OUTCOMES = {
    "absent": "46dddfa53406ee40454f56e10ff587c907bd8d988bc5c29c6127d67fb1e908ac",
    "superuser": "16c3606e8ded743b607c30b25eee01b5456b3797aa59ab164ff9f8adb601dd9e",
    "denied": "7782db6df8f5e4d49c04097208fa83f46d4f0e840a0b15820d227ba429601893",
    "creator": "f57b303e492dfc8ff8223b7c9fd3dabbc92fc32b7b757755aa298684591e83bc"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed text search definitions")


def scenarios(db):
    db.execute("CREATE ROLE observer")
    for mode, setup in [
        ("absent", ""),
        ("superuser", "CREATE SCHEMA witness_1"),
        ("denied", "CREATE SCHEMA witness_1; SET LOCAL ROLE observer"),
        ("creator", """CREATE SCHEMA witness_1; GRANT CREATE ON SCHEMA public,witness_1 TO observer;
                       SET LOCAL ROLE observer"""),
    ]:
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            yield mode, db


def inventory(db):
    names, = db.execute("""
        SELECT json_build_object('database',current_database(),'actor',current_user,'superuser',rolsuper,
           'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY nspname),
           'usable',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY nspname),
           'writable',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE') ORDER BY nspname),
           'searchPath',current_schemas(true),'creationSchema',current_schema())
        FROM pg_roles WHERE rolname=current_user""").fetchone()
    assert not db.execute("""SELECT 1 FROM pg_ts_parser WHERE prsname='witness_1'
        UNION ALL SELECT 1 FROM pg_ts_template WHERE tmplname='witness_1'
        UNION ALL SELECT 1 FROM pg_ts_config WHERE cfgname='witness_1'
        UNION ALL SELECT 1 FROM pg_ts_dict WHERE dictname='witness_1'""").fetchall()
    return dict(tables=[], searchDefinitionState=dict(names=names, closedNames=["witness_1"], closedFunctions=[],
                functions=[], rows=[], stopLists=[], thesauri=[], fresh=[]))


def controls(mode, db, state):
    if mode != "absent":
        return
    partial = deepcopy(state)
    partial["searchDefinitionState"]["names"]["schemas"] = []
    yield "CREATE TEXT SEARCH TEMPLATE x (unsupported_key)", partial, "unsupported"
    yield "CREATE TEXT SEARCH TEMPLATE x (lexize=dsimple_lexize)", dict(tables=[]), "valid"
    yield "CREATE TEXT SEARCH DICTIONARY x (template=simple)", dict(tables=[]), "valid"
    # Compare successful definitions in all four catalogs. Use the OID
    # PostgreSQL actually assigned to each new object as the fresh input.
    for sql in [
        "CREATE TEXT SEARCH TEMPLATE x (init=dsimple_init,lexize=dsimple_lexize)",
        "CREATE TEXT SEARCH PARSER x (start=prsd_start,gettoken=prsd_nexttoken,end=prsd_end,lextypes=prsd_lextype)",
        "CREATE TEXT SEARCH DICTIONARY x (template=simple)",
        'CREATE TEXT SEARCH CONFIGURATION x (parser=pg_catalog."default")',
    ]:
        with db.transaction(force_rollback=True):
            db.execute("CREATE SCHEMA app; CREATE SCHEMA alter1; CREATE SCHEMA blocked;" + PATH)
            before = decode(db.execute(snapshot(False)).fetchone()[0], False)
            db.execute(sql)
            after = decode(db.execute(snapshot(False)).fetchone()[0], False)
            row, = [r for r in after["rows"] if r["name"] == "x" and r["schema"] == "app"]
            before["fresh"] = [row["oid"]]
            yield sql, dict(tables=[], searchDefinitionState=before), after


def observe(db, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        raise AssertionError(("Unexpected successful registration", sql))


def compact(i, item):
    doc = item["static"]
    spec = doc["staticContract"]
    assert spec["kind"] == "search-definition-prerequisites" and spec["conditions"]
    assert spec["command"] == item["ast"]["searchDefinition"]["command"]
    assert "searchDefinitionState" in spec["obligations"] and "outputSearchDefinitionState" not in doc
    assert doc["status"] == "invalid" and doc["refutation"] == "all-search-definition-catalogs"
    code = "create_text_search.template" if i == 2677 else "create_text_search.option"
    assert spec["obstruction"] == doc["diagnostic"]["code"] == code


def compare(i, doc, observed):
    code, _ = observed
    assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
    assert "outputSearchDefinitionState" not in doc and "staticContract" not in doc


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
    for mode, conn in scenarios(db):
        state = inventory(conn)
        for text, env, expected in controls(mode, conn, state):
            item, = typed(EXE, path, [text], env)
            if isinstance(expected, dict):
                doc = item["static"]
                assert doc["status"] == "valid" and "staticContract" not in doc
                assert doc["outputSearchDefinitionState"] == expected
                checked_report(EXE, path, text, doc)
            else:
                assert item["static"]["status"] == expected
                if expected == "valid":
                    assert item["static"]["searchBinding"]["row"]["name"] == "x"
                    assert item["static"]["externalConditions"]
                    checked_report(EXE, path, text, item["static"])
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
            checked_report(EXE, path, c, a["static"])
            results.append((i, actual[0]))
        assert inventory(conn) == state and digest(results) == OUTCOMES[mode], mode
        print("Text search creation", mode, dict(Counter(code for _, code in results)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()

