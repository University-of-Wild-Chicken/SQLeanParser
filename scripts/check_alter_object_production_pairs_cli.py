#!/usr/bin/env python3
"""ALTER object addresses and dependency edges in temporary PostgreSQL 16 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_alter_object_cli import CATALOG
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_production_pairs_cli import probes

IDS = [28, *range(169, 174), 178, *range(182, 186), *range(191, 199),
       4296, 4297, 4299, 4300, 4301, 4303, 4304, 4305, 4307, 4309, 4311, 4313,
       4317, 4318, 4322, 4323, 4325, 4326, 4328, 4329, 4341, 4342]
PIN = "cae44e172e0ceb96ae0a1a3b200f5d0a43bab77eae421594a91b896c35a2811f"
SNAPSHOT = (CATALOG.replace("('a','b','c')", "('public','witness_1')")
            .replace("('r','i','S','v','m')", "('r','i','S','v','m','f')")
            .replace("WHEN 'S' THEN 'sequence'", "WHEN 'f' THEN 'foreignTable' WHEN 'S' THEN 'sequence'")
            .replace("p.proowner,NULL,ARRAY[]::text[] FROM pg_proc p", "p.proowner,NULL,"
                     "ARRAY(SELECT format_type(t,NULL) FROM unnest(p.proargtypes) t) FROM pg_proc p"))
NAMES = 'public."authorization"', "public.witness_1"
FUNCTIONS = ";".join(f"CREATE FUNCTION {t}() RETURNS int RETURN 1" for t in NAMES)
FUNCTIONS_INT = ";".join(f"CREATE FUNCTION {t}(int) RETURNS int RETURN $1" for t in NAMES)
PROCEDURES = ";".join(f"CREATE PROCEDURE {t}() LANGUAGE sql AS 'SELECT 1'" for t in NAMES)
TABLE = """CREATE TABLE public.witness_1(id serial PRIMARY KEY, other int CHECK(other>0));
CREATE FUNCTION public.handle() RETURNS trigger LANGUAGE plpgsql AS 'BEGIN RETURN NEW; END';
CREATE TRIGGER witness_1 BEFORE INSERT ON public.witness_1 FOR EACH ROW EXECUTE FUNCTION public.handle()"""
SCENARIOS = {
    "absent": "",
    "table": TABLE + ";" + FUNCTIONS,
    "procedure": "CREATE SEQUENCE public.witness_1;" + PROCEDURES,
    "overloads": "CREATE VIEW public.witness_1 AS SELECT 1 AS k;" + FUNCTIONS + ";" + FUNCTIONS_INT,
    "mixed": "CREATE TABLE public.other(k int); CREATE INDEX witness_1 ON public.other(k);" +
             PROCEDURES + ";" + FUNCTIONS_INT,
    "materialized": "CREATE MATERIALIZED VIEW public.witness_1 AS SELECT 1 AS k",
    "foreign": """CREATE FOREIGN DATA WRAPPER no_io; CREATE SERVER fixture FOREIGN DATA WRAPPER no_io;
                  CREATE FOREIGN TABLE public.witness_1(k int) SERVER fixture""",
    "collision": """CREATE TABLE public.witness_1(k int); CREATE TABLE witness_1.witness_1(k int);
                    CREATE FUNCTION witness_1."authorization"() RETURNS int RETURN 2;""" + FUNCTIONS,
}
EDGE_CHECKS = {"table", "procedure", "mixed", "materialized"}
OUTCOMES = {
    "absent": "fbb3b56ff0e33c5ac7548ecdcfbfc6d5032d9b33aee1d57080c5aab1e5b02dbd",
    "table": "a23b80849f4a45efec4c45f632efe768eb1367cf54ca629da87b4541bfd4a73a",
    "procedure": "16320889f60fe90f879ac08ff43e97ab6ac457ef928d0f7761819e87f49aef35",
    "overloads": "43248cd8267d375f354368998b3ce3ed1378c9f267fcdc36b022c038fda4b8bb",
    "mixed": "d824c6b8e033da791e244447263fd8ffd09898313ac3893c269ddd65e7e8ddf7",
    "materialized": "cabc4d622ae3414586a96341d9623afbeb5efa76ad1ad226d0c5b94203452628",
    "foreign": "b01c8264901471e91e6d0bcff50d7f3b1406cd24d1154a4d66715884957525f7",
    "collision": "abed5ed502b1c91f923a0a65d18dabfbcd8f9fa177906b1bb0ba055f3342b760"
}


def sorted_state(state):
    state = deepcopy(state)
    state["objects"].sort(key=lambda o: (o["kind"], o["oid"]))
    state["dependencies"].sort(key=lambda d: (d["catalog"], d["oid"], d["extensionName"]))
    return state


def inventory(db):
    data, = db.execute(SNAPSHOT).fetchone()
    data["objects"] = data["objects"] or []
    env, = db.execute("""SELECT json_build_object('database',current_database(),'actor',current_user,
      'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),'ownedRoles',ARRAY[current_user],
      'schemas',ARRAY(SELECT nspname FROM pg_namespace WHERE nspname NOT LIKE 'pg_toast%'
        AND nspname NOT LIKE 'pg_temp%' ORDER BY nspname),
      'usable',current_schemas(true),'writable',current_schemas(true),'searchPath',current_schemas(true),
      'extensions',ARRAY(SELECT extname FROM pg_extension ORDER BY extname))""").fetchone()
    assert env["superuser"] and "plpgsql" in env["extensions"] and "witness_1" not in env["extensions"]
    return sorted_state(dict(env, **data))


def observe(db, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", inventory(db)


def compact(i, item):
    doc = item["static"]
    cmd = item["ast"]["alterObject"]["command"]
    contract = doc["staticContract"]
    assert contract["kind"] == "alter-object-prerequisites" and contract["conditions"]
    (op, attrs), = cmd["action"].items()
    assert contract["operation"] == op and all(contract[k] == v for k, v in attrs.items())
    (target, identity), = cmd["target"].items()
    assert contract["targetKind"] == identity.get("kind", target)
    assert contract["skipIfAbsent"] == identity.get("ifExists", False)
    if target == "routine":
        assert contract["inputTypes"] == identity["identity"]["arguments"]
    if target == "trigger":
        assert contract["relation"] == identity["relation"]["name"]
    name = identity.get("target", identity.get("identity", identity))["name"]
    assert contract["name"] == name
    assert "outputAlterObjectState" not in doc
    if target == "routine":
        from check_move_transitions_cli import generated
        doc = generated(i, doc)
        assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "alter_object.state"
        assert "alterObjectState" in contract["obligations"]
    else:
        assert contract["resolution"] == "closed-relations" and contract["obligations"] == []
        assert contract["missingRelation"] == ["witness_1"]
        if identity.get("ifExists", False):
            assert doc["status"] == "valid" and doc["skipped"] and doc["catalogUnchanged"]
        else:
            assert doc["status"] == "invalid" and doc["refutation"] == "closed-alter-relation"
            assert doc["diagnostic"]["code"] == "alter_object.missing_relation"


def compare(i, doc, observed):
    code, after = observed
    assert "staticContract" not in doc
    if code == "00000":
        assert doc["status"] == "valid" and sorted_state(doc["outputAlterObjectState"]) == after, (i, doc, after)
    else:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "outputAlterObjectState" not in doc


def installed(sql):
    # Only the final extension identifier changes in the positive fixture.
    head, marker, name = sql.partition(" DEPENDS ON EXTENSION ")
    assert marker and name in ("witness_1", '"witness_1";')
    return head + marker + ("plpgsql" if not name.endswith(";") else '"plpgsql";')


def projected(state):
    # This supplied catalog tests the original spelling under an equivalent
    # extension identity. The actual PostgreSQL installation stays unchanged.
    if state is None:
        return None
    result = deepcopy(state)
    result["extensions"] = ["witness_1" if n == "plpgsql" else n for n in result["extensions"]]
    for d in result["dependencies"]:
        if d["extensionName"] == "plpgsql":
            d["extensionName"] = "witness_1"
    return sorted_state(result)


def compare_edges(db, path, pairs):
    rows = [p for p in pairs if " DEPENDS ON EXTENSION " in p[1]]
    assert len(rows) == 18
    for prior in (False, True):
        with db.transaction(force_rollback=True):
            if prior:
                for _, sql, _ in rows:
                    if " NO DEPENDS" not in sql and observe(db, installed(sql))[0] == "00000":
                        db.execute(installed(sql))
            before = inventory(db)
            actual = []
            for _, s, c in rows:
                result = observe(db, installed(s))
                assert result == observe(db, installed(c))
                actual.append(result)
            for project in (False, True):
                state = projected(before) if project else before
                change = (lambda q: q) if project else installed
                a = typed(EXE, path, [change(s) for _, s, _ in rows], dict(tables=[], alterObjectState=state))
                b = typed(EXE, path, [change(c) for _, _, c in rows], dict(tables=[], alterObjectState=state))
                for (i, _, _), doc, rendered, (code, after) in zip(rows, a, b, actual, strict=True):
                    assert doc["static"] == rendered["static"]
                    compare(i, doc["static"], (code, projected(after) if project else after))
            assert inventory(db) == before
            yield {i for (i, _, _), (code, _) in zip(rows, actual, strict=True) if code == "00000"}


def run(path, db):
    catalog = probes() + probes(True)
    assert len(IDS) == 41 and all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    a = typed(EXE, path, sql, {"tables": []})
    canonical = [x["canonical"] for x in a]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    if digest(pairs) != PIN:
        raise AssertionError("Unreviewed ALTER object statements")
    b = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, _), left, right in zip(pairs, a, b, strict=True):
        assert left["ast"] == right["ast"] and left["static"] == right["static"]
        compact(i, left)
        checked_report(EXE, path, s, left["static"])
    fresh = typed(EXE, path, sql + canonical, None)
    successes = set()
    for mode, setup in SCENARIOS.items():
        with db.transaction(force_rollback=True):
            if setup:
                db.execute("CREATE SCHEMA witness_1")
                db.execute(setup)
            before = inventory(db)
            if mode == "table":
                damaged = deepcopy(before)
                damaged["objects"].append(damaged["objects"][0])
                item, = typed(EXE, path, [sql[0]], dict(tables=[], alterObjectState=damaged))
                assert item["static"]["status"] == "invalid" and "staticContract" not in item["static"]
            state = dict(tables=[], alterObjectState=before)
            left = typed(EXE, path, sql, state)
            right = typed(EXE, path, canonical, state)
            results = []
            for n, ((i, s, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
                actual = observe(db, s)
                assert actual == observe(db, c) and a["static"] == b["static"], (mode, i)
                compare(i, a["static"], actual)
                if mode == "absent":
                    for doc in (fresh[n]["static"], fresh[n+len(IDS)]["static"]):
                        assert doc["status"] == a["static"]["status"] and "staticContract" not in doc, (i, doc)
                        if actual[0] != "00000":
                            assert doc["diagnostic"]["code"] == "postgresql." + actual[0]
                if i in {28, 171, 178, 184, 191, 193, 195, 197, 4296, 4300, 4325}:
                    checked_report(EXE, path, c, a["static"])
                results.append((i, actual[0]))
                if actual[0] == "00000":
                    successes.add(i)
            assert digest(results) == OUTCOMES[mode] and inventory(db) == before
            if mode in EDGE_CHECKS:
                for positive in compare_edges(db, path, pairs):
                    successes.update(positive)
            print("Alter object", mode, dict(Counter(code for _, code in results)))
    assert successes == set(IDS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()
