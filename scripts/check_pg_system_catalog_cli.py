#!/usr/bin/env python3
"""Compare full PG16 catalog rows and application queries using Parse and Describe only."""
import argparse
import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from application_system_catalog import pg_system_metadata
from check_assurance_cli import EXIT_CODES, PROFILES, ROOT, invoke
from check_pagination_cli import replay
from check_postgresql_cli import connection, run

PROFILE = "sqlean-pg16-system-catalog-v0.1"
LABEL = {
    "_aclitem": "aclitem[]",
    "_text": "text[]",
    "char": '"char"',
    "int8": "bigint",
    "int4": "int32",
    "int2": "smallint",
    "float4": "real",
    "timestamptz": "timestamp with time zone",
}
DISPLAY = {"int32": "integer", "bool": "boolean"}
SHADOW = {
    "schema": "app",
    "name": "pg_class",
    "exposeUnqualified": True,
    "columns": [{"name": "custom", "type": "bigint"}],
}
OTHER = {"schema": "app", "name": "ordinary", "columns": [{"name": "id", "type": "int"}]}


def read_cases():
    selected = {}
    for group in ("river", "temporal"):
        for line in (ROOT / f"fixtures/external_postgresql/{group}.jsonl").read_text().splitlines():
            entry = json.loads(line)
            if entry["symbol"] in (
                "indexExists",
                "indexReindexArtifacts",
                "indexesExist",
                "terminateDatabaseConnectionsQuery",
                "pGAdvisoryXactLock",
                "pGNotifyMany",
                "tableExists",
            ):
                assert entry["raw_sql"] == entry["sql"] and not entry["transformations"]
                selected[entry["symbol"]] = entry["sql"]
    assert len(selected) == 7
    return selected


def check_cli(path, sql, status="valid", cols=None, params="", profile=PROFILE, depth=1024):
    args = ["--assurance", "contract", "--schema", str(path), "--max-depth", str(depth)]
    if params:
        args += ["--param-types", params]
    result = invoke(args, stdin=sql)
    doc = json.loads(result.stdout)
    assert (result.returncode, doc["status"], doc["profile"]) == (EXIT_CODES[status], status, profile), (
        sql,
        doc,
    )
    if status == "valid":
        assert doc["evidence"] == "declarative-derivation" and doc["catalogUnchanged"] is True
        got = [
            (c["name"], c["type"], c["nullable"], coll)
            for c, coll in zip(doc["outputColumns"], doc["outputCollations"], strict=True)
        ]
        assert got == cols, (sql, got, cols)
    else:
        assert doc["evidence"] == "none" and "outputColumns" not in doc, doc


def describe(psql, sql, param_types, expected, sqlstate="00000", setup=""):
    # Native Parse infers parameter types from the exact source. \gdesc describes
    # EXECUTE's row shape without ever binding/executing the application SQL.
    body = (
        setup
        + "\n\\set ON_ERROR_STOP off\nPREPARE sys_read AS "
        + sql.rstrip().rstrip(";")
        + ";\n\\echo :SQLSTATE\n"
    )
    if sqlstate == "00000":
        body += (
            "SELECT array_to_string(parameter_types,',') FROM pg_catalog.pg_prepared_statements "
            "WHERE name='sys_read';\nEXECUTE sys_read"
        )
        if param_types:
            body += "(" + ",".join("NULL" for _ in param_types) + ")"
        body += "\n\\gdesc\n"
    lines = run(psql, input=body).stdout.splitlines()
    wanted = [sqlstate]
    if sqlstate == "00000":
        wanted += [",".join(param_types), *[n + "|" + DISPLAY.get(t, t) for n, t in expected]]
    assert lines == wanted, (sql, lines, wanted)


def exercise(path, psql):
    meta = pg_system_metadata(psql)
    assert meta["visible"] == ["pg_class", "pg_namespace", "pg_stat_activity"] and meta["builtinNamespace"]
    document = {"tables": [OTHER], "postgresSystemCatalog": meta}
    path.write_text(json.dumps(document))
    attrs = 0
    checks = 0
    for rel in meta["inventory"]["relations"]:
        cols = [
            (
                c["name"],
                LABEL.get(c["type"], c["type"]),
                c["nullable"],
                c["collation"].removeprefix("pg_catalog.") if c["collation"] else None,
            )
            for c in rel["columns"]
        ]
        attrs += len(cols)
        q = "SELECT * FROM pg_catalog." + rel["name"]
        for variant in (q, replay("postgres", q)["sql"]):
            check_cli(path, variant, cols=cols)
            describe(psql, variant, [], [(n, t) for n, t, _, _ in cols])
            checks += 1
    assert attrs == 59
    originals = read_cases()
    for symbol, params, cols, profile in [
        (
            "terminateDatabaseConnectionsQuery",
            ["name"],
            [("pg_terminate_backend", "bool", True, None)],
            PROFILE,
        ),
        ("indexExists", ["text", "text"], [("exists", "bool", False, None)], PROFILE),
        ("indexReindexArtifacts", ["text", "text"], [("index_name", "text", False, "C")], PROFILE),
        (
            "indexesExist",
            ["text", "text[]"],
            [("index_name", "text", True, "default"), ("exists", "bool", False, None)],
            "sqlean-pg16-cte-rows-v0.1",
        ),
    ]:
        source = originals[symbol]
        for variant in (source, replay("postgres", source)["sql"]):
            check_cli(path, variant, cols=cols, params=",".join(t + "?" for t in params), profile=profile)
            describe(psql, variant, params, [(n, t) for n, t, _, _ in cols])
            checks += 1
    effect_profile = "sqlean-pg16-backend-void-v0.1"
    for symbol, params, cols, profile in [
        ("tableExists", ["text"], [("case", "bool", False, None)], PROFILES["contract"]),
        ("pGAdvisoryXactLock", ["bigint"], [("pg_advisory_xact_lock", "void", True, None)], effect_profile),
        ("pGNotifyMany", ["text", "text", "text[]"], [("pg_notify", "void", True, None)], effect_profile),
    ]:
        source = originals[symbol]
        for variant in (source, replay("postgres", source)["sql"]):
            check_cli(path, variant, cols=cols, params=",".join(t + "?" for t in params), profile=profile)
            describe(psql, variant, params, [(n, t) for n, t, _, _ in cols])
            checks += 1
    for sql, params, cols, profile, status, sqlstate in [
        (
            "SELECT pg_catalog.to_regclass($1) AS relation",
            ["text"],
            [("relation", "regclass", True, None)],
            PROFILES["contract"],
            "valid",
            "00000",
        ),
        (
            "SELECT pg_catalog.pg_notify('topic','payload') AS effect",
            [],
            [("effect", "void", True, None)],
            effect_profile,
            "valid",
            "00000",
        ),
        (
            "SELECT pg_advisory_xact_lock(1,2)",
            [],
            [("pg_advisory_xact_lock", "void", True, None)],
            effect_profile,
            "unsupported",
            "00000",
        ),
        ("SELECT ARRAY[pg_notify('a','b')]", [], [], PROFILES["contract"], "unsupported", "42704"),
        (
            "SELECT pg_notify('a','b')=pg_notify('a','b')",
            [],
            [],
            PROFILES["contract"],
            "unsupported",
            "42883",
        ),
        (
            """SELECT pg_notify(CAST('a' AS text) COLLATE "C",CAST('b' AS text) COLLATE "POSIX")""",
            [],
            [],
            effect_profile,
            "invalid",
            "42P21",
        ),
    ]:
        check_cli(path, sql, status, cols, ",".join(params), profile)
        describe(psql, sql, params, [(n, t) for n, t, _, _ in cols], sqlstate)
        checks += 1
    declarations = run(
        psql,
        input="""SELECT p.oid,p.proargtypes,p.prorettype FROM pg_catalog.pg_proc p
      WHERE p.pronamespace='pg_catalog'::regnamespace AND p.oid IN (2026,2096,3036,3089,3495) ORDER BY p.oid;
      SELECT pg_get_expr(proargdefaults,0) FROM pg_catalog.pg_proc WHERE oid=2096;""",
    ).stdout.splitlines()
    assert declarations == [
        "2026||23",
        "2096|23 20|16",
        "3036|25 25|2278",
        "3089|20|2278",
        "3495|25|2205",
        "0",
    ]
    for sql, status, cols, sqlstate in [
        (
            "SELECT c.relkind, n.oid, c.relpartbound FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace",
            "valid",
            [
                ("relkind", '"char"', False, None),
                ("oid", "oid", False, None),
                ("relpartbound", "pg_node_tree", True, "C"),
            ],
            "00000",
        ),
        (
            "SELECT relkind = CAST('i' AS TEXT) AS k FROM pg_catalog.pg_class",
            "valid",
            [("k", "bool", False, None)],
            "00000",
        ),
        (
            "SELECT pg_terminate_backend(pid, CAST(0 AS BIGINT)) FROM pg_catalog.pg_stat_activity",
            "valid",
            [("pg_terminate_backend", "bool", True, None)],
            "00000",
        ),
        (
            "SELECT relfrozenxid = relfrozenxid AS eq FROM pg_catalog.pg_class",
            "unsupported",
            [("eq", "bool", False, None)],
            "00000",
        ),
        (
            "SELECT oid FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n ON true",
            "unsupported",
            [],
            "42702",
        ),
        ("SELECT pg_class.oid FROM pg_catalog.pg_class c", "unsupported", [], "42P01"),
        ("SELECT no_such_attribute FROM pg_catalog.pg_stat_activity", "unsupported", [], "42703"),
    ]:
        check_cli(path, sql, status, cols)
        describe(psql, sql, [], [(n, t) for n, t, _, _ in cols], sqlstate)
        checks += 1
    cte_shadow = (
        "WITH pg_class AS (SELECT 9 AS application_value), second_source AS "
        "(SELECT application_value FROM pg_class) SELECT application_value FROM second_source"
    )
    check_cli(
        path, cte_shadow, cols=[("application_value", "int32", False, None)], profile=PROFILES["contract"]
    )
    describe(psql, cte_shadow, [], [("application_value", "int32")])
    checks += 1
    probe = "SELECT relkind FROM pg_catalog.pg_class"
    check_cli(path, probe, "inconclusive", depth=0)
    old = [("relkind", '"char"', False, None)]
    for field, value in [
        ("name", "fake"),
        ("type", "text"),
        ("oid", 42),
        ("nullable", True),
        ("typmod", 1),
        ("collation", "pg_catalog.C"),
    ]:
        changed = copy.deepcopy(document)
        changed["postgresSystemCatalog"]["inventory"]["relations"][0]["columns"][0][field] = value
        path.write_text(json.dumps(changed))
        check_cli(path, probe, "unsupported")
    for remove in ("postgresSystemCatalog",):
        changed = document.copy()
        del changed[remove]
        path.write_text(json.dumps(changed))
        check_cli(path, probe, "unsupported")
    run(psql, input="CREATE SCHEMA app; CREATE TABLE app.pg_class(custom bigint NOT NULL);")
    setup = "SET search_path=app,pg_catalog;"
    shadow = pg_system_metadata(psql, setup)
    assert "pg_class" not in shadow["visible"]
    path.write_text(json.dumps({"tables": [SHADOW, OTHER], "postgresSystemCatalog": shadow}))
    check_cli(path, probe, cols=old)
    describe(psql, probe, [], [(old[0][0], old[0][1])], setup=setup)
    check_cli(
        path,
        "SELECT custom FROM pg_class",
        cols=[("custom", "bigint", False, None)],
        profile=PROFILES["contract"],
    )
    describe(psql, "SELECT custom FROM pg_class", [], [("custom", "bigint")], setup=setup)
    path.write_text(json.dumps({"tables": [SHADOW], "postgresSystemCatalog": meta}))
    check_cli(path, "SELECT custom FROM pg_class", "unsupported")
    # A conflicting exact or defaulted function can affect overload selection even
    # if its schema follows pg_catalog. Mark this environment outside the profile.
    run(psql, input="CREATE FUNCTION app.pg_backend_pid() RETURNS text LANGUAGE sql AS $$SELECT 'shadow'$$;")
    shadow = pg_system_metadata(psql, "SET search_path=pg_catalog,app;")
    assert shadow["builtinNamespace"] is False
    path.write_text(json.dumps({"tables": [], "postgresSystemCatalog": shadow}))
    check_cli(path, probe, "unsupported")
    return attrs, checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--local-bin")
    target.add_argument("--dsn")
    parser.add_argument("--psql")
    args = parser.parse_args()
    with connection(args) as conn, TemporaryDirectory() as temporary:
        psql = [*conn, "-XqAt", "-v", "ON_ERROR_STOP=1"]
        version = run(psql, input="SHOW server_version_num").stdout.strip()
        assert int(version) // 10000 == 16
        attrs, checks = exercise(Path(temporary) / "schema.json", psql)
    print(
        f"PASS: PostgreSQL {version}: {attrs} complete stock catalog attributes, {checks} native source/rendered "
        "descriptions and analysis controls, including seven unchanged River/Temporal queries"
    )
    print("PASS: metadata corruption, missing metadata, shadowed relations and competing functions checked")
    print(
        "Scope: application SQL received Parse and Describe only, including pg_terminate_backend, pg_notify and pg_advisory_xact_lock."
    )


if __name__ == "__main__":
    main()
