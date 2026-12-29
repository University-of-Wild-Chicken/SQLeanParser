#!/usr/bin/env python3
"""Check competing stock and application signatures under every order of three schemas."""
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_compound_cli import verify as verify_compound
from fixed_scalar_overloads import KINDS, SQL_TYPES, VISIBLE


def definitions():
    # Input OIDs, independent of the order in which DDL was supplied.
    return [
        "CREATE FUNCTION alt.abs(integer) RETURNS text LANGUAGE SQL AS $$SELECT 'x'::text$$",
        "CREATE FUNCTION public.abs(integer) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$",
        "CREATE FUNCTION public.quote_ident(varchar) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$",
        "CREATE FUNCTION alt.quote_ident(text) RETURNS bigint LANGUAGE SQL AS $$SELECT 1::bigint$$",
        "CREATE FUNCTION alt.quote_ident(name) RETURNS integer LANGUAGE SQL AS $$SELECT 1$$",
        "CREATE FUNCTION public.gcd(integer, integer) RETURNS text LANGUAGE SQL AS $$SELECT 'x'::text$$",
        "CREATE FUNCTION alt.gcd(smallint, integer) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$",
        "CREATE FUNCTION alt.to_hex(smallint) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$",
        "CREATE PROCEDURE public.to_hex(smallint) LANGUAGE SQL AS $$SELECT 1$$",
    ]


def inputs():
    # Include a stock identity without an identical application signature,
    # plus a later exact application match despite earlier implicit matches.
    yield "abs", ["1"], [23]
    yield "abs", ["1::bigint"], [20]
    yield "quote_ident", ["'ab'::varchar(3)"], [1043]
    yield "quote_ident", ["NULL::text"], [25]
    yield "quote_ident", ["NULL::name"], [19]
    yield "gcd", ["1::smallint", "2"], [21, 23]
    yield "gcd", ["1", "2"], [23, 23]
    yield "to_hex", ["1::smallint"], [21]


def cases():
    for name, args, types in inputs():
        for marked in (False, True):
            actual = [*args[:-1], ("VARIADIC " if marked else "") + args[-1]]
            yield name, types, marked, f"SELECT {name}({', '.join(actual)}) AS v"


def winner(db, name, types, marked):
    [(ns, oid, kind, result, path)] = db.execute("""
        SELECT n.nspname, p.oid, p.prokind, p.prorettype, current_schemas(true)
        FROM pg_proc p JOIN pg_namespace n ON n.oid = p.pronamespace
        WHERE p.proname = %s AND p.proargtypes = %s::oidvector AND pg_function_is_visible(p.oid)
    """, (name, " ".join(map(str, types)))).fetchall()
    labels = {**SQL_TYPES, 19: "name"}
    return result, dict(name=name, inputs=[labels[t] for t in types], schema=ns,
                        stockOid=oid if ns == "pg_catalog" else None, kind=KINDS[kind],
                        result=labels[result], searchPath=path, variadicNotation=marked)


def paths(db, binary, path):
    items = list(cases())
    commands = definitions()
    sources, observations, reports = [], [], []
    winners, states = Counter(), Counter()
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA alt")
        for sql in commands:
            db.execute(sql)
        paths = [*permutations(("public", "alt", "pg_catalog")), ("alt", "public"), ("public", "alt")]
        for order in paths:
            db.execute("SET LOCAL search_path = " + ", ".join(order))
            registry = dict(searchPath=order, definitions=commands)
            schema = dict(tables=[], routineRegistry=registry)
            rows = typed(binary, path, [sql for *_, sql in items], schema)
            again = typed(binary, path, [r["canonical"] for r in rows], schema)
            reverse = dict(tables=[], routineRegistry=dict(registry, definitions=commands[::-1]))
            reversed_rows = typed(binary, path.with_name("reversed.json"), [sql for *_, sql in items], reverse)
            for (name, types, marked, sql), a, b, c in zip(items, rows, again, reversed_rows, strict=True):
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and
                        a["static"] == b["static"] == c["static"], (order, sql, a["static"], b["static"], c["static"]))
                result, selected = winner(db, name, types, marked)
                state = "42809" if selected["kind"] != "function" else "00000"
                winners[selected["schema"]] += 1
                states[state] += 1
                sources.append([order, sql, a["canonical"], a["ast"]])
                for text in (sql, b["canonical"]):
                    with db.transaction(force_rollback=True):
                        observed = describe(db, text)
                    require(observed == (state, [("v", result)] if state == "00000" else []),
                            (order, text, selected, observed))
                    observations.append((selected, observed))
                    contract = direct(binary, path, text, "contract")
                    checked = direct(binary, path, text, "checked")
                    require(a["static"] == contract and contract["externalConditions"] and
                            contract["profile"] == VISIBLE and contract["visibleRoutine"] == selected,
                            (order, text, selected, a["static"], contract))
                    if state == "00000":
                        typ = {16: "bool", 23: "int32"}.get(result, SQL_TYPES[result])
                        require(contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
                                and contract["outputColumns"] == [dict(name="v", type=typ, nullable=True)]
                                and contract["outputCollations"] == ["default" if result == 25 else None]
                                and checked == dict(contract, status="checked", evidence="checker-acceptance",
                                                    assurance="executable", typePrecision="family"), (text, contract, checked))
                    else:
                        require(contract["status"] == "invalid" and contract["evidence"] == "none"
                                and contract["diagnostic"]["code"] == "postgresql.42809"
                                and checked == dict(contract, status="rejected", assurance="executable"),
                                (text, contract, checked))
                    reports.append((contract, checked))
    require(len(sources) == 128 and len(observations) == 256 and states == {"00000": 120, "42809": 8}, states)
    require(winners == {"alt": 50, "pg_catalog": 44, "public": 34}, winners)
    require(fingerprint([commands, sources]) == "d6018c335411c6876b9fa7a8e124e1454368f78e9388a20a7755c8ccc24923c0"
            and fingerprint(observations) == "d11d1c2b954af2b5ec665e01170091011f50b2d03353f129f1efb7506356ba03"
            and fingerprint(reports) == "8e346838894f9484ff00d303c15f51eaebfc3d8da1a09b90d9969d51010e7503",
            "search path cases, PostgreSQL choices or static contracts changed")
    return dict(contexts=len(sources), searchPaths=len(paths), definitions=len(commands), winners=winners, states=states,
                typedChecks=3 * len(sources), assuranceChecks=2 * len(reports), nativeChecks=len(observations),
                inputsSha256=fingerprint([commands, sources]), nativeSha256=fingerprint(observations),
                reportsSha256=fingerprint(reports))


def boundaries(db, binary, path):
    # Keep all eight earlier boundaries and their original PostgreSQL states.
    # Five more now have a derivation for their string or compound expression.
    one = definitions()[1]
    controls = [
        ([one], "SELECT abs(NULL)", "00000"),
        ([one], "SELECT abs('1')", "00000"),
        ([one], "SELECT abs(1) + abs(2)", "42883"),
        ([one], "SELECT abs(1), abs(2)", "00000"),
        ([one], "SELECT abs(1) FROM (VALUES (1)) s(n)", "00000"),
        (["CREATE FUNCTION public.to_hex(x smallint, y integer DEFAULT 0) RETURNS boolean "
          "LANGUAGE SQL AS $$SELECT true$$"], "SELECT to_hex(1::smallint)", "00000"),
        (["CREATE FUNCTION public.to_hex(VARIADIC smallint[]) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$"],
         "SELECT to_hex(1::smallint)", "00000"),
        ([one, "CREATE FUNCTION public.length(boolean) RETURNS int LANGUAGE SQL AS $$SELECT 1$$"],
         "SELECT length(abs(1))", "00000"),
    ]
    require(fingerprint(controls) == "459ce7cb6edd4f26de39ceffa4e9c67998b2bf19aeb679b3804f7b26d7bc9ffe",
            "prior boundary cases changed")
    resolved = 0
    for declarations, sql, state in controls:
        schema = dict(tables=[], routineRegistry=dict(searchPath=["public", "pg_catalog"], definitions=declarations))
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path = public, pg_catalog")
            for ddl in declarations:
                db.execute(ddl)
            row, = typed(binary, path, [sql], schema)
            expected = None
            if sql in ("SELECT abs(NULL)", "SELECT abs('1')"):
                resolved += 1
                expected = dict(name="abs", schema="pg_catalog", kind="function", stockOid=1395,
                                result="double precision", inputs=["double precision"],
                                searchPath=["public", "pg_catalog"], variadicNotation=False)
            elif sql == "SELECT to_hex(1::smallint)":
                resolved += 1
                packed = "VARIADIC" in declarations[0]
                expected = dict(name="to_hex", schema="public", kind="function", stockOid=None, result="boolean",
                                inputs=["smallint[]"] if packed else ["smallint", "integer"],
                                searchPath=["public", "pg_catalog"], variadicNotation=False)
                if packed:
                    expected["variadic"] = dict(element="smallint", expanded=1)
                else:
                    expected["omittedDefaults"] = 1
            for text in (sql, row["canonical"]):
                with db.transaction(force_rollback=True):
                    observed = describe(db, text)
                require(observed[0] == state, (text, observed, state))
                if expected is not None:
                    contract = direct(binary, path, text, "contract")
                    checked = direct(binary, path, text, "checked")
                    name = expected["name"]
                    oid, label = (701, "double precision") if name == "abs" else (16, "bool")
                    require(observed == ("00000", [(name, oid)]) and row["static"] == contract
                            and contract["profile"] == VISIBLE and contract["visibleRoutine"] == expected
                            and contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
                            and contract["outputColumns"] == [dict(name=name, type=label, nullable=True)]
                            and contract["outputCollations"] == [None]
                            and checked == dict(contract, status="checked", evidence="checker-acceptance",
                                                assurance="executable", typePrecision="family"), (text, observed, contract))
                    continue
                first = dict(name="abs", schema="public", kind="function", stockOid=None, result="boolean",
                             inputs=["integer"], searchPath=["public", "pg_catalog"], variadicNotation=False)
                nested = dict(first, name="length", inputs=["boolean"], result="integer")
                bindings = [first, nested] if len(declarations) == 2 else [first] * sql.count("abs(")
                columns = [(name, {16: "bool", 23: "int32"}[oid], None) for name, oid in observed[1]]
                contract = direct(binary, path, text, "contract")
                checked = direct(binary, path, text, "checked")
                verify_compound("select", (state, bindings, columns), row, contract, checked)
            if expected is None:
                resolved += 1
    require(resolved == len(controls), resolved)
    return dict(controls=len(controls), resolved=resolved, deferred=len(controls)-resolved, nativeChecks=2 * len(controls), assuranceChecks=4 * len(controls),
                sourcesSha256=fingerprint(controls))


if __name__ == "__main__":
    args = arguments()
    start = digest(args.binary)
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        snapshot = Path(folder) / "schema.json"
        result = dict(binarySha256=start, postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                      driverSha256=digest(Path(__file__)), paths=paths(db, args.binary, snapshot),
                      boundaries=boundaries(db, args.binary, snapshot))
    require(start == digest(args.binary), "parser changed")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["paths"]["contexts"], "path contexts,", result["boundaries"]["controls"], "scope controls")
