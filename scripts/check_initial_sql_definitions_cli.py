#!/usr/bin/env python3
"""Check SQL definitions independently on a fresh 16.15 catalog and with a supplied schema."""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

# Use the public script parser to isolate declarations from multi-command
# fixtures. Compare both spellings before submitting any CREATE to PostgreSQL.
SOURCES = (
    ("check_relation_alterations_cli.py", "public.sqlean_opts", "pg_scalar_operands",
     [1009], 3802, {"rangeColumns": ["option_name", "option_value"]}),
    ("check_role_declarations_cli.py", "public.sqlean_password_free", "routine_property",
     [26], 16, {"relation": "pg_authid", "field": "rolpassword"}),
    ("check_routine_drop_catalog_cli.py", "second_node", "function_signature",
     [23], 23, {"unresolved": "first_node"}),
    ("check_routine_drop_catalog_cli.py", "last_node", "function_signature",
     [23], 23, {"unresolved": "second_node"}),
    ("check_routine_drop_catalog_cli.py", "pair_node", "function_signature",
     [23], 23, {"unresolved": "free_node"}),
    ("check_routine_drop_catalog_cli.py", "shadowed", "routine_signature",
     [25], 23, {"inputNamespace": "pg_catalog"}),
    ("check_sql_from_arguments_cli.py", "rum_page_items_info", "routine_signature",
     [25, 23, 23], 2249, {"recordArity": 1}),
    ("check_table_functions_cli.py", "rf_record", "routine_signature",
     [23], 2249, {"recordArity": 2}),
)
PAIR_SHA = "d95c186356df4f8fdea3e366f84a7ffd8b4168cce3ff0dab099d81d1c3b0b29c"
STOCK_CONDITIONS_SHA = "f078b4a78cfdca19e4f3566a94bb13077bc3842007e7b91d03c084a5fa071e1a"


def pairs(binary):
    results = []
    for file, name, *_ in SOURCES:
        tree = ast.parse((ROOT / "scripts" / file).read_text())
        marker = "CREATE FUNCTION " + name + ("(pg_catalog.text)" if name == "shadowed" else "(")
        scripts = {node.value.strip() for node in ast.walk(tree)
                   if isinstance(node, ast.Constant) and isinstance(node.value, str) and marker in node.value}
        script, = scripts
        doc = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=script, text=True, timeout=60))
        item, = [s for s in doc["statements"] if s["source"].strip().startswith(marker)]
        source, canonical = item["source"], item["canonical"]
        printed = typed(binary, canonical)
        require(item["ast"] == printed["ast"] and canonical == printed["canonical"], name)
        results.append((source, canonical))
    require(fingerprint(results) == PAIR_SHA, ("unreviewed SQL declarations", fingerprint(results)))
    return results


def check(binary, empty, supplied, texts):
    for (_, name, previous, args, result, fields), pair in zip(SOURCES, texts, strict=True):
        for text in pair:
            initial = typed(binary, text)["static"]
            for tier, good, bad in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
                record = assurance(binary, text, tier)
                if tier == "contract":
                    require(record == initial, (name, record))
                expected = dict(arguments=args, result=result, returnsSet=fields.get("recordArity") == 1, **fields)
                require(record.get("sqlDefinition") == expected and record.get("stage") == "sql-body" and
                        record["externalConditions"], (name, record))
                answer = assurance(binary, text, tier, empty)
                if "unresolved" in fields:
                    require(record["status"] == bad and record["diagnostic"]["code"] == "postgresql.42883",
                            (name, record))
                    lookup = answer["bodyLookup"]
                    require(answer["status"] == bad and answer["diagnostic"]["code"] == "postgresql.42883"
                            and answer["stage"] == lookup["stage"] == "sql-creation"
                            and lookup["priorDiagnostic"]["code"] == previous
                            and lookup["registration"] is None and answer["externalConditions"]
                            and "sqlDefinition" not in answer, (name, answer))
                else:
                    require(record["status"] == good, (name, record))
                    # A supplied relation keeps the original prerequisite open.
                    # An empty table list permits the exact stock result only
                    # under the additional routine analysis assumptions.
                    abstract = assurance(binary, text, tier, supplied)
                    require(abstract["status"] == "unsupported" and abstract["diagnostic"]["code"] == previous
                            and "sqlDefinition" not in abstract and "snapshotObligation" not in abstract,
                            (name, abstract))
                    conditions = record["externalConditions"]
                    extra = answer["externalConditions"][len(conditions):]
                    require(fingerprint(extra) == STOCK_CONDITIONS_SHA and
                            answer == dict(record, snapshotObligation=abstract["diagnostic"],
                                           externalConditions=conditions + extra), (name, answer))


def boundaries(binary, texts):
    for index, before, after in [
        (0, "option_name,option_value", "no_field, option_value"),
        (0, "pg_options_to_table", "other_to_table"),
        (1, "pg_catalog", "public"),
        (1, "rolpassword", "no_field"),
        (2, "first_node", "second_node"),
        (2, "first_node", "pg_catalog.first_node"),
        (2, "$1", "$2"),
        (5, "pg_catalog.text", "public.text"),
        (6, "WHERE false", "WHERE bad_value"),
        (7, "$1", "$2"),
    ]:
        q = texts[index][0]
        require(before in q, (index, before))
        for mode in ("contract", "checked"):
            answer = assurance(binary, q.replace(before, after), mode)
            require("sqlDefinition" not in answer, (index, before, after, answer))


def observe(conn, texts):
    import psycopg
    require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
    require(fingerprint(texts) == PAIR_SHA, "unreviewed native SQL")
    require(conn.execute("SHOW check_function_bodies").fetchone() == ("on",), "SQL validator is off")
    for (_, name, _, args, result, fields), pair in zip(SOURCES, texts, strict=True):
        for text in pair:
            # No function is invoked. For a missing target a separate
            # transaction adds just the dependency before checking CREATE.
            for supplied in ([False, True] if "unresolved" in fields else [False]):
                state = "00000"
                try:
                    with conn.transaction(force_rollback=True):
                        if supplied:
                            target = fields["unresolved"]
                            conn.execute(f"CREATE FUNCTION {target}(integer) RETURNS integer RETURN $1")
                        conn.execute(text)
                        row, = conn.execute("""SELECT proargtypes::text, prorettype, proretset, prolang
                            FROM pg_proc WHERE pronamespace = 'public'::regnamespace AND proname = %s""",
                                            (name.split(".")[-1],)).fetchall()
                        require(row == (" ".join(map(str, args)), result, fields.get("recordArity") == 1, 14),
                                (name, row))
                except psycopg.Error as exc:
                    state = exc.sqlstate
                expected = "42883" if "unresolved" in fields and not supplied else "00000"
                require(state == expected, (name, supplied, state, expected))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    texts = pairs(args.binary)
    with TemporaryDirectory() as temp:
        empty = Path(temp) / "schema.json"
        empty.write_text('{"tables":[]}')
        supplied = Path(temp) / "application.json"
        supplied.write_text('{"tables":[{"name":"witness_1","columns":[{"name":"i","type":"int"}]}]}')
        check(args.binary, empty, supplied, texts)
    boundaries(args.binary, texts)
    with connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user="sqlean_test", dbname="postgres", autocommit=True) as conn:
        observe(conn, texts)
    print("Checked eight paired SQL definitions, three dependency restorations and ten boundary controls.")


if __name__ == "__main__":
    main()
