#!/usr/bin/env python3
"""Recheck raw acceptance, typed trees and first validation outcomes on previously untyped inputs."""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path

from check_assurance_cli import EXE, ROOT
from check_initial_routine_options_cli import typed
from check_postgresql_cli import connection
from plpgsql_dynamic_context import command_caller
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import native

# Literal controls are read as data. The pair digest also guards rendered SQL.
CASES = (
    ("check_cte_contract_cli.py", "0c7ed8e680bfce21f9b5745bc8052a162cb0e9e3702cfe2e01ddbf6ecaf99f85", "routine"),
    ("check_dialect_cli.py", "66ee4c72c852424ddcbd5a327808063b84fa4a6d8e6f9f80a74facdef982e705", "query"),
    ("check_dialect_cli.py", "a42ba58174cdc9f27cb41e059de06c75d787843952e90fa5c45deec5057c8abd", "query"),
    ("check_dialect_cli.py", "47e5b2b50486dbd44f065d7b4c7daa130fc7a1232ff9279e723d8706d60cdda8", "query"),
    ("check_dialect_cli.py", "9d858a3a9410e45e262b833ef646e47353d27fb211f8b0037103124bf1c04db8", "query"),
    ("check_dialect_cli.py", "76a73b08028dc27847ff25d9af4902f97b6fc51c7a673bb9568152dffe97f4e8", "query"),
    ("check_dialect_cli.py", "98f9eeff03ceb810c8f84e02ff50b28fe96a16ddd46e293dca1a719e4e37d9a7", "query"),
    ("check_json_existence_cli.py", "8c8a5a40d9fc9ea21a8055545091d7800e051920811f2b07f90b87cd0784b4df", "query"),
    ("check_mutation_targets_cli.py", "29275d179105975dba44e21c7b1bb87f7d877473336c698df94ff5eb7cc58860", "routine"),
    ("check_ordering_constants_cli.py", "d50cb6ba590308ecb843f32044ccabc181b1cf38fe6acdeb86d85787aedf79bc", "routine"),
    ("check_pg_expression_forms_cli.py", "88d13b7c40c75651a102cf1dce84926a496d74d9788ffed43182f50db6bf506a", "routine"),
    ("check_pg_is_predicates_cli.py", "167471a4c55907bd2795d24abc3dad9322fc02706c3397c2a2bbf76556904e48", "routine"),
    ("check_pg_xml_constructors_cli.py", "9b609bb81eebb829b2c3d27759cea3e005ddeada8416dd7f3d403322e25b8bd2", "routine"),
    ("check_pg_xmltable_cli.py", "62384460768984929de54f0620d2db4e27bb16b1dc545dab03c2cda055046368", "routine"),
    ("check_plpgsql_labels_cli.py", "6ab987b8e6d5c09195b3eb3b5ac68077f4921253a742488b4081313ee459dc79", "doOptions"),
    ("check_plpgsql_source_bodies.py", "01991d00ecffe5d114c04338c72ac4a3ec6aad27bf808915e00c056b22a13f77", "doOptions"),
    ("check_recursive_boundaries.py", "9dfadfc7ff6c5a956a29be6450221d4ec24ebd43bf5348e7927806e930772c9d", "routine"),
    ("check_routine_cli.py", "01cc47fa830aed8734ea1d1c844835113e3147878d0fb2467e8c4d58f4494c5a", "routineDeclaration"),
    ("check_select_into_cli.py", "4c50d1abb38f31eed78c6f328b90ca4ef5482aff03615580e49766a9894a1e87", "misplacedInto"),
    ("check_select_into_cli.py", "b81378ed3fb26a59b6f0c493a7e6e4efcd66cd50ae3a4f702595dbe0668fa3b2", "misplacedInto"),
    ("check_set_operation_structure.py", "261e677c1f4ffeee438b5ad44e075dfebb7621291475290de722ab6577c21114", "routine"),
    ("check_set_operations_cli.py", "352eeb5cbd5c8ad7e2214be1d2f57d4e00d54ebd968322e64fafaa0a89a193e1", "routine"),
    ("check_set_order_sequences.py", "9300ce66aece8d7d40561753f6e6bf99aaa8f40645257f68baf1b1b6808fee4d", "routine"),
    ("check_subqueries_cli.py", "6b253dcb81a96c7fc832623f9da5092befe8868d8de359ebd0cfee3d6cf17065", "routine"),
    ("check_subqueries_cli.py", "8a960ad7330e8d24b63ddd777d93c0903c4f1a2de84b7b2e29edb831c496f0f9", "routine"),
    ("check_values_queries_cli.py", "ef30ea3ed6e3be8ba07ee681dee8e393b94c68ab84c69adbfb8582827d809ac8", "routine"),
    ("check_window_frames_cli.py", "7e0f5cf1da53c5fc5a5e028a5043861688c68a8b840274d0268dace7b27bbba7", "routine"),
)
PAIRS = "669b54c12ccaa4dfb1a2d56e4af7057361b8aca2366b70c2569f70cc545915f8"


def sources():
    for filename, digest, kind in CASES:
        tree = ast.parse((ROOT / "scripts" / filename).read_text())
        texts = {node.value.strip() for node in ast.walk(tree)
                 if isinstance(node, ast.Constant) and isinstance(node.value, str)}
        sql, = [s for s in texts if sha256(s.encode()).hexdigest() == digest]
        yield sql, kind


def observe(args, pairs):
    require(len(pairs) == 27 and sha256(json.dumps(pairs, separators=(",", ":")).encode()).hexdigest() == PAIRS,
            "unreviewed source or canonical SQL")
    with connection(args) as pg:
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        require(native(pg, "SELECT string_agg(oprkind::text, ',' ORDER BY oid) FROM pg_operator WHERE oprname='?'") == "b",
                "unexpected stock question mark operators")
        for (source, printed), (_, _, kind) in zip(pairs, CASES, strict=True):
            for sql in (source, printed):
                if kind == "routine":
                    # Compile only. The DECLARE and nested utility operands are checked.
                    # The dynamic argument is unknown here and the routine is never called.
                    value = native(pg, "BEGIN; SET LOCAL check_function_bodies = on; " + sql.rstrip(";") +
                                   "; SELECT count(*) FROM pg_proc WHERE pronamespace=pg_my_temp_schema(); ROLLBACK;")
                    require(value == "1", (sql, value))
                else:
                    native(pg, sql, "42883" if kind == "query" else "42601")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = []
    for sql, kind in sources():
        item = typed(args.binary, sql)
        canonical = item["canonical"]
        again = typed(args.binary, canonical)
        require(kind in item["ast"] and item["ast"] == again["ast"] and canonical == again["canonical"],
                ("typed round-trip", sql, item, again))
        for statement in (item, again):
            outcome = statement["static"]
            if kind == "routine":
                require(outcome["status"] == "valid" and outcome["stage"] == "plpgsql-creation" and
                        outcome["evidence"] == "declarative-derivation" and
                        command_caller(outcome["bodyAssurance"])["status"] == "unsupported", ("registration", sql, outcome))
            else:
                code = "postgresql.42883" if kind == "query" else "postgresql.42601"
                require(outcome["status"] == "invalid" and outcome["diagnostic"]["code"] == code,
                        ("first error", sql, outcome))
        pairs.append((sql, canonical))
    observe(args, pairs)
    print("Checked 27 source and canonical pairs, 15 compiled helpers and 12 native rejections.")


if __name__ == "__main__":
    main()
