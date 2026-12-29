#!/usr/bin/env python3
"""Check exact PostgreSQL operator signatures before selectivity settings."""
from pathlib import Path
import re

from check_initial_extension_opclass_cli import arguments, extension_scripts, report, run_cases
from check_postgresql_grammar_cli import require

PAIRS = "c1f71f51b7c3cb95ab9ce8fe1080f9b98075253937077be0346b8e663c92e05b"
TARGETS = {("intarray--1.0--1.1.sql", n) for n in range(10, 15)} | {("pg_trgm--1.4--1.5.sql", 3)}
CONTROLS = [
    ("ALTER OPERATOR @> (int[], int[]) SET (RESTRICT = NONE)", "42883", True),
    ("ALTER OPERATOR pg_catalog.&& (integer[], pg_catalog._int4) SET (RESTRICT = eqsel)", "42883", True),
    # Already rejected in the existing stock profile.
    ("ALTER OPERATOR %% (text,text) SET (JOIN = missing_estimator)", "42883", False),
    ("ALTER OPERATOR public.= (text,text) SET (RESTRICT = eqsel)", "42883", False),
    ("ALTER OPERATOR = (text,text) SET (RESTRICT = eqsel)", "00000", False),
    ("ALTER OPERATOR && (anyarray,anyarray) SET (RESTRICT = eqsel)", "00000", False),
    ("ALTER OPERATOR = (int,int) SET (RESTRICT = eqsel)", "00000", False),
    ("ALTER OPERATOR && (missing_type,missing_type) SET (RESTRICT = eqsel)", "42704", False),
]


def inventory(db):
    lean = (Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/ExtensionOperator.lean").read_text()
    names = re.findall(r'"([^"]+)"', lean.split("def textOps :")[1].split("\n\n")[0])
    rows = db.execute("""
        SELECT oprnamespace::regnamespace::text, oprleft::int, oprright::int, oprname
        FROM pg_operator WHERE oprleft = oprright AND oprleft IN (25,1007)
        ORDER BY oprname COLLATE "C" """).fetchall()
    require(rows == [("pg_catalog", 25, 25, name) for name in names], rows)
    require(db.execute("""
        SELECT oid::int, typname, typarray::int, typcategory='A', typlen, typbyval, typalign
        FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND oid IN (23,25,1007)
        ORDER BY oid""").fetchall() ==
            [(23, "int4", 1007, False, 4, True, "i"), (25, "text", 1009, False, -1, False, "i"),
             (1007, "_int4", 0, True, -1, False, "i")], "changed operator type inventory")


def verify(row, code, views):
    expected, changed = "42883", True
    if row["source"] == "control":
        _, expected, changed = CONTROLS[row["ordinal"] - 1]
    require(code == expected, (row, code))
    for result in views:
        facts = result.get("initialOperator")
        require((facts is not None) == changed, (row, result))
        if code == "00000":
            update = result["operatorEstimator"]
            require(result["status"] == "valid" and result["standaloneOperator"]["rule"] == "restriction"
                    and update["after"] == 101 and update["before"] == (3817 if "&&" in row["sql"] else 101)
                    and result.get("catalogUnchanged", False) == (update["before"] == 101), (row, result))
        if not changed:
            continue
        oid = 25 if row["source"].startswith("pg_trgm") else 1007
        require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + code
                and result["evidence"] == "none" and facts["operandOids"] == [oid, oid]
                and facts["stage"] == "operator-lookup" and
                facts["priorDiagnostic"]["code"] == "operator_object.catalog", (row, result))


def main():
    args = arguments()
    rows = [row for row in extension_scripts(args.local_bin)[1] if (row["source"], row["ordinal"]) in TARGETS]
    rows.extend(dict(source="control", ordinal=i, line=i, sql=sql) for i, (sql, *_) in enumerate(CONTROLS, 1))
    records = run_cases(args, rows, PAIRS, verify, inventory, ("operatorObjectState",), "initialOperator")
    report(args, __file__, records, len(TARGETS))


if __name__ == "__main__":
    main()
