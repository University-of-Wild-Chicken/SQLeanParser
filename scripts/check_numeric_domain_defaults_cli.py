#!/usr/bin/env python3
"""Compare domain source types, unary signs and stored display scales on PostgreSQL 16.15."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import typed
from check_domain_transitions_cli import inspect, observe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from transition_replay import execute

VALUES = [
    "0", "0123", "-0", "+0", "-1", "+(-21)", "2147483647", "-2147483648",
    "2147483648", "-2147483649", "+2147483648", "9223372036854775807",
    "-9223372036854775808", "9223372036854775808", "-9223372036854775809",
    "+9223372036854775808", "0.00", "+0.0", "-0.00", "-1.23", "1.234",
    "1234.56", "0E2", "1.2300E-2", "'0'", "'+0'", "'001'", "'-1'", "'001.2300'",
    "'-1.23'", "'-0.00'", "'12345678'", "'.125'", "'1.'",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    inputs = [f"CREATE DOMAIN sample AS {base} DEFAULT {value}"
              for base in ("numeric", "numeric(4,2)", "numeric(8,2)") for value in VALUES]
    inputs.extend(["CREATE DOMAIN sample AS integer DEFAULT +1", "CREATE DOMAIN sample AS text DEFAULT +1"])
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as temp:
        path = Path(temp) / "schema.json"
        docs = typed(args.binary, path, inputs, dict(tables=[]))
        forms, rows = paired(args.binary, path, dict(tables=[], rawModeVariables=[]), inputs)
        pairs = list(zip(range(len(inputs)), inputs, forms, strict=True))
        for (i, q, form), doc, row in zip(pairs, docs, rows, strict=True):
            require(row == doc["static"] and row["status"] == "valid" and row["externalConditions"], (i, q, row))
            native = observe(db, doc["ast"], q)
            require(native["state"] == "00000" and native == observe(db, doc["ast"], form), (i, q, native))
            inspect(row, native)
        direct(args.binary, path, pairs, rows)
        with db.transaction(force_rollback=True):
            db.execute("CREATE DOMAIN sample AS numeric(4,2) DEFAULT 1234.56")
            db.execute("CREATE TABLE deferred_check (v sample)")
            require(execute(db, "INSERT INTO deferred_check DEFAULT VALUES") == "22003", "typmod evaluation")
        for literal in ["'bad-input'", "'1.2.3'", "'1' || '2'"]:
            q = "CREATE DOMAIN sample AS numeric(4,2) DEFAULT " + literal
            row, = paired(args.binary, path, dict(tables=[]), [q])[1]
            require(row["status"] == "unsupported" and "domainTransition" not in row, (q, row))
    print(len(inputs), "numeric and signed domain defaults with paired catalog projections")


if __name__ == "__main__":
    main()
