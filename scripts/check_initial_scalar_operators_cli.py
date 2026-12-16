#!/usr/bin/env python3
"""Check closed casts and operator resolution against PostgreSQL 16.15 Parse and Describe."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-initial-scalar-operators-v0.1"


def matrix():
    types = {
        "int2vector": "1 2 3", "oidvector": "0 42 65536", "inet": "1.2.3.4/8",
        "macaddr": "00:11:22:33:44:55", "macaddr8": "00:11:22:33:44:55:66:77",
        "pg_lsn": "1/FF", "money": "5.25", "regtype": "int4", '"char"': "a",
    }
    for t, literal in types.items():
        a = f"'{literal}'::{t}"
        for dest in [*types, "text", "int4", "varchar", "numeric", "float8", "oid", "bigint", "smallint",
                     "text[]", "oid[]", "int2[]", "int4[]", "bit(32)"]:
            yield f"select ({a})::{dest}"
        for b in [a, "NULL", "2", "2.0", "'a'", "1::float8", "NULL::text", "NULL::oid", "NULL::bigint",
                  "NULL::int2", "NULL::bool"]:
            for op in ["=", "<", "is distinct from", "||", "+", "-", "*", "/"]:
                yield f"select {a} {op} {b}"
            yield f"select array[{a},{b}]"
            yield f"select coalesce({a},{b})"
            yield f"select {a} in ({b})"
        for raw in ["", "garbage", "0", "-1", "1.2", "-32769", "4 2", "4294967296", "18446744073709551616",
                    "000012", "1.00", "1:2:3:4:5:6", "0/00000000", "000/1", "1.0.0.0/00", "1.0.0.0/08",
                    "1.2.3.4/32", "-2147483649", "9999999999999999", "1 -2", "-32768", "-2147483648"]:
            yield f"select '{raw}'::{t}"
    for a in ["NULL::bpchar", "NULL::oid", "NULL::xid8", "'int4'::regtype"]:
        for expr in [f"1 + {a}", f"{a} % 2", f"{a} * 1.5", f"{a} - 123::int8", f"{a} / 1::float8"]:
            yield f"select {expr}"
    for b in ["NULL::bpchar", "NULL::oid", "'z'", "'1.2'", "'{}'"]:
        yield f"select pg_current_xact_id() = {b}"


# Explicit mask byte count, octal OIDs, compact and short hardware addresses,
# C-locale money range, candidate selection and operand input precedence.
EDGES = [
    "select '09'::regtype",
    "select '0.0/23'::inet as a",
    "select '0/16'::inet",
    "select '00/15'::inet",
    "select 'abcdeabcdefab'::macaddr8",
    "select 'aabbccddeeff00112'::macaddr8",
    "select '0.0/24'::inet",
    "select 'a:b:c:d:e:f'::macaddr",
    "select 'a:b:c:d:e:f'::macaddr8",
    "select '92233720368547758'::money",
    "select '92233720368547759'::money",
    "select 'int4'::regtype = '09'",
    "select '100/FF'::pg_lsn - '0/AB' as difference",
    "select '0/15'::inet + 'bad'",
    "select '1 2'::int2vector || 45 as xs",
    "select '7'::money / NULL as ratio",
    "select 'host'::inet + 'bad'::money",
    "select NULL::int2vector || NULL::float8",
    "select pg_catalog.pg_current_xact_id() = 'abc'",
    "select '1 2'::int2vector || '{}'",
    "select ('a'::macaddr)::oid",
    "select '99'::regtype || NULL::oid",
]


# This profile must not bypass source resolution, target modifiers, sibling
# targets, ordering, alternate address grammars or ambiguous input precedence.
OUTSIDE = {
    "select '4'::money * '86e544fa58'": "22003",
    "select 'bad'::inet from absent": "42P01",
    "select '0/15'::inet from arbitrary": "42P01",
    "select '0/15'::inet, 'bad'::regtype": "42704",
    "select 'x'::public.inet": "42704",
    "select 'x'::regtype(8)": "42601",
    "select '1/00'::inet where false": "00000",
    "select '1:2:3:4:5:6:7:8'::inet": "00000",
    "select 'x'::money(2)": "42601",
    "select '0/15'::inet + 2::float4": "42883",
    "select '1/00'::inet as x order by 2": "42P10",
    "select 'z'::macaddr8 from (values (1)) t(k)": "22P02",
}


def typed(binary, queries):
    for start in range(0, len(queries), 16):
        batch = queries[start:start + 16]
        result = subprocess.run([binary, "--postgres-typed"], check=True, text=True, capture_output=True,
                                input=";\n".join(batch) + ";", timeout=30)
        for sql, item in zip(batch, json.loads(result.stdout)["statements"], strict=True):
            yield sql, item["canonical"], item["static"]


def compare(sql, native, contract):
    require(contract["assurance"] == "declarative", sql)
    extension = contract["profile"] == PROFILE
    if extension:
        require(any("C monetary locale" in c for c in contract["externalConditions"]), sql)
    details = f"{sql}: {contract} against {native}"
    if native["status"] == "described":
        require(contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
                and contract["typePrecision"] == "exact" and contract["catalogUnchanged"], details)
        (name, kind), = native["columns"]
        column, = contract["outputColumns"]
        require(not native["parameters"] and name == column["name"] and same_type(column["type"], kind), details)
        return "00000"
    require(native["status"] == "prepare_error" and contract["status"] == "invalid", details)
    code = contract["diagnostic"]["code"]
    # Some earlier query-typing rules report their own diagnostic vocabulary.
    if extension or code.startswith("postgresql."):
        require(code == "postgresql." + native["sqlstate"], details)
    return native["sqlstate"]


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    queries = list(dict.fromkeys(matrix())) + EDGES
    require(len(queries) == len(set(queries)) == 1531, "scalar matrix changed")
    decided, previous, cache = Counter(), Counter(), {}
    with connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres", autocommit=True,
            options="-c default_transaction_read_only=on") as db:
        require(db.info.server_version == 160015, "PostgreSQL 16.15 required")
        require(db.execute("SHOW lc_monetary").fetchone()[0] == "C", "C monetary locale required")
        require(db.execute("SHOW server_encoding").fetchone()[0] == "UTF8", "UTF8 required")
        for sql, rendered, contract in typed(args.binary, queries):
            # Neither user expression is bound or executed. observe() only
            # runs a fixed catalog lookup for each output OID and typmod.
            native = observe(db, sql, cache)
            require(native == observe(db, rendered, cache), f"rendering changed analysis of {sql}: {rendered}")
            state = compare(sql, native, contract)
            if contract["profile"] == PROFILE:
                decided[state] += 1
            else:
                previous[contract["status"]] += 1
        for sql, rendered, contract in typed(args.binary, list(OUTSIDE)):
            native = observe(db, sql, cache)
            require(native == observe(db, rendered, cache) and native.get("sqlstate", "00000") == OUTSIDE[sql],
                    f"boundary observation changed for {sql}")
            require(contract["profile"] != PROFILE, f"scalar rule exceeded its premises for {sql}")
            if contract["status"] != "unsupported":
                compare(sql, native, contract)
    require(previous == {"valid": 256, "invalid": 551}, f"earlier scalar judgments changed: {previous}")
    require(decided == {"00000": 75, "42883": 417, "22P02": 171, "42846": 17, "42601": 16,
                        "42804": 14, "22003": 7, "42725": 4, "42704": 3}, f"scalar decisions changed: {decided}")
    print("PostgreSQL 16.15 verified 1,531 scalar source/render pairs and 12 profile boundaries")


if __name__ == "__main__":
    main()
