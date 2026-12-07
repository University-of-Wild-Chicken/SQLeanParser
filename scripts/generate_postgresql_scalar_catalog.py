#!/usr/bin/env python3
"""Generate SQLean's reviewed fixed-signature catalog from PostgreSQL 16.15."""
import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
from itertools import groupby
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "fixtures/postgresql_scalar_catalog"
GENERATED = ROOT / "SQLean/SelectContract/ExactBuiltinCatalog.lean"
COMMIT = "f0595c3d839debdb140903621c1b44a4f4d86256"
SOURCES = {
    "src/include/catalog/pg_proc.dat": "18399cd7414c40469e4e1786f69d70d75c4ffbe1bcf915825b24659f3231e5fd",
    "src/include/catalog/pg_proc.h": "deb57a6965ed698dc4528de7252757d4fa11b646c3a7e84bea4222a3c5c5fbbe",
    "src/backend/catalog/system_functions.sql": "56b935b41d653a9dd7282b7d0871b37a4ecccd72bbfe03e79a89e05e0131347c",
}
# Scope is by function name. All signatures are selected from the catalog, including
# overloads involving supported array types. Existing implicit-resolution families
# have a separate inventory in ScalarSignatures.lean.
REVIEWED = set(
    """
acos acosd acosh asin asind asinh atan atand atan2 atan2d atanh cos cosd cosh cot cotd
sin sind sinh tan tand tanh erf erfc factorial gcd lcm log10 min_scale scale trim_scale width_bucket
ascii chr initcap md5 sha224 sha256 sha384 sha512 encode decode repeat reverse translate strpos
split_part lpad rpad quote_ident quote_literal quote_nullable starts_with to_ascii to_hex
convert convert_from convert_to date_part date_trunc age timezone date_bin make_date make_time
make_timestamp make_timestamptz isfinite to_char to_number justify_days justify_hours justify_interval
get_bit set_bit get_byte set_byte bit_count bit_length uuid_send int2send int4send int8send
float4send float8send jsonb_pretty json_strip_nulls jsonb_strip_nulls json_object jsonb_object
jsonb_concat jsonb_delete_path jsonb_object_field jsonb_object_field_text jsonb_array_element
jsonb_array_element_text json_object_field json_object_field_text json_array_element json_array_element_text
regexp_count regexp_instr regexp_like regexp_substr regexp_replace regexp_split_to_array string_to_array
version current_setting
pg_input_is_valid pg_get_viewdef xml_is_well_formed xml_is_well_formed_content
xml_is_well_formed_document unistr getdatabaseencoding pg_trigger_depth pg_stat_get_snapshot_timestamp
has_table_privilege has_column_privilege has_schema_privilege has_sequence_privilege
has_function_privilege has_parameter_privilege has_foreign_data_wrapper_privilege has_server_privilege
hashint2 hashint4 hashint8 hashfloat4 hashfloat8 hashtext hashbpchar hash_numeric
hashint2extended hashint4extended hashint8extended hashfloat4extended hashfloat8extended hashtextextended
hashbpcharextended hash_numeric_extended time_hash_extended timetz_hash_extended timestamp_hash_extended
""".split()
)

# Left side uses bootstrap type identifiers; right side uses unmodified ScalarType.
LEAN_TYPE = dict(
    zip(
        "int2 int4 int8 text name bool float4 float8 numeric varchar bpchar date time timetz timestamp "
        "timestamptz interval uuid json jsonb bytea bit varbit".split(),
        [
            "smallInt",
            "int32",
            "int64",
            "text",
            "name",
            "bool",
            "real",
            "doublePrecision",
            "numeric []",
            "varchar []",
            "char []",
            "date",
            "time []",
            "timeTZ []",
            "timestamp []",
            "timestampTZ []",
            "interval []",
            "uuid",
            "json",
            "jsonb",
            "bytea",
            "bit []",
            "varbit []",
        ],
        strict=True,
    )
)


@dataclass(frozen=True)
class Fact:
    name: str
    oid: int
    inputs: tuple[str, ...]
    output: str
    sole_at_arity: bool


def source_files():
    result = {}
    for path, expected in SOURCES.items():
        data = (SOURCE / Path(path).name).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"Source hash mismatch for {path} at PostgreSQL commit {COMMIT}")
        result[Path(path).name] = data.decode()
    return result


def catalog_rows(data):
    # pg_proc.dat is pinned, and every record starts at column 1 with an OID.
    # Anchor fields to their record and match quoted values as units.
    groups = re.findall(r"(?ms)^\{ (oid => .*?) \},$", data)
    if len(groups) != data.count("\n{") or not groups:
        raise ValueError("Unrecognized bootstrap catalog record")
    rows = []
    field = re.compile(r"(\w+)\s*=>\s*'((?:[^'\\]|\\.)*)'\s*(?:,\s*|\Z)")
    for group in groups:
        pos, row = 0, {}
        while pos < len(group):
            match = field.match(group, pos)
            if not match or match[1] in row:
                raise ValueError(f"Unrecognized catalog field in {group[:60]}")
            row[match[1]] = match[2]
            pos = match.end()
        rows.append(row)
    return rows


def lean_type(name):
    if name.startswith("_") and name[1:] in LEAN_TYPE:
        return f".array (.{LEAN_TYPE[name[1:]]})"
    base = LEAN_TYPE.get(name)
    return "." + base if base else None


def selected():
    source = source_files()
    defaults = dict(re.findall(r"\b(pro\w+)(?:\[1\])? BKI_DEFAULT\(([^)]+)\)", source["pg_proc.h"]))
    rows = [defaults | row for row in catalog_rows(source["pg_proc.dat"])]
    installs = re.findall(
        r'CREATE OR REPLACE FUNCTION\s+"?(\w+)"?\s*\((.*?)\)\s*RETURNS',
        source["system_functions.sql"],
        re.S | re.I,
    )
    if len(installs) != len(
        re.findall(r"CREATE OR REPLACE FUNCTION\b", source["system_functions.sql"], re.I)
    ):
        raise ValueError("Unrecognized system function declaration")
    excluded = {name for name, params in installs if re.search(r"\b(DEFAULT|VARIADIC)\b", params, re.I)}
    excluded.update(
        row["proname"] for row in rows if row["provariadic"] != "0" or row["pronargdefaults"] != "0"
    )
    # Count *every* competing bootstrap overload at this arity, including ones
    # outside our type/profile filter. Disable this rule for names redeclared
    # by initdb SQL; it can add overloads beyond the bootstrap catalog.
    installed_names = {name for name, _ in installs}
    arities = Counter(
        (r["proname"], len(r["proargtypes"].split())) for r in rows if r["pronamespace"] == "pg_catalog"
    )
    facts = []
    for row in rows:
        name = row["proname"]
        if (
            name not in REVIEWED
            or name in excluded
            or row["pronamespace"] != "pg_catalog"
            or row["prokind"] != "f"
            or row["proretset"] != "f"
            or row["proargmodes"] != "_null_"
            or row["prolang"] not in ("internal", "sql")
            or row["provolatile"] not in ("i", "s")
        ):
            continue
        args, result = tuple(row["proargtypes"].split()), row["prorettype"]
        if all(lean_type(t) for t in (*args, result)):
            sole = name not in installed_names and arities[name, len(args)] == 1
            facts.append(Fact(name, int(row["oid"]), args, result, sole))
    if len({(f.name, f.inputs) for f in facts}) != len(facts) or len({f.oid for f in facts}) != len(facts):
        raise ValueError("Duplicate catalog identity")
    missing = REVIEWED - {f.name for f in facts}
    if missing:
        raise ValueError(f"Reviewed names without a fixed signature: {sorted(missing)}")
    return sorted(facts, key=lambda f: (f.name, f.inputs))


def render(facts):
    lines = [
        "import SQLean.SelectContract.Profile",
        "",
        "/-! Exact pg_catalog function signatures from the pinned PostgreSQL 16.15 catalog.",
        "Generated by scripts/generate_postgresql_scalar_catalog.py. -/",
        "namespace SQLean.SelectContract",
        "",
        "structure ExactBuiltin where",
        "  oid : Nat",
        "  inputs : List ScalarType",
        "  output : ScalarType",
        "  soleAtArity : Bool",
        "  deriving Repr, BEq, DecidableEq",
        "",
        "def exactBuiltinCatalog : Name → List ExactBuiltin",
    ]
    for name, group in groupby(facts, key=lambda f: f.name):
        lines.append(f'  | "{name}" =>')
        rows = []
        for fact in group:
            types = ", ".join(lean_type(t) for t in fact.inputs)
            rows.append(
                f"⟨{fact.oid}, [{types}], {lean_type(fact.output)}, {str(fact.sole_at_arity).lower()}⟩"
            )
        lines.append("    [" + ",\n     ".join(rows) + "]")
    lines += ["  | _ => []", "", "end SQLean.SelectContract", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    facts = selected()
    expected = render(facts)
    if args.check:
        if GENERATED.read_text() != expected:
            raise SystemExit(f"{GENERATED.name} differs from the pinned source")
    else:
        GENERATED.write_text(expected)
    print(f"PASS: {len(facts)} exact scalar overloads across {len(REVIEWED)} pg_catalog names at {COMMIT}")


if __name__ == "__main__":
    main()
