#!/usr/bin/env python3
"""Generate SQLean's fixed-signature catalog from PostgreSQL 16.15."""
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
# Preserve all previously reviewed names when expanding to the full filtered
# inventory. This set is a regression check, not an admission list.
PREVIOUS = set(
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
CONTEXTUAL = set("""
abs sign ceil ceiling floor sqrt exp ln cbrt degrees radians round trunc log power div mod lower upper
length char_length character_length octet_length btrim ltrim rtrim replace substr substring to_date
to_timestamp now transaction_timestamp statement_timestamp clock_timestamp pi random json_typeof
jsonb_typeof json_array_length jsonb_array_length jsonb_set concat concat_ws num_nulls num_nonnulls
current_schema current_database current_schemas current_user session_user system_user make_interval
left right array_append array_length array_lower array_upper pg_backend_pid pg_terminate_backend
to_regclass jsonb_build_object json_build_object
""".split())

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


def stock_catalog():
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
    return rows, excluded, installed_names, arities


def selected():
    rows, excluded, installed_names, arities = stock_catalog()
    facts = []
    for row in rows:
        name = row["proname"]
        if (
            name in CONTEXTUAL
            or name in LEAN_TYPE  # one-argument calls can be function-style type casts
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
    missing = PREVIOUS - {f.name for f in facts}
    if missing:
        raise ValueError(f"Reviewed names without a fixed signature: {sorted(missing)}")
    return sorted(facts, key=lambda f: (f.name, f.inputs))


@dataclass(frozen=True)
class TableFact:
    name: str
    oid: int
    inputs: tuple[str, ...]
    output: str
    columns: tuple[tuple[str, str], ...]


def table_facts():
    rows, excluded, _, _ = stock_catalog()
    facts = []
    for row in rows:
        name = row["proname"]
        # generate_series has a separate argument-promotion rule. Anonymous
        # record functions require a column descriptor at each call site.
        if (name in excluded or name in LEAN_TYPE or name == "generate_series"
                or row["pronamespace"] != "pg_catalog" or row["prokind"] != "f"):
            continue
        args = tuple(row["proargtypes"].split())
        if not all(lean_type(t) for t in args):
            continue
        columns = ()
        output = row["prorettype"]
        if row["proargmodes"] != "_null_":
            def elements(key):
                raw = row[key]
                if not raw.startswith("{") or not raw.endswith("}"):
                    raise ValueError((name, key, raw))
                return [t.strip() for t in raw[1:-1].split(",")]
            modes = elements("proargmodes")
            if set(modes) - {"i", "o"} or output != "record":
                continue
            layout = list(zip(modes, elements("proargnames"), elements("proallargtypes"), strict=True))
            if args != tuple(t for m, _, t in layout if m == "i"):
                raise ValueError((name, layout))
            columns = tuple((n, t) for m, n, t in layout if m == "o")
            if len(columns) < 2 or not all(lean_type(t) for _, t in columns):
                continue
            if not all(re.fullmatch(r"[a-z_][a-z0-9_]*", n) for n, _ in columns):
                raise ValueError((name, columns))
        elif row["proretset"] != "t" or not lean_type(output):
            continue
        facts.append(TableFact(name, int(row["oid"]), args, output, columns))
    if len({(f.name, f.inputs) for f in facts}) != len(facts):
        raise ValueError("Duplicate table function identity")
    return sorted(facts, key=lambda f: (f.name, f.inputs))


def table_lines():
    lines = [
        "structure ExactTableBuiltin where",
        "  oid : Nat",
        "  inputs : List ScalarType",
        "  result : TableFunctionResult",
        "  deriving Repr, BEq, DecidableEq",
        "",
        "private def stockField (n : Name) (t : ScalarType) : Advanced.FunctionResultColumn :=",
        "  ⟨n,⟨t.dataType,false,false,[]⟩,none,0⟩",
        "",
        "def exactTableBuiltinCatalog : Name → List ExactTableBuiltin",
    ]
    for name, group in groupby(table_facts(), key=lambda f: f.name):
        lines.append(f'  | "{name}" =>')
        records = []
        for fact in group:
            inputs = ", ".join(lean_type(t) for t in fact.inputs)
            if fact.columns:
                cols = ", ".join(f'stockField "{n}" ({lean_type(t)})' for n, t in fact.columns)
                result = ".composite [" + cols + "]"
            else:
                result = f".scalar (ScalarType.dataType ({lean_type(fact.output)})) none"
            records.append(f"⟨{fact.oid}, [{inputs}], {result}⟩")
        lines.append("    [" + ",\n     ".join(records) + "]")
    return lines + ["  | _ => []"]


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
        "def exactBuiltinCatalog (name : Name) : List ExactBuiltin :=",
        "  match name.length with",
    ]
    # Short branches keep lookup reducible in kernel-checked equality proofs.
    length = None
    for name, group in groupby(sorted(facts, key=lambda f: len(f.name)), key=lambda f: f.name):
        if len(name) != length:
            if length is not None:
                lines.append("    | _ => []")
            length = len(name)
            lines.append(f"  | {length} => match name with")
        lines.append(f'    | "{name}" =>')
        rows = []
        for fact in group:
            types = ", ".join(lean_type(t) for t in fact.inputs)
            rows.append(
                f"⟨{fact.oid}, [{types}], {lean_type(fact.output)}, {str(fact.sole_at_arity).lower()}⟩"
            )
        lines.append("      [" + ",\n       ".join(rows) + "]")
    lines += ["    | _ => []", "  | _ => []", "", *table_lines(), "", "end SQLean.SelectContract", ""]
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
    print(f"PASS: {len(facts)} exact scalar overloads across {len({f.name for f in facts})} pg_catalog names at {COMMIT}")


if __name__ == "__main__":
    main()
