#!/usr/bin/env python3
"""Close concrete input identities for additional PostgreSQL 16.15 scalar names."""
import argparse
from collections import defaultdict
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re

import generate_postgresql_scalar_catalog as catalog

GENERATED = catalog.ROOT / "SQLean/VisibleScalar/Additional.lean"
ATOMS = {"jsonpath": "jsonpath", "oid": "oid", "regtype": "regtype", "pg_lsn": "pgLsn"}
LEAVES = {**catalog.LEAN_TYPE, **{t: "catalogAtom ." + name for t, name in ATOMS.items()}}
PSEUDO = set("""
any anyarray anyelement anyenum anynonarray anyrange anymultirange
anycompatible anycompatiblearray anycompatiblenonarray anycompatiblerange anycompatiblemultirange
""".split())
# Include all reviewed array/JSON names, even those shared with the fixed catalog.
ARRAY_JSON = set("""
array_append array_cat array_dims array_fill array_length array_lower array_ndims array_position
array_positions array_prepend array_remove array_replace array_to_json array_to_string array_upper
cardinality json_extract_path json_extract_path_text jsonb_delete jsonb_delete_path jsonb_exists
jsonb_extract_path jsonb_extract_path_text jsonb_insert jsonb_object jsonb_pretty jsonb_set
jsonb_set_lax jsonb_strip_nulls string_to_array to_json to_jsonb
""".split())


@dataclass(frozen=True)
class Fact:
    name: str
    oid: int
    inputs: tuple[str, ...]
    output: str
    variadic: str | None
    defaults: int


def lean_type(t):
    if t.startswith("_") and t[1:] in LEAVES:
        return f".array (.{LEAVES[t[1:]]})"
    return "." + LEAVES[t] if t in LEAVES else None


def installation_signature(params, result):
    """Read the simple trailing literal defaults used by these initdb replacements."""
    aliases = {"integer": "int4", "double precision": "float8", "boolean": "bool", "text[]": "_text"}
    args, defaults = [], 0
    for param in params.split(","):
        match = re.fullmatch(
            r"(?:\w+\s+)?(double precision|\w+(?:\[\])?)"
            r"(?:\s+DEFAULT\s+(true|false|\d+(?:\.\d+)?|'[^']*'))?", param.strip(), re.I,
        )
        if not match or (defaults and not match[2]):
            raise ValueError(f"Unverified installation parameter {param!r}")
        args.append(aliases.get(match[1], match[1]))
        defaults += int(match[2] is not None)
    output = result.strip().split()[0]
    return tuple(args), aliases.get(output, output), defaults


def ordinary(row):
    """Reject a whole name on any unsupported overload, including OUT or set results."""
    inputs = row["proargtypes"].split()
    var = row["provariadic"]
    modes = "{"+",".join(["i"] * (len(inputs)-1) + ["v"])+"}" if var != "0" else "_null_"
    return (row["prokind"] == "f" and row["proretset"] == "f"
            and row["prolang"] in ("internal", "sql") and row["proargmodes"] == modes
            and all(lean_type(t) or t in PSEUDO for t in [*inputs, row["prorettype"]]))


def declarations():
    """All overloads under supported names, including polymorphic declarations."""
    rows, special, _, _ = catalog.stock_catalog()
    groups = defaultdict(list)
    for row in rows:
        if row["pronamespace"] == "pg_catalog":
            groups[row["proname"]].append(row)
    fixed = {f.name for f in catalog.stock_identities()}
    names = {
        name for name, group in groups.items()
        if name in ARRAY_JSON or name in special or
        (name not in fixed and any(PSEUDO.intersection(r["proargtypes"].split()) for r in group))
    }
    names = {name for name in names if name not in LEAVES and all(map(ordinary, groups[name]))}
    if ARRAY_JSON - names:
        raise ValueError(f"Missing array/JSON names: {sorted(ARRAY_JSON - names)}")
    installs = {}
    for name, params, result in catalog.installation_functions(catalog.source_files()["system_functions.sql"]):
        if name in names:
            args, output, count = installation_signature(params, result)
            key = name, args, output
            if key in installs:
                raise ValueError(f"Duplicate initdb signature: {key}")
            installs[key] = count
    facts = []
    for name in sorted(names):
        for row in groups[name]:
            inputs, output = tuple(row["proargtypes"].split()), row["prorettype"]
            var = None if row["provariadic"] == "0" else row["provariadic"]
            defaults = installs.pop((name, inputs, output), int(row["pronargdefaults"]))
            if var and (defaults or not inputs or inputs[-1] != ("any" if var == "any" else "_" + var)):
                raise ValueError(f"Unexpected variadic type for {name}")
            # Omitted defaults must never hide the only pseudo-type. A VARIADIC
            # "any" tail still has pseudo-type "any" when expanded to >= 1 slot.
            if PSEUDO.intersection(inputs):
                if not PSEUDO.intersection(inputs[:len(inputs)-defaults]):
                    raise ValueError(f"Vanishing polymorphic input for {name}")
            elif not lean_type(output):
                raise ValueError(f"Unrepresentable concrete output for {name}")
            facts.append((Fact(name, int(row["oid"]), inputs, output, var, defaults), row))
    if installs:
        raise ValueError(f"Unmatched initdb replacements: {installs}")
    if len({f.oid for f, _ in facts}) != len(facts) or len({(f.name, f.inputs) for f, _ in facts}) != len(facts):
        raise ValueError("Duplicate routine identity")
    return facts


def inventory():
    """Every name is closed only for exact concrete matches within additionalInput."""
    result = {}
    for fact, _ in declarations():
        group = result.setdefault(fact.name, [])
        if not PSEUDO.intersection(fact.inputs):
            group.append(fact)
    return result


def render(groups):
    def literal(f):
        inputs = ", ".join(map(lean_type, f.inputs))
        var = f"some ({lean_type(f.variadic)})" if f.variadic else "none"
        return f"⟨{f.oid}, [{inputs}], {lean_type(f.output)}, {var}, {f.defaults}⟩"

    def listed(items, width):
        return "[ " + ",\n    ".join(", ".join(items[i:i+width]) for i in range(0, len(items), width)) + " ]"

    mixed = {f.name for f, _ in declarations() if PSEUDO.intersection(f.inputs)}
    closed_names = listed([f'"{n}"' for n in groups if n not in mixed], 3)
    leaves = listed([lean_type(t) for t in LEAVES], 5)
    pseudo_names = listed([f'"{n}"' for n, fs in groups.items() if not fs], 3)
    lines = [f"""import SQLean.VisibleScalar.Stock

/-! Generated by scripts/generate_postgresql_visible_routines.py from PostgreSQL 16.15. -/
namespace SQLean.VisibleScalar
open SelectContract

structure Additional where
  oid : Nat
  inputs : List ScalarType
  output : ScalarType
  variadic : Option ScalarType
  defaults : Nat
  deriving Repr, BEq, DecidableEq

private def additionalLeaves : List ScalarType :=
  {leaves}

/-- Unmodified base types or their canonical PostgreSQL array identities. -/
def additionalInput (t : ScalarType) : Bool :=
  t == t.unmodified && additionalLeaves.contains t.arrayElement

/-- All declarations are concrete under these names, so absence and
implicit selection can use the complete effective signature list. -/
def additionalComplete (name : String) : Bool :=
  {closed_names}.contains name

private def onlyPolymorphic : List String :=
  {pseudo_names}

/-- All concrete declarations under each closed name. An empty list rules
out an exact stock match for concrete inputs only. It says nothing about
coercion or polymorphic resolution when no exact match exists. -/
def additionalStock : String → Option (List Additional)"""]
    for name, facts in groups.items():
        if facts:
            lines.append(f'  | "{name}" => some')
            lines.append("    [" + ",\n     ".join(map(literal, facts)) + "]")
    lines.append("  | name => if onlyPolymorphic.contains name then some [] else none\n\nend SQLean.VisibleScalar\n")
    return "\n".join(lines)


def validate_inventory(db):
    """Require every live pg_proc row under these names, independent of its kind."""
    groups = inventory()
    if db.info.server_version != 160015 or GENERATED.read_text() != render(groups):
        raise ValueError("Expected PostgreSQL 16.15 and current generated identities")
    expected = sorted(
        (f.oid, f.name, list(f.inputs), f.output, f.variadic, f.defaults,
         row["prokind"], row["proretset"] == "t", row["prolang"], row["provolatile"],
         None if row["proargmodes"] == "_null_" else row["proargmodes"])
        for f, row in declarations()
    )
    actual = db.execute("""
        SELECT p.oid, p.proname,
               ARRAY(SELECT t.typname FROM pg_catalog.unnest(p.proargtypes) WITH ORDINALITY a(typ,i)
                       LEFT JOIN pg_catalog.pg_type t ON t.oid=a.typ
                            AND t.typnamespace='pg_catalog'::regnamespace ORDER BY i),
               CASE WHEN o.typnamespace='pg_catalog'::regnamespace THEN o.typname END,
               CASE WHEN p.provariadic=0 THEN NULL
                    WHEN v.typnamespace='pg_catalog'::regnamespace THEN v.typname ELSE '' END,
               p.pronargdefaults, p.prokind, p.proretset, l.lanname, p.provolatile, p.proargmodes::text
          FROM pg_catalog.pg_proc p
          LEFT JOIN pg_catalog.pg_type o ON o.oid=p.prorettype
          LEFT JOIN pg_catalog.pg_type v ON v.oid=p.provariadic
          LEFT JOIN pg_catalog.pg_language l ON l.oid=p.prolang
         WHERE p.pronamespace='pg_catalog'::regnamespace AND p.proname=ANY(%s)
         ORDER BY p.oid""", (list(groups),)).fetchall()
    if actual != expected:
        raise ValueError(("Unexpected PostgreSQL 16.15 identities",
                          [a for a in actual if a not in expected], [e for e in expected if e not in actual]))
    if db.execute("""
        SELECT typname FROM pg_catalog.pg_type
         WHERE typnamespace='pg_catalog'::regnamespace AND typname=ANY(%s)""", (list(groups),)).fetchall():
        raise ValueError("A type name can trigger function-style coercion")
    types = db.execute("""
        SELECT t.typname, t.typtype, a.typname
          FROM pg_catalog.pg_type t
          LEFT JOIN pg_catalog.pg_type a ON a.oid=t.typarray AND a.typelem=t.oid
               AND a.typnamespace='pg_catalog'::regnamespace
         WHERE t.typnamespace='pg_catalog'::regnamespace AND t.typname=ANY(%s)""",
                       (sorted(set(LEAVES) | PSEUDO),)).fetchall()
    if (set((name, array) for name, kind, array in types if kind == "b") != {(n, "_" + n) for n in LEAVES}
            or {name for name, kind, _ in types if kind == "p"} != PSEUDO):
        raise ValueError(("Unexpected PostgreSQL base, array, or pseudo type identities", types))
    return actual


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify generated Lean without rewriting it")
    parser.add_argument("--local-bin", type=Path, help="Also compare with a fresh PostgreSQL 16.15 cluster")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    groups = inventory()
    text = render(groups)
    if args.check:
        if not GENERATED.exists() or GENERATED.read_text() != text:
            raise SystemExit(f"{GENERATED} is stale")
    else:
        GENERATED.write_text(text)
    concrete = [f for fs in groups.values() for f in fs]
    rows = [f for f, _ in declarations()]
    report = {
        "postgresCommit": catalog.COMMIT, "sources": catalog.SOURCES,
        "generatorSha256": digest(Path(__file__)), "scalarGeneratorSha256": digest(Path(catalog.__file__)),
        "generatedSha256": digest(GENERATED), "names": len(groups), "allNames": sorted(groups),
        "rows": len(rows), "concrete": len(concrete), "polymorphic": len(rows) - len(concrete),
        "onlyPolymorphicNames": sum(not fs for fs in groups.values()),
        "concreteVariadic": sum(f.variadic is not None for f in concrete),
        "concreteDefaulted": sum(f.defaults > 0 for f in concrete), "inputLeaves": sorted(LEAVES),
    }
    if args.local_bin:
        from check_initial_database_transitions_cli import local_cluster
        from check_postgresql_bootstrap_cli import fingerprint

        with local_cluster(args.local_bin.resolve()) as db:
            actual = validate_inventory(db)
            report.update(serverVersion=db.info.server_version, inventorySha256=fingerprint(actual),
                          postgresSha256=digest(args.local_bin / "postgres"), verifiedRows=len(actual))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"PostgreSQL 16.15 additional routines: {len(groups)} names, {len(rows)} rows, "
          f"{len(concrete)} concrete signatures" + (" (native match)" if args.local_bin else ""))


if __name__ == "__main__":
    main()
