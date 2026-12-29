#!/usr/bin/env python3
"""Generate whole-row field fallback candidates for PostgreSQL 16.15.

The source is a fresh named composite, without inheritance or added casts.
Inspect every routine kind before projecting the possible unary inputs.
With --local-bin validate all declarations, coercion assumptions and every
stock spelling in an isolated cluster. No expression under test is executed.
"""
import argparse
from collections import Counter
from dataclasses import astuple, dataclass
import hashlib
import json
from pathlib import Path
import re

import generate_postgresql_scalar_catalog as catalog

GENERATED = catalog.ROOT / "SQLean/VisibleScalar/RowStock.lean"
NAMES = catalog.ROOT / "SQLean/InitialCatalog/Routines.lean"
NAMES_MODULE = "0b766414dc74f7056c3a0a9d8d98c07be8a97495d903334d3237d10afa05173b"
TYPES = "c1cf4ef735e4884ef27e200140a0657738b17a927e3716d79740fb6dfd984655"
IMPLICIT = "0991462b7794f8006966e513f5a10752bd0f73f9886db9ea8038254787b74c7e"

# A table row is neither an array, enum, range nor multirange. It can
# satisfy RECORD and the unrestricted or non-array polymorphic families.
ROW_INPUT = {"record": 2249, "any": 2276, "anyelement": 2283, "anynonarray": 2776,
             "anycompatible": 5077, "anycompatiblenonarray": 5079}
TYPES_USED = dict(ROW_INPUT, bytea=17, int8=20, int4=23, text=25, json=114, float8=701, regtype=2206,
                  cstring=2275, anyarray=2277, jsonb=3802)
# pg_aggregate distinguishes normal, ordered-set and hypothetical-set
# aggregates. Verify this classification for every aggregate at initdb.
ORDERED = {3972, 3974, 3976, 3978, 3980, 3982, 3984}
HYPOTHETICAL = {3986, 3988, 3990, 3992}
KINDS = {("f", None): "scalar", ("w", None): "window", ("a", "n"): "aggregate",
         ("a", "o"): "ordered", ("a", "h"): "hypothetical"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Routine:
    name: str
    oid: int | None
    kind: str
    aggregate: str | None
    many: bool
    inputs: tuple[str, ...]
    output: str
    defaults: int = 0
    variadic: str | None = None

    def unary(self):
        if not 1 <= len(self.inputs) <= 1 + self.defaults:
            return None
        if self.variadic and len(self.inputs) == 1:
            return self.variadic
        return self.inputs[0]


# These five handlers are installed outside pg_proc.dat. Their OIDs are
# allocated by initdb, so only their signatures are pinned across hosts.
INSTALLED = [
    Routine("dsnowball_init", None, "f", None, False, ("internal",), "internal"),
    Routine("dsnowball_lexize", None, "f", None, False, ("internal",) * 4, "internal"),
    Routine("plpgsql_call_handler", None, "f", None, False, (), "language_handler"),
    Routine("plpgsql_inline_handler", None, "f", None, False, ("internal",), "void"),
    Routine("plpgsql_validator", None, "f", None, False, ("oid",), "void"),
]


def routines():
    rows, _, _, _ = catalog.stock_catalog()
    names = Counter(r["proname"] for r in rows)
    # All initdb declarations adding defaults replace a unique name.
    defaults = {}
    for name, params, _ in catalog.installation_functions(catalog.source_files()["system_functions.sql"]):
        count = len(re.findall(r"\bDEFAULT\b", params, re.I))
        if count:
            require(names[name] == 1 and name not in defaults, ("ambiguous installed defaults", name))
            defaults[name] = count
    require(len(rows) == 3281 and len(defaults) == 30, "unexpected PostgreSQL bootstrap catalog")
    result = []
    for r in rows:
        oid, name, kind = int(r["oid"]), r["proname"], r["prokind"]
        require(r["pronamespace"] == "pg_catalog" and r["pronargdefaults"] == "0", (name, oid))
        args = tuple(r["proargtypes"].split())
        count = defaults.get(name, 0)
        require(count <= len(args), (name, args, count))
        var = r["provariadic"] if r["provariadic"] != "0" else None
        if var:
            require(args and args[-1] == ("any" if var == "any" else "_" + var), (name, args, var))
        agg = "o" if oid in ORDERED else "h" if oid in HYPOTHETICAL else "n" if kind == "a" else None
        require((kind, agg) in KINDS, ("unknown callable kind", oid))
        result.append(Routine(name, oid, kind, agg, r["proretset"] == "t", args, r["prorettype"], count, var))
    return result + INSTALLED


def inventory():
    rows = routines()
    names = sorted({r.name for r in rows})
    # Use the same unfiltered spelling list that guards columnFailure?.
    # Pin the concatenation as well as all 2,694 entries in its chunks.
    require(len(names) == 2694 and digest(NAMES) == NAMES_MODULE and
            re.findall(r'"([A-Za-z_0-9]+)"', NAMES.read_text()) == names, "initial routine names differ")
    choices = {}
    for r in rows:
        target = r.unary()
        if target in ROW_INPUT:
            require(not r.many and r.oid is not None and r.name not in choices,
                    ("ambiguous or set-returning row candidate", r))
            choices[r.name] = dict(oid=r.oid, kind=r.kind, aggregate=r.aggregate, effectiveInput=ROW_INPUT[target],
                                   declaredResult=TYPES_USED[r.output],
                                   variadic=TYPES_USED[r.variadic] if r.variadic else 0)
    return rows, names, choices


def render(choices):
    header = """import Std

/-! Generated by scripts/generate_postgresql_row_stock.py for PostgreSQL 16.15.
Every stock routine spelling is accounted for by InitialCatalog.routineNames.
These are the possible unary bindings for an ordinary named composite with
no inheritance or added casts. Application declarations are checked separately. -/
namespace SQLean.VisibleScalar.RowStock

inductive Kind where
  | scalar | aggregate | ordered | hypothetical | window
  deriving BEq, Repr

/-- The input OID is effective after variadic expansion. The output OID
is the declared type and may still need polymorphic substitution. -/
structure Fact where
  name : String
  oid : Nat
  kind : Kind
  input : Nat
  output : Nat
  variadic : Bool
  deriving Repr, BEq

def facts : List Fact :=
  ["""
    facts = []
    for name, f in sorted(choices.items()):
        kind = KINDS[f["kind"], f["aggregate"]]
        facts.append(f'⟨"{name}", {f["oid"]}, .{kind}, {f["effectiveInput"]}, '
                     f'{f["declaredResult"]}, {str(bool(f["variadic"])).lower()}⟩')
    return header + ",\n   ".join(facts) + """]

def lookup (name : String) : Option Fact :=
  facts.find? fun f => f.name == name

end SQLean.VisibleScalar.RowStock
"""


def validate_catalog(db, rows):
    records = db.execute("""
        SELECT p.proname::text, p.oid, p.prokind, a.aggkind, p.proretset,
               p.proargtypes::oid[], p.prorettype, p.pronargdefaults, p.provariadic
          FROM pg_catalog.pg_proc p
          LEFT JOIN pg_catalog.pg_aggregate a ON a.aggfnoid=p.oid
         WHERE p.pronamespace='pg_catalog'::regnamespace ORDER BY p.oid""").fetchall()
    active = {t for _, _, _, _, _, ins, out, _, var in records for t in [*ins, out, var] if t}
    types = db.execute("""
        SELECT oid, typname, typtype, typcategory, typbasetype, typelem
          FROM pg_catalog.pg_type
         WHERE typnamespace='pg_catalog'::regnamespace AND oid=ANY(%s) ORDER BY oid""",
                       (sorted(active),)).fetchall()
    require(len(types) == len(active) and fingerprint(types) == TYPES, "stock type inventory changed")
    require(all(k not in ("c", "d") and not base for _, _, k, _, base, _ in types),
            "composite or domain signature needs separate analysis")
    by_oid = {t: name for t, name, *_ in types}
    require(all(by_oid.get(t) == name for name, t in TYPES_USED.items()), "wrong candidate type OID")
    installed = {r.name for r in INSTALLED}
    live = [Routine(n, None if n in installed else oid, kind, agg, many,
                    tuple(by_oid[t] for t in args), by_oid[out], defaults, by_oid[var] if var else None)
            for n, oid, kind, agg, many, args, out, defaults, var in records]
    require(Counter(live) == Counter(rows), "initdb declarations differ from the complete signature inventory")
    return records, types


def validate_row(db):
    db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
    row, array = db.execute("""
        SELECT t.oid, t.typarray FROM pg_catalog.pg_type t
         WHERE t.typrelid='public.measurements'::regclass AND t.typtype='c'
           AND t.typcategory='C' AND t.typelem=0 AND t.typbasetype=0 AND t.typarray<>0
           AND NOT EXISTS (SELECT FROM pg_catalog.pg_inherits WHERE inhrelid=t.typrelid)
           AND NOT EXISTS (SELECT FROM pg_catalog.pg_cast WHERE castsource=t.oid)""").fetchone()
    casts = db.execute("""
        SELECT castsource, casttarget, castmethod FROM pg_catalog.pg_cast
         WHERE castcontext='i' ORDER BY castsource, casttarget""").fetchall()
    require(fingerprint(casts) == IMPLICIT and not any(src in (row, ROW_INPUT["record"]) for src, *_ in casts),
            "unexpected implicit cast inventory")
    return row, array, casts


def validate_fields(db, names, choices, row, array):
    from check_guarded_utility_syntax_cli import describe

    require(not set(names).intersection({"i", "flag", "label", "n", "tableoid", "ctid", "xmin", "xmax",
                                         "cmin", "cmax"}), "a probe would resolve to a real column")
    observations = []
    for name in names:
        # A text cast permits DESCRIBE even for cstring and polymorphic
        # return types. Neither PREPARE nor the view executes this call.
        sql = f'SELECT m."{name}"::text AS v FROM public.measurements AS m'
        with db.transaction(force_rollback=True):
            state, columns = describe(db, sql)
            observations.append((name, state, columns))
            if name not in choices:
                require(state == "42703", ("unexpected row candidate", name, state))
                continue
            fact = choices[name]
            kind = KINDS[fact["kind"], fact["aggregate"]]
            if kind in ("window", "ordered", "hypothetical"):
                require(state == "42809", ("unexpected call context", name, state))
                continue
            require(state == "00000" and columns == [("v", 25)], ("wrong descriptor", name, state, columns))
            db.execute("CREATE TEMP VIEW row_probe AS " + sql)
            tree, = db.execute("""
                SELECT ev_action::text FROM pg_catalog.pg_rewrite
                 WHERE ev_class='pg_temp.row_probe'::regclass AND rulename='_RETURN'""").fetchone()
            output = fact["declaredResult"]
            concrete = {TYPES_USED["anyelement"]: row, TYPES_USED["anyarray"]: array}.get(output, output)
            node = (":aggfnoid {} :aggtype {} " if kind == "aggregate" else ":funcid {} :funcresulttype {} ")
            require(node.format(fact["oid"], concrete) in tree and f":varattno 0 :vartype {row} " in tree,
                    ("unexpected function or whole-row binding", name))
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the generated Lean file byte for byte")
    parser.add_argument("--local-bin", type=Path, help="Also validate against an isolated PostgreSQL 16.15 cluster")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    rows, names, choices = inventory()
    text = render(choices).encode()
    if args.check and (not GENERATED.exists() or GENERATED.read_bytes() != text):
        raise SystemExit(f"{GENERATED} is stale")
    report = dict(postgresCommit=catalog.COMMIT, sources=catalog.SOURCES, generatorSha256=digest(Path(__file__)),
                  scalarGeneratorSha256=digest(Path(catalog.__file__)), routineNamesSha256=NAMES_MODULE,
                  names=len(names), namesSha256=fingerprint(names), rows=len(rows),
                  inventorySha256=fingerprint([astuple(r) for r in rows]), rowInputTypes=ROW_INPUT,
                  installedHandlers=len(INSTALLED), defaultedSignatures=sum(r.defaults > 0 for r in rows),
                  unary=sum(r.unary() is not None for r in rows), missing=len(names) - len(choices),
                  candidates=choices, candidatesSha256=fingerprint(choices),
                  kinds=Counter(KINDS[c["kind"], c["aggregate"]] for c in choices.values()))
    if args.local_bin:
        from check_initial_database_transitions_cli import local_cluster

        with local_cluster(args.local_bin.resolve()) as db, db.transaction(force_rollback=True):
            records, types = validate_catalog(db, rows)
            row, array, casts = validate_row(db)
            checks = validate_fields(db, names, choices, row, array)
            states = Counter(s for _, s, _ in checks)
            report.update(serverVersion=db.info.server_version, postgresSha256=digest(args.local_bin / "postgres"),
                          verifiedRows=len(records), stockSha256=fingerprint(records), verifiedTypes=len(types),
                          typesSha256=fingerprint(types), implicitCasts=len(casts), castsSha256=fingerprint(casts),
                          nativeChecks=len(checks), nativeStates=states, nativeSha256=fingerprint(checks),
                          viewChecks=states["00000"])
    if not args.check:
        GENERATED.write_bytes(text)
    report["generatedSha256"] = digest(GENERATED)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"PostgreSQL 16.15 whole-row lookup: {len(rows)} routines, {len(names)} names, "
          f"{len(choices)} possible row bindings" + (" (native match)" if args.local_bin else ""))


if __name__ == "__main__":
    main()
