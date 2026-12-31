#!/usr/bin/env python3
"""Generate PostgreSQL 16.15 unary matches on TID, XID and CID.

Offline generation uses the pinned pg_proc sources plus the type and cast
invariants checked by --local-bin. The native oracle only parses, describes
and stores queries in temporary views. It never executes the calls.
"""
import argparse
from collections import Counter
from dataclasses import astuple
import json
from pathlib import Path
import re

import generate_postgresql_row_stock as stock
from generate_postgresql_row_stock import digest, fingerprint, require

GENERATED = stock.GENERATED.with_name("SystemStock.lean")
TYPE_CATEGORIES = "a5562b4799d2a273914e5b1fb946bd1dbdd58905060202712351fb9aabfd5d96"
STABLE_TYPES = "d2f30487d5ec32540edd83bd02b1934279a10fc51c5fdb510354cf347e2a8cf8"
CASTS = "633bab7a035913489477cee61bb32b0dcefe766a8811afec940760e9f00c463f"
SPELLINGS = "223af3b97f268e96c3ac3429ef020b61e5bc4664ccd7074ee6645a7f3343961c"
SYSTEM = {"tid": 27, "xid": 28, "cid": 29}
ARRAY = {27: 1010, 28: 1011, 29: 1012}
STRINGS = {"name": 19, "text": 25, "bpchar": 1042, "varchar": 1043}
TYPES = dict(stock.TYPES_USED, **SYSTEM, timestamptz=1184)
# These three base types are not composites, ranges, arrays or enums.
# Only the unrestricted and non-array polymorphic inputs can also match.
POLYMORPHIC = set(stock.ROW_INPUT) - {"record"}
SYSTEM_COLUMNS = {27: ("ctid", -1), 28: ("xmin", -2), 29: ("cmin", -3)}


def candidates(rows):
    found = {}
    for ty, argument in SYSTEM.items():
        for r in rows:
            target = r.unary()
            if target != ty and target not in POLYMORPHIC:
                continue
            output = TYPES[r.output]
            result = {"anyelement": argument, "anyarray": ARRAY[argument]}.get(r.output, output)
            require(r.oid and (r.name, argument) not in found, ("competing stock declarations", ty, r))
            found[r.name, argument] = dict(
                name=r.name, argument=argument, oid=r.oid, kind=stock.KINDS[r.kind, r.aggregate],
                input=TYPES[target], output=output, result=result, variadic=bool(r.variadic), many=r.many)
        # There are no outgoing pg_cast rows. Function-style type names
        # can still relabel an identical type or coerce to a string via I/O.
        for name, result in {ty: argument, **STRINGS}.items():
            require((name, argument) not in found, ("cast competes with function", ty, name))
            found[name, argument] = dict(name=name, argument=argument, oid=0, kind="cast", input=argument,
                                         output=result, result=result, variadic=False, many=False)
    require(len(found) == 137, "unexpected system candidate count")
    return dict(sorted(found.items()))


def inventory():
    return candidates(stock.inventory()[0])


def spellings(db):
    rows = db.execute("""
        SELECT proname::text FROM pg_catalog.pg_proc WHERE pronamespace='pg_catalog'::regnamespace
        UNION ALL
        SELECT typname::text FROM pg_catalog.pg_type WHERE typnamespace='pg_catalog'::regnamespace
    """).fetchall()
    names = sorted({name for name, in rows})
    require(len(names) == 3104 and fingerprint(names) == SPELLINGS
            and all(re.fullmatch("[a-zA-Z_0-9]+", name) for name in names), "changed stock spellings")
    return names


def validate_catalog(db):
    require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
    records, types = stock.validate_catalog(db, stock.inventory()[0])
    rows = db.execute("""
        SELECT typname, oid, typtype, typcategory, typbasetype, typelem, typarray
          FROM pg_catalog.pg_type WHERE typnamespace='pg_catalog'::regnamespace ORDER BY oid""").fetchall()
    # OIDs assigned to views' composite row types and arrays can vary.
    categories = sorted((n, k, c) for n, _, k, c, *_ in rows)
    composites = {oid for _, oid, k, *_ in rows if k == "c"}
    stable = [row for row in rows if row[1] not in composites and row[5] not in composites]
    require(fingerprint(categories) == TYPE_CATEGORIES and fingerprint(stable) == STABLE_TYPES,
            "unexpected stock type inventory")
    by_name = {row[0]: row[1:] for row in rows}
    require(all(by_name[n][0] == oid for n, oid in TYPES.items()), "unexpected signature OIDs")
    for ty, oid in SYSTEM.items():
        require(by_name[ty] == (oid, "b", "U", 0, 0, ARRAY[oid])
                and by_name["_" + ty] == (ARRAY[oid], "b", "A", 0, oid, 0), ("system type", ty))
    require({n: oid for n, oid, _, c, *_ in rows if c == "S"} == STRINGS
            and not any(k == "d" for _, k, _ in categories), "unexpected type-name cast")
    casts = db.execute("""
        SELECT castsource, casttarget, castmethod, castcontext, castfunc FROM pg_catalog.pg_cast
         ORDER BY castsource, casttarget""").fetchall()
    implicit = [r[:3] for r in casts if r[3] == "i"]
    require(fingerprint(casts) == CASTS and fingerprint(implicit) == stock.IMPLICIT
            and not any(src in ARRAY for src, *_ in casts), "changed system cast paths")
    return dict(serverVersion=db.info.server_version, verifiedRows=len(records), stockSha256=fingerprint(records),
                verifiedTypes=len(types), typesSha256=fingerprint(types), typeNames=len(rows),
                typeCategoriesSha256=TYPE_CATEGORIES, stableTypes=len(stable), stableTypesSha256=STABLE_TYPES,
                casts=len(casts), castsSha256=CASTS, implicitCasts=len(implicit), implicitSha256=stock.IMPLICIT)


def render(facts):
    header = """import Std

/-! Generated by scripts/generate_postgresql_system_stock.py for PostgreSQL 16.15.
These are stock unary bindings for the ordinary system attributes of type
TID, XID and CID. The calling rule must separately exclude competing
application declarations. OID has outgoing casts and is outside this list. -/
namespace SQLean.VisibleScalar.SystemStock

inductive Kind where
  | scalar | aggregate | ordered | hypothetical | window | cast
  deriving Repr, BEq, DecidableEq

/-- All types are PostgreSQL OIDs. The actual argument determines the
polymorphic result. Input is the effective formal type after variadic
expansion and output is the declared return type. Casts use oid zero. -/
structure Fact where
  name : String
  argument : Nat
  oid : Nat
  kind : Kind
  input : Nat
  output : Nat
  result : Nat
  variadic : Bool
  many : Bool
  deriving Repr, BEq, DecidableEq

def facts : List Fact :=
  ["""
    values = []
    for f in facts.values():
        values.append(f'⟨"{f["name"]}", {f["argument"]}, {f["oid"]}, .{f["kind"]}, '
                      f'{f["input"]}, {f["output"]}, {f["result"]}, '
                      f'{str(f["variadic"]).lower()}, {str(f["many"]).lower()}⟩')
    return header + ",\n   ".join(values) + """]

def lookup (name : String) (argument : Nat) : Option Fact :=
  facts.find? fun f => f.name == name && f.argument == argument

end SQLean.VisibleScalar.SystemStock
"""


def collation(oid):
    if oid == STRINGS["name"]:
        return 950  # C
    return 100 if oid in STRINGS.values() else 0  # database default or non-collatable


def view_witness(db, sql, fact):
    oid, kind, result = fact["oid"], fact["kind"], fact["result"]
    arg = fact["argument"]
    _, attnum = SYSTEM_COLUMNS[arg]
    # Views cannot expose pseudo-types. Preserve the inner node, with its
    # original OID and collation, beneath an outer cast only in these cases.
    wrapped = result in (TYPES["record"], TYPES["cstring"])
    view_sql = sql.replace(" AS v FROM", "::text AS v FROM") if wrapped else sql
    db.execute("CREATE TEMP VIEW system_probe AS " + view_sql)
    tree, = db.execute("""
        SELECT ev_action::text FROM pg_catalog.pg_rewrite
         WHERE ev_class='pg_temp.system_probe'::regclass AND rulename='_RETURN'""").fetchone()
    column = db.execute("""
        SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
         WHERE attrelid='pg_temp.system_probe'::regclass AND attnum=1""").fetchone()
    exposed = STRINGS["text"] if wrapped else result
    require(column == ("v", exposed, collation(exposed)), (sql, column))
    term = tree.rpartition(":targetList ")[2].partition(":override")[0]
    var = f"{{VAR :varno 1 :varattno {attnum} :vartype {arg} :vartypmod -1 :varcollid 0 "
    require(term.count("{VAR ") == 1 and var in term, ("wrong system argument", sql, term))
    coll = collation(result)
    if kind == "cast":
        if arg == result:
            require(":expr " + var in term, ("wrong identity cast", sql, term))
        else:
            require(":expr {COERCEVIAIO :arg " + var in term and
                    f":resulttype {result} :resultcollid {coll} :coerceformat 0 " in term,
                    ("wrong I/O cast", sql, term))
    elif kind == "aggregate":
        require(f"{{AGGREF :aggfnoid {oid} :aggtype {result} :aggcollid {coll} " in term
                and f":aggargtypes (o {arg}) " in term, ("wrong aggregate", sql, term))
    else:
        many = str(fact["many"]).lower()
        require(kind == "scalar" and f"{{FUNCEXPR :funcid {oid} :funcresulttype {result} :funcretset {many} " in term
                and f":funccollid {coll} " in term, ("wrong function", sql, term))
    return dict(name=fact["name"], argument=arg, attribute=attnum, oid=oid, result=result, collation=coll,
                viewType=column[1], viewCollation=column[2])


def validate_calls(db, facts):
    from check_guarded_utility_syntax_cli import describe

    names = spellings(db)
    db.execute("CREATE TABLE public.measurements(i integer)")
    attributes = db.execute("""
        SELECT attname, attnum, atttypid FROM pg_catalog.pg_attribute
         WHERE attrelid='public.measurements'::regclass AND attnum < 0 ORDER BY attnum DESC""").fetchall()
    require(attributes == [("ctid", -1, 27), ("xmin", -2, 28), ("cmin", -3, 29), ("xmax", -4, 28),
                           ("cmax", -5, 29), ("tableoid", -6, 26)], attributes)
    collations = db.execute("""
        SELECT oid, collname FROM pg_catalog.pg_collation WHERE oid IN (100,950) ORDER BY oid""").fetchall()
    require(collations == [(100, "default"), (950, "C")], collations)
    observations, views = [], []
    for arg, (column, _) in SYSTEM_COLUMNS.items():
        for name in names:
            fact = facts.get((name, arg))
            sql = f'SELECT pg_catalog."{name}"({column}) AS v FROM public.measurements'
            with db.transaction(force_rollback=True):
                state, outputs = describe(db, sql)
                observations.append((name, arg, state, outputs))
                if not fact:
                    require(state == "42883", ("unexpected unary match", sql, state))
                elif fact["kind"] in ("window", "ordered", "hypothetical"):
                    require(state == "42809", ("unexpected routine kind", sql, state))
                else:
                    require(state == "00000" and outputs == [("v", fact["result"])],
                            ("unexpected descriptor", sql, state, outputs))
                    views.append(view_witness(db, sql, fact))
    states = Counter(state for _, _, state, _ in observations)
    require(states == {"00000": 110, "42809": 27, "42883": 9175}, states)
    return dict(names=len(names), namesSha256=SPELLINGS, attributes=attributes, collations=collations,
                nativeChecks=len(observations), nativeStates=states, nativeSha256=fingerprint(observations),
                viewChecks=len(views), viewsSha256=fingerprint(views), views=views)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the generated Lean file byte for byte")
    parser.add_argument("--local-bin", type=Path, help="Validate in an isolated PostgreSQL 16.15 cluster")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    rows, names, _ = stock.inventory()
    facts = candidates(rows)
    data = render(facts).encode()
    if args.check and (not GENERATED.exists() or GENERATED.read_bytes() != data):
        raise SystemExit(f"{GENERATED} is stale")
    matches = list(facts.values())
    report = dict(postgresCommit=stock.catalog.COMMIT, sources=stock.catalog.SOURCES,
                  scalarGeneratorSha256=digest(Path(stock.catalog.__file__)), rowGeneratorSha256=digest(Path(stock.__file__)),
                  generatorSha256=digest(Path(__file__)), routineNamesSha256=stock.NAMES_MODULE,
                  rows=len(rows), inventorySha256=fingerprint([astuple(r) for r in rows]),
                  routineNames=len(names), unary=sum(r.unary() is not None for r in rows),
                  arguments=SYSTEM, arrays=ARRAY, stringTypes=STRINGS, candidates=matches,
                  candidatesSha256=fingerprint(matches), kinds=Counter(f["kind"] for f in matches))
    if args.local_bin:
        from check_initial_database_transitions_cli import local_cluster

        with local_cluster(args.local_bin.resolve()) as db, db.transaction(force_rollback=True):
            report.update(validate_catalog(db), postgresSha256=digest(args.local_bin / "postgres"))
            report.update(validate_calls(db, facts))
    if not args.check:
        GENERATED.write_bytes(data)
    report["generatedSha256"] = digest(GENERATED)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"PostgreSQL 16.15 system attributes: {len(rows)} declarations, {len(facts)} unary matches"
          + (f', {report["nativeChecks"]} native checks' if args.local_bin else ""))


if __name__ == "__main__":
    main()
