#!/usr/bin/env python3
"""Cross-check visible routine selection under every additional stock name.

Analyze temporary views to inspect the function OID selected by PostgreSQL
for each spelling and path. Neither stock nor application functions execute.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_postgresql_visible_routines as catalog
from check_assurance_cli import EXE
from check_catalog_coercions_cli import type_sql
from check_domain_production_pairs_cli import typed
from check_exact_builtins_cli import LABELS
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PATHS, PROFILE, sql_name

INVENTORY = "4524690795b8cd19456d7783da180ac4fe5a88f6fece13026980bcc3a0be3223"
PRIOR = "3c687bba3005a627e3476e05c0b2b8924c17d0db5ffaad38248db2faa5755f29"
SOURCES = "b694d887986bf7d2451f7286b6a375b2320078a4599b38c8a1afb949acc1d50c"
SYNTAX = "7306a96f41126ddd129714465e94dfaf53f2cba29cef3a465896a2a497b528ff"
PRIOR_REPORTS = "cd687ab4123ae5c8aa75a4f534922614f5db37a4537b2be2256c1fc9769cb596"
NATIVE = "6c335e757f296be7a85661a9a7978593c5e62ce057ca4d36901e918065963d5c"


@dataclass(frozen=True)
class Case:
    stock: catalog.Fact
    inputs: tuple[str, ...]
    output: str
    ddl: str
    marked: bool
    sql: str


def substitute(t):
    # These are competing concrete signatures, not inferred bindings for
    # polymorphic routines. E.g. smallint need not belong to an enum type.
    if t in ("anyarray", "anycompatiblearray"):
        return "_int2"
    if t == "anymultirange":
        return "int4"
    return "int2" if t in catalog.PSEUDO else t


def cases():
    for fact, _ in catalog.declarations():
        inputs = tuple(map(substitute, fact.inputs))
        declared = list(map(type_sql, inputs))
        variadic = fact.variadic == "text"
        if variadic:
            declared[-1] = "VARIADIC " + declared[-1]
        target, body = ("int4", "1") if fact.output == "bool" else ("bool", "true")
        ddl = (f'CREATE FUNCTION public."{fact.name}"({", ".join(declared)}) RETURNS {type_sql(target)} '
               f'LANGUAGE SQL AS $$SELECT {body}$$')
        for marked in ([False, True] if inputs else [False]):
            # Expand two keys so jsonb_delete(jsonb,text) is not also exact.
            actual = inputs[:-1] + ("text", "text") if variadic and not marked else inputs
            args = [f"CAST(NULL AS {type_sql(t)})" for t in actual]
            if marked:
                args[-1] = "VARIADIC " + args[-1]
            sql = f'SELECT "{fact.name}"({", ".join(args)}) AS v'
            yield Case(fact, inputs, target, ddl, marked, sql)
            if "oid" in inputs:
                yield Case(fact, inputs, target, ddl.replace("OID", "pg_catalog.oid"), marked,
                           sql.replace("OID", "pg_catalog.oid"))


def replay(binary, path, items, search):
    contexts = [dict(tables=[], routineRegistry=dict(searchPath=search, definitions=[case.ddl]))
                for case in items]
    sources = [case.sql for case in items]
    schema = dict(statementContexts=contexts)
    rows = typed(binary, path, sources, schema)
    syntax = fingerprint([(r["ast"], r["canonical"]) for r in rows])
    canonical = [r["canonical"] for r in rows]
    rendered = typed(binary, path, canonical, schema)
    for sql, a, b in zip(sources, rows, rendered, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("rendering changed", sql))
    return syntax, canonical, [r["static"] for r in rows]


def spelling(t):
    return spelling(t[1:]) + "[]" if t.startswith("_") else sql_name(t)


def view(db, sql, case, search, app_oid):
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO " + ", ".join(search))
        db.execute("CREATE TEMP VIEW observed_call AS " + sql)
        row, = db.execute("""
            SELECT ns.nspname, p.oid,
                   ARRAY(SELECT t.typname FROM pg_catalog.unnest(p.proargtypes) WITH ORDINALITY x(typ,i)
                          JOIN pg_catalog.pg_type t ON t.oid=x.typ ORDER BY i),
                   t.typname, a.atttypmod, c.collname, v.typname, pg_catalog.current_schemas(true)
              FROM pg_catalog.pg_rewrite r
              CROSS JOIN LATERAL pg_catalog.regexp_matches(r.ev_action::text, ':funcid ([0-9]+)', 'g') f(id)
              JOIN pg_catalog.pg_proc p ON p.oid=f.id[1]::oid
              JOIN pg_catalog.pg_namespace ns ON ns.oid=p.pronamespace
              JOIN pg_catalog.pg_attribute a ON a.attrelid=r.ev_class
              JOIN pg_catalog.pg_type t ON t.oid=a.atttypid AND t.oid=p.prorettype
              LEFT JOIN pg_catalog.pg_collation c ON c.oid=a.attcollation
              LEFT JOIN pg_catalog.pg_type v ON v.oid=p.provariadic
             WHERE r.ev_class='pg_temp.observed_call'::regclass AND r.rulename='_RETURN'
               AND p.proname=%s AND p.prokind='f' AND NOT p.proretset
               AND a.attnum>0 AND NOT a.attisdropped AND a.attname='v'""", (case.stock.name,)).fetchall()
    schema, oid, args, output, typmod, coll, variadic, path = row
    actual = [s for s in path if not s.startswith("pg_temp_")]
    stock = search == ["public"] and case.stock.inputs == case.inputs
    winner = ("pg_catalog", case.stock.oid, case.stock.output) if stock else ("public", app_oid, case.output)
    require((schema, oid, output) == winner and args == list(case.inputs) and typmod == -1
            and actual == (["pg_catalog", "public"] if search == ["public"] else search)
            and variadic == ("text" if case.stock.variadic == "text" else None), (case, sql, row, winner))
    binding = dict(name=case.stock.name, schema=schema, inputs=list(map(spelling, args)), searchPath=actual,
                   stockOid=oid if stock else None, result=spelling(output), kind="function",
                   variadicNotation=case.marked)
    if variadic:
        binding["variadic"] = dict(element=spelling(variadic), expanded=0 if case.marked else 2)
    return binding, LABELS.get(output, output), coll


def native(db, items, canonical):
    results = {mode: [] for mode in PATHS}
    for case, rendered in zip(items, canonical, strict=True):
        with db.transaction(force_rollback=True):
            db.execute(case.ddl)
            app_oid, = db.execute("""
                SELECT oid FROM pg_catalog.pg_proc
                 WHERE pronamespace='public'::regnamespace AND proname=%s""", (case.stock.name,)).fetchone()
            for mode, search in PATHS.items():
                a, b = [view(db, text, case, search, app_oid) for text in (case.sql, rendered)]
                require(a == b, ("canonical binding changed", case.sql, rendered, a, b))
                results[mode].append(a)
    return results


# Reconstruct the baseline without requiring CI to install another binary.
# Full prior and native fingerprints cover every statement in order on both paths.
FIXED = {"jsonb_delete_path", "jsonb_exists", "jsonb_object", "jsonb_pretty",
         "jsonb_strip_nulls", "string_to_array"}
BASIC = set("""
array_sample array_shuffle concat concat_ws format hash_array hash_array_extended
json_build_array json_build_object jsonb_build_array jsonb_build_object make_interval
num_nonnulls num_nulls parse_ident pg_terminate_backend pg_typeof trim_array
""".split())
NONNULL = {"concat", "json_build_array", "json_build_object", "jsonb_build_array", "jsonb_build_object",
           "num_nonnulls", "num_nulls", "pg_typeof"}


def previous(case, current):
    f = case.stock
    if f.name in FIXED:
        # These are the fixed declarations already handled by the previous
        # resolver. The prior digest pins the entire binding and descriptor.
        return current
    base = dict(assurance="declarative", profile="sqlean-basic-select-v0.37")
    status = "unsupported"
    if f.name in catalog.ARRAY_JSON:
        code = "function_signature"
        message = "An array or JSON function has a competing signature on the supplied search path"
    elif f.name == "satisfies_hash_partition" and " AS OID)" in case.sql:
        code = "cast_type"
        message = "Cast target is outside the concrete PostgreSQL scalar profile"
    elif case.marked and f.variadic == "any" and f.name in BASIC:
        status, code = "invalid", "postgresql.42804"
        message = "PostgreSQL rejects the signature, operand type or literal input for this expression"
    elif case.marked and f.name != "format":
        code = "pg_scalar_operands"
        message = "Additional PostgreSQL type or literal conversion evidence is required"
    elif f.name in BASIC or f.name.startswith("jsonb_path_"):
        typ = "smallint[]" if f.output == "anyarray" else LABELS.get(f.output, f.output)
        column = dict(name="v", type=typ, nullable=f.name not in NONNULL)
        collation = "default" if f.output in ("text", "_text") else None
        return dict(base, catalogUnchanged=True, evidence="declarative-derivation", status="valid",
                    typePrecision="exact", outputColumns=[column], outputCollations=[collation])
    else:
        code = "function_signature"
        message = "User-defined functions and other built-ins require a separate signature profile"
    return dict(base, status=status, evidence="none", diagnostic=dict(code=code, message=message))


def verify(mode, items, observations, reports, prior):
    counts = Counter()
    for case, observation, report, old in zip(items, observations, reports, prior, strict=True):
        binding, typ, coll = observation
        require(report["status"] == "valid" and report["profile"] == PROFILE
                and report["typePrecision"] == "exact" and report["catalogUnchanged"]
                and report["evidence"] == "declarative-derivation" and report["assurance"] == "declarative"
                and report["externalConditions"] and "diagnostic" not in report
                and report["visibleRoutine"] == binding, (mode, case.sql, binding, report))
        column, = report["outputColumns"]
        require(column["name"] == "v" and column["type"] == typ and report["outputCollations"] == [coll]
                and isinstance(column["nullable"], bool)
                and (binding["stockOid"] is not None or column["nullable"]), (mode, case.sql, observation, report))
        if old["status"] == "unsupported":
            counts["resolved"] += 1
        elif old["status"] == "invalid":
            counts["correctedRejection"] += 1
        elif old["outputColumns"][0]["type"] != typ:
            counts["correctedType"] += 1
        else:
            require(old["outputColumns"] == [column] and old["outputCollations"] == [coll],
                    ("retained descriptor changed", mode, case.sql, old, report))
            counts["retainedBinding" if "visibleRoutine" in old else "retainedDescriptor"] += 1
    return dict(valid=len(items), transitions=counts, reportsSha256=fingerprint(reports))


def check(binary, bins, path, prior_binary=None):
    before = digest(binary)
    items = list(cases())
    sources = fingerprint([(x.stock.oid, x.ddl, x.sql) for x in items])
    require(sources == SOURCES and len(items) == len({c.sql for c in items}) == 388, "source inventory changed")
    reports, prior = {}, {}
    if prior_binary:
        require(digest(prior_binary) == PRIOR, "unexpected prior binary")
    for mode, search in PATHS.items():
        syntax, canonical, reports[mode] = replay(binary, path, items, search)
        require(syntax == SYNTAX, "typed syntax changed")
        prior[mode] = [previous(c, r) for c, r in zip(items, reports[mode], strict=True)]
        if prior_binary:
            require(replay(prior_binary, path, items, search) == (syntax, canonical, prior[mode]),
                    ("earlier reports or syntax changed", mode))
    if prior_binary:
        require(digest(prior_binary) == PRIOR, "prior binary changed")
    require(fingerprint(prior) == PRIOR_REPORTS, "earlier reports changed")
    with local_cluster(bins) as db:
        rows = catalog.validate_inventory(db)
        require(fingerprint(rows) == INVENTORY, "stock routine inventory changed")
        observations = native(db, items, canonical)
    require(fingerprint(observations) == NATIVE, "native procedure choice or descriptor changed")
    groups = catalog.inventory()
    concrete = {f.oid for fs in groups.values() for f in fs}
    implicit = [b["stockOid"] for b, _, _ in observations["implicit"] if b["stockOid"] is not None]
    require(set(implicit) == concrete and {c.stock.name for c in items} == groups.keys()
            and {c.stock.oid for c in items} == {r[0] for r in rows}
            and all(b["schema"] == "public" for b, _, _ in observations["publicFirst"]),
            "incomplete concrete collisions, name coverage, or path reversal")
    result = {mode: verify(mode, items, observations[mode], reports[mode], prior[mode]) for mode in PATHS}
    require(before == digest(binary), "parser changed during checks")
    return dict(binarySha256=before, priorBinarySha256=PRIOR, priorReportsSha256=PRIOR_REPORTS,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"), serverVersion=160015,
                generatorSha256=digest(Path(catalog.__file__)), stockSha256=digest(catalog.GENERATED),
                inventorySha256=INVENTORY, sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                stockRows=len(rows), signatures=len({(x.stock.name, x.inputs) for x in items}), names=len(groups),
                concreteSignatures=len(concrete), polymorphicSignatures=len(rows) - len(concrete),
                pathFlips=len(implicit), bothApplication=len(items) - len(implicit),
                programs=len(items), marked=sum(c.marked for c in items), paths=PATHS, contexts=len(items) * len(PATHS),
                typedChecks=2 * len(items) * len(PATHS), nativeChecks=2 * len(items) * len(PATHS), profiles=result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = check(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json",
                       opts.prior_binary)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "additional routine contexts", {k: v["transitions"] for k, v in report["profiles"].items()})
