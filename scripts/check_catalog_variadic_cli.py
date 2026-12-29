#!/usr/bin/env python3
"""Check fixed pg_proc identities, descriptors and routine registration without invoking the calls."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_array_dimensions_cli as arrays
import check_exact_builtins_cli as exact
import generate_postgresql_scalar_catalog as catalog
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def expressions():
    facts = catalog.selected()
    require(catalog.GENERATED.read_text() == catalog.render(facts), "generated catalog changed")
    for fact in facts:
        if not fact.inputs:
            continue
        slots = [i for i, t in enumerate(fact.inputs) if t == "text"]
        for mask in range(1 << len(slots)):
            unknown = {i for bit, i in enumerate(slots) if mask & (1 << bit)}
            operands = ["'example'" if i in unknown else f"CAST(NULL AS {exact.SQL_TYPES.get(t, t.upper())})"
                        for i, t in enumerate(fact.inputs)]
            operands[-1] = "VARIADIC " + operands[-1]
            yield fact, mask, f"pg_catalog.{fact.name}({', '.join(operands)})"


def cases():
    for fact, mask, expr in expressions():
        typ = exact.SQL_TYPES.get(fact.output, fact.output.upper()).split("(")[0]
        if fact.output == "timestamptz":
            typ = "TIMESTAMP WITH TIME ZONE"
        elif fact.output == "timetz":
            typ = "TIME WITH TIME ZONE"
        for kind, sql in arrays.programs(typ, expr):
            if kind != "do":
                yield fact, mask, kind, sql


SOURCES = "7a5c8559bd0c33f4ac89908b5fb364669de06c1b50e431544651cc522cb12f7f"
SYNTAX = "d350671a2f050835b0611529d3386699c4827d4c87cd39c8efaba266f3e4af83"


def declarations(db, items):
    facts = {fact.oid: fact for fact, *_ in items}
    names = sorted({fact.name for fact in facts.values()})
    require(len(names) == 736 and len(facts) == 869, "nonempty generated signatures")
    rows = db.execute("""
        SELECT oid, proname, ARRAY(SELECT typname FROM unnest(proargtypes) WITH ORDINALITY x(t,i)
                                  JOIN pg_type ON oid=x.t ORDER BY i),
               (SELECT typname FROM pg_type WHERE oid=prorettype), prokind, proretset,
               proargmodes, provariadic::int, pronargdefaults
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
        ORDER BY oid""", (names,)).fetchall()
    require(all(row[-2:] == (0, 0) for row in rows), "competing variadic or defaulted declaration")
    require(not db.execute("""SELECT typname FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace
                              AND typname=ANY(%s)""", (names,)).fetchall(), "type-name competitor")
    by_oid = {oid: values for oid, *values in rows}
    for oid, f in facts.items():
        require(by_oid[oid][:6] == [f.name, list(f.inputs), f.output, 'f', False, None], (oid, by_oid[oid], f))
    return fingerprint(rows)


def observe(db, kind, sql, fact):
    # Never select from the views or call a routine. Some pg_catalog
    # functions observe the environment or access server files.
    with db.transaction(force_rollback=True):
        if kind != "select":
            db.execute(sql)
            return None
        db.execute("CREATE TEMP VIEW exact_scalar_probe AS " + sql)
        result = db.execute("""
            SELECT substring(r.ev_action::text FROM ':funcid ([0-9]+)')::integer,
                   a.attname,t.typname,a.atttypmod,c.collname
              FROM pg_rewrite r JOIN pg_attribute a ON a.attrelid=r.ev_class
              JOIN pg_type t ON t.oid=a.atttypid
              LEFT JOIN pg_collation c ON c.oid=a.attcollation
              WHERE r.ev_class='pg_temp.exact_scalar_probe'::regclass AND r.rulename='_RETURN'
                AND a.attnum>0 AND NOT a.attisdropped""").fetchall()
        require(len(result) == 1 and result[0][:4] == (fact.oid, 'v', fact.output, -1), (sql, result, fact))
        return result[0]


def oracle(bins, items, syntax):
    require(fingerprint([q for *_, q in items]) == SOURCES and fingerprint(syntax) == SYNTAX, "catalog cases changed")
    observations = []
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone()
                == ("on",), "unexpected PostgreSQL settings")
        signatures = declarations(db, items)
        for (fact, _, kind, sql), (_, rendered) in zip(items, syntax, strict=True):
            observed = observe(db, kind, sql, fact)
            require(observe(db, kind, rendered, fact) == observed, (sql, rendered))
            observations.append(observed)
    return signatures, observations


SIGNATURES = "c02af69ec537fed425323ba233d1a060cd449258b468e62c05572fcd3b802730"
NATIVE = "659f7996cc076cf0e8a88981b2026799ad0e58c76bb2b8de2834bf9aeed5e4fe"
PRIOR = "9d5e3461028d3794171e59ad1da6e62289a3cf0b456451b40e7bd1859a9c5335"
BEFORE = {
    "fresh": {"source": "227a63e6875208abc7eabe26c22a1464fd7bfbd34573ee334840e6f82334c817",
              "canonical": "a2fec2a7e4c03b818b24a20dd477ffff333d53cc3f16fdb7d29da17a8fd43105"},
    "explicit": dict.fromkeys(("source", "canonical"),
                              "fffc0601d3dc372bba05568622777aebe9bd8d26f73097c4a7fa3505ef000947"),
}


def check_rows(items, rows, observed, before):
    stages = Counter()
    for i, ((fact, _, kind, sql), row, view) in enumerate(zip(items, rows, observed, strict=True)):
        result = row["static"]
        prev = before[i]["static"] if before else None
        if kind.startswith("plpgsql"):
            require(result["status"] == "valid" and result["bodyAssurance"]["stage"] == "plpgsql-body", sql)
            if prev:
                require({k: v for k, v in prev.items() if k != "bodyAssurance"} ==
                        {k: v for k, v in result.items() if k != "bodyAssurance"}, ("registration changed", sql))
                prev = prev["bodyAssurance"]
            result = result["bodyAssurance"]
        require(result["status"] == "valid" and not result.get("diagnostic"), (sql, result))
        if kind == "select":
            expected = dict(name="v", type=exact.LABELS[fact.output], nullable=True)
            require(result["typePrecision"] == "exact" and result["outputColumns"] == [expected] and
                    result["outputCollations"] == [view[-1]], (sql, result, view))
        retained = fact.name in {"jsonb_delete_path", "jsonb_exists", "jsonb_object", "jsonb_pretty",
                                 "jsonb_strip_nulls", "string_to_array"}
        if prev:
            if retained:
                require(prev == result, ("changed earlier result", sql))
            else:
                require(prev["status"] == "unsupported" and prev["diagnostic"]["code"] == "pg_scalar_operands",
                        ("unexpected prior report", sql, prev))
        stages[kind + ("/retained" if retained else "/resolved")] += 1
    require(len(stages) == 14 and all(v == (19 if k.endswith("/retained") else 1334)
                                      for k, v in stages.items()), stages)
    return stages


def run(args, path):
    binary = args.binary.resolve()
    start = digest(binary)
    if args.prior_binary:
        require(digest(args.prior_binary) == PRIOR, "wrong prior parser")
    items = list(cases())
    sources = [sql for *_, sql in items]
    require(len(items) == len(set(sources)) == 9471 and fingerprint(sources) == SOURCES, "catalog sample")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        profiles[mode] = {}
        forms = sources
        for spelling in ("source", "canonical"):
            rows = typed(binary, path, forms, schema)
            syntax = [(r["ast"], r["canonical"]) for r in rows]
            require([r["source"] for r in rows] == [q.removesuffix(";") for q in forms] and
                    fingerprint(syntax) == SYNTAX, (mode, spelling))
            if mode == "fresh" and spelling == "source":
                ids, observations = oracle(args.local_bin, items, syntax)
                require(ids == SIGNATURES and fingerprint(observations) == NATIVE, "native descriptor drift")
            prior = None
            if args.prior_binary:
                prior = typed(args.prior_binary, path, forms, schema)
                require([(r["ast"], r["canonical"]) for r in prior] == syntax and
                        fingerprint([r["static"] for r in prior]) == BEFORE[mode][spelling], (mode, spelling))
            stages = check_rows(items, rows, observations, prior)
            profiles[mode][spelling] = dict(stages=stages, reportsSha256=fingerprint([r["static"] for r in rows]),
                                            priorReportsSha256=BEFORE[mode][spelling])
            forms = [r["canonical"] for r in rows]
    require(digest(binary) == start and (not args.prior_binary or digest(args.prior_binary) == PRIOR), "parser changed")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (arrays, exact, catalog)},
                postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                signaturesSha256=SIGNATURES, syntaxSha256=SYNTAX, sourcesSha256=SOURCES, nativeSha256=NATIVE,
                names=736, signatures=869, programs=len(items), descriptorsPerSpelling=1353,
                registrationsPerSpelling=8118, callsPerSpelling=0, profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = run(args, Path(folder) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["programs"], "catalog programs,", report["signatures"], "fixed overloads,",
          report["registrationsPerSpelling"], "registrations per spelling")
