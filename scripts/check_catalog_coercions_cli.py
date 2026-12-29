#!/usr/bin/env python3
"""Check simultaneous implicit conversions for the generated PostgreSQL 16.15 scalar catalog.

Deduplicate the Cartesian products before asking PostgreSQL which overload wins.
Only analyze temporary views in the private cluster. Never invoke the functions.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_postgresql_scalar_catalog as catalog
from audit_scalar_catalog_casts import observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_exact_builtins_cli import LABELS, SQL_TYPES
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_raw_actions_cli import digest

FIXTURE = ROOT / "fixtures/functions/catalog_coercions.tsv"
INVENTORY = "831820d7a14c8d4d15877cb19856c451f76f8e7a9aaca5460203020f22864f71"
SELECTIONS = "bf033b863f7a4bd7c7ebffc29fa16d98c205c0d9cfa0becabd5e2e484c70b63d"
SOURCES = "8ee2c8a273eef1de223770ed32a9b3b567d25bcc548c7f684bac128f622e87a8"
SYNTAX = "1519a26b7c37b9dda4d7d308575a2ed35209fb0b7449bfc931e30c3c1af27029"
DESCRIPTORS = "dfb51277dc010e25ec2ebdce135c38e14fade58bd66483921f5bb33ab75ac939"
BEFORE = {
    "fresh": "11535351dff94215c219897292fcef6b2d9e9a4a6538d985bcabba27f1f20763",
    "explicit": "b0dd84880b922188c70bc9625c136196b9e22d35a7b6462c22628d8894eecab4",
}


def check_type_preferences(db):
    """Verify the catalog categories used to resolve unknown inputs."""
    categories = {
        "N": "int2 int4 int8 numeric float4 float8 oid",
        "S": "name text bpchar varchar",
        "B": "bool",
        "D": "date time timetz timestamp timestamptz",
        "T": "interval",
        "V": "bit varbit",
        "U": "bytea json jsonb uuid xid",
    }
    preferred = {"float8", "oid", "text", "bool", "timestamptz", "interval", "varbit"}
    expected = {name: (category, name in preferred)
                for category, names in categories.items() for name in names.split()}
    require(expected.keys() == set(catalog.LEAN_TYPE) | {"oid", "xid"}, "changed type universe")
    expected.update({"_" + name: ("A", False) for name in catalog.LEAN_TYPE})
    rows = db.execute("""
        SELECT typname, typcategory, typispreferred FROM pg_type
        WHERE typnamespace='pg_catalog'::regnamespace AND typname=ANY(%s)""", (list(expected),)).fetchall()
    require({name: (category, preference) for name, category, preference in rows} == expected,
            "changed pg_type categories or preferences")
    edges = db.execute("""
        SELECT a.typname, b.typname FROM pg_cast c
        JOIN pg_type a ON c.castsource=a.oid JOIN pg_type b ON c.casttarget=b.oid
        WHERE c.castcontext='i' AND a.typname=ANY(%s) AND b.typname IN ('oid','xid')""",
                       (list(catalog.LEAN_TYPE),)).fetchall()
    require(set(edges) == {(source, "oid") for source in ("int2", "int4", "int8")},
            ("changed implicit OID or XID inputs", edges))


def inventory(db):
    facts = catalog.selected()
    require(db.info.server_version == 160015 and catalog.GENERATED.read_text() == catalog.render(facts),
            "wrong source or server")
    check_type_preferences(db)
    names = sorted({f.name for f in facts})
    rows = db.execute("""
        SELECT p.oid, p.proname, ARRAY(SELECT typname FROM unnest(p.proargtypes) WITH ORDINALITY x(t,i)
                                     JOIN pg_type ON oid=x.t ORDER BY i),
               t.typname, p.prokind, p.proretset, p.proargmodes, p.provariadic::int, p.pronargdefaults
        FROM pg_proc p JOIN pg_type t ON t.oid=p.prorettype
        WHERE p.pronamespace='pg_catalog'::regnamespace AND p.proname=ANY(%s) ORDER BY p.oid""",
                      (names,)).fetchall()
    require(len(rows) == 958 and all(r[-2:] == (0, 0) for r in rows), "changed fixed signatures")
    catalog.validate_nullable_inventory(rows)
    by_oid = {oid: row for oid, *row in rows}
    for f in facts:
        require(by_oid[f.oid][:6] == [f.name, list(f.inputs), f.output, "f", False, None], f)
    types = sorted(catalog.LEAN_TYPE)
    casts = db.execute("""
        SELECT a.typname, b.typname, c.castmethod FROM pg_cast c
        JOIN pg_type a ON c.castsource=a.oid JOIN pg_type b ON c.casttarget=b.oid
        WHERE c.castcontext='i' AND c.castsource<>c.casttarget AND a.typname=ANY(%s)
          AND b.typname=ANY(%s) ORDER BY a.typname, b.typname""", (types, types)).fetchall()
    choices = {t: {t} for t in types}
    for source, target, _ in casts:
        choices[target].add(source)
    # Array coercion follows the element coercion, without transitive scalar casts.
    choices.update({"_" + t: {"_" + x for x in xs} for t, xs in choices.items()})
    vectors = sorted({(f.name, len(f.inputs), actual) for f in facts
                      for actual in product(*(choices[t] for t in f.inputs))})
    return {f.oid: f for f in facts}, vectors, fingerprint([rows, casts])


def type_sql(t):
    return type_sql(t[1:]) + "[]" if t.startswith("_") else SQL_TYPES.get(t, t.upper())


def cases(vectors):
    for name, _, actual in vectors:
        args = [f"CAST(NULL AS {type_sql(t)})" for t in actual]
        yield name, actual, f"SELECT pg_catalog.{name}({', '.join(args)}) AS v"
        if args:
            args[-1] = "VARIADIC " + args[-1]
            yield name, actual, f"SELECT pg_catalog.{name}({', '.join(args)}) AS v"


def fixture(facts, items, observations):
    selected = {}
    for (name, actual, sql), row in zip(items, observations, strict=True):
        state, oid, result, mod, _ = row
        if state == "00000":
            f = facts.get(oid)
            require(f and (f.name, len(f.inputs), f.output, -1) == (name, len(actual), result, mod), (sql, row))
        else:
            require(state == "42725" and oid is None, (sql, row))
        require(selected.setdefault((name, actual), row) == row, ("different marked call", sql))
    require(set(facts) == {r[1] for r in observations if r[1]}, "uncovered pg_proc signature")
    lines = ["name\targuments\tselectedInputs\tresult\toid"]
    for (name, actual), (_, oid, result, _, _) in selected.items():
        # The 24 calls with zero arguments have no conversion or VARIADIC form.
        if actual:
            fields = [",".join(facts[oid].inputs), result, str(oid)] if oid else ["-"] * 3
            lines.append("\t".join([name, ",".join(actual), *fields]))
    return "\n".join(lines) + "\n"


def replay(binary, path, forms, schema, syntax_sha=SYNTAX):
    # Bound peak memory by discarding each batch of typed trees after hashing.
    syntax, canonical, reports = [], [], []
    for i in range(0, len(forms), 512):
        batch = forms[i:i + 512]
        for sql, row in zip(batch, typed(binary, path, batch, schema), strict=True):
            require(row["source"] == sql.removesuffix(";"), ("source mismatch", sql))
            syntax.append(fingerprint((row["ast"], row["canonical"])))
            canonical.append(row["canonical"])
            reports.append(row["static"])
    require(fingerprint(syntax) == syntax_sha, "typed AST or canonical SQL drift")
    return canonical, reports


def check(forms, reports, observations, prior):
    counts, changes = Counter(), Counter()
    for i, (sql, r, view) in enumerate(zip(forms, reports, observations, strict=True)):
        code = r.get("diagnostic", {}).get("code")
        if view[0] == "00000":
            require(r["status"] == "valid" and code is None and r.get("outputCollations") == [view[4]] and
                    r.get("outputColumns") == [dict(name="v", type=LABELS[view[2]], nullable=True)], (sql, r, view))
        else:
            require(r["status"] == "invalid" and code == "postgresql.42725", (sql, r, view))
        counts[r["status"]] += 1
        if prior is not None:
            old = prior[i]
            if old["status"] == "unsupported":
                changes[old["diagnostic"]["code"] + "->" + r["status"]] += 1
            else:
                require(all(old.get(k) == r.get(k) for k in ("status", "outputColumns", "outputCollations")) and
                        old.get("diagnostic", {}).get("code") == code, ("prior decision changed", sql, old, r))
                changes["retained/" + r["status"]] += 1
    result = dict(counts=counts, reportsSha256=fingerprint(reports))
    if prior is not None:
        result.update(priorCounts=Counter(r["status"] for r in prior), transitions=changes,
                      priorReportsSha256=fingerprint(prior))
    return result


def profile(mode, options, directory, sources, observations, syntax_sha=SYNTAX, before=BEFORE):
    path = directory / (mode + ".json")
    schema = None if mode == "fresh" else dict(tables=[])
    forms, results = sources, {}
    for spelling in ("source", "canonical"):
        canonical, reports = replay(options.binary, path, forms, schema, syntax_sha)
        earlier = None
        if options.prior_binary:
            _, earlier = replay(options.prior_binary, path, forms, schema, syntax_sha)
            require(fingerprint(earlier) == before[mode], ("prior report drift", mode, spelling))
        results[spelling] = check(forms, reports, observations, earlier)
        forms = canonical
    require(results["source"] == results["canonical"], ("static spelling drift", mode))
    return results, forms


def run(options, directory):
    binary, prior = options.binary, options.prior_binary
    h, before = digest(binary), digest(prior) if prior else None
    with local_cluster(options.local_bin) as db:
        facts, vectors, inventory_hash = inventory(db)
        items = list(cases(vectors))
        sources = [sql for *_, sql in items]
        require(inventory_hash == INVENTORY and len(vectors) == 14848 and len(items) == len(set(sources)) == 29672 and
                fingerprint(sources) == SOURCES and digest(FIXTURE) == SELECTIONS, "catalog case drift")
        observations = [observe(db, sql) for sql in sources]
        require(fingerprint(observations) == DESCRIPTORS and fixture(facts, items, observations) == FIXTURE.read_text(),
                "native descriptor or pg_proc selection drift")
        with ThreadPoolExecutor(max_workers=2) as pool:
            runs = {mode: pool.submit(profile, mode, options, directory, sources, observations)
                    for mode in ("fresh", "explicit")}
            profiles = {mode: task.result()[0] for mode, task in runs.items()}
        canonical = runs["fresh"].result()[1]
        require(canonical == runs["explicit"].result()[1], "different canonical spellings")
        for sql, view in zip(canonical, observations, strict=True):
            require(observe(db, sql) == view, ("native spelling drift", sql, view))
    require(digest(binary) == h and (not prior or digest(prior) == before), "changed parser")
    return dict(binarySha256=h, priorBinarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(options.local_bin / "postgres"), signatures=len(facts),
                names=len({f.name for f in facts.values()}), argumentVectors=len(vectors), programs=len(items),
                inventorySha256=inventory_hash, fixtureSha256=SELECTIONS, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=DESCRIPTORS, native=Counter(o[0] for o in observations), profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        result = run(args, Path(temp))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    for mode, data in result["profiles"].items():
        print(result["programs"], mode, data["source"]["counts"], data["source"].get("transitions", {}))
