#!/usr/bin/env python3
"""Compare supplied table row casts with PostgreSQL 16.15 and a live structured type registry."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import describe
from check_required_types_cli import CLOSED, inspect as missing_type
from check_sql_polymorphic_families_cli import assurance
from check_structured_types_cli import snapshot


PROFILE = "sqlean-pg16-supplied-composite-casts-v0.1"
CONTEXTS = "b4780c18543ca740f91f8482cc5f5a86f8d8ee485b86e75b219480e1940ff13e"
NATIVE = "dc199f2ec48684f3ca89b988c7537f32df800889b633984f0fc6082bf515f2c2"
SYNTAX = "755492d2977f8ee9e89c217ba5ccbd1a4f53abe7bdbe7690c94a2146a49dd302"
RETAINED = "07ed8e6bddf47fdbc86c58a64569b7e5e27f07bdd8e9cdfe9209069fec4f5eab"
PRIOR = "393e2956df7fd9076870c922b1da428b15b9db6961844e2bb32182425ffcb46d"
FIXTURE = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/create_view.sql"
UPSTREAM = FIXTURE.read_text().splitlines()[668]
TABLES = {
    "int8_tbl": {"q1": "bigint", "q2": "bigint"},
    "int8_copy": {"q1": "bigint", "q2": "bigint"},
    "int4_tbl": {"f1": "int"},
    "flags": {"enabled": "boolean", "label": "text"},
}
TYPES = {
    "nestedcomposite": ["int8_tbl"],
    "doublewrap": ["int8_tbl", "int8_tbl"],
    "copywrap": ["int8_copy"],
    "intwrap": ["int4_tbl"],
    "flagwrap": ["flags"],
    "flagpair": ["flags", "flags"],
}
SCHEMA = dict(tables=[
    dict(name=table, columns=[dict(name=n, type=t, nullable=True) for n, t in fields.items()])
    for table, fields in TABLES.items()
])


def setup(db):
    require(UPSTREAM == "select row(i.*::int8_tbl)::nestedcomposite from int8_tbl i;", UPSTREAM)
    db.execute("SET search_path = public")
    for table, fields in TABLES.items():
        columns = ", ".join(f"{n} {t}" for n, t in fields.items())
        db.execute(f"CREATE TABLE public.{table} ({columns})")


def install(db):
    for name, types in TYPES.items():
        columns = ", ".join(f"{label} public.{t}" for label, t in zip("xy", types))
        db.execute(f"CREATE TYPE public.{name} AS ({columns})")


def inventory(db):
    # Use the structured DDL inventory, moving both its pg_type and
    # pg_class filters to the fixture schema. Only relkind=c carries
    # a standalone layout. The table row identities come from pg_type.
    names = set(TABLES) | set(TYPES) | {"unavailable"}
    builtin = {"int4", "int8", "bool", "text"}
    query = snapshot(names | builtin, builtin, names, collations=("C", "default"))
    query = query.replace("('app','later')", "('public')").replace(
        "('app'::regnamespace,'later'::regnamespace)", "('public'::regnamespace)")
    state = db.execute(query).fetchone()[0]
    return dict(SCHEMA, structuredTypeState=state)


def valid():
    yield UPSTREAM, "nestedcomposite"
    yield "SELECT ROW(int8_tbl)::nestedcomposite FROM int8_tbl", "nestedcomposite"
    yield "SELECT ROW(i)::nestedcomposite FROM int8_tbl i", "nestedcomposite"
    yield "SELECT CAST(ROW(i) AS public.nestedcomposite) AS v FROM public.int8_tbl AS i", "nestedcomposite"
    yield "SELECT ROW(i, i.*::int8_tbl)::doublewrap AS v FROM int8_tbl i", "doublewrap"
    yield "SELECT ROW(i.*::public.int8_tbl, i)::public.doublewrap FROM public.int8_tbl AS i", "doublewrap"
    yield "SELECT ROW(i::int8_tbl)::nestedcomposite FROM int8_tbl i", "nestedcomposite"
    yield "SELECT ROW(q1.*::int8_tbl)::nestedcomposite FROM int8_tbl q1", "nestedcomposite"
    yield "SELECT ROW(i)::nestedcomposite AS v FROM int8_tbl AS i(col1, col2)", "nestedcomposite"
    yield ("SELECT ROW(i)::nestedcomposite AS v, ROW(i,i.*::int8_tbl)::doublewrap AS w FROM int8_tbl i",
           ["nestedcomposite", "doublewrap"])
    for outer, fields in TYPES.items():
        inner = fields[0]
        for qualified, term in [(False, "v"), (False, f"v.*::{inner}"), (True, f"v.*::public.{inner}")]:
            ns = "public." if qualified else ""
            args = ", ".join([term] * len(fields))
            yield f"SELECT ROW({args})::{ns}{outer} AS wrapped FROM {ns}{inner} AS v", outer


BOUNDARY = [
    ("SELECT ROW(i)::unavailable FROM int8_tbl i", "42704"),
    ("SELECT ROW(i.*::unavailable)::nestedcomposite FROM int8_tbl i", "42704"),
    ("SELECT ROW(i.*::int4_tbl)::nestedcomposite FROM int8_tbl i", "42846"),
    ("SELECT ROW(i.*::int8_copy)::nestedcomposite FROM int8_tbl i", "42846"),
    ("SELECT ROW(i)::copywrap FROM int8_tbl i", "42846"),
    ("SELECT ROW(i)::nestedcomposite FROM int8_copy i", "42846"),
    ("SELECT ROW(i)::intwrap FROM int8_tbl i", "42846"),
    ("SELECT ROW(i,i)::nestedcomposite FROM int8_tbl i", "42846"),
    ("SELECT ROW(i)::doublewrap FROM int8_tbl i", "42846"),
    ("SELECT ROW(i.*)::nestedcomposite FROM int8_tbl i", "42846"),
    ("SELECT ROW(i.q1)::nestedcomposite FROM int8_tbl i", "42846"),
    ("SELECT ROW(q1)::nestedcomposite FROM int8_tbl q1", "42846"),
    ("SELECT ROW(int8_tbl)::nestedcomposite FROM int8_tbl i", "42703"),
    ("SELECT ROW(j.*::int8_tbl)::nestedcomposite FROM int8_tbl i", "42P01"),
    ("SELECT ROW(i)::pg_catalog.nestedcomposite FROM int8_tbl i", "42704"),
    ("SELECT ROW(i)::nestedcomposite FROM missing i", "42P01"),
]


def identities(db):
    rows = db.execute("""
        SELECT c.reltype, c.relname, c.relkind, c.oid FROM pg_class c
        JOIN pg_type t ON t.oid=c.reltype AND t.typrelid=c.oid
          AND t.typname=c.relname AND t.typnamespace=c.relnamespace AND t.typtype='c'
        WHERE c.relnamespace='public'::regnamespace AND c.relkind IN ('r', 'c')""").fetchall()
    require({n for _, n, kind, _ in rows if kind == "r"} == TABLES.keys(), rows)
    return {oid: name for oid, name, _, _ in rows}, {name: rel for _, name, _, rel in rows}


def check_layout(schema, names, relations):
    state = schema["structuredTypeState"]
    catalog = state["catalog"]
    require(catalog["searchPath"] == CLOSED["searchPath"] and set(names.values()) <= set(catalog["closedTypes"]),
            "incomplete type lookup")
    require({t["oid"]: t["name"] for t in catalog["types"] if t["schema"] == "public"
             and t["kind"] == "c" and t["defined"]} == names, "row type identities")
    actual = {}
    for item in state["composites"]:
        name = names[item["type"]]
        require(item["relation"] == relations[name], (name, item))
        actual[name] = [(a["name"], names[a["oid"]], a["modifier"], a["collation"])
                        for a in item["attributes"]]
    expected = {name: [(label, t, -1, 0) for label, t in zip("xy", ts)] for name, ts in TYPES.items()}
    require(len(state["composites"]) == len(TYPES) and actual == expected, actual)


def name_inventory(db):
    # The closed search path must also cover the tables' automatic array types.
    names = [n for n, in db.execute(
        "SELECT typname FROM pg_type WHERE typnamespace='public'::regnamespace ORDER BY typname")]
    return dict(CLOSED, relations=[dict(schema="public", name=t) for t in TABLES],
                otherTypes=[dict(schema="public", name=n) for n in names if n not in TABLES])


def scenarios(db):
    qualified = "SELECT ROW(i)::public.nestedcomposite FROM int8_tbl i"
    absent = [(UPSTREAM, "42704", None), (qualified, "42704", None)]
    yield "tables", SCHEMA, absent
    yield "routines", dict(SCHEMA, routineRegistry=dict(searchPath=["public"], definitions=[])), absent
    before = name_inventory(db)
    yield "partial", dict(SCHEMA, typeCatalog=dict(before, closedNamespaces=["public"])), absent
    yield "closed", dict(SCHEMA, typeCatalog=before), absent
    install(db)
    yield "identity", dict(SCHEMA, typeCatalog=name_inventory(db)), [
        (q, "00000", "nestedcomposite") for q, _, _ in absent]
    cases = [(q, "00000", t) for q, t in valid()] + [(q, state, None) for q, state in BOUNDARY]
    yield "registered", inventory(db), cases


def paired(binary, path, cases):
    left = typed(binary, path, [q for q, _, _ in cases])
    right = typed(binary, path, [r["canonical"] for r in left])
    for (sql, _, _), a, b in zip(cases, left, right, strict=True):
        forms = sql, a["canonical"]
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and a["static"] == b["static"],
                ("typed round trip", forms))
        pairs = [[assurance(binary, q, tier, path) for tier in ("contract", "checked")] for q in forms]
        require(pairs[0] == pairs[1] and pairs[0][0] == a["static"], ("direct reports", forms, pairs))
        yield forms, a["ast"], pairs[0]


def verify(group, sql, native, reports, prior):
    state, fields = native
    contract, checked = reports
    detail = group, sql, native, reports
    if not prior and group == "registered" and state == "00000":
        require(contract["status"] == "valid" and contract["typePrecision"] == "exact"
                and contract["evidence"] == "declarative-derivation" and checked["status"] == "checked"
                and checked["evidence"] == "checker-acceptance", detail)
        columns = [dict(name=label, type=f'"public"."{target}"', nullable=False,
                        typeIdentity=dict(schema="public", name=target, array=False))
                   for label, target, _ in fields]
        for result in reports:
            require(result["profile"] == PROFILE and result["externalConditions"] and result["catalogUnchanged"]
                    and result["outputColumns"] == columns and result["outputCollations"] == [None] * len(columns), detail)
        return
    require(all(r["profile"] != PROFILE and r["evidence"] == "none" and "outputColumns" not in r
                for r in reports), detail)
    if group == "closed" or (group == "partial" and sql != UPSTREAM):
        require(state == "42704" and missing_type(contract) == "nestedcomposite"
                and contract["staticContract"]["schema"] == (None if sql == UPSTREAM else "public")
                and checked["status"] == "rejected" and checked["diagnostic"] == contract["diagnostic"]
                and checked["staticContract"] == contract["staticContract"], detail)
    elif state == "42P01" and "FROM missing" in sql:
        require(contract["status"] == "invalid" and contract["diagnostic"]["code"] == "relation_binding"
                and checked["status"] == "rejected", detail)
    else:
        require(contract["status"] == "unsupported" and checked["status"] in ("unsupported", "rejected"), detail)


def controls(binary, path, registry):
    # These intentionally incomplete or inconsistent snapshots do not describe a live database.
    # They may not certify the upstream query, even if it is valid under the real catalog.
    names = {t["name"]: t["oid"] for t in registry["structuredTypeState"]["catalog"]["types"]
             if t["schema"] == "public"}
    def target(state):
        return next(c for c in state["composites"] if c["type"] == names["nestedcomposite"])

    damaged = {
        "missing-layout": lambda s: s["composites"].remove(target(s)),
        "duplicate-layout": lambda s: s["composites"].append(target(s)),
        "same-shape-other-table": lambda s: target(s)["attributes"][0].update(oid=names["int8_copy"]),
        "type-modifier": lambda s: target(s)["attributes"][0].update(modifier=42),
        "unexpected-collation": lambda s: target(s)["attributes"][0].update(collation=100),
        "invalid-relation-oid": lambda s: target(s).update(relation=0),
        "extra-attribute": lambda s: target(s)["attributes"].append(dict(target(s)["attributes"][0], name="y")),
        "open-target": lambda s: s["catalog"]["closedTypes"].remove("nestedcomposite"),
        "open-source": lambda s: s["catalog"]["closedTypes"].remove("int8_tbl"),
        "unknown-field": lambda s: s.update(unknown=True),
    }
    statuses = {}
    for label, damage in damaged.items():
        schema = deepcopy(registry)
        damage(schema["structuredTypeState"])
        path.write_text(json.dumps(schema))
        (_, _, pair), = paired(binary, path, [(UPSTREAM, None, None)])
        require(pair[0]["status"] in ("unsupported", "invalid") and pair[1]["status"] in ("unsupported", "rejected")
                and all("outputColumns" not in r for r in pair), (label, pair))
        statuses[label] = pair[0]["status"]
    return statuses


def run(args, root, *, prior=False):
    binary = digest(args.binary)
    pg = digest(args.local_bin / "postgres")
    path = root / "types.json"
    contexts, syntax, native, reports, retained = [], [], [], [], []
    cohorts = {}
    with local_cluster(args.local_bin) as db:
        setup(db)
        for group, schema, cases in scenarios(db):
            names, relations = identities(db)
            if group == "registered":
                check_layout(schema, names, relations)
            path.write_text(json.dumps(schema))
            results = paired(args.binary, path, cases)
            counts = Counter()
            for (sql, expected, target), (forms, ast, pair) in zip(cases, results, strict=True):
                a, b = [describe(db, q) for q in forms]
                require(a == b and a[0] == expected, (sql, expected, a, b))
                if target:
                    targets = [target] if isinstance(target, str) else target
                    require([names[oid] for _, oid, _ in a[1]] == targets
                            and all(modifier == -1 for _, _, modifier in a[1]), (sql, targets, a, names))
                    a[1] = [[label, names[oid], modifier] for label, oid, modifier in a[1]]
                verify(group, sql, a, pair, prior)
                contexts.append([group, sql, expected, target])
                syntax.append([ast, forms[1]])
                native.append(a)
                reports.append(pair)
                if group != "registered" or not target:
                    retained.append(pair)
                counts[pair[0]["status"]] += 1
            cohorts[group] = counts
            if group == "registered":
                damaged = controls(args.binary, path, schema)
    size = len(contexts)
    counts = sum(cohorts.values(), Counter())
    require(size == len({(g, q) for g, q, _, _ in contexts}) == 54 and len(damaged) == 10, size)
    require(fingerprint([SCHEMA, TYPES, contexts]) == CONTEXTS, "changed query or type inventory")
    require(fingerprint(native) == NATIVE, "changed native SQLSTATEs or row types")
    require(fingerprint(syntax) == SYNTAX, "changed AST or printed form")
    require(len(retained) == 26 and fingerprint(retained) == RETAINED, "changed boundary report")
    if prior:
        require(counts == dict(invalid=4, unsupported=50) and fingerprint(reports) == PRIOR, "changed predecessor")
    else:
        require(counts == dict(valid=28, invalid=4, unsupported=22), counts)
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    return dict(binarySha256=binary, postgresSha256=pg, driverSha256=digest(Path(__file__)), serverVersion=160015,
                contexts=size, contextsSha256=CONTEXTS, priorReportsSha256=PRIOR,
                counts=counts, cohorts=cohorts, catalogControls=damaged, sqlstates=Counter(n[0] for n in native),
                reportsSha256=fingerprint(reports), retainedSha256=RETAINED,
                syntaxSha256=SYNTAX, nativeSha256=NATIVE, nativeChecks=2 * size,
                typedChecks=2 * (size + len(damaged)), directAssuranceChecks=4 * (size + len(damaged)))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        if args.prior_binary:
            prior = argparse.Namespace(binary=args.prior_binary, local_bin=args.local_bin)
            run(prior, Path(folder), prior=True)
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Nested composite casts", result["contexts"], result["counts"], result["sqlstates"])


if __name__ == "__main__":
    main()
