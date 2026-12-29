#!/usr/bin/env python3
"""Verify stock call selection, including named arguments and type-name casts.

Use Parse and Describe only, even when the target pg_proc entry is volatile.
No generated SQL is sent to Bind or Execute.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, PROFILES
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-initial-scalar-call-v0.1"
VALUES = [
    "NULL", "'z'", "'0'", "'1'", "'1.2'", "1.234", "1", "1::int8", "true", "NULL::int[]", "'0'::text",
    "'int4'::regtype", "NULL::name", "NULL::bpchar", "NULL::varchar", "NULL::xid8", "NULL::oid",
    "ARRAY[1]", "ARRAY['x']", "'{}'", "'{}'::json", "NULL::point", "NULL::box", "NULL::circle", "NULL::polygon",
]
CALLS = [
    "parse_ident(str => @)", "parse_ident(@)", "parse_ident(@, strict=>false)",
    "parse_ident(strict=>@,str=>'test')", "parse_ident('foo',@)", "array_in(@,23,-1)", "array_in('{}',@,-1)",
    "anyrange_in('[1,2)',@,-1)", "pg_replication_origin_create(@)", "width_bucket(@, ARRAY[0,1,2])",
    "xpath('/',@)", "cotd(@)", "point(1,@)", "circle(@,1)", "circle(point(1,2),@)", "box(point(1,2),@)",
    "polygon(@)",
]
ATOMS = [
    "'1 2 3'::int2vector", "'0 42 65536'::oidvector", "'1.2.3.4/8'::inet", "'00:11:22:33:44:55'::macaddr",
    "'00:11:22:33:44:55:66:77'::macaddr8", "'1/FF'::pg_lsn", "'5.25'::money", "'int4'::regtype", '\'a\'::"char"',
]

# cotd now rejects these inputs directly, before the stock lookup paths.
COTD_OVERLOAD = {f"select cotd({x})" for x in (
    "true", "'0'::text", "NULL::varchar", "NULL::xid8", "'{}'::json")}
COTD_EXPRESSION = {f"select cotd({x})" for x in (
    "NULL::int[]", "'int4'::regtype", "NULL::name", "ARRAY[1]", "ARRAY['x']",
    "NULL::point", "NULL::box", "NULL::circle", "NULL::polygon")}
COTD = COTD_OVERLOAD | COTD_EXPRESSION


def cases():
    for arg in ATOMS:
        for pattern in ("array_to_json(@)", "hash_array(@)", "format_type(@)", "format_type(array[@])", "unnest(@)"):
            yield "select " + pattern.replace("@", arg)
    for value in VALUES:
        for pattern in CALLS:
            yield "select " + pattern.replace("@", value)


def typed(exe, inputs, schema=None):
    for pos in range(0, len(inputs), 12):
        rows = inputs[pos:pos + 12]
        text = "\n".join(s.rstrip(";") + ";" for s in rows)
        p = subprocess.run([exe, "--postgres-typed", *(["--schema", schema] if schema else [])],
                           text=True, input=text, capture_output=True, check=True, timeout=60)
        statements = json.loads(p.stdout)["statements"]
        require(len(statements) == len(rows), ("wrong statement count", pos))
        yield from statements


def compare(conn, cache, sql, model):
    native = observe(conn, sql, cache)
    if native["status"] == "described":
        require(model["status"] == "valid", (sql, model, native))
        (name, ty), = native["columns"]
        col, = model["outputColumns"]
        require(name == col["name"] and same_type(col["type"], ty), (sql, model, native))
        if model["profile"] == PROFILE:
            require(col["nullable"] and model["catalogUnchanged"], (sql, model))
        return ("ok", name, ty)
    code = model.get("diagnostic", {}).get("code", "")
    require(native["status"] == "prepare_error" and model["status"] == "invalid", (sql, model, native))
    if model["profile"] == PROFILE or code.startswith("postgresql."):
        require(code == "postgresql." + native["sqlstate"], (sql, model, native))
    return ("error", native["sqlstate"])


def prior_cotd(sql):
    """Reconstruct the earlier conditional contract solely for the historical digests."""
    boolean = sql == "select cotd(true)"
    contract = dict(
        actualArity=1, arguments=[dict(input="bool" if boolean else "unresolved", name=None)],
        bindingAlternatives=["routine", "type-conversion"] + ([] if boolean else ["field-projection"]),
        formalNames=[], kind="select-application", minimumResultFields=0,
        obligations=["visible-binding", "argument-coercions", "result-type", "enclosing-query"],
        path=["cotd"], profile="sqlean-pg16-select-obligations-v0.1", site="target",
        stage="catalog-check", status="conditional")
    diagnostic = dict(code="function_signature",
                      message="These arguments require inference outside the exact built-in signature profile")
    return dict(assurance="declarative", diagnostic=diagnostic, evidence="none",
                profile=PROFILES["contract"], status="unsupported", staticContract=contract)


def direct_cotd(binary, empty, richer, pairs):
    from check_sql_polymorphic_families_cli import assurance
    require(len(pairs) == 14 and {sql for sql, _ in pairs} == COTD, "changed cotd inputs")
    expected = dict(assurance="declarative", evidence="none", status="invalid", profile=PROFILES["contract"],
                    diagnostic=dict(code="postgresql.42883",
                                    message="No stock text or numeric function accepts these arguments"))
    checked = dict(expected, assurance="executable", status="rejected")
    forms = [q for pair in pairs for q in pair]
    for schema in (None, empty, richer):
        for sql, row in zip(forms, typed(binary, forms, schema), strict=True):
            require(row["static"] == expected and assurance(binary, sql, "contract", schema) == expected
                    and assurance(binary, sql, "checked", schema) == checked, (sql, schema, row))


def refined_calls(conn, cache, binary, empty, richer, changes):
    """Keep the prior obligations and compare both refined spellings with Parse/Describe."""
    require(len(changes) == 255, ("changed compact expression inputs", len(changes)))
    sql, canon, _, _ = zip(*changes)
    earlier = []
    statuses = Counter()
    oids = {"integer": 23, "json": 114, "box": 603, "polygon": 604, "circle": 718}
    for (text, printed, doc, native), compact, rich, rendered in zip(
            changes, typed(binary, canon, empty), typed(binary, sql, richer),
            typed(binary, canon, richer), strict=True):
        require(doc == compact["static"] and compare(conn, cache, text, doc)
                == compare(conn, cache, printed, doc) == native, (text, doc))
        if text in COTD_EXPRESSION:
            require(doc == rich["static"] == rendered["static"] and native == ("error", "42883"), (text, doc))
            earlier.append((text, prior_cotd(text)))
            statuses[doc["status"]] += 1
            continue
        require(doc["externalConditions"], (text, doc))
        if native[0] == "ok":
            _, name, ty = native
            analysis = dict(rule="expression-input", fields=[dict(name=name, typeOid=oids[ty])], sqlstate=None)
            require(doc["catalogUnchanged"] and doc["evidence"] == "declarative-derivation", (text, doc))
        else:
            analysis = dict(rule="expression-input", fields=[], sqlstate=native[1])
            require(doc["evidence"] == "none" and doc["diagnostic"]["code"] == "postgresql." + native[1],
                    (text, doc))
        require(doc["queryAnalysis"] == analysis, (text, doc))
        # An application table prevents the empty-catalog specialization.
        prior = rich["static"]
        require(prior == rendered["static"] and prior["status"] == "unsupported"
                and prior["diagnostic"] == doc["priorDiagnostic"] and "staticContract" not in prior,
                (text, rich, rendered))
        earlier.append((text, dict(prior, staticContract=doc["staticContract"])))
        statuses[doc["status"]] += 1
    require(statuses == {"valid": 23, "invalid": 232} and
            hashlib.sha256(json.dumps(earlier, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
            == "39f99b4a901bdee836a399b5162d97acff6f171b7d491dbe4a0c8d0e4b68af25",
            ("compact expression obligations changed", statuses))


def earlier_failures(conn, cache, binary, empty, failures):
    """The earlier compact overload and scalar unnest decisions remain in force."""
    require(len(failures) == 39, ("changed compact failures", len(failures)))
    template = next(doc for sql, _, doc, _ in failures if sql == "select parse_ident(true)")
    prior = []
    rules = Counter()
    for (sql, canonical, doc, expected), printed in zip(
            failures, typed(binary, [r[1] for r in failures], empty), strict=True):
        require(doc == printed["static"] and doc["evidence"] == "none"
                and doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42883"
                and compare(conn, cache, sql, doc) == compare(conn, cache, canonical, doc)
                == expected == ("error", "42883"), (sql, doc))
        if sql in COTD_OVERLOAD:
            # The old standalone failure shared the parse_ident envelope.
            old = prior_cotd(sql)
            doc = dict(template, staticContract=old["staticContract"],
                       standaloneCalls=dict(template["standaloneCalls"], priorDiagnostic=old["diagnostic"]))
        require(doc["externalConditions"], (sql, doc))
        if "contextQuery" in doc:
            rule = doc["contextQuery"]
            require(rule["rule"] == "scalar-call" and doc["priorDiagnostic"]["code"] == "unnest_argument", doc)
        else:
            rule = doc["standaloneCalls"]
            require(rule["rule"] == "overload" and rule["priorDiagnostic"]["code"] == "function_signature"
                    and doc["staticContract"]["kind"] == "select-application", doc)
        require(rule["sqlstate"] == "42883", doc)
        rules[rule["rule"]] += 1
        prior.append((sql, doc))
    require(rules == {"overload": 32, "scalar-call": 7} and
            hashlib.sha256(json.dumps(prior, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
            == "48cb7cdbacc65d582e965c3b03cd4cfe8c4e11bed71b3d1b9b35fb86a50450bd",
            ("earlier compact failures changed", rules))


def main():
    import psycopg
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--binary", type=Path, default=EXE)
    opts.add_argument("--local-bin", type=Path, required=True)
    args = opts.parse_args()
    inputs = list(cases())
    require(len(set(inputs)) == len(inputs) == 470, "changed input family")
    rows = list(typed(args.binary, inputs))
    canon = [r["canonical"] for r in rows]
    counts = Counter()
    changes = []
    compact_points = []
    refined = []
    failures = []
    direct = []
    cache = {}
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as conn:
        require(conn.info.server_version == 160015, "requires PostgreSQL 16.15")
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        richer = empty.with_name("application.json")
        richer.write_text(json.dumps({"tables": [dict(name="app", columns=[dict(name="id", type="int")])]}))
        for sql, row, printed, explicit in zip(inputs, rows, typed(args.binary, canon),
                                                 typed(args.binary, inputs, empty), strict=True):
            model = row["static"]
            observed = compare(conn, cache, sql, model)
            require(compare(conn, cache, row["canonical"], printed["static"]) == observed, sql)
            require(printed["canonical"] == row["canonical"] and
                    model["profile"] == printed["static"]["profile"], sql)
            if sql in COTD:
                require(observed == ("error", "42883") and model == printed["static"] == explicit["static"],
                        (sql, observed, model))
                direct.append((sql, row["canonical"]))
                group = failures if sql in COTD_OVERLOAD else refined
                group.append((sql, row["canonical"], model, observed))
            elif model["profile"] == PROFILE:
                bound = explicit["static"]
                if bound["profile"] == "sqlean-pg16-call-resolution-v0.1":
                    require(bound["externalConditions"] and bound["status"] == "valid" and
                            compare(conn, cache, sql, bound) == observed, (sql, bound))
                    require(next(typed(args.binary, [row["canonical"]], empty))["static"] == bound, sql)
                    compact_points.append((sql, bound))
                elif bound["profile"] == "sqlean-pg16-stock-query-analysis-v0.1":
                    refined.append((sql, row["canonical"], bound, observed))
                elif "contextQuery" in bound or "standaloneCalls" in bound:
                    failures.append((sql, row["canonical"], bound, observed))
                else:
                    require(bound["status"] == "unsupported", (sql, explicit))
            else:
                continue
            counts[observed[0]] += 1
            changes.append((sql, row["canonical"], observed))
        direct_cotd(args.binary, empty, richer, direct)
        earlier_failures(conn, cache, args.binary, empty, failures)
        refined_calls(conn, cache, args.binary, empty, richer, refined)
        for sql in ["select box(point(1,2),'1e2000')", "select circle('1e-600',1)",
                    "select point(13,2.5) as p", "select pg_catalog.circle(point(2,3),1) as c"]:
            row = next(typed(args.binary, [sql]))
            facts = compare(conn, cache, sql, row["static"])
            other = next(typed(args.binary, [row["canonical"]]))
            require(compare(conn, cache, row["canonical"], other["static"]) == facts, sql)
        for sql in ["select point(1,absent())", "select polygon('1,2')",
                    "select absent.parse_ident(1)", "select parse_ident(foo=>1)",
                    "select parse_ident(1) from missing"]:
            require(next(typed(args.binary, [sql]))["static"]["profile"] != PROFILE, sql)
    require(len(compact_points) == 7 and hashlib.sha256(json.dumps(compact_points, separators=(",", ":")).encode())
            .hexdigest() == "441f4df61bd2e663a29e6fc88b15159e7f25d8fcc50eeeabcb726b52cdb708cb",
            "compact point calls changed")
    digest = hashlib.sha256(json.dumps(changes, separators=(",", ":")).encode()).hexdigest()
    print(len(rows), counts, digest)
    require(counts == {"ok": 44, "error": 337} and digest == "f6d094c5e5bf07b9d831da119b60aba08f0dfd8ce0b44ba84a8b0d4bd937a9c4", (counts, digest))


if __name__ == "__main__":
    main()
