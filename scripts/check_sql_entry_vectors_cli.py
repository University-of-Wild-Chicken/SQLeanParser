#!/usr/bin/env python3
"""Compare concrete SQL routine invocations to PostgreSQL 16.15 in isolated transactions."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance, fingerprint
from check_invocation_supplements_cli import MATRIX, PAIRS_SHA, SOURCES, declarations
from check_postgresql_grammar_cli import COMMIT, require
from sql_family_context import invocation


NAMES = ("least", "first", "leading", "text", "missing", "project")
TYPE_OIDS = {"integer": 23, "bigint": 20, "numeric": 1700, "boolean": 16,
             "text": 25, "json": 114, "date": 1082}
MATRIX_SHA = "ea1d9bfa46d487b42b059b13465d943592bb99b79b405580d93e48aa01c1123d"
GAPS = {("first", t) for t in ("boolean", "text", "json", "date")} | {
    ("leading", "boolean"), ("leading", "json")}


class Probe(NamedTuple):
    name: str
    label: str
    types: tuple
    call: str
    state: str
    result: str | None = None
    value: str | None = None
    message: str | None = None
    column: str | None = None

    def context(self):
        tables = []
        if self.column:
            tables.append(dict(name="sqlean_missing_relation", columns=[dict(name=self.column, type="int")]))
        return dict(tables=tables, routineInvocationTypes=list(self.types))


def vector(name, typ):
    lo, hi = MATRIX[typ]
    scalar = f"{lo}::{typ}"
    array = f"VARIADIC ARRAY[{scalar},{hi}::{typ}]"
    call = {"least": f"app.least_accum({scalar},{array})",
            "project": f"app.least_trans({scalar},{array})",
            "first": f"public.packed({array})",
            "leading": f"public.packed({scalar},{array})",
            "text": f"public.greeting({scalar})",
            "missing": f"public.sqlean_poly({scalar})"}[name]
    types = (typ,) if name in ("text", "missing") else (
        (typ + "[]",) if name == "first" else (typ, typ + "[]"))
    if name == "missing":
        return Probe(name, typ, types, call, "42P01", message='relation "sqlean_missing_relation" does not exist')
    if name in ("least", "first", "leading") and typ in ("boolean", "json"):
        aggregate = "min" if name == "least" else "max"
        return Probe(name, typ, types, call, "42883", message=f"function {aggregate}({typ}) does not exist")
    value = hi if name in ("first", "leading") else lo
    return Probe(name, typ, types, call, "00000", "text" if name == "text" else typ,
                 value.strip("'").lower())


def controls():
    # A mismatch rejects the call itself before PostgreSQL can look up min or max.
    for name, function in [("least", "app.least_accum"), ("leading", "public.packed"),
                           ("project", "app.least_trans")]:
        yield Probe(name, "mixed-elements", ("integer", "text[]"),
                    f"{function}(9::integer, VARIADIC ARRAY['a','b']::text[])", "42883",
                    message=f"function {function}(integer, text[]) does not exist")
    # Empty arrays distinguish the two packed seeds. Non-unit lower bounds
    # distinguish the minimum from projecting the first argument.
    yield Probe("first", "empty", ("integer[]",), "public.packed(VARIADIC '{}'::int[])", "00000", "integer")
    yield Probe("leading", "empty", ("integer", "integer[]"),
                "public.packed(9, VARIADIC '{}'::int[])", "00000", "integer", "9")
    for name, fun, value in [("least", "least_accum", "4"), ("project", "least_trans", "9")]:
        yield Probe(name, "shifted", ("integer", "integer[]"),
                    f"app.{fun}(9, VARIADIC '[0:2]={{4,NULL,7}}'::int[])", "00000", "integer", value)
    yield Probe("missing", "restored", ("integer",), "public.sqlean_poly(3)", "00000", "integer", "8", column="a")
    yield Probe("missing", "wrong-column", ("integer",), "public.sqlean_poly(3)", "42703",
                message='column "a" does not exist', column="b")


def observe(db, probe, declaration):
    with db.transaction(force_rollback=True):
        if probe.name in ("least", "project"):
            db.execute("CREATE SCHEMA app")
        if probe.column:
            db.execute(f"CREATE TABLE sqlean_missing_relation({probe.column} integer)")
            db.execute("INSERT INTO sqlean_missing_relation VALUES (8)")
        db.execute(declaration)
        # Definition and setup errors must never satisfy a call rejection.
        try:
            rows = db.execute(f"""SELECT pg_typeof(v)::text, pg_typeof(v)::oid, v::text
                                  FROM (SELECT {probe.call} AS v) AS q""").fetchall()
        except psycopg.Error as exc:
            require((exc.sqlstate, exc.diag.message_primary) == (probe.state, probe.message),
                    (probe, exc.sqlstate, exc))
            return dict(sqlstate=exc.sqlstate, message=exc.diag.message_primary)
        require(probe.state == "00000" and rows == [(probe.result, TYPE_OIDS[probe.result], probe.value)],
                (probe, rows))
        typ, oid, value = rows[0]
        return dict(sqlstate="00000", type=typ, oid=oid, value=value)


def check_cli(args, path, sql, probe, static):
    path.write_text(json.dumps(probe.context()))
    gap = args.baseline and (probe.name, probe.label) in GAPS
    status = "unsupported" if gap else ("valid" if probe.state == "00000" else "invalid")
    code = "aggregate" if gap else {"00000": None, "42883": "postgresql.42883",
                                    "42P01": "relation_binding", "42703": "column_binding"}[probe.state]
    for tier, expected in [("contract", status), ("checked", {"valid": "checked", "invalid": "rejected",
                                                              "unsupported": "unsupported"}[status])]:
        result = assurance(args.binary, sql, tier, path)
        require(result["status"] == expected and result.get("diagnostic", {}).get("code") == code and
                result["profile"] == "sqlean-pg16-routine-body-v0.1", (probe, tier, result))
        if tier == "contract":
            require(result == static, (probe, result, static))
        if status == "valid":
            evidence = "declarative-derivation" if tier == "contract" else "checker-acceptance"
            require(result["evidence"] == evidence and result["externalConditions"] and
                    result.get("defaultArgumentPositions", []) == ([1] if probe.name == "text" else []), result)
        else:
            require(result["evidence"] == "none", result)
    return dict(status=status, diagnostic=code)


def replay(args, db, path, pairs, items, probes):
    commands = [sql for p in probes for sql in pairs[p.name]]
    contexts = [p.context() for p in probes for _ in range(2)]
    docs = typed(args.binary, path, commands, {"statementContexts": contexts})
    records = []
    for i, p in enumerate(probes):
        results = []
        for j, sql in enumerate(pairs[p.name]):
            doc = docs[2*i+j]
            require(doc["ast"] == items[p.name][j]["ast"] and doc["canonical"] == pairs[p.name][1],
                    ("changed invocation AST", p))
            verdict = check_cli(args, path, sql, p, doc["static"])
            results.append(dict(**verdict, native=observe(db, p, sql)))
        require(results[0] == results[1], (p, results))
        records.append(dict(name=p.name, case=p.label, schema=p.context(), call=p.call, **results[0]))
    return records


def check_entry(items, rows, baseline):
    """Compare the complete family with the independently supplied concrete calls."""
    entries = {}
    rules = dict(first="greatest-max", leading="greatest-max", text="text-default",
                 least="guarded", project="projection", missing="missing-range")
    for name in NAMES:
        selected = [row for row in rows if row["name"] == name]
        named = name in ("least", "project")
        for item in items[name]:
            creation = item["static"]
            body = creation["bodyAssurance"]
            require(creation["status"] == ("invalid" if named else "valid") and
                    (not named or creation["diagnostic"]["code"] == "postgresql.3F000"), (name, creation))
            old = invocation(body)
            require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "routine_polymorphic_invocation"
                    and old["staticContract"]["rule"] == rules[name], (name, old))
            if baseline:
                require(body == old, (name, body))
                continue
            entry = body["polymorphicEntry"]
            require(entry["rule"] == rules[name] and entry["installation"] == ("supplied-schema" if named else "initial")
                    and entry["schema"] == ("app" if named else "public"), (name, entry))
            if name == "missing":
                require(body["status"] == "invalid" and entry["relation"] == "sqlean_missing_relation" and
                        all(r["native"]["sqlstate"] == entry["sqlstate"] for r in selected), entry)
            else:
                calls = [dict(types=r["schema"]["routineInvocationTypes"], expectedRecord=None) for r in selected]
                pairs = list(zip(calls, selected, strict=True))
                accepted = [c for c, r in pairs if r["native"]["sqlstate"] == "00000"]
                refused = [dict(call=c, cause="min" if name == "least" else "max", sqlstate=r["native"]["sqlstate"])
                           for c, r in pairs if r["native"]["sqlstate"] != "00000"]
                require(entry["broadVectors"] == calls and entry["broadDecisions"] == dict(
                    count=len(calls), validCount=len(accepted), accepted=accepted, refutations=refused), (name, entry))
            require(entries.setdefault(name, entry) == entry, ("changed entry after rendering", name))
    return entries


def scope_controls(args, db, path, pairs):
    """Check first-use order, missing schemas and declaration names outside the matrix."""
    from check_initial_routine_options_cli import typed as single

    # The target expression cannot mask a missing FROM item. Use the
    # same controls as the projection, operator, container and frame tests.
    examples = [
        ("anyelement", "anyelement", "$1 FROM missing_table", "2", "missing_table"),
        ("anyelement", "anyelement", "$1+1 FROM missing", "2", "missing"),
        ("anyelement", "anyarray", "ARRAY[$1] FROM missing", "2", "missing"),
        ("anyarray,anyelement", "anyarray", "$1 || $2 FROM missing", "ARRAY[1],2", "missing"),
        ("x anyelement", "anyelement", "x FROM missing", "2", "missing"),
    ]
    docs = []
    for typ, result, body, actual, name in examples:
        sql = f"CREATE FUNCTION example({typ}) RETURNS {result} LANGUAGE sql AS $$SELECT {body}$$"
        docs.append((sql, f"public.example({actual})", "missing-range", name, None))
    for name, call, rule, value in [
        ("first", "app.packed(VARIADIC ARRAY['a','b']::text[])", "greatest-max", "b"),
        ("leading", "app.packed(9,VARIADIC ARRAY[4,7])", "greatest-max", 9),
        ("text", "app.greeting()", "text-default", "World"),
        ("missing", "app.sqlean_poly(1)", "missing-range", None),
    ]:
        src = pairs[name][0].replace("CREATE FUNCTION ", "CREATE FUNCTION app.", 1)
        docs.append((src, call, rule, "sqlean_missing_relation" if name == "missing" else None, value))
    path.write_text('{"tables":[]}')
    out = []
    for src, call, rule, absent, expected in docs:
        original = single(args.binary, src)
        qualified = call.startswith("app.")
        for sql in (src, original["canonical"]):
            created = single(args.binary, sql)
            require(created["ast"] == original["ast"] and created["canonical"] == original["canonical"], sql)
            initial = created["static"]
            require(initial["status"] == ("invalid" if qualified else "valid") and
                    (not qualified or initial["diagnostic"]["code"] == "postgresql.3F000"), initial)
            for tier in ("contract", "checked"):
                answer = assurance(args.binary, sql, tier)
                empty = assurance(args.binary, sql, tier, path)
                for doc in (answer, empty):
                    if args.baseline:
                        require(doc["status"] == "unsupported" and "polymorphicEntry" not in doc, (sql, doc))
                    else:
                        require(doc["polymorphicEntry"]["rule"] == rule and
                                invocation(doc)["diagnostic"]["code"] == "routine_polymorphic_invocation", doc)
                if not args.baseline:
                    entry = answer["polymorphicEntry"]
                    require(entry["installation"] == ("supplied-schema" if qualified else "initial") and
                            entry["schema"] == ("app" if qualified else "public") and
                            (not absent or entry["relation"] == absent) and
                            empty["polymorphicEntry"] == dict(entry, installation="assumed") and
                            initial["bodyAssurance"]["polymorphicEntry"] == entry, (sql, entry))
            if qualified:
                try:
                    with db.transaction(force_rollback=True):
                        db.execute(sql)
                except psycopg.Error as exc:
                    require(exc.sqlstate == "3F000", (sql, exc))
                else:
                    raise AssertionError(("unexpected CREATE success", sql))
            with db.transaction(force_rollback=True):
                if qualified:
                    db.execute("CREATE SCHEMA app")
                db.execute(sql)
                try:
                    with db.transaction():
                        value, = db.execute("SELECT " + call).fetchone()
                except psycopg.Error as exc:
                    require(absent and exc.sqlstate == "42P01" and
                            exc.diag.message_primary == f'relation "{absent}" does not exist', (sql, exc))
                else:
                    require(not absent and value == expected, (sql, value))
        out.append(dict(source=src, canonical=original["canonical"], rule=rule, call=call,
                        initialCreate="3F000" if qualified else "00000", entry="42P01" if absent else "00000",
                        result=expected))
    # Never create a replacement for an existing system namespace or
    # activate the $user entry in the default search path.
    for schema in ("pg_catalog", "information_schema", "pg_temp", "pg_reserved", "sqlean_test"):
        sql = pairs["project"][0].replace("app.", schema + ".")
        for form in (sql, single(args.binary, sql)["canonical"]):
            for context in (None, path):
                doc = assurance(args.binary, form, "contract", context)
                require(doc["status"] == "unsupported" and "polymorphicEntry" not in doc, (form, doc))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = (args.binary, args.local_bin / "postgres")
    hashes = [sha256(p.read_bytes()).hexdigest() for p in files]
    pairs, items = declarations(args.binary)
    require(fingerprint(MATRIX) == MATRIX_SHA, "changed invocation inputs")
    probes = [vector(n, t) for n in NAMES for t in MATRIX]
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "schema.json"
        require(db.info.server_version == 160015 and db.execute("""SELECT current_schema(),
            to_regnamespace('app'), to_regclass('sqlean_missing_relation'),
            current_setting('check_function_bodies')""").fetchone() == ("public", None, None, "on"),
            "expected a fresh PostgreSQL 16.15 cluster")
        rows = replay(args, db, path, pairs, items, probes)
        extra = replay(args, db, path, pairs, items, list(controls()))
        scopes = scope_controls(args, db, path, pairs)
        require(db.execute("SELECT to_regnamespace('app'), to_regclass('sqlean_missing_relation')").fetchone()
                == (None, None), "setup leaked across transactions")
    counts = Counter(r["status"] for r in rows)
    expected = dict(valid=27, invalid=9, unsupported=6) if args.baseline else dict(valid=29, invalid=13)
    require(len(rows) == 42 and counts == expected and len(extra) == 9, (counts, len(extra)))
    entries = check_entry(items, rows, args.baseline)
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in files], "changed replay inputs")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "refusing to overwrite inputs")
        args.report_json.parent.mkdir(exist_ok=True, parents=True)
        sources = {n: dict(file=SOURCES[n][0], sourceSha256=sha256(pairs[n][0].encode()).hexdigest(),
                           canonicalSha256=sha256(pairs[n][1].encode()).hexdigest()) for n in NAMES}
        report = dict(baseline=args.baseline, binarySha256=hashes[0], postgresSha256=hashes[1],
                      postgresCommit=COMMIT, entries=entries,
                      postgresql=160015, declarationSetSha256=PAIRS_SHA, matrixSha256=MATRIX_SHA,
                      sources=sources, counts=counts, vectors=rows, controls=extra, scopes=scopes)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"SQL entry vectors {dict(counts)} and {len(extra)} controls, {len(scopes)} scope cases, five excluded schemas.")


if __name__ == "__main__":
    main()
