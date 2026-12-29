#!/usr/bin/env python3
"""Replay conditional named-argument PL/pgSQL bodies only after registration."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed as parse
import check_plpgsql_composite_transfer_cli as composites
import check_plpgsql_domain_calls_cli as domains
import check_plpgsql_scalar_calls_cli as scalars
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

LOW, HIGH = -(2**31), 2**31-1
ALT = [
    """create function adjust(x weight) returns weight as $$
declare y weight := 4;
begin y := x - 5; return y - 2; end$$ language plpgsql;""",
    """create function paint(hue) returns text as $$
begin return $1::text || '?!'; end$$ language plpgsql;""",
    """create function rate(s measurement) returns int4 as $$
begin if s is null then return null; else return s.distance / s.duration;
end if; end$$ language plpgsql;""",
]
PIN = "59528b2c1480d0c87463d03163683fa27c84396551c573dacbcd38f7c3e2209b"


def programs(binary):
    # Each source loader verifies a separate digest over both spellings.
    for src, line, *pair in domains.programs(binary):
        fn, name, oid, op = domains.PROGRAMS[Path(src).name, line]
        yield src, line, pair, fn, dict(operation=op, domain=name, baseOid=oid)
    for src, line, *pair in composites.programs(binary):
        fn, op = composites.PROGRAMS[Path(src).name, line]
        name = "check_con_tbl" if op == "compare" else "avg_state"
        fields = {"compare": ["f1"], "narrow": ["total"]}.get(op, ["total", "count"])
        yield src, line, pair, fn, dict(operation=op, type=name, fields=fields)
    for key, pair in scalars.sources(binary).items():
        fn, name, rule = scalars.TARGETS[key]
        yield key[0], key[1], pair, fn, dict(rule=rule, type=name)
    extra = [[sql, parse(binary, sql)["canonical"]] for sql in ALT]
    require(digest(encoded(extra)) == PIN, "unreviewed invocation variants")
    yield "variant", 1, extra[0], "adjust", dict(domain="weight", baseOid=23, operation="decrement")
    yield "variant", 2, extra[1], "paint", dict(type="hue", rule="enum")
    yield "variant", 3, extra[2], "rate", dict(type="measurement", operation="divide",
                                               fields=["distance", "duration"])


def expected(meta, fn, line):
    facts = dict(meta, scope="every-admitted-input", schema="public", sqlstate="00000")
    if "domain" in meta:
        facts["binding"] = dict(schema="public", layers=[meta["domain"]], baseOid=meta["baseOid"],
                                typmod=-1, notNull=False, checks=[], default=None)
        if meta["operation"] == "decrement":
            facts["subtract"] = [5, 2] if fn == "adjust" else [1, 1]
            facts["minimumNonNull"] = LOW + sum(facts["subtract"])
            del facts["baseOid"]
    elif "fields" in meta:
        facts["fieldOid"] = 23
    elif meta["rule"] == "integer-equality":
        facts.update(representation="binary-int4", values=[False, True] if line == 265 else [None, False, True])
    elif meta["rule"] == "enum":
        facts["suffix"] = "?!" if fn == "paint" else "wtf"
    elif meta["rule"] == "negate":
        facts["function"] = "myinteq"
    return facts


def inspect(args, path, sql, meta, want):
    item, = typed(args.binary, path, [sql], {"tables": []})
    for tier, ok in (("contract", "valid"), ("checked", "checked")):
        body = assurance(args.binary, sql, tier, path)
        creation = body.pop("creationAssurance")
        require(creation["status"] == ok and body["stage"] == "plpgsql-body" and
                creation["plpgsqlSignatureAction"]["stockDiagnostic"] == "postgresql.42704", creation)
        if tier == "contract":
            require(item["static"] == dict(creation, bodyAssurance=body), (sql, item))
        open_contract = body["staticContract"]
        require(all(open_contract[k] == v for k, v in meta.items()), (meta, open_contract))
        if args.baseline:
            require(body["status"] == "unsupported" and "bodyContext" not in body, body)
        else:
            ctx = body["bodyContext"]
            require(body["status"] == ok and body["externalConditions"] and
                    ctx["site"] == "argument" and ctx["kind"] == open_contract["kind"] and
                    encoded(ctx["facts"]) == encoded(want), (sql, want, body))
    # Even an empty explicit argument list is supplied evidence.
    explicit, = typed(args.binary, path, [sql], dict(tables=[], routineInvocationArguments=[]))
    require("bodyContext" not in explicit["static"]["bodyAssurance"], (sql, explicit))
    return item["ast"], item["static"]


def observe(db, query, values, expected):
    with db.transaction(force_rollback=True):
        try:
            value, = db.execute(query, values).fetchone()
            observed = dict(sqlstate="00000", result=value)
        except psycopg.Error as error:
            observed = dict(sqlstate=error.sqlstate)
    require(encoded(observed) == encoded(expected), (query, values, expected, observed))
    return dict(arguments=values, **observed)


def domain_calls(db, sql, fn, facts):
    name, op = facts["domain"], facts["operation"]
    oid = facts["binding"]["baseOid"]
    db.execute(f"CREATE DOMAIN {name} AS {domains.TYPES[oid]}")
    db.execute(sql)
    if op in ("implicit-null", "zero-initializer", "decrement"):
        minimum = facts.get("minimumNonNull", LOW)
        types = [name]
        vectors = [[None], [minimum], [0], [HIGH]]
        if op == "decrement":
            vectors += [[minimum-1], [LOW]]
    else:
        _, types, vectors = domains.fixtures(op, name, oid)
    query = f"SELECT to_json({fn}(" + ",".join("%s::" + t for t in types) + "))"
    for values in vectors:
        value = values[0]
        if op == "decrement" and value is not None:
            value -= sum(facts["subtract"])
            if value < LOW:
                yield observe(db, query, values, dict(sqlstate="22003"))
                continue
        elif op == "array-local":
            value = values
        elif op == "overwrite-cell":
            value = [values[0], values[2]]
        elif op == "array-equality":
            value = None if None in values else values[0] == values[1]
        yield observe(db, query, values, dict(sqlstate="00000", result=value))


def row_calls(db, sql, fn, facts):
    name, op, fields = facts["type"], facts["operation"], facts["fields"]
    for order in [fields] + ([fields[::-1]] if len(fields) == 2 else []):
        with db.transaction(force_rollback=True):
            db.execute(f"CREATE TYPE {name} AS (" + ",".join(f + " int" for f in order) + ")")
            db.execute(sql)
            if op == "divide":
                trials = [(None, None), ([None, 0], None), ([7, -3], -2), ([LOW, 1], LOW),
                          ([1, 0], "22012"), ([LOW, -1], "22003")]
            elif op == "accumulate":
                trials = [(None, dict(total=1, count=1)), ([5, 0], dict(total=6, count=1)),
                          ([HIGH, 1], "22003"), ([1, HIGH], "22003"), ([None, 1], dict(total=None, count=2))]
            elif op == "narrow":
                trials = [(None, None), ([HIGH], HIGH), ([LOW], LOW)]
            else:
                trials = [(None, None), ([0], False), ([HIGH], True)]
            for row, value in trials:
                vals = [row[::-1] if row and order != fields else row]
                if op == "accumulate":
                    vals.append(1)
                outcome = composites.native(db, fn, name, vals)
                want = dict(sqlstate=value) if isinstance(value, str) else dict(sqlstate="00000", result=value)
                require(encoded(want) == encoded(outcome), (fn, vals, want, outcome))
                yield dict(columns=order, arguments=vals, **outcome)


def scalar_calls(db, sql, fn, facts, line, helpers):
    name, rule = facts["type"], facts["rule"]
    if rule == "enum":
        db.execute(f"CREATE TYPE {name} AS ENUM ('x', '雪')")
        db.execute(sql)
        for x in [None, "x", "雪"]:
            yield observe(db, f"SELECT {fn}(%s::{name})", [x],
                          dict(sqlstate="00000", result=x and x + facts["suffix"]))
        return
    db.execute(scalars.SETUP)
    for callee in ([155, 228, 265] if rule == "negate" else [None]):
        with db.transaction(force_rollback=True):
            if callee:
                db.execute(helpers[callee])
            db.execute(sql)
            for _, values, actual in scalars.observations(db, fn, rule):
                if rule == "identity":
                    want, = values
                else:
                    x, y = values
                    if x is y is None:
                        want = (callee or line) == 155
                    elif (callee or line) == 265:
                        want = (x or 0) == (y or 0)
                    else:
                        want = None if None in values else x == y
                    if callee and want is not None:
                        want = not want
                require(encoded(want) == encoded(actual), (fn, line, callee, values, want, actual))
                yield dict(helperLine=callee, arguments=values, sqlstate="00000", result=actual)


def constrained(db, sql, fn, facts):
    # All of these arguments pass the domain checks before body entry.
    op = facts.get("operation")
    if op not in ("implicit-null", "zero-initializer", "decrement"):
        return []
    with db.transaction(force_rollback=True):
        name = facts["domain"]
        db.execute(f"CREATE DOMAIN {name} AS int NOT NULL CHECK (VALUE > 0)")
        db.execute(sql)
        query = f"SELECT to_json({fn}(%s::{name}))"
        values = [[1]] if op != "decrement" else [[1], [sum(facts["subtract"])]]
        code = "23502" if op == "implicit-null" else "23514"
        binding = dict(facts["binding"], notNull=True, checks=["VALUE > 0"])
        return [dict(binding=binding, **observe(db, query, vs, dict(sqlstate=code))) for vs in values]


def admitted(facts, call):
    if "binding" in call:
        return call["binding"] == facts["binding"]
    values = call["arguments"]
    op = facts.get("operation")
    if op == "decrement":
        return values[0] is None or values[0] >= facts["minimumNonNull"]
    if op in ("accumulate", "divide") and values[0] is not None:
        row = dict(zip(call["columns"], values[0]))
        x, y = [row[field] for field in facts["fields"]]
        if op == "divide":
            return x is None or y is None or (y != 0 and (x, y) != (LOW, -1))
        return values[1] is None or ((x is None or LOW <= x + values[1] <= HIGH)
                                     and (y is None or y + 1 <= HIGH))
    return True


def refutation(args, path, sql, facts, call):
    env = dict(tables=[], routineInvocationArguments=call["arguments"])
    if "columns" in call:
        fields = [dict(name=n, type="integer") for n in call["columns"]]
        env["plpgsqlCompositeTypes"] = [dict(name=facts["type"], columns=fields,
                                            exposeUnqualified=True, schema="public")]
    else:
        env["plpgsqlLocalBinding"] = call.get("binding", facts["binding"])
    item, = typed(args.binary, path, [sql], env)
    for tier, status in (("contract", "invalid"), ("checked", "rejected")):
        body = assurance(args.binary, sql, tier, path)
        if tier == "contract":
            creation = body.pop("creationAssurance")
            require(item["static"] == dict(creation, bodyAssurance=body), (sql, item))
        require("bodyContext" not in body and body["status"] == status and
                body["diagnostic"]["code"] == "postgresql." + call["sqlstate"], (sql, env, call, body))


def replay(args, db, path):
    pairs = list(programs(args.binary))
    require(len(pairs) == 22, len(pairs))
    helpers = {line: pair for src, line, pair, *_ in pairs if src == scalars.EXP}
    for src, line, pair, fn, meta in pairs:
        facts = expected(meta, fn, line)
        observations = []
        for index, sql in enumerate(pair):
            ast, static = inspect(args, path, sql, meta, facts)
            with db.transaction(force_rollback=True):
                if "domain" in facts:
                    calls = list(domain_calls(db, sql, fn, facts))
                elif "fields" in facts:
                    calls = list(row_calls(db, sql, fn, facts))
                else:
                    calls = list(scalar_calls(db, sql, fn, facts, line, {k: p[index] for k, p in helpers.items()}))
            calls.extend(constrained(db, sql, fn, facts))
            for call in calls:
                call["admitted"] = admitted(facts, call)
                require(call["admitted"] == (call["sqlstate"] == "00000"), (sql, facts, call))
                if not call["admitted"]:
                    refutation(args, path, sql, facts, call)
            observations.append((ast, static, calls))
            yield dict(source=src, line=line, spelling=("source", "canonical")[index],
                       sqlSha256=digest(sql.encode()), static=static, registration="00000", native=calls)
        require(observations[0] == observations[1], (src, line, observations))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        records = list(replay(args, db, Path(tmp) / "schema.json"))
    states = Counter(c["sqlstate"] for record in records for c in record["native"])
    require(len(records) == 44 and states == {
        "00000": 632, "22003": 24, "22012": 8, "23502": 2, "23514": 10}, states)
    report = dict(binarySha256=digest(args.binary.read_bytes()), baseline=args.baseline,
                  records=records, outcomes=states)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2) + "\n")
    print("PL/pgSQL argument invocation", len(records), "spellings", dict(states))


if __name__ == "__main__":
    main()
