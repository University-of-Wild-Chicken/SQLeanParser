#!/usr/bin/env python3
"""Check named polymorphic calls with closed scalar and array actuals on PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_polymorphic_entry_cli import programs
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_source_calls import digest, population
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, definition, observe


def examples():
    identity = "(a anyelement) RETURNS anyelement"
    for expr, name in [
        ("(-32768)::smallint", "smallint"), ("-32767::smallint", "smallint"),
        ("32767::smallint", "smallint"), ("+42", "integer"),
        ("-2147483648", "integer"), ("2147483648", "bigint"), ("-2147483649", "bigint"),
        ("9223372036854775807", "bigint"), ("-9223372036854775808", "bigint"),
        ("1::integer", "integer"), ("7::bigint", "bigint"), ("42::numeric", "numeric"),
        ("'abc'::text", "text"), ("'x'::varchar", "varchar"), ("true::boolean", "boolean"),
        ("ARRAY[1,NULL]", "integer[]"), ("ARRAY[NULL::bigint]", "bigint[]"),
        ("ARRAY[NULL,NULL]", "text[]"), ("ARRAY['a','b']", "text[]"),
        ("ARRAY['a','b'::varchar]", "varchar[]"), ("ARRAY[true,false,NULL]", "boolean[]"),
        ("ARRAY[1, 2::bigint, NULL]", "bigint[]"), ("ARRAY[1::smallint, 2]", "integer[]"),
        ("ARRAY[1,2::numeric]", "numeric[]"), ("ARRAY[]::integer[]", "integer[]"),
        ("ARRAY[NULL]::smallint[]", "smallint[]"), ("ARRAY[1,NULL]::smallint[]", "smallint[]"),
        ("ARRAY[1,2]::bigint[]", "bigint[]"), ("ARRAY['hi']::text[]", "text[]"),
    ]:
        yield identity, "a => " + expr, [name], [False]
    simple = "(a anyelement, b anyelement) RETURNS anyelement"
    for actual in ["a=>7::bigint,b=>1", "1,b=>ARRAY[1]", "b=>'x'::text,a=>true",
                   "b=>ARRAY[1],a=>ARRAY[1::bigint]", "a=>ARRAY[1],bad=>1",
                   "a=>ARRAY[1],a=>ARRAY[1]"]:
        yield simple, actual, None, None
    yield simple, "b=>NULL, a=>7::bigint", ["bigint"] * 2, [False, True]
    yield simple, "a=>NULL, b=>ARRAY[1]", ["integer[]"] * 2, [True, False]
    yield simple, "ARRAY[NULL], b=>ARRAY['b']", ["text[]"] * 2, [False, False]
    yield simple, "b=>'other', a=>'v'::text", ["text"] * 2, [False, False]
    yield simple, "a=>'other', b=>'v'::varchar", ["varchar"] * 2, [False, False]
    yield simple, "'literal', b=>NULL::text", ["text"] * 2, [False, True]
    common = "(a anycompatible, b anycompatible) RETURNS anycompatible"
    for actual, selected in [
        ("b=>'q',a=>'p'", "text"), ("a=>'a',b=>'typed'::varchar", "varchar"),
        ("b=>'typed'::text,a=>'other'", "text"),
        ("7::smallint,b=>1", "integer"), ("b=>1::bigint,a=>7", "bigint"),
        ("b=>7::numeric,a=>1::bigint", "numeric"),
        ("b=>ARRAY[1::bigint],a=>ARRAY[2]", "bigint[]"),
        ("a=>ARRAY[1],b=>ARRAY[2::bigint]", "bigint[]"),
        ("b=>'z'::text, a=>'y'::varchar", "text"),
        ("a=>'y'::varchar, b=>'z'::text", "varchar"),
    ]:
        yield common, actual, [selected] * 2, [False, False]
    linked = "(a anyarray, b anyelement) RETURNS anyarray"
    yield linked, "b=>'test', a=>ARRAY['hi']", ["text[]", "text"], [False, False]
    yield linked, "ARRAY['x'::varchar], b=>'y'", ["varchar[]", "varchar"], [False, False]
    yield linked, "b=>1, a=>ARRAY[2,NULL]", ["integer[]", "integer"], [False, False]
    yield linked, "ARRAY[true], b=>false", ["boolean[]", "boolean"], [False, False]
    yield linked, "b=>NULL, a=>ARRAY[NULL]", ["text[]", "text"], [False, True]
    yield linked, "a=>ARRAY[7::bigint], b=>1", None, None
    yield linked, "a=>ARRAY[NULL]::integer[], b=>NULL", ["integer[]", "integer"], [False, True]
    yield linked, "a=>NULL::integer[], b=>1::integer", ["integer[]", "integer"], [True, False]


def check(args, path, db, forms, call, types, flags):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    reports = [assurance(args.binary, s, "contract", path) for s in forms]
    if args.baseline:
        require(all(r["status"] == "unsupported" and "namedCall" not in r for r in reports), (call, reports))
        return "deferred"
    a, b = [observe(db, s, call) for s in forms]
    require(a == b, (call, a, b))
    state = a["sqlstate"]
    ok = state == "00000"
    require(ok == (types is not None), (call, a))
    detail = reports[0].get("namedCall")
    for sql, r in zip(forms, reports, strict=True):
        exe = assurance(args.binary, sql, "checked", path)
        require(detail and r.get("namedCall") == exe.get("namedCall") == detail and
                r["status"] == ("valid" if ok else "invalid") and
                exe["status"] == ("checked" if ok else "rejected"), (call, sql, a, r, exe))
        require((r["evidence"], exe["evidence"]) == (("declarative-derivation", "checker-acceptance")
                                                      if ok else ("none", "none")),
                (call, r, exe))
        statement = typed(args.binary, sql, path)["static"]
        body = statement.get("bodyAssurance", statement)
        require(body["status"] == r["status"] and body.get("namedCall") == detail, (call, r, body))
        if not ok:
            require(r["diagnostic"] == exe["diagnostic"] and r["diagnostic"]["code"] == "postgresql." + state
                    and detail["sqlstate"] == state, (call, a, r, exe))
            continue
        require(detail["inputTypes"] == types and detail["nullInputs"] == flags, (call, a, r))
        require(all(bool(rep.get("routineBodySkipped")) == any(flags) for rep in (r, exe)), (call, r, exe))
        require(a["fields"][0][1] == types[0].replace("varchar", "character varying") and
                (a["rows"] == [[None]]) == any(flags), (call, a, r))
    return state


def pinned(binary):
    """Use the same registered declarations as the reviewed family replays."""
    row, = [r for r in population(json.loads(BASE.read_bytes()), "sql") if r["line"] == 934]
    require(row["sqlSha256"] == "39299894869bb42deb9392e28ec79d70030fa97122666ea751b14bb590e188eb", row)
    sql = definition(row)
    canonical = typed(binary, sql)["canonical"]
    require(digest(canonical.encode()) == "c1819afbb714bd94337a6e06d4a525a0a2c3f539dc6027416b907243673a6514", row)
    for actual, item_type, result in [
        ("a=>7::bigint", "bigint", "7"),
        ("b=>'other',a=>'chosen'::text", "text", "chosen"),
        ("a=>ARRAY[1,2], flag=>false", "integer[]", None),
        ("b=>ARRAY[3],a=>ARRAY[1,NULL],flag=>false", "integer[]", "{3}"),
        ("'a'::text,flag=>false,b=>'b'::text", "text", "b"),
        ("a=>7::bigint,b=>NULL::integer", None, None),
    ]:
        types = [item_type, item_type, "boolean"] if item_type else None
        yield (sql, canonical), "dfunc", actual, types, result
    blocks = programs()
    for line, name, actual, types, result in [
        (1256, "rwagg_sfunc", "ARRAY[3], y=>ARRAY[1,2]", ["integer[]"] * 2, "{1,1,1,1}"),
        (1263, "rwagg_finalfunc", "x=>ARRAY[NULL::integer]", ["integer[]"], "{NULL,NULL,NULL,NULL}"),
        (1263, "rwagg_finalfunc", "x=>ARRAY[]::integer[]", ["integer[]"], "{NULL,NULL,NULL,NULL}"),
        (1565, "f1", "x=>1::bigint", ["bigint"], "2"),
        (1575, "f1", "x=>1::bigint", ["bigint"], "{2,3}"),
        (1584, "f1", "x=>ARRAY[2::bigint, 3]", ["bigint[]"], "2"),
        (1584, "f1", "x=>ARRAY[NULL,'a']", ["text[]"], None),
        (1584, "f1", "x=>ARRAY[]::integer[]", ["integer[]"], None),
        (1595, "f1", "x=>ARRAY[true, NULL]", ["boolean[]"], "{t,NULL}"),
        (1595, "f1", "x=>ARRAY['a','b']", ["text[]"], "{a,b}"),
        (1595, "f1", "x=>1::bigint", None, None),
        (1621, "f1", "y=>'bar',x=>'foo'", ["text", "text"], "{foo,bar}"),
        (1621, "f1", "y=>1::bigint,x=>7", ["bigint"] * 2, "{7,1}"),
        (1621, "f1", "x=>1,y=>'x'::text", None, None),
        (1746, "duplic", "i=>1::bigint", ["bigint"], '(1,"{1,1}")'),
        (587, "add_group", "ARRAY[1],ad=>2,size=>3", ["integer[]", "integer", "integer"], "{1,2}"),
    ]:
        yield blocks[line], name, actual, types, result


def replay(args, path, db):
    counts = Counter()
    for forms, name, actual, types, result in pinned(args.binary):
        call = f"SELECT public.{name}({actual})"
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
        language = "sql" if name == "dfunc" else "plpgsql"
        observations = [observe(db, s, call) for s in forms]
        a, b = observations
        state = "42883" if types is None else "00000"
        require(a == b and a["sqlstate"] == state and (types is None or a["rows"] == [[result]]), (call, a, b))
        reports = [assurance(args.binary, s, tier, path) for s in forms for tier in ("contract", "checked")]
        if args.baseline:
            require(all(r["status"] == "unsupported" and "namedCall" not in r for r in reports), (call, reports))
            counts[language, "deferred"] += 1
            continue
        detail = reports[0].get("namedCall")
        require(detail and all(r.get("namedCall") == detail for r in reports), (call, reports))
        expect = ["invalid", "rejected"] if types is None else ["valid", "checked"]
        require([r["status"] for r in reports] == expect * 2, (call, reports))
        if types is None:
            require(all(r["diagnostic"]["code"] == "postgresql." + state for r in reports), (call, reports))
        else:
            require(detail["inputTypes"] == types and not any(r.get("routineBodySkipped") for r in reports),
                    (call, reports))
        counts[language, state] += 1
    expected = ({("sql", "deferred"): 6, ("plpgsql", "deferred"): 16} if args.baseline else
                {("sql", "00000"): 5, ("sql", "42883"): 1, ("plpgsql", "00000"): 14, ("plpgsql", "42883"): 2})
    require(counts == expected, counts)
    print("Vendored calls with scalar and array literals", counts)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    counts = Counter()
    declarations = {}
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(tmp) / "schema.json"
        replay(args, path, db)
        for signature, actual, types, flags in examples():
            if signature not in declarations:
                sql = "CREATE FUNCTION f" + signature + " LANGUAGE sql STRICT AS 'SELECT $1'"
                item = typed(args.binary, sql)
                canonical = typed(args.binary, item["canonical"])
                require(item["ast"] == canonical["ast"] and item["canonical"] == canonical["canonical"], sql)
                declarations[signature] = (sql, item["canonical"])
            call = "SELECT public.f(" + actual + ")"
            counts[check(args, path, db, declarations[signature], call, types, flags)] += 1
        simple = declarations["(a anyelement, b anyelement) RETURNS anyelement"]
        for actual in ["a=>'not-an-integer',b=>1", "b=>TRUE, a=>'true'", "a=>'x',b=>NULL",
                       "a=>ARRAY[1],b=>'{2}'", "a=>'v',b=>'w'"]:
            path.write_text(json.dumps(dict(tables=[], routineNamedCall=f"SELECT public.f({actual})")))
            for s in simple:
                r = assurance(args.binary, s, "contract", path)
                require(r["status"] == "unsupported" and "namedCall" not in r, (actual, r))
        # This previously deferred control now checks a rectangular matrix.
        # PostgreSQL represents both ranks by a single integer[] type.
        matrix = "SELECT public.f(a=>ARRAY[ARRAY[1]])"
        code = check(args, path, db, next(iter(declarations.values())), matrix, ["integer[]"], [False])
        require(code == ("deferred" if args.baseline else "00000"), code)
        boundaries = {
            "-32768::smallint": "22003", "32768::smallint": "22003", "ARRAY[32768]::smallint[]": "22003",
            "ARRAY[]": "42P18", "ARRAY[1,'bad']": "22P02", "ARRAY['bad']::date[]": "22007",
            "ARRAY[true,1]": "42804", "ARRAY[ARRAY[1],ARRAY[2,3]]": "2202E", "ARRAY[1]::local_type[]": "42704",
            "'a'::varchar(1)": "00000", "column_ref": "42703", "now()": "00000",
        }
        for expr, state in boundaries.items():
            call = f"SELECT public.f(a=>{expr})"
            path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
            for s in next(iter(declarations.values())):
                observed = observe(db, s, call)
                require(observed["sqlstate"] == state, (expr, state, observed))
                r = assurance(args.binary, s, "contract", path)
                require(r["status"] == "unsupported" and "namedCall" not in r, (expr, r))
    require(counts == ({"deferred": 59} if args.baseline else {"00000": 52, "42883": 6, "42601": 1}), counts)
    print("Polymorphic calls with scalar and array literals", counts)


if __name__ == "__main__":
    main()
