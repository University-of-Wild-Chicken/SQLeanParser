#!/usr/bin/env python3
"""Compare PL/pgSQL return proofs, open value rules and guarded calls against PostgreSQL 16.15."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources

# Reviewed definition and rendering digests. Mutations never reach PostgreSQL.
PINS = {
    1256: (
        "src/test/regress/sql/aggregates.sql",
        "d79a119062c423f7daeb3475fa4c1ad4a69ae969bddcb8ea0ee5330b91affe33",
        "cdfa22b3faae65282dc8688da2719ca55bd1b9f133cc4b5f0cc0be3d8f867338"),
    1263: (
        "src/test/regress/sql/aggregates.sql",
        "49c4db4986c06f45c6faeb128fa669493c8f29de77a00f5b0a537dc286425ae8",
        "8a367772e27373682c5bd0a5c1e276ef866c73fcead84f738f9511267e697f75"),
    229: (
        "src/test/regress/sql/enum.sql",
        "34007497a080a73071a79116271069d43aeb868e0c9620286225a79015a7d9c3",
        "0a4b91b8f2ed951f227cf2b5741b80d01663bbeb07958c982d24c5cd13d14503"),
    868: (
        "src/test/regress/sql/multirangetypes.sql",
        "e1900abd4bd1f551ee2d6c07599cbe15ba2aed49fdc289db5deeabbf68f6c8e7",
        "a47bfd172cd55419e571d3122903cbb8c87d7e00c5f85f4e7e174254a65c525a"),
    1565: (
        "src/test/regress/sql/plpgsql.sql",
        "eb2dbcdf80b29557be2d02c27a56c491156f8ade31a1e4302fbe62ed775aae83",
        "50ff7c1148db536579e43315ccc39d188df082e598b37b5d786751be779b3ab4"),
    1575: (
        "src/test/regress/sql/plpgsql.sql",
        "cf26c720e98a9ac25f7827c5f76fda42a3a34c2d86b7ac82fc1c1e8b19e57a00",
        "d5c1c7e182b020df6ed8d4d4fd55915c9772a51929c7205e0a46390df3ebb5fe"),
    1584: (
        "src/test/regress/sql/plpgsql.sql",
        "74f4fc7e5247c896a130ced57b972150e4bbb8937f4417a273b149c194506559",
        "9c429c829ade30198c578fc3e129291f55789e7b2909e69dbba8cdf7045af1b5"),
    1595: (
        "src/test/regress/sql/plpgsql.sql",
        "04539f22d805dff02a32dfa30ca1db7c2a1c42e45f23cce6bd92ce648a0e7ff6",
        "d5d0171fafbcd05772457b1268d288c2f5b53c7c3bc27613fc3304f16b86d413"),
    1612: (
        "src/test/regress/sql/plpgsql.sql",
        "33585276d5107aa4ab6020ee8da0e835d4c4e52e95949ad59759e9eec6cb9010",
        "db1ddd25ebc2ce8b38b7791fe1a94d6ca0461d21250d1e65de09ff7b13118737"),
    1621: (
        "src/test/regress/sql/plpgsql.sql",
        "888c9975bfffc7475bcb2c3994915f5df557e37f61458ddbce740777cdd8feb5",
        "0f9edd7fc361d4bc2a5d18dbbe5a0728ddf0e50705cb96aa5eb30793e598b693"),
    1630: (
        "src/test/regress/sql/plpgsql.sql",
        "ca859a83aba7a34cfc90345b279d01a9ebcc14c00edf2d4ff25654e675f79678",
        "33f74be6ed902f3699d9812eeee5afbca7c1e11486b0cd2c4618c144bcef4be0"),
    1647: (
        "src/test/regress/sql/plpgsql.sql",
        "0fa1faf59ca5c429fbd2dced9041b41cc69ae1fbe4384ccc3dfee9b245d0279b",
        "d2c4dde0a01846dbf19c9c36b2e22a91466dcd85d710867702f1396a6ebb3d7c"),
    1656: (
        "src/test/regress/sql/plpgsql.sql",
        "dbcb978571e606486a5261262d5b5a6c7efbd7253fc268dc72486258fc60c793",
        "a1b704ee271dc655dd252bc9e300706b5b8d1f7e5b29fe925137d102aba94240"),
    1746: (
        "src/test/regress/sql/plpgsql.sql",
        "40c39330def0203e182a2e990ffd994c962e043d3563c99e6bdd68baadbfe23e",
        "ff47b117939764831ede3572ae2350afd69b438716a340810baca973e3e94d5b"),
    1758: (
        "src/test/regress/sql/plpgsql.sql",
        "f2326974c49b492011ddfba9538529f298b493eb95fa29a5f9222fbde547e3f0",
        "c91986872aef3f7046cdd970cc4a955d28844b22116ea4b04fde074f3272c358"),
    587: (
        "src/test/regress/sql/polymorphism.sql",
        "795bf086e1e821e32ea420dd47fce7fe04c23b274c442c418cfa98a2d9c70aca",
        "fa54e715bac5a9c468777eccd176fa71237f454d1eba141ece4700e16446bbc7"),
    1192: (
        "src/test/regress/sql/updatable_views.sql",
        "03eb9c34131dffe7619a93deed76d683fbc0838021e66fcc2784526b2835c033",
        "82a380db2efd7995d59729da96e82837bbccd37dce2660ffd0fe5e47faa5782a"),
    1202: (
        "src/test/regress/sql/updatable_views.sql",
        "77d7dde133b1148ce1e62a5be4f3a0eb58409576b7619657e4a3e639098e2935",
        "7e55ab3b55bd18afcedee0218fe87837b3d52a7b1423e76beca90fd157fcbb2d"),
}

MUTATIONS = [
    (1256, 'ARRAY[4]', 'ARRAY[0]'),
    (1263, 'res x%TYPE', 'res bad%TYPE'),
    (229, "'omg'", 'missing'),
    (868, 'multirange($1)', 'public.multirange($1)'),
    (1565, 'x + 1', 'x + 1.5'),
    (1575, 'x + 2', 'x + missing'),
    (1584, 'x[1]', 'x[missing]'),
    (1595, 'return x', 'return missing'),
    (1612, 'lower(x)', 'public.lower(x)'),
    (1621, 'array[x, y]', 'array[x, missing]'),
    (1630, 'lower(x)', 'unknown_column'),
    (1647, 'return x', 'return y'),
    (1656, 'x := a || b', 'x := d || b'),
    (1746, 'j := i;', 'j := k;'),
    (1758, 'j := lower(i)', 'j := i'),
    (587, '< size', '<= size'),
    (1192, 'snooped value: %', 'snooped value: %%'),
    (1202, 'RETURN true', 'RETURN missing'),
]

X = ["input", 1]
Y = ["input", 2]
LOWER = ["lower", 1]
UPPER = ["upper", 1]
INDEX = ["index", 1, 1]
SIMPLE = "anyelement"
ARRAY = "anyarray"
COMMON = "anycompatible"
COMMON_ARRAY = "anycompatiblearray"

INPUTS = {
    1256: [ARRAY, ARRAY], 1263: [ARRAY], 229: ["anyenum"], 868: ["anyrange"],
    1565: [SIMPLE], 1575: [SIMPLE], 1584: [ARRAY], 1595: [ARRAY], 1612: ["anyrange"],
    1621: [COMMON, COMMON], 1630: ["anycompatiblerange", COMMON, COMMON],
    1647: ["anycompatiblerange", COMMON_ARRAY], 1656: [SIMPLE, ARRAY, COMMON, COMMON],
    1746: [SIMPLE], 1758: ["anycompatiblerange"], 587: [ARRAY, SIMPLE, "integer"],
    1192: [SIMPLE], 1202: [SIMPLE],
}

# Independently transcribed from the PL targets, in OUT declaration order.
EXPECTED = {
    1256: ("array-fill", [ARRAY], [["array", *([["index", 2, 1]] * 4)]]),
    1263: ("local-type", [ARRAY], [["array", INDEX, INDEX, INDEX, INDEX]]),
    229: ("enum-text", ["text"], [["enumSuffix", 1, "omg"]]),
    868: ("return", ["anymultirange"], [["multirange", 1]]),
    1565: ("integral", [SIMPLE], [["add", 1, 1]]),
    1575: ("integral", [ARRAY], [["array", ["add", 1, 1], ["add", 1, 2]]]),
    1584: ("return", [SIMPLE], [INDEX]),
    1595: ("return", [ARRAY], [X]),
    1612: ("return", [ARRAY], [["array", LOWER, UPPER]]),
    1621: ("return", [COMMON_ARRAY], [["array", X, Y]]),
    1630: ("return", [COMMON_ARRAY], [["array", LOWER, UPPER, Y, ["input", 3]]]),
    1647: ("return", ["anycompatiblerange"], [X]),
    1656: ("out-assignments", [ARRAY, COMMON_ARRAY],
           [["prepend", X, 2], ["array", ["input", 3], ["input", 4]]]),
    1746: ("out-assignments", [SIMPLE, ARRAY], [X, ["array", X, X]]),
    1758: ("out-assignments", [COMMON, COMMON_ARRAY], [LOWER, ["array", LOWER, UPPER]]),
    587: ("array-upper", [ARRAY], [["appendBelow", 1, 2, 3]]),
    1192: ("boolean", ["boolean"], [["notice", "snooped value: ", 1, "", True]]),
    1202: ("boolean", ["boolean"], [["boolean", True]]),
}


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def programs():
    found = {}
    for source, path, _ in vendored_sources():
        if not any(x[0] == source for x in PINS.values()):
            continue
        text = path.read_text()
        for kind, a, b in source_spans(text):
            if kind != "sql":
                continue
            line = text.count("\n", 0, a) + 1
            if line not in PINS or PINS[line][0] != source:
                continue
            sql = text[a:b]
            assert digest(sql) == PINS[line][1] and line not in found
            printed = canonical(sql)
            assert digest(printed) == PINS[line][2]
            found[line] = sql, printed
    assert found.keys() == PINS.keys() == INPUTS.keys() == EXPECTED.keys() == CALLS.keys()
    return found


# Keep the original hash-selected cohort, including the declarations
# now decided without a specific argument vector.
# Each proof quantifies over the binding scope reported for its operation.
UNIVERSAL = {PINS[line][1]: line for line in (
    229, 868, 1192, 1202, 1256, 1263, 1584, 1595, 1612, 1621, 1630, 1647, 1746, 1758)}


def check_return(key, body, tier="contract", compact=False):
    line = UNIVERSAL[key]
    _, outputs, operations = EXPECTED[line]
    status, evidence = (("valid", "declarative-derivation") if tier == "contract"
                        else ("checked", "checker-acceptance"))
    require(body["profile"] == "sqlean-pg16-routine-body-v0.1" and body["stage"] == "plpgsql-body" and
            body["status"] == status and body["evidence"] == evidence and body.get("diagnostic") is None and
            "staticContract" not in body and "routineOutputColumns" not in body, (key, body))
    proof = body["polymorphicReturn"]
    if line in (1746, 1758):
        require(len(outputs) == len(operations) == 2, (key, outputs, operations))
        fields = dict(outputs=outputs, operations=operations)
    else:
        result, = outputs
        operation, = operations
        fields = dict(result=result, operation=operation)
    scope = "ordinary-array-bindings" if line in (1256, 1263) else "all-resolved-calls"
    require(proof == dict(stage="function-invocation", scope=scope,
                          inputs=INPUTS[line], strict=line in (1202, 1263), **fields), (key, proof))
    if line in (1256, 1263, 1192) and not compact:
        pending = body["invocationAssurance"]
        original = pending["staticContract"]
        require(pending["status"] == "unsupported" and
                pending["diagnostic"]["code"] == "routine_polymorphic_invocation" and
                original["kind"] == "plpgsql-polymorphic" and original["invocation"] == "unresolved" and
                original["strict"] == proof["strict"] and original["inputs"] == INPUTS[line] and
                (original["path"], original["outputs"], original["tokens"]) == EXPECTED[line] and
                original["conditions"] and original["obligations"], (key, body))
    if not compact:
        require(body["externalConditions"], (key, body))
    return proof


def verify(path, sql, schema, expected):
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    open_code = "routine_polymorphic_invocation"
    for level in ("contract", "checked"):
        result = invoke(["--assurance", level, *flags], stdin=sql)
        value = json.loads(result.stdout)
        registration = value.pop("creationAssurance")
        check_registration(EXE, schema, sql, registration)
        if expected in UNIVERSAL.values():
            proof = check_return(PINS[expected][1], value, level)
            assert result.returncode == EXIT_CODES[value["status"]]
            if level == "contract":
                creation, body = registration, value
            else:
                assert proof == body["polymorphicReturn"]
            continue
        from plpgsql_body_context import stock_obligation
        assert result.returncode == EXIT_CODES[value["status"]]
        pending = stock_obligation(sql, value, "call") if expected is not None else value
        assert (pending["status"], pending["diagnostic"]["code"]) == ("unsupported", open_code), (sql, value)
        assert pending["stage"] == "plpgsql-body" and pending["evidence"] == "none"
        if expected is None:
            assert "staticContract" not in value, (sql, value)
        else:
            proof = value["staticContract"]
            assert (proof["kind"], proof["stage"], proof["invocation"]) == (
                "plpgsql-polymorphic", "function-invocation", "unresolved"), proof
            assert proof["conditions"] and proof["obligations"]
            assert proof["inputs"] == INPUTS[expected], proof
            assert proof["strict"] == (expected in (1263, 1202))
            assert (proof["path"], proof["outputs"], proof["tokens"]) == EXPECTED[expected], (sql, proof)
        if level == "contract":
            creation, body = registration, value
        else:
            assert body.get("staticContract") == value.get("staticContract")
    doc = invoke(["--postgres-typed", *flags], stdin=sql)
    assert doc.returncode == 0
    entry, = json.loads(doc.stdout)["statements"]
    assert entry["static"] == {**creation, "bodyAssurance": body}
    return body.get("polymorphicReturn", body.get("staticContract"))


# Deliberately use non-default lower bounds, different compatible argument
# types, both null containers and null cells, empty ranges and overflow.
CALLS = {
    1256: [("rwagg_sfunc(ARRAY[9], '[0:1]={3,8}'::int[])", "{8,8,8,8}"),
           ("rwagg_sfunc(NULL::text[], ARRAY[NULL]::text[])", "{NULL,NULL,NULL,NULL}")],
    1263: [("rwagg_finalfunc('[2:3]={6,7}'::int[])", "{NULL,NULL,NULL,NULL}"),
           ("rwagg_finalfunc(ARRAY['red'::text])", "{red,red,red,red}"),
           ("rwagg_finalfunc(NULL::int[])", "<null>")],
    229: [("echo_me('blue'::sample_metal)", "blueomg"), ("echo_me(NULL::sample_metal)", "<null>")],
    868: [("mr_polymorphic('[2,8)'::int4range)", "{[2,8)}"),
          ("mr_polymorphic('empty'::numrange)", "{}"), ("mr_polymorphic(NULL::int8range)", "<null>")],
    1565: [("f1(-20)", "-19"), ("f1(2147483647)", "22003"),
           ("f1(2147483647::bigint)", "2147483648"), ("f1(NULL::integer)", "<null>")],
    1575: [("f1(1)", "{2,3}"), ("f1(2147483646)", "22003"),
           ("f1(9223372036854775807::bigint)", "22003"), ("f1(NULL::bigint)", "{NULL,NULL}")],
    1584: [("f1('[0:1]={2,5}'::int[])", "5"), ("f1('[2:3]={2,5}'::int[])", "<null>"),
           ("f1(NULL::int[])", "<null>")],
    1595: [("f1('[0:1]={2,NULL}'::int[])", "[0:1]={2,NULL}"), ("f1(NULL::text[])", "<null>")],
    1612: [("f1('[3,7]'::int4range)", "{3,8}"), ("f1('empty'::int4range)", "{NULL,NULL}"),
           ("f1('(,5)'::numrange)", "{NULL,5}")],
    1621: [("f1(2::smallint,99999)", "{2,99999}"), ("f1(NULL::int,4.5)", "{NULL,4.5}")],
    1630: [("f1('[4,6)'::int4range,3,8::smallint)", "{4,6,3,8}"),
           ("f1('empty'::numrange,3::numeric,NULL::numeric)", "{NULL,NULL,3,NULL}")],
    1647: [("f1('[2,7)'::numrange, ARRAY[2])", "[2,7)"),
           ("f1(NULL::int4range,ARRAY[7])", "<null>")],
    1656: [("f1(8, '[0:1]={7,9}'::int[], 1::smallint, 4.5)", "[0:2]={8,7,9}|{1,4.5}"),
           ("f1(NULL::int,NULL::int[],3,4)", "{NULL}|{3,4}")],
    1746: [("duplic(9)", "9|{9,9}"), ("duplic(NULL::text)", "<null>|{NULL,NULL}")],
    1758: [("duplic('[3,7)'::int4range)", "3|{3,7}"),
           ("duplic('empty'::numrange)", "<null>|{NULL,NULL}")],
    587: [("add_group(NULL::int[],8,0)", "{8}"), ("add_group('{}'::int[],8,5)", "{}"),
          ("add_group('[0:1]={2,3}'::int[],9,2)", "[0:2]={2,3,9}"),
          ("add_group('[0:1]={2,3}'::int[],9,1)", "[0:1]={2,3}"),
          ("add_group(ARRAY[1],NULL::int,8)", "{1,NULL}"),
          ("add_group(ARRAY[1],8,NULL::int)", "{1}")],
    1192: [("snoop(42)", "true"), ("snoop(NULL::text)", "true")],
    1202: [("leakproof(42)", "true"), ("leakproof(NULL::text)", "<null>")],
}


# These calls violate, respectively, the availability of integral addition,
# common range subtype selection, and the one-dimensional append premise.
OUTSIDE = {
    1565: ("f1('red'::text)", "42883"),
    1575: ("f1('red'::text)", "42883"),
    1630: ("f1('[1,3)'::int4range,1,2.5)", "42883"),
    1647: ("f1('[2,7)'::int4range,ARRAY[1.5])", "42883"),
    587: ("add_group(ARRAY[[1,2],[3,4]],8,4)", "22000"),
}


def compare(pg, line, text, call, value):
    setup = "CREATE TYPE sample_metal AS ENUM ('blue','green'); " if line == 229 else ""
    cmd = "BEGIN; " + setup + text.rstrip(";") + "; SET LOCAL transaction_read_only=on; "
    if line in (1656, 1746, 1758):
        cmd += f"SELECT coalesce(a::text,'<null>'),coalesce(b::text,'<null>') FROM {call} AS t(a,b)"
    else:
        cmd += f"SELECT coalesce(({call})::text,'<null>')"
    cmd += "; ROLLBACK;"
    if value in ("22003", "42883", "22000"):
        native(pg, cmd, value)
    elif line == 1192:
        result = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1"], input=cmd,
                                text=True, capture_output=True, check=True, timeout=25)
        notice = "snooped value: " + ("<NULL>" if "NULL" in call else "42")
        assert result.stdout.strip() == value and result.stderr.count(notice) == 1, result
    else:
        observed = native(pg, cmd)
        assert observed == value, (line, call, value, observed)


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    sources = programs()
    count = 0
    for line, forms in sources.items():
        reports = []
        for text in forms:
            reports.append(verify(path, text, {"tables": []}, line))
            verify(path, text, {"tables": [], "routineInvocationNulls": [False]}, None)
            for call, expected in CALLS[line]:
                compare(pg, line, text, call, expected)
                count += 1
            if line in OUTSIDE:
                compare(pg, line, text, *OUTSIDE[line])
                count += 1
        assert reports[0] == reports[1]
    assert {line for line, _, _ in MUTATIONS} == PINS.keys()
    for line, before, after in MUTATIONS:
        sql = sources[line][0]
        assert before in sql
        changed = sql.replace(before, after)
        for form in (changed, canonical(changed)):
            verify(path, form, {"tables": []}, None)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as folder:
        count = exercise(pg, Path(folder) / "schema.json")
    print(f"Checked 18 symbolic PL/pgSQL bodies, {count} native calls and 72 mutation or scope guards.")


if __name__ == "__main__":
    main()
