#!/usr/bin/env python3
"""Compare supplied local domain and composite bindings with stock PostgreSQL 16.15."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_postgresql_cli import connection, sql_literal
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources

PINS = {
    ("src/test/regress/sql/plpgsql.sql", 3211):
        "f500922254535a28e24167b86b938b858b364ae6e8cb7b70635cceb384f11d49",
    ("src/test/regress/sql/domain.sql", 666):
        "b6009526a024efd394f31bb612d1f511a43ebe774f30b11adf40b30ad55ba192",
    ("src/test/regress/sql/domain.sql", 679):
        "b5c32b04e37e660933ba4df666b22cace3389f3a892bf28b759a5fee609eb281",
    ("src/test/regress/sql/domain.sql", 709):
        "0c1e37592263cf8927175faff456e62c54be8112ce27d459fe18513bd6217c50",
    ("src/test/regress/sql/plpgsql.sql", 2686):
        "60392a413ebcd9181e3274ee25b7d1491972ac3fb5e1c3e7903fb4e3aa37e0aa",
    ("src/test/regress/sql/plpgsql.sql", 2696):
        "ac7489b9e9cdd7886568fa43d1469c49e84f88220e5b432278f8cb8ff16f7350",
    ("src/test/regress/sql/plpgsql.sql", 3199):
        "a1f850eb55df099d0ab5cee86a42a5a7a341fc08920c989368f0145fd1063094",
    ("src/test/regress/sql/plpgsql.sql", 4350):
        "b0043a6c4b94bff03ee92fbac67ccf058820ee7555ac7300e58d184df1f4f1a1",
    ("src/test/regress/sql/plpgsql.sql", 4357):
        "a207b44da9803b8a6761ec89c1e32b6e6bd0ab8942cfc02e304ad13132356923",
    ("src/test/regress/sql/plpgsql.sql", 4372):
        "6a8a75289923f7883f756ff0d3d64a0411ed71e72d34f5582417bf9c73f3826b",
    ("src/test/regress/sql/plpgsql.sql", 4380):
        "ac7e029f61c768877a8de8d062db45794232cdfe0732f625572d476c5758d7f5",
    ("src/test/regress/sql/plpgsql.sql", 4344):
        "cdeb724701fe1848e7fb32fad6ca0c6eb505f0183cc5b305c0762ee700534366",
    ("src/test/regress/sql/plpgsql.sql", 4366):
        "ba38a85f216f718ac98a2deab88a75ca96534b9491b7eabe894ff0bcdafec237",
}


def sources():
    out = {}
    for upstream, path, _ in vendored_sources():
        if not any(src == upstream for src, _ in PINS):
            continue
        text = path.read_text()
        for kind, start, end in source_spans(text):
            key = upstream, text.count("\n", 0, start) + 1
            if kind != "sql" or key not in PINS:
                continue
            sql = text[start:end]
            assert hashlib.sha256(sql.encode()).hexdigest() == PINS[key]
            assert key[1] not in out
            out[key[1]] = sql
    assert len(out) == len(PINS)
    return out


def verify(path, sql, schema, expected, field="resolvedLocal"):
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text(json.dumps(schema))
    inline = sql.lstrip().lower().startswith("do ")
    args = ["--schema", str(path)]
    for level, valid, invalid in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
        result = invoke(["--assurance", level, *args], stdin=sql)
        doc = json.loads(result.stdout)
        state = expected and expected.get("sqlstate")
        want = "unsupported" if expected is None else invalid if state else valid
        assert result.returncode == EXIT_CODES[doc["status"]]
        if "bodyContext" in doc:
            from plpgsql_body_context import symbolic_body
            assert expected is None and schema == {"tables": []}
            ctx = doc["bodyContext"]
            assert (ctx["site"], ctx["kind"]) in {("compilation", "local-type"), ("call", "type-resolution")}
            assert doc["status"] == invalid
            assert symbolic_body(doc)["status"] == want
        else:
            assert doc["status"] == want, (sql, schema, want, doc)
        if not inline:
            creation = doc.pop("creationAssurance")
            check_registration(EXE, schema, sql, creation)
            assert doc["stage"] == "plpgsql-body"
        if expected is None:
            assert "resolvedLocal" not in doc and "compositeInto" not in doc
        else:
            if state:
                assert doc["diagnostic"]["code"] == "postgresql." + state
            assert doc["externalConditions"]
            fact = doc[field]["resolvedLocal"] if field == "inlineType" else doc[field]
            assert fact == expected, doc
        if level == "contract":
            body = doc
            if not inline:
                registration = creation
    result = invoke(["--postgres-typed", *args], stdin=sql)
    entry, = json.loads(result.stdout)["statements"]
    item = entry["static"]
    if inline:
        compilation = item.pop("inlineCompilation")
        assert compilation["stage"] == "plpgsql-inline-compilation" and compilation["status"] == (
            "valid" if field == "inlineType" else "unsupported")
        assert item == body, entry
    else:
        assert item == {**registration, "bodyAssurance": body}, entry


def domain(layers, oid, typmod=-1, checks=()):
    return {"layers": layers, "schema": "public", "baseOid": oid, "typmod": typmod,
            "checks": list(checks), "default": None, "notNull": False}


def composite(name, oids, strict=False):
    return {"schema": "public", "name": name, "attributeOids": oids, "typmods": [-1]*len(oids),
            "strictMultiAssignment": strict}


def compare(pg, path, sql, setup, binding, rule, args=None, call=None, value=None, error=None, failed=None):
    schema = {"tables": [], "plpgsqlLocalBinding": binding}
    inline = args is None
    if not inline:
        schema["routineInvocationArguments"] = args
    target = binding["layers"][0] if "layers" in binding else binding["name"]
    expected = {"stage": "inline-entry" if inline else "function-invocation", "type": target, "rule": rule,
                "sqlstate": error, "value": value, "failedWrite": failed}
    for text in (sql, canonical(sql)):
        verify(path, text, schema, expected)
        command = "BEGIN; SET LOCAL search_path TO public, pg_catalog; " + setup + "; "
        if inline:
            command += "SET LOCAL transaction_read_only=on; " + text
        else:
            command += (text + "; SET LOCAL transaction_read_only=on; "
                        f"SELECT coalesce(({call})::text,'<null>')")
        output = native(pg, command + "; ROLLBACK;", error)
        if not error:
            assert output == ("" if inline else "<null>" if value is None else value), (command, output)


def cells(pg, path, src):
    for line, layers in [(666, ["mynums"]), (679, ["mynums2", "mynums"])]:
        setup = "CREATE DOMAIN mynums AS numeric(4,2)[1]"
        if line == 679:
            setup += "; CREATE DOMAIN mynums2 AS mynums"
        image = domain(layers, 1231, 4*65536+2+4)
        for arg, value in [(1.2345, "1.23"), (1.235, "1.24"), (-1.235, "-1.24"), (-0.004, "0.00"),
                           (None, None), (99.994, "99.99"), (99.995, False), (-100, False)]:
            failure = value is False
            call = f"array_elem_check(({'NULL' if arg is None else arg})::numeric)"
            compare(pg, path, src[line], setup, image, "numeric-cell", [arg], call,
                    None if failure else value, "22003" if failure else None, 1 if failure else None)
    for precision, scale, arg, expected in [(3, 0, -2.5, "-3"), (9, 4, 1.23456, "1.2346"),
                                             (3, 1, 0.05, "0.1"), (2, 2, 0.995, False)]:
        image = domain(["mynums"], 1231, precision*65536 + scale + 4)
        failed = expected is False
        compare(pg, path, src[666], f"CREATE DOMAIN mynums AS numeric({precision},{scale})[]",
                image, "numeric-cell", [arg], f"array_elem_check(({arg})::numeric)",
                None if failed else expected, "22003" if failed else None, 1 if failed else None)
    check = "VALUE[1] < VALUE[2]"
    image = domain(["orderedpair"], 1007, checks=[check])
    for arg in [None, -5, 1, 2, 12]:
        failed = arg is not None and arg <= 1
        call = f"array_elem_check(({'NULL' if arg is None else arg})::int)"
        compare(pg, path, src[709], f"CREATE DOMAIN orderedpair AS int[2] CHECK ({check})",
                image, "ordered-cell", [arg], call, None if failed or arg is None else str(arg),
                "23514" if failed else None, 2 if failed else None)


def records(pg, path, src):
    for definition in (src[3199], src[3211]):
        compare(pg, path, definition, "CREATE TYPE compostype AS (x int, y varchar)",
                composite("compostype", [23, 1043]), "record-int4", [], "compos()", error="22P02")
    for line, widths in [(2686, [2, 3]), (2696, [1])]:
        for strict in [True, False]:
            for n in [1, 2, 3]:
                mode = "strict_multi_assignment" if strict else "none"
                failed = next((i for i, width in enumerate(widths, 1) if strict and n != width), None)
                cols = ",".join(f"v{i} int" for i in range(n))
                setup = f"CREATE TYPE test_01 AS ({cols}); SET LOCAL plpgsql.extra_errors='{mode}'"
                compare(pg, path, src[line], setup, composite("test_01", [23]*n, strict), "record-into",
                        error="42804" if failed else None, failed=failed)


def positive_checks(pg, path, src):
    for line, failed in [(4350, None), (4357, 2), (4372, None), (4380, 2)]:
        array = line >= 4372
        helper = src[4366 if array else 4344]
        name = "plpgsql_arr_domain" if array else "plpgsql_domain"
        base = "int[]" if array else "int"
        setup = helper + f" CREATE DOMAIN {name} AS {base} CHECK ({name}_check(value))"
        image = domain([name], 1007 if array else 23, checks=[helper])
        compare(pg, path, src[line], setup, image, "positive-check",
                error="23514" if failed else None, failed=failed)
        relaxed = helper.replace("val > 0", "val >= 0")
        if not array:
            assert relaxed != helper
            compare(pg, path, src[line], setup.replace(helper, relaxed),
                    domain([name], 23, checks=[relaxed]), "integer-checks")


# Explicit compact entry checks use a two-field strict composite and
# nullable positive domains. The supplied-binding controls vary both.
INLINE_TYPES = {
    387: ("hstore-read", None, None),
    2686: ("record-into", "42804", 2),
    2696: ("record-into", "42804", 1),
    4350: ("positive-check", None, None),
    4357: ("positive-check", "23514", 2),
    4372: ("positive-check", None, None),
    4380: ("positive-check", "23514", 2),
}


def guards(path, src):
    for line, text in src.items():
        if line in INLINE_TYPES:
            rule, code, failed = INLINE_TYPES[line]
            name = "test_01" if line in (2686, 2696) else "plpgsql_arr_domain" if line >= 4372 else "plpgsql_domain"
            verify(path, text, {"tables": []}, dict(stage="inline-entry", type=name, rule=rule,
                                                    sqlstate=code, value=None, failedWrite=failed), "inlineType")
        elif line not in (4344, 4366):
            verify(path, text, {"tables": []}, None)
    correct = domain(["mynums"], 1231, 4*65536+6)
    for extra in [{"notNull": True}, {"layers": ["other"]}, {"checks": ["false"]},
                  {"typmod": -1}, {"baseOid": 1007}, {"default": 0}]:
        verify(path, src[666], {"tables": [], "routineInvocationArguments": [1.235],
                               "plpgsqlLocalBinding": {**correct, **extra}}, None)
    verify(path, src[666], {"tables": [], "routineInvocationArguments": ["1.235"],
                            "plpgsqlLocalBinding": correct}, None)
    mixed = composite("test_01", [23, 25])
    verify(path, src[2686], {"tables": [], "plpgsqlLocalBinding": mixed},
           dict(type="test_01", numbering="physical", liveAttributes=[1, 2], strictMultiAssignment=False,
                assignments=[dict(found=True, values=[1, "2"])] * 2,
                failedWrite=None, failedAttribute=None, sqlstate=None), "compositeInto")
    verify(path, src[2686], {"tables": [], "plpgsqlLocalBinding": dict(mixed, typmods=[-1])}, None)
    altered = src[4344].replace("val > 0", "val + 1 > 0")
    assert altered != src[4344]
    verify(path, src[4357], {"tables": [], "plpgsqlLocalBinding":
                             domain(["plpgsql_domain"], 23, checks=[altered])}, None)


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    src = sources()
    cells(pg, path, src)
    records(pg, path, src)
    positive_checks(pg, path, src)
    guards(path, src)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        exercise(pg, Path(tmp) / "locals.json")
    print("PostgreSQL 16.15 matched local domain conversions and strict composite assignments")


if __name__ == "__main__":
    main()
