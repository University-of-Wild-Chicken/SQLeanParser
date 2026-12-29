#!/usr/bin/env python3
"""Check NUMERIC spelling and bound ordering against PostgreSQL 16.15.

Only Parse and Describe see the test expressions. A cast through TEXT can
be described successfully even if the final conversion would fail at execution.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
import literal_input_pairs

PRIOR = "c8e02279e8c654f785adde3fea7a03bfe57234f0e4244cc6e9ae1ed69323e206"
SOURCES = "793c677b0ece8839d0c7ba3d358548da6913d8f76d28d88f7923ac6474733a15"
NATIVE = "f6c717e9e4acd2c9763940b262f54a51cd1acabe46728c2c077d9ea8728ceb74"
BEFORE = "9bdc06a1598c290a9d599298b6f1bae4cc0f090fde001ec38a967acc4bdb6642"
OIDS = {"numeric": 1700, "numrange": 3906, "nummultirange": 4532}


def new_numbers():
    for prefix, digits, wrong in (("0b", "1011", "2"), ("0o", "705", "8"), ("0x", "ABcd", "G")):
        for sign in ("", "+", "-"):
            for suffix in ("", "_", "_0", digits, "_" + digits, "_".join(digits), digits + "_", digits + "__0",
                           wrong, digits + wrong, digits + ".0", digits + "e+1", "+1", " 1", "__0"):
                yield sign + prefix + suffix
        yield f" \t-{prefix.upper()}_{digits} \n"
        yield prefix + digits * 24
    for raw in ("_1", "1_", "1__2", "1_.0", "1._0", "1_2.", "1_2.3_4", ".0_0", "._1", "1_2e_1",
                "0_1e1_0", "1e+_1", "1_2.e+3_0", "3.2_1e-0_1", "7e1_2_", "7e1__2", "1e1_",
                "Na_N", "0_x2", "0_0_0.0_0e0_0", "0_02", "nan(1)"):
        for sign in ("", "+", "-"):
            yield sign + raw
    for mantissa, exponent in product(("0", "1", "1.00", ".01"), (
            "13_1071", "131_072", "-16_383", "-16_384", "+1_073_741_823", "1_073_741_824",
            "-1_073_741_824", "0_000_000_001", "131_072bad", "1_073_741_824bad", "999_999_999_999_")):
        yield mantissa + "e" + exponent


def spans():
    for raw in new_numbers():
        if ")" in raw:
            raw = f'"{raw}"'
        yield f"[{raw},0]"
        yield f"(0,{raw})"
    # Compare unlike spellings of the same value, across signs and on
    # either side of a power of ten. Keep extra precision beyond float8.
    for x, y in (("0b1_000", "8"), ("+0o_12", "10"), ("-0x_fF", "-255"), ("1.2_0", "1.200"),
                 ("1.20e+0_2", "120"), ("-0x0", "+0"), ("0x1" + "0" * 32, str(2 ** 128)),
                 ("1_000.00000000000000000001", "1000"), ("-0.000_000_01", "-1e-8")):
        for a, b in ((x, y), (y, x)):
            for opening, closing in product("[(", ")]"):
                yield f"{opening}{a},{b}{closing}"
    for x, y in product(("0x10", "-0b_1", "0_0", "-1_2", "1_2e-4", "1_2e+4"),
                        ("-Infinity", "0", "1e-100", "0o_20", "16", "+inf", "NaN", "1__0", "1e-16384")):
        yield f"({x},{y}]"
    yield from ('["0x_1F","3_1"]', r"[1\_0,0b1010]", "[1e131_072,x)", "[0x_,1e-16384)")


def cases():
    # Last column records which conversions were previously unsupported.
    # The ordered sources and complete earlier reports are independently pinned.
    for i, raw in enumerate(new_numbers()):
        cast = f"'{raw}'::numeric" if i % 2 == 0 else f"CAST('{raw}' AS DECIMAL)"
        yield "numeric", "scalar", f"SELECT {cast} AS v", True
    for i, span in enumerate(dict.fromkeys(spans())):
        ns = "pg_catalog." if i % 2 else ""
        yield "numrange", "bounds", f"SELECT '{span}'::{ns}numrange AS v", True
        multi = "{empty, " + span + ", (,)}"
        yield "nummultirange", "members", f"SELECT '{multi}'::{ns}nummultirange AS v", True
    # A malformed outer range is rejected before subtype input. An already
    # closed multirange member is converted before a subsequent delimiter.
    for bad in ("1__0", "0x_", "1e131_072", "1e-16_384", "0x7"):
        yield "numrange", "precedence", f"SELECT '[{bad},1]tail'::numrange AS v", False
        yield "nummultirange", "precedence", f"SELECT '{{[{bad},1]tail}}'::nummultirange AS v", True
    for raw in ("", "abc", "0", "-0.0", "NaN", "+NaN", "-inf", "+Infinity", ".125", "1.", "1.e-5",
                "1e131071", "1e131072", "1e-16383", "1e-16384", "1e131072x", "1e1073741823bad",
                "0e1073741823", "0e1073741824"):
        yield "numeric", "control", f"SELECT '{raw}'::numeric AS v", False
    # A too-large exponent fails while scanning, before trailing junk.
    # Vertical tab and form feed are valid input whitespace in the C locale.
    for raw in ("1e1073741824bad", "1e-1073741824bad", "\v99", "\f0x8"):
        yield "numeric", "correction", f"SELECT '{raw}'::numeric AS v", False
    for name, values in (
            ("numeric", ["1__0", "0x_", "0b010", "1e-16384"]),
            ("numrange", ["[1__0,1]", "[0x20,1]", "[2,1]", "bad"]),
            ("nummultirange", ["{[0o8,1)}", "{[1e-16384,1)}", "{[2,1]}", "bad"])):
        for raw in values:
            yield name, "runtime", f"SELECT '{raw}'::text::{name} AS v", False


def earlier(group, deferred, current):
    if deferred:
        issue = dict(code="literal_input", message="This spelling requires additional PostgreSQL type input rules")
    elif group == "correction":
        issue = dict(code="postgresql.22P02", message="PostgreSQL rejects this literal during input conversion")
    else:
        return current
    return dict(assurance="declarative", evidence="none", profile="sqlean-basic-select-v0.37",
                status="unsupported" if deferred else "invalid", diagnostic=issue)


def executable(name, group, contract, state):
    # The expanded tier exposes NUMERIC as the wider 'real' family and
    # carries scalar conversion errors in its validation message.
    expanded = dict(assurance="executable", profile="sqlean-expanded-v0")
    if name == "numeric":
        if state == "00000":
            return dict(expanded, status="checked", catalogUnchanged=True, evidence="checker-acceptance",
                        typePrecision="family", outputColumns=[dict(name="v", type="real", nullable=False)])
        issue = dict(code="expanded.rejected", message=f"PostgreSQL {state} in literal input conversion")
        return dict(expanded, status="rejected", evidence="none", diagnostic=issue)
    if group == "runtime":
        # The legacy checker rejects a named range target after a TEXT
        # expression. It must never attempt to convert that text at parse time.
        issue = dict(code="expanded.rejected", message="invalid type modifiers")
        return dict(expanded, status="rejected", evidence="none", diagnostic=issue)
    result = dict(contract, assurance="executable", status="rejected")
    if state == "00000":
        result.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    return result


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    items = list(cases())
    require(fingerprint(items) == SOURCES, "changed numeric test population")
    rows, native = literal_input_pairs.inspect(binary, bins, path, [q for _, _, q, _ in items])
    require(fingerprint(native) == NATIVE, "native NUMERIC results changed")
    reports = [r["static"] for r in rows]
    prior = [earlier(g, u, doc) for (_, g, _, u), doc in zip(items, reports, strict=True)]
    require(fingerprint(prior) == BEFORE, "earlier numeric contracts changed")
    transitions, states, witnesses = Counter(), Counter(), {}
    corrections = []
    for i, ((name, group, sql, deferred), doc, result) in enumerate(zip(items, reports, native, strict=True)):
        literal_input_pairs.verify(name, OIDS[name], sql, doc, result)
        state = result[0]
        states[name + "/" + state] += 1
        if group == "correction":
            corrections.append(dict(sql=sql, before="22P02", after=state))
            transitions["22P02/" + state] += 1
        else:
            transitions["unsupported/" + doc["status"] if deferred else "unchanged"] += 1
        # Check every TEXT and correction control plus a witness per result
        # and operation, including the DECIMAL alias and both range spellings.
        key = sql if group in ("runtime", "correction") else ("DECIMAL" in sql, "pg_catalog." in sql)
        witnesses.setdefault((name, group, state, key), i)
    require(transitions == {"unsupported/valid": 473, "unsupported/invalid": 1047,
                            "22P02/22003": 2, "22P02/00000": 2, "unchanged": 36}, transitions)
    checked = []
    for spelling in ("source", "canonical"):
        forms = [row[spelling] for row in rows]
        other = typed(binary, path, forms, dict(tables=[]))
        for a, b in zip(rows, other, strict=True):
            require(a["static"] == b["static"] and a["ast"] == b["ast"] and a["canonical"] == b["canonical"],
                    ("catalog changed numeric conversion", a["source"], spelling))
        for i in witnesses.values():
            name, group, _, _ = items[i]
            expected = executable(name, group, reports[i], native[i][0])
            for schema in (None, path):
                require(direct(binary, schema, forms[i], "contract") == reports[i], (forms[i], spelling))
                result = direct(binary, schema, forms[i], "checked")
                require(result == expected, (forms[i], spelling, result, expected))
                checked.append(result)
    require(digest(binary) == start, "parser changed during replay")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, serverVersion=160015,
                postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                helperSha256=digest(Path(literal_input_pairs.__file__)), pairs=len(items),
                sourcesSha256=SOURCES, nativeSha256=NATIVE, nativeParseAttempts=2 * len(items),
                priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports), states=states,
                transitionsPerProfile=transitions, corrections=corrections,
                assuranceChecks=2 * len(checked), executableSha256=fingerprint(checked))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "numeric queries,", report["assuranceChecks"], "direct checks,",
          report["transitionsPerProfile"])
