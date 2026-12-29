#!/usr/bin/env python3
"""Replay unknown-literal and runtime float casts against PostgreSQL 16.15.

The oracle uses Parse and Describe. A typed TEXT source defers conversion
until execution, even when the identical unknown literal must be rejected.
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

PRIOR = "8252f2ee80556a7c7453bde6d14423fe7169d97877165b15d8b2d95896fe6f1f"
SOURCES = "895d3e07795d4d1cfbb76ddd39143f4ed38198a97f82850948ba2384ba9968cb"
NATIVE = "d5027aafc960d81f3491bbc6bb4f4c3d9abc9571e3a3e2d248564aa3b0cbf794"
BEFORE = "302ceec90d6e18d63b10e6f77cd98d493f51793db59829474bd4e1b0790921e1"
OIDS = {"real": 700, "double precision": 701}


def boundaries(bits, highest):
    # A magnitude of exactly half the smallest subnormal rounds to zero.
    # Half a step above the largest finite value rounds out of range.
    # Use integers throughout, including the last digit on each side.
    for n, power in ((1, 1 - highest - bits), (2 ** (bits + 1) - 1, highest - bits)):
        digits = n * 5 ** -power if power < 0 else n << power
        exponent = min(0, power)
        for sign, delta in product(("", "-"), (-1, 0, 1)):
            decimal = f"{sign}{digits * 10 + delta}e{exponent - 1}"
            hexa = f"{sign}0x{n * 16 + delta:x}p{power - 4:+}"
            yield "threshold", decimal, True
            yield "threshold", hexa, True
            # Only the hex tail was deferred. Decimal tails originally
            # got 22P02 even when the prefix had already failed with 22003.
            in_range = delta == (1 if power < 0 else -1)
            yield "control" if in_range else "correction", decimal + "junk", False
            yield "tail", hexa + "junk", True
    # Least and greatest subnormal, least normal and greatest finite.
    sub = 2 - highest - bits
    for n, power in ((1, sub), (2 ** (bits - 1) - 1, sub), (1, 1 - highest),
                     (2 ** bits - 1, highest - bits + 1)):
        digits = f"{n:X}"
        yield "finite", f"0x{digits}P{power:+}", True
        yield "finite", f"-0X0.{digits}p{power + 4 * len(digits):+}", True


def spellings(bits, highest):
    yield from boundaries(bits, highest)
    small, large = (-46, 38) if bits == 24 else (-324, 308)
    for m, e in product(("1", "2", "3", "4", "7", "9", "1.79", "2.47", "3.40", "7.01"), (small, large)):
        yield "decimal", f"{m}e{e}", True
    for e in (small - 1, small + 1, large - 1, large + 1):
        yield "control", f"1e{e}", False
    for sign in ("", "+", "-"):
        for raw in ("0x", "0x.", "0xp0", "0x.8", "0X1.", "0Xaf", "0x0.0", "0x1e3", "0x1e+3",
                    "0x1.p", "0x1p+", "0x1p-0", "0x1p 1", "0x1p.1", "0x0p9999999999", "0xFF.p2",
                    "0xA.bcP-13", "0X00.02P+08", "0x1p99999x", "0x1p-99999x", "0x1p99999999999999",
                    "0x1p-99999999999999", "0x1p+0000000000000001", "0x1p2p3", "0x10g", "0b1", "0o1"):
            yield "radix", sign + raw, True
        for raw in ("_1", "1_", "1_2", "1__2", "1_.0", "1._0", ".0_1", "1_2e9", "1e_1", "1e-1_0",
                    "1e9999_", "1e-9999_0", "1e0_9999", "0_x2", "0x_1", "0xa_b", "0x1.p_1", "0x1p9999_",
                    "Na_N", "in_fin_ity"):
            yield "separator", sign + raw, True
        for payload in ("", "0", "_", "_x7", "foo", "xYz_09", "0xabc", "0b100", "0xffffffffffffffff",
                        "18446744073709551615", "0123", "0999", " ", "1.0", "a-b", "+1", "é", "x)", "("):
            yield "payload", f"{sign}NaN({payload})", True
        for raw in ("nan(", "NaN(0", "nan()x", "nan(x) ()", "nan(0)\t", "nan(x)\nabc"):
            yield "payload", sign + raw, True
        for raw in ("NaN", "iNF", "INFINITY", "INFI", "infinit", "INF(0)", "infinityx", "nan x", "nan ()"):
            yield "special", sign + raw, False
    # Unsigned overflowing payloads are libc-version dependent.
    for sign, payload in product("+-", ("18446744073709551616", "0x10000000000000000")):
        yield "payload", f"{sign}nan({payload})", True
    for m, e in product(("1", "-.05", "+0", "0.0"), ("0000000001", "-0000000001", "+99999999999",
                                                       "-99999999999", "0000000000000000000000000000000")):
        yield "exponent", f"{m}e{e}", True
    for raw in ("0e-10001", "-0e10001", ".00e10000000", "0.0e+9999999999999999999999"):
        yield "exponent", raw, True
    # Range errors during prefix conversion take precedence over trailing
    # junk. Form feed and vertical tab count as whitespace in the C locale.
    for raw in ("1e9999x", "1e-9999.0", "-1e+9999e", "+.1e-9999 x", "1e123456789bad", "1e9999\f",
                "\f42", "1\v", "\vNaN(1)", "  -inf\v", "\f0x8", "\v1e-9999"):
        yield "correction", raw, False
    for raw in ("", " ", "bad", "0", "-0.0", "+.12e+02", "1.", ".0", "1.e-5", ".", "+", "--2", "1.2.3",
                "1e", "1e+", "1e- 2", "1e1e2", "0e9999x", "1e-9999", "1e9999", "0e-9999", " 1.25\t",
                "1\n2", "1 2", "\u00a01", "１２", "1,2"):
        yield "control", raw, False
    for raw in ("bad", "1e9999", "1e-9999x", "0x1p9999", "1_2", "NaN(.)", "0x.8", ""):
        yield "runtime", raw, False


def cases():
    # Last column marks deferrals in the prior binary. The two
    # spelling/profile replays also pin every unchanged earlier report.
    for name, alias, bits, highest in (("real", "float4", 24, 127), ("double precision", "float8", 53, 1023)):
        for i, (group, raw, deferred) in enumerate(spellings(bits, highest)):
            target = (name, name, alias, name, "pg_catalog." + alias)[i % 5]
            if group == "correction":
                target = name
            source = f"'{raw}'" + ("::text" if group == "runtime" else "")
            yield name, group, f"SELECT {source}::{target} AS v", deferred


def earlier(group, deferred, current):
    if deferred:
        issue = dict(code="literal_input", message="This spelling requires additional PostgreSQL type input rules")
    elif group == "correction":
        issue = dict(code="postgresql.22P02", message="PostgreSQL rejects this literal during input conversion")
    else:
        return current
    return dict(assurance="declarative", evidence="none", profile="sqlean-basic-select-v0.37",
                status="unsupported" if deferred else "invalid", diagnostic=issue)


def executable(state):
    # Named and SQL-standard spellings share the same real family.
    base = dict(assurance="executable", profile="sqlean-expanded-v0")
    if state == "00000":
        return dict(base, status="checked", evidence="checker-acceptance", catalogUnchanged=True,
                    typePrecision="family", outputColumns=[dict(name="v", type="real", nullable=False)])
    else:
        message = f"PostgreSQL {state} in literal input conversion"
    return dict(base, status="rejected", evidence="none",
                diagnostic=dict(code="expanded.rejected", message=message))


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    items = list(cases())
    require(fingerprint(items) == SOURCES, "changed floating-point test population")
    rows, native = literal_input_pairs.inspect(binary, bins, path, [q for _, _, q, _ in items])
    require(fingerprint(native) == NATIVE, "native float observations changed")
    reports = [r["static"] for r in rows]
    before = [earlier(g, u, doc) for (_, g, _, u), doc in zip(items, reports, strict=True)]
    require(fingerprint(before) == BEFORE, "earlier float contracts changed")
    states, transitions, witnesses = Counter(), Counter(), {}
    corrections = []
    for i, ((name, group, sql, deferred), doc, result) in enumerate(zip(items, reports, native, strict=True)):
        literal_input_pairs.verify(name, OIDS[name], sql, doc, result)
        state = result[0]
        states[name + "/" + state] += 1
        if group == "correction":
            transitions["22P02/" + state] += 1
            corrections.append(dict(sql=sql, before="22P02", after=state))
        else:
            transitions["unsupported/" + doc["status"] if deferred else "unchanged"] += 1
        # Every correction and TEXT cast, plus one witness per type and
        # SQLSTATE for each operation or named alias.
        target = sql.rsplit("::", 1)[1].removesuffix(" AS v")
        category = group if target == name else "alias"
        key = sql if group in ("runtime", "correction") else (target, category, state)
        witnesses.setdefault(key, i)
    require(transitions == {"unsupported/valid": 240, "unsupported/invalid": 376,
                            "22P02/22003": 30, "22P02/00000": 10, "unchanged": 140}, transitions)
    checked = []
    for spelling in ("source", "canonical"):
        forms = [r[spelling] for r in rows]
        other = typed(binary, path, forms, dict(tables=[]))
        for a, b in zip(rows, other, strict=True):
            require(a["static"] == b["static"] and a["ast"] == b["ast"] and a["canonical"] == b["canonical"],
                    ("catalog changed float conversion", a["source"], spelling))
        for i in witnesses.values():
            expected = executable(native[i][0])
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
    print(report["pairs"], "float queries,", report["assuranceChecks"], "direct checks,",
          report["transitionsPerProfile"])
