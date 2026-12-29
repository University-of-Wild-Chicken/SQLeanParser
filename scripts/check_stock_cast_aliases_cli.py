#!/usr/bin/env python3
"""Check exact integer widths at PostgreSQL 16.15 boolean and bit casts.

Only int4 has a direct boolean cast in both directions. Fixed-length bit
strings exchange with int4 and int8. Test resolution before family erasure,
including the source of a nested cast and the type of an integer literal.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
import literal_input_pairs

PRIOR = "8252f2ee80556a7c7453bde6d14423fe7169d97877165b15d8b2d95896fe6f1f"
BEFORE = {"fresh": "b3ce1eaa25ddefe32a4c00c7eff2cd2ff1503036cb5f1f4ad4de8b6459458dfe",
          "explicit": "c051537f2b6c547b2129638a402e5c8c9ef38e720f5f5a728df2df7ba39c722d"}
SOURCES = "cb2f4271f8cf9e7f10a106e87e367fafd928b6bd6381b50294295fb80962ffb8"
NATIVE = "03315813cfc0c77123d090c3b4b92d362b05d753ff135e5ea87632ad4af9c5e5"

# Exact contract names, result OIDs and the families exposed by checked.
OUTPUTS = {"smallint": (21, "int"), "int32": (23, "int"), "bigint": (20, "int"),
           "bool": (16, "bool"), "bit(1)": (1560, "bit"), "bit(4)": (1560, "bit"),
           "bit": (1560, "bit")}
DIAGNOSTICS = {"42846": ("cast_signature", "unsupported cast signature"),
               "42601": ("type_declaration", "invalid type modifiers"),
               "42704": ("postgresql.42704", None)}


def expressions():
    for ints, boolean in ((("smallint", "integer", "bigint"), "boolean"),
                          (("int2", "int4", "int8"), "bool"),
                          (("pg_catalog.int2", "pg_catalog.int4", "pg_catalog.int8"), "pg_catalog.bool")):
        for t, result in zip(ints, ("smallint", "int32", "bigint"), strict=True):
            int4 = result == "int32"
            bits = result != "smallint"
            yield f"1::{t}", result
            yield f"true::{t}", result if int4 else "42846"
            yield f"'t'::{boolean}::{t}", result if int4 else "42846"
            yield f"1::{t}::{boolean}", "bool" if int4 else "42846"
            yield f"1::{t}::bit", "bit(1)" if bits else "42846"
            yield f"1::{t}::bit(4)", "bit(4)" if bits else "42846"
            yield f"'0011'::bit(4)::{t}", result if bits else "42846"
        # The immediately preceding cast determines the source type.
        yield f"1::{ints[2]}::{ints[1]}::{boolean}", "bool"
        yield f"1::{ints[1]}::{ints[2]}::{boolean}", "42846"
        yield f"1::{ints[0]}::{ints[1]}::bit", "bit(1)"
        yield f"1::{ints[1]}::{ints[0]}::bit", "42846"
    for spelling in ("int2", "int4", "int8", "bool"):
        yield f"1::{spelling}(1)", "42601"
        yield f"1::pg_catalog.{spelling}(1)", "42601"
        yield f"1::public.{spelling}", "42704"
    # An unmodified pg_catalog.bit has no default width, unlike SQL BIT.
    for t, result in (("int2", "smallint"), ("int4", "int32"), ("int8", "bigint")):
        yield f"1::{t}::pg_catalog.bit", "42846" if t == "int2" else "bit"
        yield f"'1'::pg_catalog.bit::{t}", "42846" if t == "int2" else result
    yield "1::public.bit", "42704"
    for n in ("2147483647", "(-2147483648)"):
        yield f"{n}::bool", "bool"
    for n in ("2147483648", "(-2147483649)", "9223372036854775808"):
        yield f"{n}::bool", "42846"


def cases():
    for expr, result in expressions():
        yield f"SELECT {expr} AS v", result


def check_contract(sql, expected, doc, native):
    require(doc["assurance"] == "declarative", sql)
    if expected in OUTPUTS:
        oid, _ = OUTPUTS[expected]
        require(native == ("00000", [], [("v", oid)]), (sql, native))
        literal_input_pairs.verify(expected, oid, sql, doc, native)
    else:
        code, _ = DIAGNOSTICS[expected]
        require(native == (expected, [], []) and doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == code and "outputColumns" not in doc, (sql, native, doc))


def check_executable(sql, expected, doc, indirect=False):
    require(doc["assurance"] == "executable", sql)
    if expected in OUTPUTS:
        _, family = OUTPUTS[expected]
        require(doc["status"] == "checked" and doc["evidence"] == "checker-acceptance"
                and doc["catalogUnchanged"] and doc["typePrecision"] == "family"
                and doc["outputColumns"] == [dict(name="v", nullable=False, type=family)], (sql, doc))
    else:
        code, message = DIAGNOSTICS[expected]
        require(doc["status"] == "rejected" and doc["evidence"] == "none" and "outputColumns" not in doc,
                (sql, doc))
        if indirect:
            require(doc["diagnostic"] == dict(code="cast_signature",
                    message="PostgreSQL has no explicit cast between these concrete scalar types"), (sql, doc))
        elif message is None:
            require(doc["diagnostic"]["code"] == code, (sql, doc))
        else:
            require(doc["diagnostic"] == dict(code="expanded.rejected", message=message), (sql, doc))


def earlier(index, expected, current):
    # The first 25 SQL-standard forms all passed the prior family checker,
    # including eleven casts that were illegal at their exact integer width.
    if index < 25:
        if expected != "42846":
            return current
        family = {1: "int", 2: "int", 3: "bool", 4: "bit", 5: "bit", 6: "int",
                  15: "int", 16: "int", 17: "bool", 22: "bool", 24: "bit"}[index]
        return dict(assurance="executable", profile="sqlean-expanded-v0", status="checked",
                    catalogUnchanged=True, evidence="checker-acceptance", typePrecision="family",
                    outputColumns=[dict(name="v", type=family, nullable=False)])
    if expected == "42704":
        return current
    return dict(assurance="executable", profile="sqlean-expanded-v0", status="rejected", evidence="none",
                diagnostic=dict(code="expanded.rejected", message="invalid type modifiers"))


def compare(prior, schema, mode, items, forms, checked):
    before = [earlier(i, expected, doc)
              for i, ((_, expected), doc) in enumerate(zip(items, checked, strict=True))]
    require(fingerprint(before) == BEFORE[mode], ("prior checked reports changed", mode))
    changes = Counter()
    for sql, old, new in zip(forms, before, checked, strict=True):
        if prior:
            require(direct(prior, schema, sql, "checked") == old, ("prior replay mismatch", sql))
        if old == new:
            changes["unchanged"] += 1
        elif old["status"] == new["status"]:
            require(new["status"] == "rejected" and old["diagnostic"] != new["diagnostic"], sql)
            changes["correctedDiagnostic"] += 1
        else:
            changes[old["status"] + "/" + new["status"]] += 1
    require(changes == {"checked/rejected": 11, "rejected/checked": 34,
                        "correctedDiagnostic": 27, "unchanged": 27}, changes)
    return dict(priorCheckedSha256=BEFORE[mode], checkedSha256=fingerprint(checked), transitions=changes)


def indirect_controls(binary, bins, path):
    """Indirect sources need a fresh exact descriptor before casting to bool."""
    queries = [f"SELECT {expr}::bool AS v"
               for t, n in (("int8", "2147483648"), ("int4", "1"))
               for expr in (f"(+1::{t})", f"coalesce(1::{t},1::{t})", f"abs(1::{t})", f"({n}+1)")]
    rows, native = literal_input_pairs.inspect(binary, bins, path, queries)
    count = 0
    for spelling in ("source", "canonical"):
        forms = [r[spelling] for r in rows]
        explicit = typed(binary, path, forms, {"tables": []})
        for i, (sql, a, b, obs) in enumerate(zip(forms, rows, explicit, native, strict=True)):
            expected = "42846" if i < 4 else "bool"
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
            for schema, row in ((None, a), (path, b)):
                check_contract(sql, expected, row["static"], obs)
                require(direct(binary, schema, sql, "contract") == row["static"], sql)
                check_executable(sql, expected, direct(binary, schema, sql, "checked"), indirect=True)
                count += 2
    return dict(indirectControls=len(queries), indirectAssuranceChecks=count,
                indirectSourcesSha256=fingerprint(queries), indirectNativeSha256=fingerprint(native))


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    prior = args.prior_binary.resolve() if args.prior_binary else None
    require(not prior or digest(prior) == PRIOR, "wrong prior parser")
    items = list(cases())
    require(fingerprint(items) == SOURCES, "cast alias population changed")
    sources = [sql for sql, _ in items]
    rows, native = literal_input_pairs.inspect(binary, bins, path, sources)
    states = Counter(r[0] for r in native)
    for (sql, expected), row, result in zip(items, rows, native, strict=True):
        check_contract(sql, expected, row["static"], result)
    require(fingerprint(native) == NATIVE, "cast alias observations changed")
    by_profile = {"fresh": {}, "explicit": {}}
    checked, contracts = [], []
    for spelling in ("source", "canonical"):
        forms = [r[spelling] for r in rows]
        explicit = typed(binary, path, forms, {"tables": []})
        for mode, schema, batch in (("fresh", None, rows), ("explicit", path, explicit)):
            current = []
            for (_, expected), sql, a, row, obs in zip(items, forms, rows, batch, native, strict=True):
                require(a["ast"] == row["ast"] and a["canonical"] == row["canonical"], sql)
                check_contract(sql, expected, row["static"], obs)
                doc = direct(binary, schema, sql, "contract")
                require(doc == row["static"], (sql, doc, row["static"]))
                result = direct(binary, schema, sql, "checked")
                check_executable(sql, expected, result)
                contracts.append(doc)
                current.append(result)
            checked.extend(current)
            by_profile[mode][spelling] = compare(prior, schema, mode, items, forms, current)
    controls = indirect_controls(binary, bins, path)
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    return dict(binarySha256=start, postgresSha256=digest(bins / "postgres"), serverVersion=160015,
                driverSha256=digest(Path(__file__)), helperSha256=digest(Path(literal_input_pairs.__file__)),
                priorBinarySha256=PRIOR, priorReplay=bool(prior), priorAssuranceChecks=len(checked) if prior else 0,
                byProfile=by_profile, pairs=len(items), sourcesSha256=SOURCES, nativeSha256=NATIVE,
                nativeParseAttempts=2 * len(items), states=states, assuranceChecks=len(checked) + len(contracts),
                contractsSha256=fingerprint(contracts), executableSha256=fingerprint(checked), **controls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path, help="Replay the pinned previous executable directly")
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "stock cast queries,", report["assuranceChecks"], "direct checks,", report["states"])
