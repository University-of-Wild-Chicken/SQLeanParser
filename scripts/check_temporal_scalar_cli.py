#!/usr/bin/env python3
"""Check DATE, TIMESTAMP and TIMESTAMPTZ literal input against PostgreSQL 16.15.

The oracle uses Parse and Describe without execution. At the timestamp limits
every zoned input includes an explicit offset so the local zone cannot change
whether the value is representable.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
import literal_input_pairs

PRIOR = "8252f2ee80556a7c7453bde6d14423fe7169d97877165b15d8b2d95896fe6f1f"
SOURCES = "207713eb5525b1d1b4ae109f592c3c4e6effaab3eb1f9d2801e9b310a0bb7c76"
NATIVE = "d953acbc47300d043ff5b7022dea8c9e5e4f2389204f1e27935b666a393b61ab"
BEFORE = "b165bc4156ee1b4a27c49cd03a028a80490370103bdcd0e3a8020ca58143d75c"
TYPES = {"date": ("date", 1082), "timestamp": ("timestamp", 1114),
         "timestamptz": ("timestamp with time zone", 1184)}
# Indices in literals() that the prior parser decided correctly for all
# three types. BEFORE also pins the complete prior reports for every query.
CONTROLS = {0, 8, 10, 16, 33, 50, 51, 86, 87, 96, 99, 100, 101, 103, 134, 135, 136, 137, 138, 139, 140,
            142, 143, 144, 145, 146, 147, 148, 166, 167, 168, 169, 181, 183, 201, 202, 211, 212, 221,
            222, 233, 236, 239, 242}


def literals():
    for label in ("J", "jd", "JULIAN "):
        for day in ("2451545", "2451545.", "2451545.5", "2451545.000000001", "2451545.999999999999",
                    "2451545.25Z", "2451545.125 UTC", "2451545+05:30", "2451545.5-01",
                    "2451545.5+16", "2451545 12:34:56", "2451545.5 12:34:56", "2451545 2024-01-01",
                    "2147483648", "4294967296", "-1", ""):
            yield "julian", label + day
    for value in ("J0 UTC", "JD0.000001+01", "JULIAN 1.25+01", "J109203527.5Z", "J109203528 UTC",
                  "JD109203528.00001+01", "J2147483493 UTC", "J2147483494.5Z"):
        yield "limit", value
    for day in ("2024-060", "2023-366", "2024-366", "2024-367", "2024-000", "2024.366",
                "2024.367", "2024.000", "2024/060", "2024 060", "0001.060 BC", "0000-060"):
        for clock in ("", " 1:02:03+00:00:01"):
            yield "ordinal", day + clock
    for day in ("001-2-29", "400/2/29", "999.12.31", "0001/2/29 BC", "0001/2/29 AD",
                "2/29/4", "2/29/100", "2/29/400", "2/30/400", "1-1-999", "2024--02--29",
                "2024/02//30", "2024  2  29", "2024, 02, 29", "2024-02-29 AD AD", "2024-2-29 BC AD",
                "29 Feb 2024", "Feb 29, 2024", "February 29 1900", "29-FEB-400", "Feb-29-2000",
                "Thu Feb 29 2024", "Thu Thu Feb 29 2024", "Fri, 01 Mar 2024 01:02 UTC",
                "February 29 2000 at 1:00 PM", "29 Feb 2024 12:30 am", "29 Feb 2024 13:30 pm"):
        yield "calendar", day
    for day in ("4000229", "1000229", "9991231", "000000229", "000010101", "0100000229",
                "202402", "240229", "230229", "20240229"):
        for clock in ("", "T235959.9999999Z", " 2359-0130", " 256199+00"):
            yield "compact", day + clock
    for clock in ("1:", "1::", "1::02", "12:34.5", "59:60.1", "60:00.1", "24:00:00.00000049999",
                  "24:00:00.00000050001", "23:59:60.000000001", "23:59:60.999999999", "23:59:59.9999999999"):
        for suffix in ("", "Z"):
            yield "clock", "2024-02-29 " + clock + suffix
    for offset in ("+000", "-013", "+123", "-123", "+1559", "+1600", "+1:2:3", "+00:00:01",
                   "-00:00:01", "+15:59:59", "-15:59:59", "+16:00:00", "-00:60:00", "+00:00:60"):
        for clock in ("", " 12:00:00"):
            yield "zone", "2024-02-29" + clock + offset
    for day in ("2024/02/29", "2024/02/30", "2024/13/01"):
        for suffix in (" 25:00+16", " 12:60+16", " 12:00:61+16", " 12:00+16:00:00",
                       " 12:00++00", " 12:00Z+", " 12:00+00 UTC", " UTC Z", "T", "+"):
            yield "precedence", day + suffix
    for day in ("294276/12/31 23:59:59.999999", "294277/1/1 00:00:00",
                "5874897/12/31 24:00:00", "5874898/1/1 00:00:00"):
        for offset in ("Z", "+00:00:01", "-00:00:01"):
            yield "limit", day + offset
    for day in ("4714/11/23 23:59:59", "4714/11/24 00:00:00"):
        for offset in ("Z", "+00:00:01", "-00:00:01"):
            yield "limit", day + offset + " BC"


def cases():
    # Keep the standard spelling in the paired cohort. The separate alias
    # controls exercise stock name resolution and an application schema.
    for name, (display, _) in TYPES.items():
        target = "timestamp without time zone" if name == "timestamp" else display
        for i, (group, raw) in enumerate(literals()):
            cast = f"CAST('{raw}' AS {target})" if i % 2 else f"'{raw}'::{display}"
            yield name, group, f"SELECT {cast} AS v"
    # Earlier decisions to correct, grouped by their previous SQLSTATE.
    # A malformed compact clock or conflicting month is detected before
    # the invalid day can trigger calendar overflow.
    for name, (display, _) in TYPES.items():
        for raw in ("2024-12-32 1230-05:30", "2024-13-1 123456-05:30", "2024-01-00T123456-12:34",
                    "0 jan 24", "0 jan 24 BC"):
            yield name, "correction/22008", f"SELECT '{raw}'::{display} AS v"
    # Rounding a fractional second or writing 24:00 advances the day.
    # Offset adjustment can also cross a boundary in either direction.
    for name in ("timestamp", "timestamptz"):
        display = TYPES[name][0]
        for clock in ("23:59:59.9999999", "24:00:00"):
            for zone in ("Z", " UTC", "-00:01"):
                upper = f"12/31/294276 {clock}{zone}"
                lower = f"11/23/4714 {clock}{zone} BC"
                yield name, "correction/00000", f"SELECT '{upper}'::{display} AS v"
                yield name, "correction/22008", f"SELECT '{lower}'::{display} AS v"
    for raw in ("294277/1/1 00:00:00+01", "01/01/294277 00:00:00+01", "294277-1-1 00:00:00+01",
                "11/23/4714 23:59:59-00:01 BC", "4714/11/23 23:59:59-00:01 BC"):
        yield "timestamptz", "correction/22008", f"SELECT '{raw}'::timestamp with time zone AS v"
    for raw in ("12/31/294276 23:59:59-00:01", "11/24/4714 00:00:00+01 BC"):
        yield "timestamptz", "correction/00000", f"SELECT '{raw}'::timestamp with time zone AS v"

    # Compact years use atoi. Oversized prefixes can narrow to ordinary
    # years, and an invalid offset can fail before calendar validation.
    for raw in ("294277.365 BC", "5874897.365 BC", "5874898.365 BC",
                "1999090900000000+00:10", "199909090000199909090000", "1999090900000000+02:60",
                "21474836480101", "42949692960101", "1999090900000101", "00000000000020000101"):
        for name, (display, _) in TYPES.items():
            yield name, "wide-year", f"SELECT '{raw}'::{display} AS v"


def earlier(name, group, index, current):
    base = dict(assurance="declarative", profile="sqlean-basic-select-v0.37")
    if group == "correction/00000":
        column = dict(name="v", type=TYPES[name][0], nullable=False)
        return dict(base, status="valid", catalogUnchanged=True, evidence="declarative-derivation",
                    outputColumns=[column], outputCollations=[None], typePrecision="exact")
    if group == "correction/22008":
        issue = dict(code="postgresql.22008", message="PostgreSQL rejects this literal during input conversion")
        return dict(base, status="invalid", evidence="none", diagnostic=issue)
    if group != "wide-year" and index in CONTROLS:
        return current
    issue = dict(code="literal_input", message="This spelling requires additional PostgreSQL type input rules")
    return dict(base, status="unsupported", evidence="none", diagnostic=issue)


def executable(name, doc, state, explicit):
    # The expanded profile carries a scalar input SQLSTATE in its message
    # and calls TIMESTAMP WITH TIME ZONE by its family name timestamptz.
    if explicit:
        base = dict(assurance="executable", profile="sqlean-expanded-v0")
        if state == "00000":
            column = dict(name="v", type=name, nullable=False)
            return dict(base, status="checked", catalogUnchanged=True, evidence="checker-acceptance",
                        outputColumns=[column], typePrecision="family")
        issue = dict(code="expanded.rejected", message=f"PostgreSQL {state} in literal input conversion")
        return dict(base, status="rejected", evidence="none", diagnostic=issue)
    result = dict(doc, assurance="executable", status="rejected")
    if doc["status"] == "valid":
        result.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    return result


def alias_controls(binary, bins, path):
    """Aliases must resolve before modifier checks, only in the stock namespace."""
    aliases = ("timestamptz", "pg_catalog.timestamptz", "public.timestamptz")
    queries = [f"SELECT '{value}'::{alias} AS v"
               for value in ("294277-1-1 00:00:00+01", "12/31/294276 23:59:59-00:01")
               for alias in aliases]
    rows, native = literal_input_pairs.inspect(binary, bins, path, queries)
    states = ["00000", "00000", "42704", "22008", "22008", "42704"]
    for row, obs, state in zip(rows, native, states, strict=True):
        sql, doc = row["source"], row["static"]
        require(obs[0] == state, (sql, obs))
        literal_input_pairs.verify(*TYPES["timestamptz"], sql, doc, obs)
        for schema in (None, path):
            for form in (sql, row["canonical"]):
                result = direct(binary, schema, form, "checked")
                if state == "42704":
                    require(result["status"] == "rejected" and result["diagnostic"]["code"] == "postgresql.42704",
                            (form, result))
                else:
                    require(result == executable("timestamptz", doc, state, schema is not None), (form, result))
    return len(queries)


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    items = list(cases())
    require(fingerprint(items) == SOURCES, "temporal scalar sources changed")
    rows, native = literal_input_pairs.inspect(binary, bins, path, [q for _, _, q in items])
    require(fingerprint(native) == NATIVE, "native temporal scalar observations changed")
    reports = [row["static"] for row in rows]
    count = len(list(literals()))
    before = [earlier(name, group, i % count, doc)
              for i, ((name, group, _), doc) in enumerate(zip(items, reports, strict=True))]
    require(fingerprint(before) == BEFORE, "prior temporal scalar reports changed")
    states, transitions, witnesses = Counter(), Counter(), {}
    corrections = []
    for i, ((name, group, sql), doc, old, result) in enumerate(zip(items, reports, before, native, strict=True)):
        literal_input_pairs.verify(*TYPES[name], sql, doc, result)
        state = result[0]
        states[name + "/" + state] += 1
        if group.startswith("correction/"):
            prior = group.split("/")[1]
            require(prior != state, (sql, prior, state))
            corrections.append(dict(sql=sql, before=prior, after=state))
            transitions[prior + "/" + state] += 1
            witnesses[sql] = i
        else:
            require(doc == old or old["status"] == "unsupported", (sql, old, doc))
            transitions["unchanged" if old == doc else "unsupported/" + doc["status"]] += 1
            witnesses.setdefault((name, group, state), i)
    require(transitions == {"unchanged": 132, "unsupported/valid": 331, "unsupported/invalid": 311,
                            "22008/00000": 17, "00000/22008": 14, "22008/22007": 15}, transitions)

    # Check every correction and a representative of each input family,
    # target type and native SQLSTATE through both public assurance levels.
    checked = []
    for spelling in ("source", "canonical"):
        forms = [row[spelling] for row in rows]
        other = typed(binary, path, forms, dict(tables=[]))
        for a, b in zip(rows, other, strict=True):
            require(all(a[k] == b[k] for k in ("ast", "canonical", "static")),
                    ("explicit schema changed temporal input", a["source"], spelling))
        for i in witnesses.values():
            for schema in (None, path):
                expected = executable(items[i][0], reports[i], native[i][0], schema is not None)
                require(direct(binary, schema, forms[i], "contract") == reports[i], (forms[i], spelling))
                result = direct(binary, schema, forms[i], "checked")
                require(result == expected, (forms[i], spelling, result, expected))
                checked.append(result)
    aliases = alias_controls(binary, bins, path)
    require(start == digest(binary), "parser changed during replay")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, serverVersion=160015,
                postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                helperSha256=digest(Path(literal_input_pairs.__file__)), pairs=len(items),
                sourcesSha256=SOURCES, nativeSha256=NATIVE, nativeParseAttempts=2 * len(items),
                priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports), states=states,
                transitionsPerProfile=transitions, corrections=corrections,
                aliasControls=aliases, aliasChecks=4 * aliases,
                assuranceChecks=2 * len(checked), executableSha256=fingerprint(checked))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = run(opts, Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "temporal scalar queries,", report["assuranceChecks"], "direct checks,",
          report["transitionsPerProfile"])
