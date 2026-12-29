#!/usr/bin/env python3
"""Exercise Julian days, fixed abbreviations and session-dependent range order."""
import argparse
import json
from datetime import datetime, timedelta
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_range_literal_cli import KINDS
from check_session_parameters_cli import observe
from literal_input_pairs import replay

PRIOR = "8252f2ee80556a7c7453bde6d14423fe7169d97877165b15d8b2d95896fe6f1f"
SOURCES = "5e6566dae45163a7f6c62a69a1249678fbd265733796de212290046b500e703e"
NATIVE = "16a917b5c2041bc8161dfcf1e229554096fb3c2871973f7742327cf67963acb8"
BEFORE = "0e6f21525f84959a79f7b58944135c19cf095f0a220ad53eed80e1b41a86f480"
DECIDED = {*range(72, 84), *range(96, 108), *range(516, 564), *range(576, 600),
           1758, 1759, 1792, 1793, 1826, 1827, 1856, 1857}

# Fixed entries in PostgreSQL 16.15 src/timezone/tznames/Default.
# Compare both directions at the exact UTC instant and one second either side.
FIXED = {
    -36000: "HST TAHT",
    -34200: "MART",
    -32400: "AKST GAMT",
    -28800: "AKDT PST",
    -25200: "MST PDT",
    -21600: "CST GALT MDT",
    -18000: "ACT CDT COT EST PET",
    -14400: "AMT AST BOT EDT",
    -12600: "NFT NST",
    -10800: "ADT BRA BRT CLST GFT PMST PYST UYT WGT",
    -9000: "NDT",
    -7200: "BRST FNT PMDT UYST WGST",
    -3600: "AZOT EGT FNST",
    0: "AZOST EGST GMT UCT UT UTC WET Z ZULU",
    3600: "BST CET MET MEZ WAT WETDST",
    7200: "BDST CEST CETDST EET IST MEST MESZ METDST SAST",
    10800: "EAT EEST EETDST FET IDT",
    12600: "IRT",
    14400: "MSD MUT RET SCT",
    16200: "AFT",
    18000: "MUST MVT PKT TFT TJT UZT",
    20700: "NPT",
    21600: "ALMT BDT BTT KGST PKST UZST XJT YEKST",
    23400: "MMT",
    25200: "ALMST CXT ICT WAST",
    28800: "AWST BNT BORT CCT HKT MYT PHT WADT",
    31500: "ACWST",
    32400: "AWSST JAYT JST KST PWT ULAST WDT",
    34200: "ACST CAST",
    36000: "AEST CHUT DDUT KDT LIGT MPT PGT TRUT YAPT",
    37800: "ACDT ACSST CADT LHST SADT",
    39600: "AEDT AESST PONT VUT",
    43200: "FJT GILT MHT NZST NZT TVT WAKT WFT",
    45900: "CHAST",
    46800: "FJST NZDT TOT",
    49500: "CHADT",
}


def spans():
    noon = datetime(2000, 1, 15, 12)
    for seconds, names in FIXED.items():
        for word in names.split():
            wall = "2000-01-15 12:00:00 " + word
            for delta in (-1, 0, 1):
                utc = (noon + timedelta(seconds=delta - seconds)).isoformat(sep=" ") + "Z"
                yield "tstz", f"[{wall},{utc}]"
                yield "tstz", f"[{utc},{wall}]"

    for kind in ("date", "ts", "tstz"):
        suffix = "Z" if kind == "tstz" else ""
        for day, stamp in (("J2451545", "2000-01-01 00:00:00"),
                           ("jd 2451545.5", "2000-01-01 12:00:00"),
                           ("J2451545.00000000001", "2000-01-01 00:00:00"),
                           ("julian 2451545.00000000002", "2000-01-01 00:00:00.000001")):
            a, b = day + suffix, stamp + suffix
            yield kind, f"[{a},{b}]"
            yield kind, f"[{b},{a}]"
        for day in ("J0", "J-1", "J2451545.", "J2147483648", "J2451545.5.1", "JD", "julian 0.125"):
            if kind == "tstz" and day in ("J0", "julian 0.125"):
                day += "+00"
            yield kind, f"[{day},)"
        if kind != "tstz":
            yield kind, "[J0,4714-11-24 BC]"
            yield kind, "[4714-11-24 BC,J0]"
    for bounds in ("[2000-01-01,2000-01-18]", "[2000-01-18,2000-01-01]",
                   "[2000-01-01,2000-01-10 00:00Z]", "[2000-01-10 00:00Z,2000-01-01]",
                   "[2000-01-01,)", "(,2000-01-01]", "[2000-01-01,2000-01-01)",
                   "[2000-01-01,2000-02-30]", "[2000-01-01,2000-02-01 01:00+20]",
                   "[2000-02-01 01:00+20,2000-02-30]"):
        yield "tstz", bounds


def cases():
    for kind, bounds in spans():
        for multi, oid in enumerate(KINDS[kind]):
            name = kind + ("multirange" if multi else "range")
            raw = "{" + bounds + "}" if multi else bounds
            yield name, oid, f"SELECT '{raw}'::{name} AS v"


def earlier(i, _sql, report):
    if i in DECIDED:
        return report
    issue = dict(code="literal_input", message="This spelling requires additional PostgreSQL type input rules")
    return dict(assurance="declarative", profile="sqlean-basic-select-v0.37", evidence="none",
                status="unsupported", diagnostic=issue)


def session_controls(args, path):
    """The same wall clock can precede or follow a fixed instant."""
    queries = ["SELECT '[2000-01-01,2000-01-01 00:00:00Z]'::tstzrange AS v",
               "SELECT '{[2000-01-01 00:00:00Z,2000-01-01]}'::tstzmultirange AS v"]
    # Near the minimum timestamp even a single endpoint can overflow.
    for day in ("J0", "julian 0.125"):
        queries.extend([f"SELECT '[{day},)'::tstzrange AS v",
                        f"SELECT '{{[{day},)}}'::tstzmultirange AS v"])
    canonical = [r["canonical"] for r in typed(args.binary, path, queries, None)]
    for schema in (None, {"tables": []}):
        for row in typed(args.binary, path, queries + canonical, schema):
            doc = row["static"]
            require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "literal_input",
                    (row["source"], doc))
    with local_cluster(args.local_bin) as db:
        for offset, expected in (("+06:00", ["00000", "22000"] + ["22008"] * 4),
                                 ("-06:00", ["22000", "00000"] + ["00000"] * 4)):
            for sql, state in zip(queries + canonical, expected * 2, strict=True):
                with db.transaction(force_rollback=True):
                    db.execute(f"SET LOCAL TIME ZONE INTERVAL '{offset}' HOUR TO MINUTE")
                    require(observe(db, sql)[0] == state, (sql, offset, state))
    return len(queries)


def utc_calls(args, path):
    """Nested date/time arguments use the same explicit UTC premise as a bare cast."""
    queries, states = [], []
    for value, state in (("294276-12-30", "00000"), ("294277-01-01", "22008"),
                         ("4714-11-24 BC", "00000"), ("4714-11-23 BC", "22008")):
        stamp = f"timestamptz '{value}'"
        origin = "timestamptz '4000-12-20 BC'"
        queries.extend([f"SELECT date_bin('15 minutes'::interval, {stamp}, {origin}) AS v",
                        f"SELECT pg_catalog.date_bin('15 minutes'::interval, {origin}, {stamp}) AS v",
                        f"SELECT date_add({stamp}, interval '1 hour') AS v"])
        states.extend([state] * 3)
    canonical = [r["canonical"] for r in typed(args.binary, path, queries, None)]
    with local_cluster(args.local_bin) as db:
        db.execute("SET TIME ZONE 'UTC'")
        for sql, expected in zip(queries + canonical, states * 2, strict=True):
            state, params, fields = observe(db, sql)
            require(state == expected and not params and fields == ([("v", 1184)] if state == "00000" else []),
                    (sql, state, fields))
        # A POSIX offset can push the first wall clock outside the range.
        db.execute("SET TIME ZONE 'ABC120'")
        require(observe(db, queries[0])[0] == "22008", queries[0])
    for schema in (None, {"tables": []}):
        rows = typed(args.binary, path, queries + canonical, schema)
        for row, state in zip(rows, states * 2, strict=True):
            doc = row["static"]
            rule = doc.get("scalarRule") if schema is None else doc.get("standaloneCalls", {}).get("rule")
            require(rule == "utc-limit" and any("TimeZone UTC" in c for c in doc["externalConditions"]),
                    (row["source"], doc))
            if state == "00000":
                require(doc["status"] == "valid" and doc["typePrecision"] == "exact"
                        and doc["outputColumns"] == [dict(name="v", type="timestamp with time zone", nullable=True)],
                        (row["source"], doc))
            else:
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state,
                        (row["source"], doc))
    return len(queries)


def run(args, path):
    report = replay(args, path, driver=__file__, prior=PRIOR, items=list(cases()),
                    expected=(SOURCES, NATIVE, BEFORE), earlier=earlier,
                    transitions={"unchanged": 104, "unsupported/valid": 1174, "unsupported/invalid": 580},
                    group=lambda name, sql: "2000-01-15" in sql)
    report["sessionDependentControls"] = session_controls(args, path)
    report["utcCallControls"] = utc_calls(args, path)
    return report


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
    print(report["pairs"], "zone and Julian range queries,", report["assuranceChecks"], "direct checks,",
          report["transitionsPerProfile"])
