#!/usr/bin/env python3
"""Check PostgreSQL 16.15 ordinal and compact calendar decoding.

Keep the casts unaliased to check native result labels. The interval
between neighbors in the range probes is one day or one microsecond.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_range_literal_cli import KINDS
from check_temporal_scalar_cli import TYPES
import literal_input_pairs


PRIOR = "8252f2ee80556a7c7453bde6d14423fe7169d97877165b15d8b2d95896fe6f1f"
SOURCES = "2009af5b4ed7c8c88dd925e52b4014bb6fa4c355a76012d74fec74edf6286ca4"
NATIVE = "521f284cb6e50307b7b7ba82fd09923b91e2f90cb75af523f8d7721fdb47360c"
BEFORE = "d20bad649c374b90a7d31d34cd6217757edb15966e3e041f97bd05fdcc43ffd7"

UTC_LIMITS = {"294276.364", "294276.365", "294276.366", "294277.001", "294277.002", "42952615730101"}
ROLLOVERS = {"4801.001 BC", "4801.059 BC", "4801.001 24:00:00 BC", "4801.059 24:00:00 BC"}


def inputs():
    """A fixed seed supplements the year, century, Julian and integer boundaries."""
    rng = random.Random(16)
    years = [1, 10, 20, 590, 1900, 2000, 2001, 2024, 294276, 294277, 4713, 4714, 4715, 4799,
             4800, 4801, 4802, 4900, 4954, 4955, 4956, 4957, 5040, 5874897, 5874898, 5874899,
             11759222, 2147478849, 2147483647, *(rng.randrange(1, 2**31) for _ in range(125))]
    for year, day, suffix in product(years, (1, 2, 58, 59, 60, 61, 200, 364, 365, 366),
                                     (" BC", "", " 15:00:00+00 BC", " 23:59:59+02")):
        yield f"{year:04d}.{day:03d}{suffix}"

    # The year prefix in a compact date narrows to a signed int via atoi.
    prefixes = (2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**32 + 2000, 2**32 + 2001, 2**32 + 294277,
                2**32 + 5874897, 2**32 + 5874898, 2**40 + 1234, 2**63 - 1, 2**63, 2**63 + 2000, 10**45 + 8)
    for year, md, suffix in product(prefixes, ("0101", "0229", "1231", "0000", "1301"),
                                    ("", "+00:00", "+25:60", " BC", " 23:59:59.9999999+00")):
        yield f"{year}{md}{suffix}"
    for year, day, suffix in product((4714, 4715, 4801, 294277, 5874897, 5874898, 5874899),
                                     ("001", "059", "365", "366"), (" BC", " 24:00:00 BC", " 00:00:00+16 BC")):
        yield f"{year}.{day}{suffix}"


def cases():
    values = dict.fromkeys(inputs())
    for label, (display, _) in TYPES.items():
        for value in values:
            yield label, value, f"SELECT '{value}'::{display}"


def range_cases(db):
    # Derive both neighbors from the server, including BC years that
    # Python's datetime cannot represent. Pin the central calendar values.
    examples = (
        ("4801.001 BC", "4560-06-19 BC", "4560-06-19 00:00:00 BC"),
        ("4801.059 BC", "4560-08-16 BC", "4560-08-16 00:00:00 BC"),
        ("4801.059 24:00:00 BC", "4560-08-16 BC", "4560-08-17 00:00:00 BC"),
        ("4802.001 BC", "4561-06-19 BC", "4561-06-19 00:00:00 BC"),
        ("4802.365 BC", "4560-06-18 BC", "4560-06-18 00:00:00 BC"),
        ("4802.366 BC", "4560-06-19 BC", "4560-06-19 00:00:00 BC"),
        ("4955.365 BC", "4713-06-18 BC", "4713-06-18 00:00:00 BC"),
        ("11759222.365 BC", "0001-01-20", "0001-01-20 00:00:00"),
        ("1900.060", "1900-03-01", "1900-03-01 00:00:00"),
        ("2000.060", "2000-02-29", "2000-02-29 00:00:00"),
    )
    for value, date, stamp in examples:
        neighbors = db.execute("""SELECT n, (%s::date + n)::text,
                                      (%s::timestamp + n * interval '1 microsecond')::text
                                  FROM generate_series(-1, 1) AS n ORDER BY n""", (value, value)).fetchall()
        require(neighbors[1] == (0, date, stamp), (value, neighbors))
        for offset, day, clock in neighbors:
            for kind, other in (("date", day), ("ts", clock)):
                for multi, oid in enumerate(KINDS[kind]):
                    name = kind + ("multirange" if multi else "range")
                    for lo, hi, sign in ((value, other, offset), (other, value, -offset)):
                        bounds = f"[{lo},{hi}]"
                        raw = "{" + bounds + "}" if multi else bounds
                        yield name, oid, f"SELECT '{raw}'::{name} AS v", "22000" if sign < 0 else "00000"


def centuries():
    """An ordinal can roll onto February 29 in a non-leap century."""
    for year, day in product((4843, 4943), (254, 255, 256)):
        value = f"{year}.{day} BC"
        for label, (display, _) in TYPES.items():
            yield label, value, f"SELECT '{value}'::{display}", "22008" if day == 255 else "00000"


def earlier(item, current):
    # The prior parser handled four-digit AD years up to day 365 and
    # the two AD range controls. The baseline digest covers every report.
    name, value, sql, _ = item
    if name in TYPES:
        day = value.split()[0]
        if len(day) == 8 and day[4] == "." and not day.endswith("366") and not value.endswith(" BC"):
            return current
    elif "1900.060" in sql or "2000.060" in sql:
        return current
    issue = dict(code="literal_input", message="This spelling requires additional PostgreSQL type input rules")
    return dict(assurance="declarative", profile="sqlean-basic-select-v0.37", evidence="none",
                status="unsupported", diagnostic=issue)


def verify(item, observation, doc, mode):
    name, value, sql, expected = item
    state, params, fields = observation
    require(expected is None or state == expected, (sql, expected, state))
    if name not in TYPES:
        literal_input_pairs.verify(name, value, sql, doc, observation)
        return

    display, oid = TYPES[name]
    require(not params and doc["assurance"] == "declarative", sql)
    rule = doc.get("scalarRule") if mode == "fresh" else doc.get("standaloneCalls", {}).get("rule")
    limited = name == "timestamptz" and value in UTC_LIMITS
    require((rule == "utc-limit") == limited, (sql, mode, doc))
    if limited:
        require(any("TimeZone UTC" in condition for condition in doc["externalConditions"]), (sql, doc))
    if value in ROLLOVERS:
        require(state == "00000", (sql, state))
    if state == "00000":
        require(fields == [(name, oid)] and doc["status"] == "valid"
                and doc["catalogUnchanged"] and doc["evidence"] == "declarative-derivation"
                and doc["typePrecision"] == "exact" and doc["outputCollations"] == [None]
                and doc["outputColumns"] == [dict(name=name, type=display, nullable=False)],
                (sql, doc, observation))
    else:
        require(not fields and doc["status"] == "invalid" and doc["evidence"] == "none"
                and "outputColumns" not in doc and doc["diagnostic"]["code"] == "postgresql." + state,
                (sql, doc, observation))


def check_profile(mode, items, native, rows):
    states, transitions, prior = Counter(), Counter(), []
    for item, result, row in zip(items, native, rows, strict=True):
        doc = row["static"]
        verify(item, result, doc, mode)
        states[item[0] + "/" + result[0]] += 1
        before = earlier(item, doc)
        prior.append(before)
        transitions["unchanged" if before == doc else "unsupported/" + doc["status"]] += 1
    require(fingerprint(prior) == BEFORE, ("prior reports changed", mode))
    require(transitions == {"unsupported/valid": 4158, "unsupported/invalid": 14616, "unchanged": 1182},
            (mode, transitions))
    return dict(states=states, transitions=transitions, reportsSha256=fingerprint([x["static"] for x in rows]))


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    primary = [(*row, None) for row in cases()]
    controls = list(centuries())
    with local_cluster(bins) as db:
        ranges = list(range_cases(db))
    items = primary + controls + ranges
    queries = [i[2] for i in items]
    require(fingerprint(queries) == SOURCES, "ordinal source drift")
    rows, native = literal_input_pairs.inspect(binary, bins, path, queries)
    require(fingerprint(native) == NATIVE, "ordinal native observation drift")
    fresh = check_profile("fresh", items, native, rows)
    rendered = [row["canonical"] for row in rows]
    explicit = typed(binary, path, queries, {"tables": []})
    for row, other in zip(rows, explicit, strict=True):
        require(row["ast"] == other["ast"] and row["canonical"] == other["canonical"], row["source"])
    del rows
    alternate = typed(binary, path, rendered, {"tables": []})
    for row, other in zip(explicit, alternate, strict=True):
        require(row["ast"] == other["ast"] and row["canonical"] == other["canonical"]
                and row["static"] == other["static"], row["source"])
    supplied = check_profile("explicit", items, native, explicit)
    limited = sum(name == "timestamptz" and value in UTC_LIMITS for name, value, _, _ in primary)
    rolled = sum(value in ROLLOVERS for _, value, _, _ in primary)
    require((limited, rolled) == (6, 12), (limited, rolled))
    require(start == digest(binary), "parser changed during replay")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, serverVersion=160015,
                postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                helperSha256=digest(Path(literal_input_pairs.__file__)), pairs=len(items),
                ordinalCasts=len(primary), centuryControls=len(controls), orderingProbes=len(ranges),
                utcConditions=limited, rolloverControls=rolled, sourcesSha256=SOURCES,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, nativeParseAttempts=2 * len(items),
                transitionsPerProfile=fresh["transitions"], profiles=dict(fresh=fresh, explicit=supplied))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "ordinal and compact date queries,", report["transitionsPerProfile"])
