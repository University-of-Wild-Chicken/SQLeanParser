#!/usr/bin/env python3
"""Replay isolation-spec SET statements as independent PG16.15 settings transitions."""
from collections import Counter, defaultdict
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_isolation_statements import inventory
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments, native
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_stock_settings_cli import observe

KEYS = {"deadlock_timeout", "seq_page_cost", "random_page_cost", "cpu_tuple_cost", "track_counts",
        "vacuum_freeze_min_age", "vacuum_multixact_freeze_min_age"}
PRIVILEGED = {"deadlock_timeout", "track_counts"}
PAIRS = "edbdbef942a6fed13939e35746cb6f78fd86a18e20bc2110a63a8b5a2995bf05"
NUMERIC_PAIRS = "48e001cef9fb42875ac889df7178818517965951eb28752fa407836caf9a2250"
CONTROLS = [
    "SET deadlock_timeout = '0.001s'", "SET deadlock_timeout = '2147483647ms'",
    "SET LOCAL deadlock_timeout = '1 min'", "SET deadlock_timeout = 0",
    "SET deadlock_timeout = '2147483648ms'", "SET deadlock_timeout = '-1s'",
    "SET track_counts TO 'o'", "SET track_counts TO 'of'", "SET track_counts TO on, off",
    "SET vacuum_freeze_min_age = -1", "SET vacuum_freeze_min_age = 1000000000",
    "SET vacuum_multixact_freeze_min_age = 1000000001",
    "SET seq_page_cost TO 0.25", "SET SESSION random_page_cost = 1.23000",
    "SET LOCAL cpu_tuple_cost = -0.125", "SET cpu_tuple_cost = 0.000123456",
    "SET seq_page_cost = 0.0001", "SET random_page_cost = 12345.6",
]
ROUNDING = [
    "SET deadlock_timeout = '0.01min'", "SET cpu_tuple_cost = 0.00001",
    "SET seq_page_cost = 0.1234567", "SET random_page_cost = '1e-3'",
    # Ties at the next smaller unit, followed by conversion to whole milliseconds.
    "SET deadlock_timeout = '0.025min'", "SET LOCAL deadlock_timeout = '0.075min'",
    "SET deadlock_timeout = '0.125h'", "SET deadlock_timeout = '0.125d'",
    "SET deadlock_timeout = '1.4999ms'", "SET deadlock_timeout = '0.5ms'",
    "SET deadlock_timeout = '1.5e4us'", "SET deadlock_timeout = '1e-3s'",
    "SET deadlock_timeout = '010e1s'", "SET deadlock_timeout = '08e-3s'",
    "SET statement_timeout TO '0.1min'", "SET statement_timeout TO '-0.1ms'",
    "SET statement_timeout TO '0.0005s'", "SET statement_timeout TO '1.2345s'",
    # Carry across each %g boundary, binary64 input rounding and signed zero.
    "SET seq_page_cost = 0.00009999995", "SET seq_page_cost = 999999.5",
    "SET LOCAL random_page_cost = 0.1234575", "SET SESSION cpu_tuple_cost = 0.000012",
    "SET cpu_tuple_cost TO 1000000", "SET random_page_cost = '1.23E+7'",
    "SET seq_page_cost = '1e-300'", "SET random_page_cost = '1e+300'",
    "SET seq_page_cost = '-0.0'", "SET cpu_tuple_cost = '-1e-7'",
]
BOUNDARIES = ["SET deadlock_timeout = '0x10ms'", "SET cpu_tuple_cost = '0x1p-5'",
        "SET seq_page_cost = '1e-301'", "SET random_page_cost = '1e301'"]


def selection():
    locations = defaultdict(list)
    for row in inventory()[1]:
        sql = row["sql"]
        if sql.startswith("SET ") and sql[4:].removeprefix("LOCAL ").split()[0] in KEYS:
            locations[sql].append((row["source"], row["ordinal"]))
    require(len(locations) == 11 and sum(map(len, locations.values())) == 36, "isolation SET cohort drift")
    return locations


def target(state, key):
    entry, = [e for e in state["entries"] if e["name"] == key]
    return entry


def decision(doc, scope, key, observed, compact, checked):
    code, tag, display, before, after, _ = observed
    valid = code == "00000"
    expected = ("checked" if valid else "rejected") if checked else ("valid" if valid else "invalid")
    require(before == after and doc["status"] == expected and doc["externalConditions"], (key, observed, doc))
    if valid:
        require(doc["commandTag"] == tag == "SET" and doc["outputColumns"] == doc["resultRows"] == [], doc)
    else:
        require(code == "22023" and doc["diagnostic"]["code"] == "postgresql." + code
                and "outputSessionSettings" not in doc and "outputColumns" not in doc, doc)
    if compact:
        plan = doc["staticContract"]
        action = dict(kind="display", value=display) if valid else dict(kind="refuse", sqlState=code)
        require(plan["key"] == key and plan["scope"] == scope and plan["action"] == action
                and plan["resolution"] == "stock-setting" and plan["conditions"] == doc["externalConditions"]
                and (key in PRIVILEGED) == any("SUSET" in c for c in plan["conditions"])
                and not plan["obligations"] and "outputSessionSettings" not in doc, (key, observed, doc))
    elif valid:
        # Bootstrap is idle. SET LOCAL produces a warning and expires at statement end.
        local = scope == "localScope"
        state = doc["outputSessionSettings"]
        entry = target(state, key)
        # local_cluster sets an 8-second execution limit. The bootstrap
        # contract starts with the server reset value.
        reset = before
        if key == "statement_timeout":
            require(observed[5] == ("0",), observed)
            reset = observed[5][0]
        image = dict(display=reset if local else display, overridden=not local)
        require(state["phase"] == "idle" and entry["reset"] == dict(display=reset, overridden=False)
                and entry["current"] == entry["onCommit"] == entry["onRollback"] == image
                and doc["warnings"] == (["SET LOCAL can only be used in transaction blocks"] if local else []),
                (key, entry, image))


def supplied(db, binary, path, state, key, sql, printed):
    """A supplied active session takes precedence over both compact assumptions."""
    state = deepcopy(state)
    state["phase"] = "active"
    entry = target(state, key)
    for field in ("current", "onCommit", "onRollback"):
        entry[field] = entry["reset"]
    if key in PRIVILEGED:
        # Check the effective actor before the value, including a zero timeout.
        target(state, "role")["current"] = dict(display="pg_checkpoint", overridden=True)
        target(state, "is_superuser")["current"] = dict(display="off", overridden=True)
    path.write_text(json.dumps(dict(tables=[], sessionSettings=state)))
    for text in (sql, printed):
        if key in PRIVILEGED:
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL ROLE pg_checkpoint")
                require(native(db, text) == "42501", text)
        else:
            code, _, display, before, after, _ = observe(db, key, text)
            require(code == "00000" and before == after, text)
        for tier in ("contract", "checked"):
            doc = assurance(binary, text, tier, path)
            require("staticContract" not in doc and doc["profile"] == "sqlean-pg16-session-settings-v0.1", doc)
            if key in PRIVILEGED:
                require(doc["status"] == ("invalid" if tier == "contract" else "rejected")
                        and doc["diagnostic"]["code"] == "postgresql.42501", (text, doc))
            else:
                result = target(doc["outputSessionSettings"], key)
                require(doc["status"] == ("valid" if tier == "contract" else "checked") and not doc["warnings"]
                        and result["current"] == dict(display=display, overridden=True)
                        and result["onCommit"] == result["onRollback"] == entry["reset"], (text, result))


GRID_INPUTS = "49b9cfc85a452c332848ff6ef841f3bf77fc3730f4d437eda159eea48756e8fe"
GRID_OUTPUTS = "fc3f8e8919c67d4fabed10dcd69f316eeaae25e798d772938c88adb66d539576"


def numeric_grid(db, binary, path):
    """Stress the two rounding steps and display boundaries independently.

    Only pinned literal assignments run on the server. Each rolls back
    before the next case. Keep this generated sample separate from the
    reviewed source/rendering pairs.
    """
    assignments = []
    costs = ("random_page_cost", "seq_page_cost", "cpu_tuple_cost")
    for mantissa in ("1", "1.000005", "1.234565", "1.234575", "9.999994", "9.999995", "9.999996",
                     "9.999999", "1.125", "6.25", "1.01", "-0.0", "-1.234565"):
        for exponent in (-275, -101, -15, -10, -9, -7, -6, -5, -4, -3, -1, 0, 1, 5, 6, 9, 15, 100, 275):
            assignments.append((costs[len(assignments) % len(costs)], f"{mantissa}e{exponent}"))
    for value in ("0", "-0", "0.0004", "0.0005", "0.0015", "0.0025", "0.025", "0.075", "0.125",
                  "0.375", "0.5", "0.4999", "0.5001", "1", "-0.125", "-0.5", "1.5", "2.5", "14.77",
                  "1e-3", "5.5e-4", "2147483647", "2147483647.5", "2147483648", "1000.1", "1.234566",
                  "5e-7", "6e+9"):
        for unit in ("", "us", "ms", "s", "min", "h", "d"):
            for key in ("statement_timeout", "deadlock_timeout", "lock_timeout"):
                assignments.append((key, value + unit))
    # Pin the original panel separately so extending its range cannot
    # replace previously tested values or silently change their results.
    ordinary = check_grid(db, binary, path, assignments, 835, GRID_INPUTS, GRID_OUTPUTS)
    assignments = []
    for key in ("random_page_cost","seq_page_cost","cpu_tuple_cost"):
        for value in ("0x1p-1074", "0x1p-1075", "0x1p-1022", "0x1p-5", "0X.8P+1", "0x1.8p2",
                      "0x1.fffffffffffffp1023", "0x1p1024", "-0x1", "-0x0", "1e-307", "1e-308",
                      "1e-310", "1e-324", "1e307", "1e308", "1.7976931348623157e308", "1e309"):
            assignments.append((key, value))
    for key in ("statement_timeout","deadlock_timeout","lock_timeout"):
        for value in ("0x1d", "0X1E2ms", "0x1p2s", "0x1.8p+2s", "0x7fffffffs", "0x7fffffffms",
                      "0x80000000ms", "0x0.8ms", "0x1.8ms", "+0x10s", "-0x1s", "-0X0", "0x10 min"):
            assignments.append((key, value))
    extremes = check_grid(db, binary, path, assignments, 93,
                          "10aadc0919044413bf4bcceb4573160ec9974f4028b81f46dcdfb9b0eb4bd403",
                          "fcdbc7808227f12c31b693faf1f7bab94715abdc459f9bb234feebacc40cb1eb")
    return dict(inputs=ordinary["inputs"] + extremes["inputs"], ordinary=ordinary, extremes=extremes)


def check_grid(db, binary, path, assignments, size, inputs_sha, outputs_sha):
    texts = [f"SET {key} TO '{value}'" for key, value in assignments]
    require(len(texts) == len(set(texts)) == size and fingerprint(texts) == inputs_sha,
            "changed numeric setting inputs")
    fresh = typed(binary, path, texts, None)
    compact = typed(binary, path, texts, {"tables": []})
    outputs = []
    for sql, (key, _), a, b in zip(texts, assignments, fresh, compact, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        observed = observe(db, key, sql)
        decision(a["static"], "implicit", key, observed, False, False)
        decision(b["static"], "implicit", key, observed, True, False)
        outputs.append((sql, observed[:3]))
    require(fingerprint(outputs) == outputs_sha, "changed PostgreSQL setting observations")
    return dict(inputs=len(texts), counts=Counter(row[0] for _, row in outputs),
                inputsSha256=inputs_sha, observationsSha256=outputs_sha)


def check(args, tmp):
    locations = selection()
    texts = list(locations) + CONTROLS + ROUNDING + BOUNDARIES
    require(len(set(texts)) == len(texts), "overlapping settings cases")
    path = tmp / "compact.json"
    source = typed(args.binary, path, texts, None)
    printed = [r["canonical"] for r in source]
    require(fingerprint(list(zip(locations, printed[:len(locations)], strict=True))) == PAIRS,
            "unreviewed isolation assignment")
    offset = len(locations) + len(CONTROLS)
    require(fingerprint(list(zip(texts[offset:], printed[offset:], strict=True))) == NUMERIC_PAIRS,
            "unreviewed numeric controls")
    views = [source, typed(args.binary, path, printed, None), typed(args.binary, path, texts, {"tables": []}),
             typed(args.binary, path, printed, {"tables": []})]
    records = []
    with local_cluster(args.local_bin) as db:
        for i, (sql, out) in enumerate(zip(texts, printed, strict=True)):
            docs = [v[i] for v in views]
            require(all(d["ast"] == source[i]["ast"] and d["canonical"] == out for d in docs), (sql, out))
            assignment = source[i]["ast"]["guc"]["command"]["assign"]
            key, = assignment["path"]
            scope = assignment["scope"]
            require(key in KEYS | {"statement_timeout"} and assignment["input"]["values"]["inputs"] and scope ==
                    ("localScope" if sql.startswith("SET LOCAL") else
                     "session" if sql.startswith("SET SESSION") else "implicit"), (sql, assignment))
            initial, rendered, explicit, again = [d["static"] for d in docs]
            require(initial == rendered and explicit == again, ("rendering changed decision", sql))
            observed = observe(db, key, sql)
            require(observed == observe(db, key, out) and (sql not in locations or observed[0] == "00000"),
                    (sql, out, observed))
            if sql in BOUNDARIES:
                require(observed[0] == "00000", (sql, observed))
            for schema, result in ((None, initial), (path, explicit)):
                decision(result, scope, key, observed, schema is not None, False)
                for text in (sql, out):
                    require(assurance(args.binary, text, "contract", schema) == result, (sql, text))
                    checked = assurance(args.binary, text, "checked", schema)
                    decision(checked, scope, key, observed, schema is not None, True)
                    require(all(checked.get(k) == result.get(k) for k in
                                ("externalConditions", "diagnostic", "staticContract", "outputSessionSettings")), text)
            if sql in locations:
                state = initial["outputSessionSettings"]
                if scope == "localScope" or key in PRIVILEGED:
                    supplied(db, args.binary, tmp / "active.json", state, key, sql, out)
                if sql == "SET deadlock_timeout = '100s';":
                    invalid = "SET deadlock_timeout = 0"
                    supplied(db, args.binary, tmp / "active.json", state, key, invalid, printed[texts.index(invalid)])
            records.append(dict(sql=sql, canonical=out, sqlSha256=sha(sql), canonicalSha256=sha(out),
                                rounding=sql in ROUNDING, key=key, scope=scope,
                                occurrences=locations.get(sql, []), sqlstate=observed[0], display=observed[2]))
        grid = numeric_grid(db, args.binary, path)
    return records, grid


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records, grid = check(args, Path(tmp))
    rounding = Counter(r["sqlstate"] for r in records if r["rounding"])
    require(rounding == {"00000": 25, "22023": 3}, ("rounding outcomes", rounding))
    result = dict(serverVersion=160015, pairsSha256=PAIRS, numericPairsSha256=NUMERIC_PAIRS,
                  driverSha256=digest(Path(__file__)),
                  binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                  counts=Counter(r["sqlstate"] for r in records), openControls=0, resolvedBoundaries=len(BOUNDARIES),
                  roundingCounts=rounding, numericGrid=grid, records=records)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(f"Verified 11 isolation SET pairs (36 occurrences), {len(CONTROLS)} control pairs, "
          f"{len(ROUNDING)} rounding pairs, {len(BOUNDARIES)} boundary pairs and {grid['inputs']} numeric cases.")


if __name__ == "__main__":
    main()
