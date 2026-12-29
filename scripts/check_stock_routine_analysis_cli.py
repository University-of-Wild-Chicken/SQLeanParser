#!/usr/bin/env python3
"""Compare new routine and DO judgments to a private PostgreSQL 16.15 cluster.

The two snapshots are independent. Only reviewed, digest-pinned declarations
and calls below reach the server. Each experiment rolls back, including on
success. A failed call cannot change a successful registration verdict.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-query-analysis"
INVENTORY = PRIOR / "open-statements.json"
SOURCE = '16105c93f004b0ee7a46fd6f8b73b9c8eb162cd3a3894f367d96c538090eac60'
PAIRS = '7322afd01ba2a79ea1be8289f50d94c0c9324b016f3a64f097e22dc1902f1f44'
RETAINED = {
    "fresh": (123, "cbe0d60643c043b5e8093edcd1040cc98e0b95b541a30c631c1eae2dd7bfdeec",
               "7668fb548f4efcb0032635ae144451c2caae71016d04aec3d902bea273032921"),
    "explicit": (80, "e91216ab9fe44012d1c585c04378970dda1f9bb4bc32519b768a0b31599fe59d",
               "0cd36e44c929a12a7236e8a8e4166c009649f4593df482435030e790923daae0"),
    "rich": (157, "24df2f6b63eb691b8aea65aca7e642700b5b70b9b1162a08126f9966f9ff7e27",
               "dc9289990c2f961b9259cca2dd206ea771ad9f997c8c7c7209c4f905071850b1"),
}
MODES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["v"]}}
# The frozen input order groups the 51 declarations with open outer checks,
# 12 inline blocks, and independent PL/pgSQL and SQL body obligations.
BLOCKS = set(range(51, 63)) - {61}
RECORDS = {107: [23, 25], 123: [23, 23]}
GUARDED = {110: "no_changes", 130: "safe_return", 141: "plan_check"}
LOCALS = {112, 128, 152}
BODIES = {99, 131} | LOCALS | RECORDS.keys() | GUARDED.keys()
REVIEWED = set(range(51)) | BLOCKS | BODIES
FAMILIES = {7: "bad_span", 23: "bad_vector", 31: "bounds", 33: "vary", 47: "single_col",
            48: "foreach_test", 49: "f3"}
SCALARS = ["integer", "bigint", "numeric", "boolean", "text", "json", "date"]
RANGES = ["int4range", "int8range", "numrange", "tsrange", "tstzrange", "daterange"]


# The subsequent entry gate checks all eight bodies, full prior creation
# reports and the direct tiers. Keep the original before-image digest for
# the other statements. Rich inputs must still reproduce all 157 reports.
ENTRY_RULES = {71: "dynamic-view-inspection", 74: "guarded-drop-notice", 93: "validator-refusal",
               117: "nullable-domain-return", 124: "caught-temporary-call", 135: "caught-temporary-call",
               150: "first-event-notice", 154: "scalar-identity"}


def load():
    require(digest(INVENTORY) == SOURCE, "unreviewed open statement inventory")
    records = json.loads(INVENTORY.read_bytes())["records"]
    routines = [r for r in records if r["kind"] == "routine"]
    first = [r for r in routines if any(k.endswith(".outer") for k in r["open"])]
    rows = first + [r for r in records if r["kind"] == "doBlock"] + [r for r in routines if r not in first]
    pairs = [[r["source"], r["canonical"]] for r in rows]
    require(len(first) == 51 and len(rows) == 157 and len(REVIEWED) == 72 and fingerprint(pairs) == PAIRS,
            "unreviewed statement or spelling")
    return rows


def calls(i):
    if i in FAMILIES:
        for element in RANGES if i in (7, 23, 31) else SCALARS:
            arg = element + ("[]" if i == 48 else "")
            as_record = f" AS t(x {element})" if i == 47 else ""
            yield arg, f"SELECT * FROM public.{FAMILIES[i]}(NULL::{arg}){as_record}"
    elif i in RECORDS:
        for value in ("NULL", "-2147483648", "1", "2147483647"):
            typ = "integer" if RECORDS[i][1] == 23 else "text"
            yield value, f"SELECT * FROM public.lookup(({value})::integer) AS t(x integer, y {typ})"
    elif i in GUARDED:
        yield "guard", f"SELECT public.{GUARDED[i]}()"
    elif i == 99:
        yield "initializer", "SELECT pg_temp.try_conversion('SELECT 1')"
    elif i == 131:
        for value in ("false", "true", "NULL"):
            yield value, f"CALL public.f({value}::boolean)"
    elif i == 50:
        yield "show", "CALL public.p()"


def invoke(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            cur = db.execute(sql)
            fields = [field.type_code for field in cur.description or []]
            if cur.description:
                cur.fetchall()
            return dict(state="00000", fields=fields)
    except psycopg.Error as error:
        return dict(state=error.sqlstate, fields=[])


def observe(db, i, text):
    import psycopg
    require(i in REVIEWED, i)
    try:
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL statement_timeout='1500ms'")
            db.execute(text)
            if i in BLOCKS:
                return dict(outer="00000", inline="00000")
            if i in LOCALS or i == 6:
                raise AssertionError(("validator unexpectedly accepted a missing declaration", i))
            name, args, result, many = db.execute("""
                SELECT proname, proargtypes::text, prorettype, proretset FROM pg_proc
                WHERE pronamespace IN ('public'::regnamespace, pg_my_temp_schema())""").fetchone()
            require(name and (i not in FAMILIES or name == FAMILIES[i]), (i, name))
            observations = {k: invoke(db, sql) for k, sql in calls(i)}
            return dict(outer="00000", registration=dict(name=name, args=list(map(int, args.split())),
                                                        result=result, setResult=many), calls=observations)
    except psycopg.Error as err:
        if i in BLOCKS:
            # The rebound cursor fails at FETCH. Missing procedures fail
            # when the CALL is prepared after compilation.
            phase = "00000" if i in (54, 55, 62) else err.sqlstate
            if i == 55:
                require(err.sqlstate == "34000" and "FETCH" in err.diag.context, (i, err.diag.context))
            if i in (54, 62):
                require(err.sqlstate == "42883" and "CALL" in err.diag.context, (i, err.diag.context))
            return dict(outer=err.sqlstate, inline=phase)
        return dict(outer=err.sqlstate)


def native(bins, rows):
    with local_cluster(bins) as db:
        require(db.execute("""SELECT current_setting('check_function_bodies'), current_setting('server_encoding'),
                           current_setting('search_path'), count(*) FROM pg_proc
                           WHERE pronamespace='public'::regnamespace""").fetchone()
                == ("on", "UTF8", '"$user", public', 0), "unexpected PostgreSQL registration context")
        results = {}
        for i in sorted(REVIEWED):
            a, b = [observe(db, i, rows[i][k]) for k in ("source", "canonical")]
            require(a == b, ("canonical divergence", i, a, b))
            results[i] = a
        require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone()
                == (0,), "registration escaped rollback")
    return results


def expected(i, evidence):
    """Keep registration separate from the first failing call."""
    result = {"outer": evidence["outer"]}
    if i in BLOCKS:
        result["inline"] = evidence["inline"]
        if evidence["inline"] != "00000":
            result["body"] = evidence["inline"]
    elif i in LOCALS or i == 6:
        result["body"] = evidence["outer"]
    elif evidence.get("calls"):
        codes = {item["state"] for item in evidence["calls"].values()}
        if "00000" in codes:
            # The mixed Boolean result family must still report every
            # incompatible binding. It has at least one admissible call.
            require(len(codes) == 1 or i == 33 and codes == {"00000", "42P13"}, (i, codes))
            result["body"] = "00000"
        else:
            result["body"], = codes
    return result


def verdict(value, state, checked=False):
    ok, bad = ("checked", "rejected") if checked else ("valid", "invalid")
    require(value["status"] == (ok if state == "00000" else bad), (state, value))
    require(value.get("diagnostic", {}).get("code") == (None if state == "00000" else "postgresql." + state),
            ("first SQLSTATE", state, value))


def projections(i, body, traces):
    if i in RECORDS:
        desc = body["recordAlternatives"]
        fields = desc["reachableOids"]
        require(desc["scope"] == "all-int4" and fields == [RECORDS[i]] and
                all([result["fields"]] == fields for result in traces.values()), (i, desc, traces))
    if i not in FAMILIES:
        return
    fact = body["controlBody"]
    data = fact["analysis"]
    if "bindings" in data:
        rows = data["bindings"]
        require(all(item["recordField"] == (item["input"] if i == 47 else None) for item in rows), i)
        actual = {x["input"]: x["sqlstate"] for x in rows}
    else:
        rows = data["broadVectors"]
        decisions = data["broadDecisions"]
        require(not decisions["refutations"] and rows == decisions["accepted"] and
                decisions["validCount"] == decisions["count"] == len(rows), (i, decisions))
        actual = {x["types"][0]: "00000" for x in rows if len(x["types"]) == 1}
    require(len(actual) == len(rows) and actual == {k: v["state"] for k, v in traces.items()},
            ("specialization", i, actual, traces))


def verify(result, mode, row, i, obs):
    states = expected(i, obs)
    prior = [k.split(".")[1] for k in row["open"] if k.startswith(mode + ".")]
    stages = {"outer": result, "body": result.get("bodyAssurance"), "inline": result.get("inlineCompilation")}
    changes = set(prior)
    if mode == "explicit" and (i in FAMILIES or i == 50):
        changes.add("body")
    for k in changes:
        value = stages[k]
        require(value is not None, ("missing stage", i, k))
        verdict(value, states[k])
        if k == "inline":
            require(value["stage"] == "plpgsql-inline-compilation", i)
        else:
            require(value["assurance"] == "declarative" and value.get("externalConditions"), (i, mode, value))
            if states[k] == "00000":
                require(value["evidence"] == "declarative-derivation", (i, value))
    if i in FAMILIES:
        installed = result["outputRoutine"]
        require(all(installed[k] == v for k, v in obs["registration"].items()), (i, installed))
    if "body" in changes:
        projections(i, stages["body"], obs.get("calls", {}))
    if i == 50:
        require(stages["body"]["failedStatement"] == 2 and stages["outer"]["stage"] == "sql-creation", i)
    if "roleSettings" in result:
        raise AssertionError(("unexpected role operation", i))
    if i == 55:
        require(result["stage"] == "plpgsql-body" and states["inline"] == "00000", result)
    return Counter(f"{k}/{states[k]}" for k in changes)


def check(binary, bins, path):
    rows = load()
    postgres = digest(bins / "postgres")
    observations = native(bins, rows)
    signature = fingerprint(observations)
    require(signature == "b3d2451d84e1935d95855a2195f4e3f8a71b598b271a5ca3996d64b74bc88fd1",
            ("registration, call or compiler outcomes changed", signature))
    profiles, assurance_checks = {}, 0
    for mode, schema in MODES.items():
        fixed, earlier_source, earlier_canonical = RETAINED[mode]
        summaries = []
        for key, pin in (("source", earlier_source), ("canonical", earlier_canonical)):
            docs = typed(binary, path, [r[key] for r in rows], schema)
            unchanged, entry = [], set()
            counts = Counter()
            for i, (row, doc) in enumerate(zip(rows, docs, strict=True)):
                require(fingerprint(doc["ast"]) == row["astSha256"] and doc["canonical"] == row["canonical"]
                        and sha(row["source"]) == row["statementSha256"], ("AST or spelling", i))
                static = doc["static"]
                if mode != "rich" and i in ENTRY_RULES:
                    body = static["bodyAssurance"]
                    require(body["routineEntry"]["rule"] == ENTRY_RULES[i] and
                            body["status"] == ("invalid" if i == 93 else "valid")
                            and ("invocationAssurance" in body) == (i == 71), (i, body))
                    entry.add(i)
                    continue
                if i not in REVIEWED or not any(k.startswith(mode + ".") for k in row["open"]):
                    unchanged.append((i, static))
                    continue
                obs = observations[i]
                counts.update(verify(static, mode, row, i, obs))
                # Direct assurance uses the body as primary when a
                # registration judgment accompanies an invocation.
                primary = static.get("bodyAssurance", static)
                code = primary.get("diagnostic", {}).get("code", "postgresql.00000")
                require(code.startswith("postgresql."), (i, code))
                for level in ("contract", "checked"):
                    report = assurance(binary, row[key], level, path if schema is not None else None)
                    verdict(report, code.removeprefix("postgresql."), level == "checked")
                    assurance_checks += 1
            require(entry == (set() if mode == "rich" else ENTRY_RULES.keys()), (mode, entry))
            require(len(unchanged) == fixed and fingerprint(unchanged) == pin,
                    ("changed existing result", mode, key, len(unchanged), fingerprint(unchanged)))
            summaries.append(counts)
        require(summaries[0] == summaries[1], ("spelling changed a decision", mode, summaries))
        profiles[mode] = dict(resolved=len(rows) - fixed - len(entry), retained=fixed,
                              refinedByEntry=len(entry), stages=summaries[0])
    require(assurance_checks == 380, assurance_checks)
    return dict(binarySha256=digest(binary), driverSha256=digest(Path(__file__)),
                postgresSha256=postgres, serverVersion=160015, openStatementsSha256=SOURCE,
                pairsSha256=PAIRS, reviewed=len(REVIEWED), pairs=len(rows), profiles=profiles,
                assuranceChecks=assurance_checks, observationsSha256=signature,
                outer=Counter(x["outer"] for x in observations.values()),
                calls=sum(len(x.get("calls", {})) for x in observations.values()),
                observations={rows[i]["sqlSha256"] + ":" + str(rows[i]["ordinal"]): obs
                              for i, obs in observations.items()})


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        summary = check(args.binary, args.local_bin, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(summary["reviewed"], "reviewed pairs,", summary["calls"], "calls per spelling,",
          summary["assuranceChecks"], "direct checks")


if __name__ == "__main__":
    main()
