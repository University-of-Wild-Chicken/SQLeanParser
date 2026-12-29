#!/usr/bin/env python3
"""Check PostgreSQL 16.15 array dimensions in queries, SQL and PL/pgSQL.

Each expression has eight uses. PostgreSQL checks SQL definitions at
creation and prepares PL/pgSQL expressions at first use. Prior decisions
are pinned separately for each spelling and catalog context.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import array_dimension_overloads
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance
import check_range_literal_bodies_cli as bodies

PRIOR = "8252f2ee80556a7c7453bde6d14423fe7169d97877165b15d8b2d95896fe6f1f"
SOURCES = "e1ae3db265bbe62f10ac1336161b78e8c51faa414c8e310cc6b821e79b3c8072"
RENDERED = "a975f90831ba6b1feb5f4b3739ee0114260216eb22112d9263f12c2ecda4f271"
NATIVE = "5a4c58b3e4a135831047d452d8ef441662b2254e7d68b5198a2e83279786d263"
SYNTAX = "93d97df99ff48cdf96fc967808f17e17979dcbc03d70d7966978f587e4dc6ef2"
# Each spelling pins both the whole prior report and the preserved components.
BEFORE = {
    ("fresh", "source"): (
        "95ad5e37e4b0d6a5805e64113ce7ba5fb3cf43634d0a4861371654999c98507b",
        "afc639e8ca0f30068e3d55cb41189bdd1014be237f4f4afb4c3d5b44c33936e1",
    ),
    ("fresh", "canonical"): (
        "b5bf5e6480f1bb1f256170f36843708a31497c2a8d245e66a803a6975f2e0d58",
        "9094eb6f15daf929b542156ff0bce6cca59459066a24aa9a6a634eec671b0c2a",
    ),
    ("explicit", "source"): (
        "00acb29a4dbd0719c036052fbbc3f2b1d6465e6f681583e40ebe11e0a8d60dd5",
        "d98d983a289d44c51c28ae4652d00304719de47b3e970049dacdf81b94bde475",
    ),
    ("explicit", "canonical"): (
        "3243276a34bb722eadaee6f3094cd56d3f6c8402d754f58414a5fd3caf1e3da4",
        "0dff5a826ec7f3845e40a5b406e618596a50e5dcf17be42a1efed0afc103dfe4",
    ),
}

# Input families determine the old signature boundary. The old cardinality
# recognized integer[] in bodies and used catalog evidence for other SELECTs.
ARRAYS = (
    ("integer", "ARRAY[1,2,3]"),
    ("other", "ARRAY[1::smallint, NULL::smallint]"),
    ("other", "ARRAY[1::bigint,2::bigint]"),
    ("other", "ARRAY[1.2::numeric,2.5::numeric]"),
    ("other", "ARRAY[1::real,2::real]"),
    ("other", "ARRAY[1::double precision,2::double precision]"),
    ("other", "ARRAY['one','two']"),
    ("other", "ARRAY['a'::varchar,'b'::varchar]"),
    ("other", "ARRAY['a'::char,'b'::char]"),
    ("other", "ARRAY[true,false]"),
    ("other", "ARRAY[DATE '2024-01-01']"),
    ("other", "ARRAY[TIME '09:15']"),
    ("other", "ARRAY[TIME WITH TIME ZONE '09:15+04']"),
    ("other", "ARRAY[TIMESTAMP '2024-01-01 09:15']"),
    ("other", "ARRAY[TIMESTAMPTZ '2024-01-01 09:15Z']"),
    ("other", "ARRAY[INTERVAL '2 days']"),
    ("other", "ARRAY['00000000-0000-0000-0000-000000000000'::uuid]"),
    ("other", "ARRAY['{}'::jsonb]"),
    ("other", "ARRAY['a'::bytea]"),
    ("integer", "ARRAY[NULL::int]"),
    ("integer", "'{}'::int[]"),
    ("integer", "ARRAY[]::int[]"),
    ("integer", "NULL::int[]"),
    ("integer", "'[2:4]={7,8,9}'::int[]"),
    ("integer", "ARRAY[[1,2],[3,4]]"),
    ("integer", "'{{1,2},{3,4}}'::int[][]"),
    ("integer", "'{{1,2},{3,4}}'::int[]"),
    ("integer", "array_fill(1, ARRAY[2,3])"),
    ("integer", "ARRAY[ARRAY[5,6],ARRAY[7,8]]"),
    ("other", "ARRAY[int4range(1,2)]"),
    ("other", "ARRAY[1::numeric(3,0)]"),
    ("malformed", "'{x}'::int[]"),
    ("malformed", "'{{1},{2,3}}'::int[]"),
    ("malformed", "'{1,}'::int[]"),
    ("nonarray", "1"),
)
DIMS = ("array_length", "array_lower", "array_upper")
NAMES = ("array_ndims", "array_dims", *DIMS, "cardinality")


def expressions():
    axes = ("1", "2", "0", "-1", "3", "NULL::integer")
    for i, (family, array) in enumerate(ARRAYS):
        for j, name in enumerate(NAMES):
            axis = ", " + axes[i % len(axes)] if name in DIMS else ""
            prefix = "pg_catalog." if (i + j) % 3 == 0 else ""
            yield family, name, f"{prefix}{name}({array}{axis})"
    for name in DIMS:
        yield "malformed", name, f"{name}(ARRAY[1,2], 'oops'::integer)"


def programs(target, value):
    function = f"CREATE FUNCTION f() RETURNS {target}"
    procedure = "CREATE PROCEDURE f()"
    yield "select", f"SELECT {value} AS v"
    yield "sql-string", f"{function} LANGUAGE SQL AS $$SELECT {value}$$"
    yield "sql-return", f"{function} LANGUAGE SQL RETURN {value}"
    yield "sql-procedure", f"{procedure} LANGUAGE SQL AS $$SELECT {value}$$"
    yield "sql-atomic-procedure", f"{procedure} LANGUAGE SQL BEGIN ATOMIC SELECT {value}; END"
    yield "plpgsql-function", f"{function} LANGUAGE plpgsql AS $$BEGIN RETURN {value}; END$$"
    yield "plpgsql-procedure", f"{procedure} LANGUAGE plpgsql AS $$BEGIN PERFORM {value}; END$$"
    yield "do", f"DO $$BEGIN PERFORM {value}; END$$"


def cases():
    for family, name, value in expressions():
        for kind, sql in programs("text" if name == "array_dims" else "integer", value):
            yield family, name, kind, sql


def native(db, name, kind, sql):
    import psycopg
    if kind != "select":
        return bodies.native(db, kind, sql)
    try:
        with db.transaction(force_rollback=True):
            cursor = db.execute(sql)
            fields = [(c.name, c.type_code) for c in cursor.description]
            require(fields == [("v", 25 if name == "array_dims" else 23)], (sql, fields))
            return "00000", cursor.fetchone()[0]
    except psycopg.Error as exc:
        require(exc.sqlstate, str(exc))
        return exc.sqlstate, None


def oracle(bins, items, rendered):
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        source = [native(db, name, kind, sql) for _, name, kind, sql in items]
        alternate = [native(db, name, kind, sql) for (_, name, kind, _), sql in zip(items, rendered, strict=True)]
        require(source == alternate, "native array dimension observations changed on rendering")
        return source


def history(family, name, kind):
    if family == "malformed":
        return "unchanged"
    if name == "cardinality" and family in ("other", "nonarray"):
        return "catalog" if kind == "select" else "deferred"
    if name == "array_ndims" or family == "nonarray":
        return "deferred"
    return "unchanged"


def preserved(items, reports):
    # Keep every unchanged report and every successful routine registration,
    # even when the body was deferred. SELECTs with prior catalog evidence
    # are checked separately against the live type or SQLSTATE.
    result = []
    for (family, name, kind, _), doc in zip(items, reports, strict=True):
        change = history(family, name, kind)
        if change == "unchanged":
            result.append(doc)
        elif kind.startswith("plpgsql"):
            result.append({k: v for k, v in doc.items() if k != "bodyAssurance"})
        elif kind == "do":
            result.append(doc["inlineCompilation"])
    return fingerprint(result)


def checked(kind, name, row, observation, mode):
    if kind != "select":
        bodies.check(kind, row, observation, mode)
        return
    doc, sql = row["static"], row["source"]
    bodies.decision(doc, observation[0], sql)
    if observation[0] == "00000":
        text = name == "array_dims"
        require(doc["outputColumns"] == [dict(name="v", type="text" if text else "int32", nullable=True)]
                and doc["typePrecision"] == "exact" and doc["outputCollations"] == ["default" if text else None]
                and doc["catalogUnchanged"], (sql, doc))


def executable(binary, path, row, state):
    """A direct contract decision must not hide a coarse-checker rejection."""
    sql = row["source"]
    result = assurance(binary, sql, "checked", path)
    require(result["assurance"] == "executable", (sql, result))
    if state == "00000":
        col, = row["static"]["outputColumns"]
        # The expanded ABI renders the int32 family as int. Exact retries
        # preserve the contract spelling. Both must retain label and nullability.
        if result["profile"] == "sqlean-expanded-v0" and col["type"] == "int32":
            col = dict(col, type="int")
        require(result["status"] == "checked" and result["evidence"] == "checker-acceptance"
                and result["typePrecision"] == "family" and result["outputColumns"] == [col], (sql, result))
    else:
        require(result["status"] == "rejected" and result["diagnostic"]["code"] == "postgresql." + state,
                (sql, result))
    return result


def verify_prior(prior, path, schema, items, forms, expected, current):
    rows = typed(prior, path, forms, schema)
    reports = [a["static"] for a in rows]
    require(fingerprint(reports) == expected[0] and preserved(items, reports) == expected[1],
            "prior array dimension report drift")
    require(fingerprint([(a["ast"], a["canonical"]) for a in rows]) == SYNTAX, "prior syntax changed")
    for (family, name, kind, sql), before, after in zip(items, reports, current, strict=True):
        change = history(family, name, kind)
        if change == "deferred":
            old = before["bodyAssurance"] if kind.startswith("plpgsql") else before
            require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "function_signature",
                    (sql, old))
        elif change == "catalog":
            require(before != after and before["status"] == after["status"] and before.get("externalConditions")
                    and before.get("outputColumns") == after.get("outputColumns")
                    and before.get("diagnostic", {}).get("code") == after.get("diagnostic", {}).get("code"),
                    (sql, before, after))
        else:
            require(before == after, (sql, before, after))


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    prior = args.prior_binary
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [sql for _, _, _, sql in items]
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items), "array dimension sources changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "rendered programs changed")
        if mode == "fresh":
            observations = oracle(bins, items, rendered)
            require(fingerprint(observations) == NATIVE, "native array dimension results changed")
        alternate = typed(binary, path, rendered, schema)
        hashes = {}
        for spelling, forms, batch in (("source", sources, rows), ("canonical", rendered, alternate)):
            require(fingerprint([(r["ast"], r["canonical"]) for r in batch]) == SYNTAX, (mode, spelling))
            reports = [r["static"] for r in batch]
            expected = BEFORE[mode, spelling]
            require(preserved(items, reports) == expected[1], ("retained array reports changed", mode, spelling))
            if prior:
                verify_prior(prior, path, schema, items, forms, expected, reports)
            hashes[spelling] = dict(priorReportsSha256=expected[0], reportsSha256=fingerprint(reports),
                                    retainedSha256=expected[1])
        stages, transitions = Counter(), Counter()
        executable_reports = []
        for (family, name, kind, sql), a, b, obs in zip(items, rows, alternate, observations, strict=True):
            require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";") and a["ast"] == b["ast"]
                    and a["canonical"] == b["canonical"], sql)
            for row in (a, b):
                checked(kind, name, row, obs, mode)
                if kind == "select":
                    executable_reports.append(executable(binary, path if schema else None, row, obs[0]))
            body = kind.startswith("plpgsql")
            state = obs[1] if body else obs[0]
            stages[kind + "/" + state] += 1
            change = history(family, name, kind)
            if change == "deferred":
                decision = a["static"]["bodyAssurance"] if body else a["static"]
                transitions[("body" if body else "statement") + "/unsupported/" + decision["status"]] += 1
            elif change == "catalog":
                for row in (a, b):
                    require(not row["static"].get("externalConditions"), ("still relies on catalog", sql))
                transitions["catalog/" + a["static"]["status"]] += 1
            else:
                transitions["unchanged"] += 1
        require(transitions == {"unchanged": 1248, "catalog/valid": 20, "catalog/invalid": 1,
                                "statement/unsupported/valid": 286, "statement/unsupported/invalid": 35,
                                "body/unsupported/valid": 102, "body/unsupported/invalid": 12}, transitions)
        require(len(executable_reports) == 426, (mode, len(executable_reports)))
        profiles[mode] = dict(spellings=hashes, stages=stages, transitions=transitions,
                              executableChecks=len(executable_reports),
                              executableSha256=fingerprint(executable_reports))
    overloads = array_dimension_overloads.check(binary, bins, path)
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    calls = sum(kind != "select" and obs[1] is not None
                for (_, _, kind, _), obs in zip(items, observations, strict=True))
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                overloadHelperSha256=digest(Path(array_dimension_overloads.__file__)), overloads=overloads,
                helperSha256=digest(Path(bodies.__file__)), postgresSha256=digest(bins / "postgres"),
                serverVersion=160015, pairs=len(items), sourcesSha256=SOURCES, canonicalSha256=RENDERED,
                syntaxSha256=SYNTAX, nativeSha256=NATIVE, callsPerSpelling=calls, profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as temp:
        report = run(opts, Path(temp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "array programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["transitions"])
