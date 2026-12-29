#!/usr/bin/env python3
"""Exercise all numeric signatures of 17 PostgreSQL 16.15 functions.

For each argument list, compare ordinary and explicit VARIADIC invocations
in projections, SQL and PL/pgSQL routines, and inline blocks.
"""
import argparse
from collections import Counter
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

import check_array_dimensions_cli as arrays
import check_json_delete_bodies_cli as routines
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

OK = "00000"
PRIOR = "9d5e3461028d3794171e59ad1da6e62289a3cf0b456451b40e7bd1859a9c5335"
CATALOG = "26975921a37ed3977cb82b38a8614028528f476661e8cb3325ffad2bf39c8062"
SOURCES = "93a99f4b88427fd9dfaa9ed5a87a9bfd9ebb3daca6856bfb232b005ae11895a5"
RENDERED = "4ed83d4c882dcf5ab16dc15994edc63352ca6ad34933406f5cdfecf32d0310bf"
SYNTAX = "b08480ffd5c8c7aefc0818040c66c82875552b35a283cdbe0a0528c3056fb551"
NATIVE = "54ce5c4f3888be25fb011a8e9d18fcb4792bf069dccef933d2ef4a527a0aac29"
# Each pair fixes the full prior reports and the components that must
# survive the change, including PL/pgSQL registration and DO compilation.
BEFORE = {
    ("fresh", "source"): (
        "b04d299e45cccb0068f43be77296d82e158ab15cd78b16ba7f65d18a50fb200e",
        "aecd00e033f335c50b3dc005e4c88aa019ec3c512f5708314ddc1ce97a7aec47",
    ),
    ("fresh", "canonical"): (
        "b99dc2c124e7bfcd9926794adf1980b3337ab74882e3a5e9fe9b9c338c4bd541",
        "f878d0e5628e2889c56e12c4c22d4a0c3bacde7e14969d6bc577a70048355220",
    ),
    ("explicit", "source"): (
        "71a349e3bc0a079d7a41004d4ad185046dbda173b87a531f607ba57ce891248d",
        "dcba751c984e1ae50916b878516507aa16b5ba851a1db69ea7e107b6049f9214",
    ),
    ("explicit", "canonical"): (
        "542266daa2165cf6864563d1a05a65cff6fe3ad37c12dfc3436ad76ab9f1b9c3",
        "54d2acb233f3653ad30ca399fc02b1928cdecccbfc8957a2b509cdb5d65bb850",
    ),
}
CHECKED_BEFORE = {
    "fresh": "68dc827a222e456b9a6b4f5d5eba78720d30eb148c8d5d4ebc30aace85ec9576",
    "explicit": "6180d7c276074d0ede97f5b6be5fe8f4aab125fe0712acf310a5ac534a41c4e8",
}
DOUBLE = "double precision"


class Args(NamedTuple):
    target: str
    last: str
    head: str = ""
    state: str = OK


def unary(value):
    return (Args("numeric", value + "::numeric"), Args(DOUBLE, value + "::double precision"),
            Args(DOUBLE, value), Args(DOUBLE, "true", state="42883"))


INPUTS = {
    "abs": (
        Args("smallint", "1::smallint"), Args("integer", "-1"), Args("bigint", "1::bigint"),
        Args("real", "1::real"), Args(DOUBLE, "1::double precision"), Args("numeric", "1.5::numeric"),
        Args(DOUBLE, "'-2'"), Args(DOUBLE, "NULL"), Args(DOUBLE, "'bad'", state="22P02"),
        Args("integer", "'bad'::integer", state="22P02"), Args("integer", "true", state="42883"),
        Args("integer", "ARRAY[1]", state="42883"),
    ),
    "sign": unary("2") + (Args(DOUBLE, "2::real"), Args(DOUBLE, "NULL::bigint")),
    "ceil": unary("2") + (Args(DOUBLE, "'1.25'"),),
    "ceiling": unary("2") + (Args("numeric", "1.25"),),
    "floor": unary("2") + (Args(DOUBLE, "'bad'", state="22P02"),),
    "sqrt": unary("4") + (Args(DOUBLE, "4::smallint"),),
    "exp": unary("0") + (Args(DOUBLE, "'0'"),),
    "ln": unary("1") + (Args(DOUBLE, "1::bigint"),),
    "cbrt": (
        Args(DOUBLE, "1::double precision"), Args(DOUBLE, "1"), Args(DOUBLE, "1::numeric"),
        Args(DOUBLE, "true", state="42883"),
    ),
    "degrees": (
        Args(DOUBLE, "0::double precision"), Args(DOUBLE, "0::real"), Args(DOUBLE, "'0'"),
        Args(DOUBLE, "'bad'", state="22P02"), Args(DOUBLE, "'a'::text", state="42883"),
    ),
    "radians": (
        Args(DOUBLE, "0::double precision"), Args(DOUBLE, "0::bigint"), Args(DOUBLE, "NULL"),
        Args(DOUBLE, "true", state="42883"),
    ),
    "round": unary("2") + (
        Args("numeric", "1", "1.25::numeric"), Args("numeric", "1::smallint", "2"),
        Args("numeric", "'1'", "'1.25'"), Args("numeric", "'bad'", "2", "22P02"),
        Args("numeric", "1::bigint", "2::numeric", "42883"),
        Args("numeric", "'2147483648'", "1", "22003"),
        Args("numeric", "'bad'::integer", "true", "22P02"),
        Args("numeric", "1", "2::double precision", "42883"),
    ),
    "trunc": unary("2") + (
        Args("numeric", "1", "1.25::numeric"), Args("numeric", "1::smallint", "2"),
        Args(DOUBLE, "NULL", state="42725"), Args(DOUBLE, "'1'", state="42725"),
        Args(DOUBLE, "'bad'", state="42725"), Args("macaddr", "NULL::macaddr"),
        Args("macaddr8", "NULL::macaddr8"),
        Args("numeric", "'1'", "'1.2'"), Args("numeric", "1::bigint", "2::numeric", "42883"),
    ),
    "log": unary("1") + (
        Args("numeric", "8::numeric", "2::numeric"), Args("numeric", "8", "2"),
        Args("numeric", "'bad'", "2", "22P02"), Args("numeric", "2::real", "2", "42883"),
    ),
    "power": (
        Args("numeric", "3::numeric", "2::numeric"), Args(DOUBLE, "3::double precision", "2::double precision"),
        Args(DOUBLE, "3", "2"), Args("numeric", "3", "2::numeric"), Args(DOUBLE, "3::real", "2"),
        Args(DOUBLE, "'3'", "'2'"), Args(DOUBLE, "'bad'", "2", "22P02"),
        Args(DOUBLE, "true", "2", "42883"), Args(DOUBLE, "2", state="42883"),
    ),
    "div": (
        Args("numeric", "2::numeric", "7::numeric"), Args("numeric", "2", "7::bigint"),
        Args("numeric", "'2'", "'7'"), Args("numeric", "'bad'", "7", "22P02"),
        Args("numeric", "2::double precision", "7", "42883"),
    ),
    "mod": (
        Args("smallint", "2::smallint", "7::smallint"), Args("integer", "2", "7"),
        Args("bigint", "2::bigint", "7::bigint"), Args("numeric", "2::numeric", "7::numeric"),
        Args("integer", "2::smallint", "7"), Args("bigint", "2::bigint", "7"),
        Args("numeric", "2", "7::numeric"), Args("integer", "'2'", "7"),
        Args("integer", "'bad'", "7", "22P02"), Args("integer", "NULL", "NULL", "42725"),
        Args("integer", "2::double precision", "7", "42883"), Args("integer", "3", "7,2", "42883"),
    ),
}


def cases():
    for name, samples in INPUTS.items():
        for index, args in enumerate(samples):
            function = ("pg_catalog." if index % 2 else "") + name
            head = args.head + "," if args.head else ""
            for form, keyword in (("ordinary", ""), ("explicit", "VARIADIC ")):
                value = f"{function}({head}{keyword}{args.last})"
                for kind, sql in arrays.programs(args.target, value):
                    yield form, name, index, kind, sql


def catalog(db):
    rows = list(db.execute("""
        SELECT p.proname, p.oid, p.provariadic, p.proargtypes::text,
               p.prorettype, p.pronargdefaults, p.prokind
          FROM pg_proc p
         WHERE p.pronamespace = 'pg_catalog'::regnamespace AND p.proname = ANY(%s)
         ORDER BY p.proname COLLATE "C", p.oid
    """, (list(INPUTS),)))
    # 39 numeric signatures and both network types of trunc. The latter
    # matter for the ambiguity of an untyped single argument.
    require(len(rows) == 41 and all(r[2] == 0 and r[6] == "f" for r in rows)
            and fingerprint(rows) == CATALOG, ("fixed signatures changed", rows))
    return rows


def projection(db, sql, state, oid, signatures):
    expected = (state, [("v", oid)] if state == OK else [])
    observed = describe(db, sql)
    require(observed == expected, (sql, observed, expected))
    if state != OK:
        return state, None, None
    # Capture overload selection before constant folding can remove
    # the call. The return type alone cannot distinguish every signature.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW n AS " + sql)
        tree, = db.execute("SELECT ev_action::text FROM pg_rewrite WHERE ev_class='pg_temp.n'::regclass").fetchone()
        selected, = [int(x) for x in re.findall(r":funcid (\d+)", tree) if int(x) in signatures]
        value, = db.execute("SELECT v::text FROM pg_temp.n").fetchone()
    return state, selected, value


def oracle(bins, items, rendered):
    observations, ordinary, selected = [], {}, set()
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        declarations = catalog(db)
        signatures = {r[1] for r in declarations}
        targets = sorted({a.target for samples in INPUTS.values() for a in samples})
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in targets}
        for (form, name, index, kind, sql), canonical in zip(items, rendered, strict=True):
            args = INPUTS[name][index]
            state = args.state
            if kind == "select":
                result = projection(db, sql, state, oids[args.target], signatures)
                require(projection(db, canonical, state, oids[args.target], signatures) == result, (sql, result))
                if state == OK:
                    selected.add(result[1])
                value = result[2]
            else:
                if kind == "do":
                    result = state, None, None
                elif kind.startswith("plpgsql"):
                    result = OK, state, value if kind == "plpgsql-function" else None
                else:
                    result = state, OK if state == OK else None, None if kind.endswith("procedure") else value
                for spelling in (sql, canonical):
                    observed = routines.routine(db, kind, spelling)
                    require(observed == result, (spelling, observed, result))
            key = name, index, kind
            if form == "ordinary":
                ordinary[key] = result
            else:
                require(ordinary.pop(key) == result, ("VARIADIC changed native outcome", sql, result))
            observations.append(result)
    require(not ordinary and selected == signatures, ("uncovered signatures", signatures - selected))
    return declarations, oids, observations


def history(form, name, index):
    a = INPUTS[name][index]
    if form == "explicit":
        # Failed explicit casts were decided before the variadic marker.
        return "unchanged" if a.last == "'bad'::integer" else "unsupported"
    if name == "trunc" and a.state == "42725":
        return "wrong-state" if a.last == "'bad'" else "false-positive"
    if a.target in ("macaddr", "macaddr8"):
        return "false-negative"
    if a.state in ("42883", "42725"):
        return "signature"
    return "unchanged"


def preserved(items, docs):
    retained = []
    for (form, name, index, kind, sql), doc in zip(items, docs, strict=True):
        if history(form, name, index) == "unchanged":
            retained.append((sql, doc))
        elif kind.startswith("plpgsql"):
            retained.append((sql, {k: v for k, v in doc.items() if k != "bodyAssurance"}))
        elif kind == "do":
            retained.append((sql, doc["inlineCompilation"]))
    return fingerprint(retained)


def outcome(doc):
    return doc.get("diagnostic", {}).get("code", doc["status"])


def previous_checked(mode, form, name, index):
    a = INPUTS[name][index]
    if form == "explicit":
        if a.last == "'bad'::integer" and mode == "fresh":
            return "postgresql.22P02"
        return "expanded.rejected"
    if history(form, name, index) == "false-positive":
        return "checked"
    misses = {"round": (4,), "trunc": (4, 9, 10), "log": (4,), "div": (0,), "mod": (3, 6)}
    return "expanded.rejected" if a.state != OK or index in misses.get(name, ()) else "checked"


def verify_prior(binary, path, schema, mode, spelling, items, forms):
    rows = typed(binary, path, forms, schema)
    docs = [r["static"] for r in rows]
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior syntax changed")
    require((fingerprint(docs), preserved(items, docs)) == BEFORE[mode, spelling],
            (mode, spelling, "prior numeric reports changed"))
    checked = []
    for (form, name, index, kind, sql), row, doc in zip(items, rows, docs, strict=True):
        change = history(form, name, index)
        result = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
        if change == "unchanged":
            bodies.decision(result, INPUTS[name][index].state, sql)
        elif change == "unsupported":
            require(result["status"] == "unsupported" and outcome(result) == "pg_scalar_operands", (sql, result))
        elif change == "false-positive":
            bodies.decision(result, OK, sql)
        elif change == "wrong-state":
            bodies.decision(result, "22P02", sql)
        else:
            require(result["status"] == "invalid" and outcome(result) == "function_signature", (sql, result))
        if kind == "select":
            report = assurance(binary, row["source"], "checked", path if schema else None)
            require(outcome(report) == previous_checked(mode, form, name, index), (mode, sql, report))
            checked.append(report)
    require(fingerprint(checked) == CHECKED_BEFORE[mode], (mode, spelling, "prior checked reports changed"))


def check_select(binary, path, row, args):
    sql, doc = row["source"], row["static"]
    bodies.decision(doc, args.state, sql)
    checked = assurance(binary, sql, "checked", path)
    require(checked["assurance"] == "executable", (sql, checked))
    if args.state != OK:
        require(checked["status"] == "rejected" and checked["evidence"] == "none"
                and outcome(checked) == "postgresql." + args.state, (sql, checked))
        return checked
    target = "int32" if args.target == "integer" else args.target
    column = dict(name="v", type=target, nullable=args.last.startswith("NULL"))
    require(doc["typePrecision"] == "exact" and doc["outputColumns"] == [column]
            and doc["outputCollations"] == [None] and doc["catalogUnchanged"], (sql, column, doc))
    # The expanded ABI reports numeric families. Exact descriptor retries
    # preserve the PostgreSQL width on both assurance tiers.
    if checked["profile"] == "sqlean-expanded-v0":
        if target in ("smallint", "int32", "bigint"):
            column = dict(column, type="int")
        elif target in ("numeric", "real", DOUBLE):
            column = dict(column, type="real")
    require(checked["status"] == "checked" and checked["evidence"] == "checker-acceptance"
            and checked["typePrecision"] == "family" and checked["outputColumns"] == [column], (sql, checked))
    return checked


def check_batch(binary, path, mode, spelling, items, rows, observations):
    docs = [r["static"] for r in rows]
    changes, stages, checked_changes = Counter(), Counter(), Counter()
    checked = []
    for (form, name, index, kind, _), row, doc, obs in zip(items, rows, docs, observations, strict=True):
        args = INPUTS[name][index]
        if kind == "select":
            report = check_select(binary, path, row, args)
            checked.append(report)
            old = previous_checked(mode, form, name, index)
            checked_changes[f"{form}/{old}/{outcome(report)}"] += 1
        else:
            bodies.check(kind, row, obs[:2], mode)
        body = kind.startswith("plpgsql")
        result = doc["bodyAssurance"] if body else doc
        stages[f"{kind}/{args.state}"] += 1
        change = history(form, name, index)
        if change == "unsupported":
            change = ("body" if body else "statement") + "/unsupported/" + result["status"]
        changes[change] += 1
    previous, retained = BEFORE[mode, spelling]
    require(preserved(items, docs) == retained, (mode, spelling, "retained numeric decisions changed"))
    require(changes == {"unchanged": 736, "signature": 200, "false-positive": 16, "false-negative": 16,
                        "wrong-state": 8, "statement/unsupported/valid": 486, "statement/unsupported/invalid": 222,
                        "body/unsupported/valid": 162, "body/unsupported/invalid": 74}, changes)
    require(len(checked) == 240, (mode, spelling, len(checked)))
    return dict(stages=stages, transitions=changes, executableTransitions=checked_changes,
                priorReportsSha256=previous, reportsSha256=fingerprint(docs), retainedSha256=retained,
                executableChecks=len(checked), priorExecutableSha256=CHECKED_BEFORE[mode],
                executableSha256=fingerprint(checked))


def run(args, path):
    binary, bins, prior = args.binary.resolve(), args.local_bin.resolve(), args.prior_binary
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [item[-1] for item in items]
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items) == 1920, "numeric programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "numeric rendering changed")
        if mode == "fresh":
            declarations, oids, observations = oracle(bins, items, rendered)
            require(fingerprint((declarations, oids, observations)) == NATIVE, "native observations changed")
        alternate = typed(binary, path, rendered, schema)
        for sql, a, b in zip(sources, rows, alternate, strict=True):
            require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        spellings = {}
        for spelling, forms, batch in (("source", sources, rows), ("canonical", rendered, alternate)):
            require(fingerprint([(r["ast"], r["canonical"]) for r in batch]) == SYNTAX, (mode, spelling))
            if prior:
                verify_prior(prior, path, schema, mode, spelling, items, forms)
            spellings[spelling] = check_batch(binary, path if schema else None, mode, spelling,
                                              items, batch, observations)
        profiles[mode] = spellings
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    calls = sum(item[-2] != "select" and obs[1] is not None for item, obs in zip(items, observations, strict=True))
    require(calls == 1128, calls)
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (arrays, bodies, routines)},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                catalogSha256=CATALOG, nativeTypeOids=oids, functions=len(INPUTS), signatures=len(declarations),
                callsPerSpelling=calls, profiles=profiles)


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
    print(report["pairs"], "numeric programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
