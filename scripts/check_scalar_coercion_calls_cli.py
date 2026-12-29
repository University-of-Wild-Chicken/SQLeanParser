#!/usr/bin/env python3
"""Replay the reviewed scalar coercion inventory and probe name resolution and arity."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_scalar_coercion_calls as sample
import fixed_scalar_overloads as overloads
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct, observe

PRIOR = (Path(__file__).resolve().parents[1] /
         "docs/corpus/typed-coverage-v0.37/2026-12-28-scalar-variadic/coercion-screen.json")
REVIEW = "07e557629d1663b439fa366c60508cbf1bff97cce9cd53896619953615ac5343"

# Exact argument types compete with the casts needed by stock functions.
# Each public definition returns a different type from its stock counterpart.
FUNCTIONS = (
    ("sin", "integer", "1", 701),
    ("acos", "smallint", "1::smallint", 701),
    ("cos", "double precision", "0::double precision", 701),
    ("log10", "integer", "1", 701),
    ("atan", "bigint", "1::bigint", 701),
    ("tanh", "real", "0::real", 701),
    ("starts_with", "varchar,varchar", "'abcd'::varchar,'a'::varchar", 16),
    ("encode", "bytea,varchar", "'abc'::bytea,'base64'::varchar", 25),
    ("decode", "varchar,varchar", "'YWJj'::varchar,'base64'::varchar", 17),
    ("to_date", "varchar,text", "'2001'::varchar,'YYYY'::text", 1082),
    ("to_number", "varchar,varchar", "'42'::varchar,'99'::varchar", 1700),
    ("to_char", "integer,varchar", "1,'FM9'::varchar", 25),
)
TYPES = {16: "boolean", 17: "bytea", 23: "integer", 25: "text", 701: "double precision", 1082: "date", 1700: "numeric"}
EXTRA_TRIG = (
    "tan", "cot", "asin", "atan2", "sind", "cosd", "tand", "cotd", "asind", "acosd", "atand", "atan2d",
    "sinh", "cosh", "asinh", "acosh", "atanh",
)


def signatures():
    yield from FUNCTIONS
    for name in EXTRA_TRIG:
        if name in ("atan2", "atan2d"):
            yield name, "integer,integer", "1,2", 701
        else:
            yield name, "integer", "0" if name == "atanh" else "1", 701


def definitions(namespace):
    result = []
    for name, types, _, stock in signatures():
        target, value = ("integer", "1") if stock == 16 else ("boolean", "true")
        result.append(f"CREATE FUNCTION {namespace}.{name}({types}) RETURNS {target} "
                      f"LANGUAGE SQL AS $$SELECT {value}$$")
    return result


def batches():
    visible, hidden, implicit = [], [], []
    for name, _, args, stock in signatures():
        head, comma, last = args.rpartition(",")
        public = 23 if stock == 16 else 16
        for marker in ("", "VARIADIC "):
            suffix = f"({head}{comma}{marker}{last})"
            call = name + suffix
            nested = f"pg_catalog.abs({call})" if stock == 16 else f"NOT ({call})"
            for group, expr in (("visible", call), ("quoted", f'"{name}"{suffix}'), ("nested", nested)):
                visible.append((group, "select", f"SELECT {expr} AS v", public))
            # cos(double precision) exactly duplicates the stock signature.
            # The implicit pg_catalog path wins only in that case.
            implicit.append(("implicit", "select", f"SELECT {call} AS v", stock if name == "cos" else public))
            for kind, sql in sample.base.arrays.programs(TYPES[stock], "pg_catalog." + call):
                if kind == "select" or name not in EXTRA_TRIG:
                    visible.append(("qualified", kind, sql, stock))
            for kind, sql in sample.base.arrays.programs(TYPES[stock], call):
                if kind == "select" or name not in EXTRA_TRIG:
                    hidden.append(("hidden", kind, sql, stock))
            for kind, sql in sample.base.arrays.programs(TYPES[public], nested):
                if kind != "select" and name not in EXTRA_TRIG:
                    visible.append(("visible", kind, sql, public))
            if marker:
                visible.append(("literal", "select", "SELECT $$" + call + "$$::text AS v", 25))
            elif name != "encode":
                # The supplied scalar profile does not cover an explicit
                # bytea input. Exercise that overload via the search path.
                implicit.append(("registered", "select", f"SELECT public.{call} AS v", public))
    yield ["public", "pg_catalog"], definitions("public"), visible
    yield ["public"], definitions("alt"), hidden
    yield ["public"], definitions("public"), implicit


    # Lookup precedes PostgreSQL's wrong-object-kind check, including
    # a window function invoked without OVER.
    for group, name, sig, args, stock in (
        ("procedure", "sin", "integer", "1", 701),
        ("window", "to_date", "varchar,text", "'2001'::varchar,'YYYY'::text", 1082),
    ):
        if group == "procedure":
            ddl = f"CREATE PROCEDURE {{}}.{name}({sig}) LANGUAGE SQL AS $$SELECT 1$$"
        else:
            ddl = f"CREATE FUNCTION {{}}.{name}({sig}) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$ WINDOW"
        head, comma, last = args.rpartition(",")
        visible, hidden = [], []
        for marker in ("", "VARIADIC "):
            call = f"{name}({head}{comma}{marker}{last})"
            visible.append((group, "select", f"SELECT {call} AS v", None))
            visible.append(("qualified", "select", f"SELECT pg_catalog.{call} AS v", stock))
            hidden.append(("hidden", "select", f"SELECT {call} AS v", stock))
        yield ["public"], [ddl.format("public")], visible
        yield ["public"], [ddl.format("alt")], hidden


def limits():
    for name, *_ in signatures():
        for count in (100, 101):
            for marker in ("", "VARIADIC "):
                args = ",".join(["1"] * (count - 1) + [marker + "1"])
                yield f"SELECT pg_catalog.{name}({args}) AS v", "42883" if count == 100 else "54023"


SOURCES = "9f04e79516ce8b6c4e6a6e1d741231d99c4f6159b9dd4c9fed7ac9fbc82d043d"
NATIVE = "bd8fc8392414fd25771001c6f5c6b0999737787c014da8d4354f48623529479b"
PRESERVED = "19534c8fdb7ee5872c36201c521084cfb26785be1af705032bea93edbb7eac59"
LIMITS = "f9ca21c77ee5a595499cc3c55fc2a8741caaf9e445dbacebd2d3ab1eb3d38b57"


def check_limits(binary, db, path):
    items = list(limits())
    require(fingerprint(items) == LIMITS, "arity controls changed")
    reports = []
    for schema in (None, dict(tables=[])):
        rows = typed(binary, path, [q for q, _ in items], schema)
        rendered = typed(binary, path, [r["canonical"] for r in rows], schema)
        for (sql, code), a, b in zip(items, rows, rendered, strict=True):
            require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
            for text, row in ((sql, a), (a["canonical"], b)):
                if schema is None:
                    with db.transaction(force_rollback=True):
                        expected = observe(db, text)
                    require(expected == (code, [], []), (text, expected))
                doc = row["static"]
                checked = direct(binary, path if schema else None, text, "checked")
                require(doc["status"] == "invalid" and checked["status"] == "rejected"
                        and doc["diagnostic"]["code"] == checked["diagnostic"]["code"] == "postgresql." + code,
                        (text, code, doc, checked))
                reports.append((doc, checked))
    return dict(inputs=len(items), states=Counter(c for _, c in items), typedChecks=len(reports),
                executableChecks=len(reports), reportsSha256=fingerprint(reports), sourcesSha256=LIMITS)


def verify(report, group, kind, oid, checked, text):
    if group == "registered" or kind != "select":
        overloads.verify(report, group, kind, oid, checked, text)
        return
    target = "bool" if oid == 16 else TYPES[oid]
    if checked and report["profile"] == "sqlean-expanded-v0" and oid in (701, 1700):
        target = "real"
    require(report["assurance"] == ("executable" if checked else "declarative")
            and report["status"] == ("checked" if checked else "valid")
            and report["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
            and report["typePrecision"] == ("family" if checked else "exact")
            and [(c["name"], c["type"]) for c in report["outputColumns"]] == [("v", target)]
            and report["catalogUnchanged"], (text, target, report))


def native_batch(db, search, ddls, entries, rows):
    observations = []
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA alt")
        db.execute("SET LOCAL search_path = " + ", ".join(search))
        # Before installing the exact overload, the NOT wrapper fails.
        # starts_with returns bool, so abs is used as the discriminator.
        for (group, kind, sql, oid), row in zip(entries, rows, strict=True):
            if group == "visible" and kind != "select":
                state = "42883" if oid == 23 else "42804"
                expected = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                for text in (sql, row["canonical"]):
                    obs = sample.base.bodies.native(db, kind, text)
                    require(obs == expected, (text, expected, obs))
                    observations.append(obs)
        for definition in ddls:
            db.execute(definition)
        routines = overloads.visible_routines(db)
        for (_, kind, sql, oid), row in zip(entries, rows, strict=True):
            for text in (sql, row["canonical"]):
                observations.append(overloads.native_check(db, kind, text, oid))
    return observations, routines


def check_overloads(binary, db, path):
    samples = list(batches())
    require(fingerprint(samples) == SOURCES, "overload controls changed")
    groups, native, replay = Counter(), [], overloads.Replay()
    for search, ddls, entries in samples:
        schema = dict(tables=[], routineRegistry=dict(searchPath=search, definitions=ddls))
        rows = typed(binary, path, [sql for _, _, sql, _ in entries], schema)
        rendered = typed(binary, path, [r["canonical"] for r in rows], schema)
        for (_, _, sql, _), a, b in zip(entries, rows, rendered, strict=True):
            require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        observations, routines = native_batch(db, search, ddls, entries, rows)
        native.extend(observations)
        for entry, a, b in zip(entries, rows, rendered, strict=True):
            groups[entry[0]] += 1
            replay.check(binary, path, entry, a, b, routines, verify)
    require(fingerprint(native) == NATIVE, "native overload observations changed")
    require(fingerprint(replay.registered) == PRESERVED, "registered scalar reports changed")
    history = replay.summary(
        syntax="a9fce3404b78f8f35a2020db9f2e085dc2a6e4be7f602f22dfd155b4f0ae67d5",
        reports="5f68dc1b07df64795b1146d5b9d5dbcbbed726371802e3759712b3055fc1e58d",
        guards="287f939742f540b771dc32678462c27b6559d211e271bb1a0a43d08c19dee401",
        bindings="b68d6ff32e34dc6be8387f534dca895fb2675d508a5d90d42e156ac4c9822e1d",
        decisions={"00000": 400, "42809": 4}, sources=SOURCES, native=NATIVE,
        publication="2026-12-28-scalar-coercions/scalar-coercion-calls.json",
        sha="2bb19a455cec1421e35e45a7f8368d8616b58d1df10ce50c8cddbe37397dd128")
    return dict(contexts=sum(groups.values()), names=len(list(signatures())), groups=groups,
                sourcesSha256=SOURCES, nativeSha256=NATIVE, retainedSha256=PRESERVED, **history)


def check(binary, bins, path, prior=None):
    require(digest(PRIOR) == REVIEW, "changed scalar coercion inventory")
    before = json.loads(PRIOR.read_bytes())
    if prior:
        require(digest(prior) == before["binarySha256"], "unexpected prior parser")
        baseline = sample.audit(prior, bins, path)
        # PostgreSQL installations of the pinned release can differ by build.
        for key in before.keys() - {"postgresSha256"}:
            require(baseline[key] == before[key], ("prior inventory changed", key))
    report = sample.audit(binary, bins, path)
    for key in ("sourcesSha256", "syntaxSha256", "observationsSha256", "programs", "callsPerSpelling",
                "nativeTypeOids", "driverSha256", "helpers", "serverVersion"):
        require(report[key] == before[key], ("scalar coercion inventory drift", key))
    require(report["profiles"].keys() == before["profiles"].keys() == {"fresh", "explicit"}, "profiles changed")
    for mode, current in report["profiles"].items():
        previous = before["profiles"][mode]
        require(previous["valid"] == 32 and previous["pending"] == len(previous["openCases"]) == 160
                and previous["forms"] == {"ordinary/valid": 32, "ordinary/function_signature": 64,
                                         "variadic/pg_scalar_operands": 96}, "prior inventory counts changed")
        require(current["pending"] == 0 and current["valid"] == 192 and not current["openCases"]
                and current["forms"] == {"ordinary/valid": 96, "variadic/valid": 96}, (mode, current["forms"]))
        current.update(resolved=previous["pending"], retained=previous["valid"],
                       resolvedSha256=previous["pendingSha256"], priorForms=previous["forms"])
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        report.update(limits=check_limits(binary, db, path), overloads=check_overloads(binary, db, path))
    report.update(priorReportSha256=REVIEW, priorBinarySha256=before["binarySha256"],
                  sampleDriverSha256=report["driverSha256"], driverSha256=digest(Path(__file__)),
                  overloadHelperSha256=digest(Path(overloads.__file__)))
    require(digest(binary) == report["binarySha256"] and (not prior or digest(prior) == before["binarySha256"]),
            "parser changed during coercion replay")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = check(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json", opts.prior_binary)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["programs"], "coercion programs,", report["overloads"]["contexts"], "overload contexts,",
          report["limits"]["inputs"], "argument-count controls")
