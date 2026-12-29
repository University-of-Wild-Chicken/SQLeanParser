#!/usr/bin/env python3
"""Try competing schemas, defaults and variadic expansion in row notation."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_visible_row_notation import observe
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_bodies_cli import PRIOR
from check_visible_row_fields_cli import lookup
from check_visible_scalar_catalog_cli import PROFILE
from audit_visible_composite_names import replay

TABLE = dict(name="ledger", schema="public", exposeUnqualified=True,
             columns=[dict(name="i", type="integer", nullable=True)])
PATHS = [["east", "west", "public"], ["west", "east", "public", "pg_catalog"], ["public", "pg_catalog"]]
ROW = '"public"."ledger"'
ARGS = {
    "fixed": "public.ledger",
    "variadic": "VARIADIC public.ledger[]",
    "default": "public.ledger, integer DEFAULT 1",
    "text": "public.ledger, text DEFAULT NULL",
    "two": "public.ledger, integer DEFAULT 1, text DEFAULT NULL",
    "required": "public.ledger, integer",
    "extra": "public.ledger, VARIADIC integer[]",
    "window": "public.ledger",
    "procedure": "public.ledger",
}
PAIRS = ["fixed", "variadic", "default", "two", "required", "extra", "procedure", "window",
         "fixed default", "default text", "default two", "fixed variadic", "variadic default",
         "fixed west.fixed", "default west.fixed", "variadic west.fixed", "fixed west.variadic",
         "default west.text", "procedure west.fixed", "window west.fixed", "fixed default west.fixed"]
NAMES = ["tax", "to_json", "count", "first_value"]


def declaration(name, label):
    schema, role = label.split(".") if "." in label else ("east", label)
    signature = f'{schema}."{name}"({ARGS[role]})'
    if role == "procedure":
        return "CREATE PROCEDURE " + signature + " LANGUAGE SQL AS $$SELECT 1$$"
    window = " WINDOW" if role == "window" else ""
    return "CREATE FUNCTION " + signature + " RETURNS integer LANGUAGE SQL" + window + " AS $$SELECT 1$$"


def programs():
    for name in NAMES:
        for case in PAIRS:
            sql = f'SELECT m."{name}"::text AS v FROM public.ledger AS m'
            yield name, sql, [declaration(name, role) for role in case.split()]


def native(db, name, ddl, sql, canonical, path, stock):
    with db.transaction(force_rollback=True):
        for text in ddl:
            db.execute(text)
        records = db.execute("""
            SELECT p.oid, n.nspname, p.prokind, p.proargtypes::oid[], p.provariadic,
                   p.pronargdefaults, p.prorettype
              FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_namespace n ON n.oid=p.pronamespace
             WHERE n.nspname IN ('east','west') AND p.proname=%s""", (name,)).fetchall()
        require(len(records) == len(ddl), (name, records))
        states = [observe(db, q) for q in (sql, canonical)]
        require(states[0] == states[1], (sql, states))
        state, cols = states[0]
        if state != "00000":
            require(state in ("42703", "42809") and not cols, (name, state))
            return state, None
        require(cols == [("v", 25)], (name, cols))
        row, array = db.execute("""SELECT oid, typarray FROM pg_catalog.pg_type
                                     WHERE oid='public.ledger'::regtype""").fetchone()
        selected = []
        for q in (sql, canonical):
            with db.transaction(force_rollback=True):
                db.execute("CREATE TEMP VIEW selected AS " + q)
                tree, = db.execute("""SELECT ev_action::text FROM pg_catalog.pg_rewrite
                                        WHERE ev_class='pg_temp.selected'::regclass
                                          AND rulename='_RETURN'""").fetchone()
                target = tree.rpartition(":targetList ")[2].partition(":override")[0]
                ids = re.findall(r":(?:funcid|aggfnoid) (\d+)", target)
                require(len(ids) == 1 and f":varattno 0 :vartype {row} " in target, (name, target[:500]))
                selected.append(int(ids[0]))
        require(selected[0] == selected[1], (sql, selected))
        oid = selected[0]
        if oid in stock:
            return state, dict(stock[oid], qualifier="m")
        (_, ns, kind, args, var, defaults, result), = [r for r in records if r[0] == oid]
        require(ns in path and kind == "f" and result == 23 and args[0] in (row, array)
                and len(args)-1 <= defaults and (args[0] == array) == (var == row), (name, records))
        names = {row: ROW, array: ROW + "[]", 23: "integer", 25: "text"}
        field = dict(name=name, qualifier="m", schema=ns, kind="function", inputs=[names[t] for t in args],
                     searchPath=path, stockOid=None, result="integer", variadic=bool(var))
        if len(args) > 1:
            field["omittedDefaults"] = len(args)-1
        return state, field


def check(opts, db, snap, path, stock):
    effective = path if "pg_catalog" in path else ["pg_catalog"] + path
    db.execute("SET LOCAL search_path = " + ",".join(path))
    items = list(programs())
    before, after = [replay(exe, snap, TABLE, path, items) for exe in (opts.prior_binary, opts.binary)]
    outcomes, states, samples = Counter(), Counter(), {}
    observations, direct_checks = [], 0
    for i, ((name, sql, ddl), a, b) in enumerate(zip(items, before, after, strict=True)):
        require(a["canonical"] == b["canonical"] and a["ast"] == b["ast"], (sql, ddl))
        state, field = native(db, name, ddl, sql, b["canonical"], effective, stock)
        observations.append((state, field))
        states[state] += 1
        old, new = a["static"], b["static"]
        action = "resolved" if old["status"] == "unsupported" else "retained"
        if new["status"] == "unsupported":
            action = "deferred"
        elif state == "00000":
            col = dict(name="v", type="text", nullable=True)
            if (new["status"] != "valid" or new.get("outputColumns") != [col]
                    or new.get("outputCollations") != ["default"] or new.get("visibleRowFields") != [field]
                    or new.get("profile") != PROFILE):
                action = "different"
        elif new["status"] != "invalid" or new["diagnostic"]["code"] != "postgresql." + state:
            action = "different"
        if action == "retained":
            require(old == new, (sql, ddl, old, new))
        outcomes[action + "/" + state] += 1
        if action in ("deferred", "different"):
            samples.setdefault(PAIRS[i % len(PAIRS)], dict(sql=sql, ddl=ddl, state=state, field=field, report=new))
        elif name == "to_json":
            snap.write_text(json.dumps(dict(tables=[TABLE], routineRegistry=dict(definitions=ddl, searchPath=path))))
            expected = dict(new, assurance="executable", status="rejected")
            if state == "00000":
                expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
            for q in (sql, b["canonical"]):
                require(direct(opts.binary, snap, q, "contract") == new
                        and direct(opts.binary, snap, q, "checked") == expected, (q, ddl, new))
                direct_checks += 2
    return dict(effectivePath=effective, nativeStates=states, outcomes=outcomes, examples=samples,
                nativeSha256=fingerprint(observations), assuranceChecks=direct_checks,
                syntaxSha256=fingerprint([(r["ast"], r["canonical"]) for r in before]),
                priorReportsSha256=fingerprint([r["static"] for r in before]),
                reportsSha256=fingerprint([r["static"] for r in after]))


def audit(opts, snap):
    exe = digest(opts.binary)
    require(digest(opts.prior_binary) == PRIOR, "wrong predecessor")
    with local_cluster(opts.local_bin) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.ledger(i integer)")
        db.execute("CREATE SCHEMA east")
        db.execute("CREATE SCHEMA west")
        stock = lookup(db)
        profiles = [check(opts, db, snap, path, stock) for path in PATHS]
    require(digest(opts.binary) == exe and digest(opts.prior_binary) == PRIOR, "executables changed")
    inputs = list(programs())
    contexts = len(inputs)*len(PATHS)
    return dict(contexts=contexts, programs=len(inputs), paths=PATHS, profiles=profiles,
                typedChecks=2*contexts, priorTypedChecks=2*contexts, nativeChecks=2*contexts,
                assuranceChecks=sum(p["assuranceChecks"] for p in profiles),
                sourcesSha256=fingerprint([TABLE, inputs]), priorBinarySha256=PRIOR, binarySha256=exe,
                serverVersion=160015, postgresSha256=digest(opts.local_bin / "postgres"),
                driverSha256=digest(Path(__file__)))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--prior-binary", type=Path, required=True)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path, required=True)
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        report = audit(args, Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for profile in report["profiles"]:
        print(profile["effectivePath"], profile["outcomes"])
    require(all(not p["examples"] for p in report["profiles"]), "unexpected composite binding")
