#!/usr/bin/env python3
"""Replay nominal SQL validators in two distinct PostgreSQL 16.15 type environments."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus

INDICES = [
    3601, 3600, 26546, 26282, 3496, 26279, 26280, 3348, 3501, 3410, 3411, 3413, 4412, 3475,
    26438, 26483, 26442, 26441, 26399, 3489, 3491, 3492, 3385, 3386, 3387, 3388, 3389, 3390,
    3391, 3346, 3568, 3570, 3347, 3569, 3571, 3590, 3479, 3480, 3589, 26590, 27048, 26592,
    27050, 27049, 26955, 26956, 26377, 26378, 26379, 3420, 3421, 26542, 27002, 26998, 27001,
    26999, 27000, 3563, 3562, 26402, 26403, 26404, 26405, 26437, 3473, 3544, 3593,
]
PAIRS = "d4ccd2763ed50768f008a70d7d729376fe9acd5ce325002a7c7779297713ecb4"
TREES = "b5a1f4047a858938f21a0a164c7f51ab6f6b788ba6f4175a789d327651948f2d"
PRIOR = "3798a7efcac5ee730c71d14c41367f183da78dfeb15aebfce85436827d4c3457"
EMPTY = {"tables": []}
OUTPUTS = {3501, 4412, 26438, 3589, 27049, 26378, 26379, 3563, 3562, 26404, 26405}
CALLS = {26378: "extractq2", 26379: "extractq2", 26404: "fcompos1", 26405: "fcompos1"}
SEQUENCES = {3589: "rngfunc_rescan_seq1"}
ABSENT = {
    3475: "default_test", 3489: "hobbies_r", **dict.fromkeys(range(3385, 3392), "equipment_r"),
    3590: "rngfunc2", 3479: "rngfunc", 3480: "rngfunc", 26955: "users", 26956: "users",
    3420: "foo", 3421: "foo", **dict.fromkeys([26542, 27002, 26998, 27001, 26999], "rls_t"),
    27000: "rls_v", 26402: "compos", 26403: "compos", 3473: "persons",
}
ROWS = {
    4412: [("f1", 23), ("f2", 23)], 26438: [("f1", 701), ("f2", 701)],
    27049: [("f1", 23), ("f2", 23)], 3562: [("id", 23)], 3563: [("id", 23)],
    26546: [("f1", 23), ("f2", 23)], 26282: [("f1", 23), ("f2", 23)],
    26279: [("f1", 23), ("f2", 23), ("f3", 25)], 26280: [("f1", 23), ("f2", 23), ("f3", 25)],
    26483: [("f1", 25)], 26442: [("f1", 20), ("f2", 20)], 26441: [("f1", 23)],
    26399: [("unique2", 23)], 3491: [("f1", 25), ("f2", 25)], 3492: [("f1", 25), ("f2", 25)],
    **dict.fromkeys([26590, 27048, 26592, 27050], [("f1", 1700), ("f2", 1700)]),
    26377: [("q2", 20)], 26437: [("first", 25), ("last", 25)], 3544: [("name", 25)], 3593: [("aa", 23)],
}
TYPES = {701: "float8", 20: "bigint", 23: "integer", 25: "text", 1700: "numeric"}


def error(i):
    if i in CALLS:
        return "42883"
    return "42P01" if i in ABSENT or i in SEQUENCES else None


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", "postgresql." + error(i)) if error(i) else ("valid", None)
            for i in OUTPUTS}


def expected(i, contract):
    refs = list(dict.fromkeys((s["schema"] or "public", s["name"]) for s in contract["requiredTypes"]))
    dest = contract["schema"] or "public"
    search = list(dict.fromkeys(["pg_catalog", "public", dest, *(s for s, _ in refs)]))
    layout = (dict(kind="composite", fields=[dict(name=n, oid=t) for n, t in ROWS[i]]) if i in ROWS
              else dict(kind="domain", baseOid=23, constraints=[]))
    lookup = dict(missingRelation=ABSENT.get(i),
                  resolution="missing-first-relation" if i in ABSENT else "typed-projection")
    if i in SEQUENCES:
        lookup = dict(missingRelation=SEQUENCES[i], resolution="missing-regclass")
    if i in CALLS:
        lookup = dict(missingRoutine=CALLS[i], resolution="missing-callee")
    return dict(kind="nominal-sql-validator", checkFunctionBodies=True, schema=dest, routine=contract["routine"],
                searchPath=search, types=[dict(schema=s, name=n, layout=layout) for s, n in refs],
                **lookup)


def prior(row):
    """Retain the full earlier obligation on arbitrary caller-supplied types."""
    return row.get("signatureAssurance", row)


def inspect(i, row, baseline=False, before_outputs=False):
    old = prior(row)
    claim = old["staticContract"]
    require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "routine_signature" and
            claim["kind"] == "sql-signature" and claim["freshRegistration"]["status"] == "invalid", (i, old))
    action = expected(i, claim)
    if baseline or (before_outputs and i in OUTPUTS):
        require(old == row, (i, row))
    else:
        good, bad = {"declarative": ("valid", "invalid"), "executable": ("checked", "rejected")}[row["assurance"]]
        require(row["stage"] == "sql-body" and row["profile"] == old["profile"] and
                old["assurance"] == row["assurance"] and row["status"] == (bad if error(i) else good) and
                row["sqlSignatureAction"] == action and len(row["externalConditions"]) == 3 and
                row.get("diagnostic", {}).get("code") == ("postgresql." + error(i) if error(i) else None),
                (i, row, action))
    return action


def setup(db, action):
    for name in action["searchPath"][2:]:
        db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(name)))
    db.execute(sql.SQL("SET LOCAL search_path = {}").format(
        sql.SQL(",").join(map(sql.Identifier, action["searchPath"][1:]))))
    for entry in action["types"]:
        ident = sql.Identifier(entry["schema"], entry["name"])
        layout = entry["layout"]
        if layout["kind"] == "domain":
            db.execute(sql.SQL("CREATE DOMAIN {} AS integer").format(ident))
        else:
            fields = sql.SQL(",").join(sql.SQL("{} {}").format(sql.Identifier(field["name"]),
                sql.SQL(TYPES[field["oid"]])) for field in layout["fields"])
            db.execute(sql.SQL("CREATE TYPE {} AS ({})").format(ident, fields))


def native(db, text, action=None, claim=None):
    with db.transaction(force_rollback=True):
        if action:
            setup(db, action)
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate
        [(name, schema, language, kind, result_set, owner, args, result)] = db.execute("""
            SELECT p.proname,n.nspname,p.prolang,p.prokind,p.proretset,p.proowner=current_user::regrole,
                   p.proargtypes::oid[],p.prorettype
              FROM pg_proc p JOIN pg_namespace n ON p.pronamespace=n.oid
             WHERE p.proowner=current_user::regrole""").fetchall()
        require(action and claim and
                (name, schema, language, owner) == (action["routine"], action["schema"], 14, True),
                (text, name, schema, language, owner))
        # Application OIDs differ across installations. Compare each slot
        # with the OID allocated by this backend, including array identity.
        for slot in claim["requiredTypes"]:
            [(base, array)] = db.execute("""
                SELECT t.oid,t.typarray FROM pg_type t JOIN pg_namespace n ON t.typnamespace=n.oid
                 WHERE n.nspname=%s AND t.typname=%s""", (slot["schema"] or "public", slot["name"])).fetchall()
            require(slot["site"] in ("argument", "result"), slot)
            observed = args[slot["position"] - 1] if slot["site"] == "argument" else result
            require(observed == (array if slot["array"] else base), (text, slot, observed, base, array))
        return dict(name=name, schema=schema, kind=kind, set=result_set)


def direct(binary, path, text, row):
    for tier in ("contract", "checked"):
        p = subprocess.run([binary, "--assurance", tier, "--schema", path], input=text,
                           text=True, capture_output=True, timeout=60)
        answer = json.loads(p.stdout)
        wanted = dict(row)
        if tier == "checked":
            wanted.update(assurance="executable", status=dict(valid="checked", invalid="rejected").get(
                row["status"], row["status"]))
            if "signatureAssurance" in wanted:
                wanted["signatureAssurance"] = dict(prior(row), assurance="executable")
            if row["status"] == "valid":
                wanted.update(evidence="checker-acceptance", typePrecision="family")
        require(p.returncode == dict(valid=0, invalid=1, unsupported=3)[row["status"]] and not p.stderr
                and answer == wanted, (text, tier, answer, wanted))


def replay(args, db, path):
    texts = corpus()
    source = [texts[i] for i in INDICES]
    docs = typed(args.binary, path, source, EMPTY)
    forms = [item["canonical"] for item in docs]
    pairs = list(zip(INDICES, source, forms, strict=True))
    require(len(set(INDICES)) == len(pairs) == 67 and digest(pairs) == PAIRS and
            digest([item["ast"] for item in docs]) == TREES, "unreviewed SQL definitions")
    second = typed(args.binary, path, forms, EMPTY)
    require(digest([prior(item["static"]) for item in docs]) == PRIOR, "changed signature obligations")
    reports = []
    for (i, text, form), doc, other in zip(pairs, docs, second, strict=True):
        row = doc["static"]
        require(other["canonical"] == form and doc["ast"] == other["ast"] and row == other["static"], i)
        action = inspect(i, row, args.baseline, args.before_outputs)
        claim = prior(row)["staticContract"]
        for q in (text, form):
            direct(args.binary, path, q, row)
            require(native(db, q) == claim["freshRegistration"]["sqlstate"], (i, "stock"))
        observed = native(db, text, action, claim)
        require(observed == native(db, form, action, claim), (i, observed))
        if error(i):
            require(observed == error(i), (i, text, observed))
        else:
            require(isinstance(observed, dict) and observed["set"] == claim["setReturning"] and
                    observed["kind"] == ("p" if i == 4412 else "f"), (i, text, observed))
        reports.append(dict(index=i, sql=text, canonical=form, native=observed, static=row))
    return reports


def controls(args, db, path):
    # Exercise the reported type choice against a genuinely different catalog.
    domain = "CREATE FUNCTION keep_metric(v metric) RETURNS int LANGUAGE sql AS 'SELECT v'"
    missing = "CREATE FUNCTION read_metric() RETURNS SETOF metric LANGUAGE sql AS 'SELECT * FROM readings'"
    shadow = """CREATE FUNCTION shadowed() RETURNS SETOF metric LANGUAGE sql AS
                'WITH readings AS (SELECT 1) SELECT * FROM readings'"""
    invalid = "CREATE FUNCTION bad_field(v metric) RETURNS int LANGUAGE sql AS 'SELECT v.unknown + 1'"
    a, b, *held = typed(args.binary, path, [domain, missing, shadow, invalid], EMPTY)
    # Neither body admits a nominal action. Initial registration first
    # needs metric itself, before resolving the CTE or the field access.
    rendered = typed(args.binary, path, [row["canonical"] for row in held], EMPTY)
    for row, back, text, site in zip(held, rendered, (shadow, invalid), ("result", "argument"), strict=True):
        result = row["static"]
        require("sqlSignatureAction" not in result and back["static"] == result and
                back["ast"] == row["ast"] and back["canonical"] == row["canonical"], row)
        if args.baseline or args.before_outputs:
            require(result["status"] == "unsupported", result)
            continue
        claim = result["staticContract"]
        slot, = claim["requiredTypes"]
        require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql.42704"
                and result["evidence"] == "none" and result["refutation"] == "initial-routine"
                and result["priorDiagnostic"]["code"] == "routine_signature"
                and claim["kind"] == "sql-signature" and slot["name"] == "metric" and slot["site"] == site
                and claim["freshRegistration"]["status"] == "invalid"
                and claim["freshRegistration"]["sqlstate"] == "42704", result)
        for form in (text, row["canonical"]):
            direct(args.binary, path, form, result)
            require(native(db, form) == "42704", form)
    if args.baseline:
        require(a["static"]["status"] == b["static"]["status"] == "unsupported", [a, b])
    else:
        report, absent = a["static"], b["static"]
        require(report["status"] == "valid" and report["sqlSignatureAction"]["types"] == [
            dict(schema="public", name="metric", layout=dict(kind="domain", baseOid=23, constraints=[]))], report)
        require(absent["status"] == "invalid" and absent["diagnostic"]["code"] == "postgresql.42P01"
                and absent["sqlSignatureAction"]["missingRelation"] == "readings", absent)
    with db.transaction(force_rollback=True):
        db.execute("CREATE DOMAIN metric AS integer")
        db.execute(domain)
        require(db.execute("SELECT keep_metric(17::metric)").fetchone() == (17,), domain)
        try:
            with db.transaction(force_rollback=True):
                db.execute(missing)
        except psycopg.Error as exc:
            require(exc.sqlstate == "42P01", exc)
        else:
            raise AssertionError("missing relation unexpectedly visible")
        db.execute("CREATE TABLE readings (n int)")
        db.execute(missing)
        db.execute(shadow)
        db.execute("INSERT INTO readings VALUES (12)")
        require(db.execute("SELECT * FROM read_metric()").fetchall() == [(12,)], missing)
        require(db.execute("SELECT * FROM shadowed()").fetchall() == [(1,)], shadow)
        require(native(db, invalid) == "42P01", invalid)
    with db.transaction(force_rollback=True):
        db.execute('CREATE TYPE metric AS ("unknown" integer)')
        db.execute(invalid)
        require(db.execute("SELECT bad_field(ROW(4)::metric)").fetchone() == (5,), invalid)
    with db.transaction(force_rollback=True):
        db.execute("CREATE DOMAIN metric AS date")
        require(native(db, domain) == "42P13", domain)
    if not args.baseline:
        for extra in [dict(rawModeVariables=["v"]), dict(tables=[dict(name="readings", columns=[])])]:
            for item in typed(args.binary, path, [domain, missing], {**EMPTY, **extra}):
                require("sqlSignatureAction" not in item["static"], item)


def output_controls(args, db, path):
    from check_definition_prerequisites_cli import code
    call = "CREATE FUNCTION read_point(p point_value) RETURNS int LANGUAGE SQL AS 'SELECT measure_point(p)'"
    sequence = """CREATE FUNCTION ticks(int, int) RETURNS SETOF point_value LANGUAGE SQL AS
                  $$ SELECT n, nextval('tick_counter') FROM generate_series($1,$2) n $$"""
    union = """CREATE FUNCTION samples() RETURNS SETOF point_value LANGUAGE SQL AS
               'SELECT 1, 2 UNION SELECT 3, 4 ORDER BY 2'"""
    controls = [call, sequence, union, union.replace("BY 2", "BY 3"),
                call.replace("measure_point", "read_point"), call.replace("measure_point", "int4")]
    rows = [r["static"] for r in typed(args.binary, path, controls, EMPTY)]
    if not args.baseline and not args.before_outputs:
        require(code(rows[0]) == "postgresql.42883" and
                rows[0]["sqlSignatureAction"]["missingRoutine"] == "measure_point", rows[0])
        require(code(rows[1]) == "postgresql.42P01" and
                rows[1]["sqlSignatureAction"]["missingRelation"] == "tick_counter", rows[1])
        require(rows[2]["status"] == "valid" and all("sqlSignatureAction" not in r for r in rows[3:]), rows)
    with db.transaction(force_rollback=True):
        db.execute("CREATE DOMAIN point_value AS integer")
        require(native(db, call) == "42883", call)
        db.execute("CREATE FUNCTION measure_point(point_value) RETURNS int LANGUAGE SQL AS 'SELECT $1'")
        db.execute(call)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE point_value AS (a integer, b bigint)")
        require(native(db, sequence) == "42P01", sequence)
        db.execute("CREATE SEQUENCE tick_counter")
        db.execute(sequence)
        db.execute(union)
        require(native(db, controls[3].replace("samples", "invalid_order")) == "42P10", union)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-outputs", action="store_true",
                          help="before composite outputs, callee and sequence checks")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        db.execute("CREATE ROLE sqlean_author")
        db.execute("GRANT CREATE ON SCHEMA public TO sqlean_author")
        db.execute(sql.SQL("GRANT CREATE ON DATABASE {} TO sqlean_author").format(sql.Identifier(db.info.dbname)))
        db.execute("SET ROLE sqlean_author")
        require(db.execute("SELECT current_user,current_setting('is_superuser'),"
                           "current_setting('check_function_bodies')").fetchone() ==
                ("sqlean_author", "off", "on"), "ordinary role with validator required")
        records = replay(args, db, Path(tmp) / "schema.json")
        controls(args, db, Path(tmp) / "schema.json")
        output_controls(args, db, Path(tmp) / "schema.json")
    require(binary == sha256(args.binary.read_bytes()).hexdigest(), "changed executable")
    counts = Counter(r["static"]["status"] for r in records)
    target = ({"unsupported": 67} if args.baseline else
              {"valid": 31, "invalid": 25, "unsupported": 11} if args.before_outputs else
              {"valid": 37, "invalid": 30})
    require(counts == target, counts)
    if args.report_json:
        report = dict(parserSha256=binary, baseline=args.baseline or args.before_outputs, postgres=160015, counts=counts,
                      pairSha256=PAIRS, treeSha256=TREES, records=records)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("67 SQL signatures with ordinary-role validator and native replay", dict(counts))


if __name__ == "__main__":
    main()
