#!/usr/bin/env python3
"""Check stock sequence options, type lookup and the first physical counter.

A fixed set of PostgreSQL 16.15 sequence controls runs in forced rollback,
one spelling at a time. Check both the implicit initial state and an empty
table list, including the older catalog-independent refutations.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

REVIEWED = "40b4765d0a1ba89df760cff1c999771adb9fe04ef3c2d08a5fbfd22ede1f0651"
NATIVE = "74295f0a978e290b30696311909c189076c53941405a9dfb40190e6884c1c18b"
FRESH = "0827ea55d0512197a56f29051954d44c916d7bcca60643654158bef905ddfea7"
COMPACT = "2a2c890b1d87a42b658ff43c580bf5829f7e3a03456af9f17dd592e54f698e6e"
VARIABLES = "cb80d9bade4bc64bc7077b5abae075aa5ab1448931e504b02c5d9581937526bb"


def cases():
    from check_sequence_creation_cli import CONTROLS as creation
    from check_sequence_ddl_cli import CASES as ddl
    from check_sequence_lookup_cli import EXTRA as lookup
    from check_sequence_production_pairs_cli import CONTROLS as options
    texts = [options[i] for i in (
        1, 3, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 30, 47, 55, 56, 57, 58, 59, 60, 61,
        64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 78, 79, 80, 83, 84, 91, 94, 95, 96, 98,
        102, 103, 104, 105, 106)]
    texts.extend(creation[i] for i in (5, 8, 12, 13))
    texts.extend(lookup[i] for i in (4, 7, 13))
    texts.extend(ddl[i][1] for i in (17, 18))
    require(len(texts) == len(set(texts)) == 56, "sequence control membership changed")
    return sorted(texts)


def review(binary, path):
    texts = cases()
    docs = typed(binary, path, texts, None)
    forms = [(q, r["canonical"], fingerprint(r["ast"])) for q, r in zip(texts, docs, strict=True)]
    require(fingerprint(forms) == REVIEWED, ("review sequence spelling and AST", fingerprint(forms)))
    return texts, docs


def inventory(db):
    require(db.execute("""
        SELECT current_schemas(true)::text = '{pg_catalog,public}'
            AND pg_my_temp_schema()=0 AND current_setting('default_transaction_read_only')='off'
            AND NOT EXISTS (SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)
            AND NOT EXISTS (SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
            AND NOT EXISTS (SELECT FROM pg_namespace WHERE nspname IN ('missing','seq'))
            AND NOT EXISTS (SELECT FROM pg_sequence)
            AND NOT EXISTS (SELECT FROM pg_default_acl)
            AND NOT EXISTS (SELECT FROM pg_event_trigger)
            AND ARRAY['int2'::regtype::oid,'int4'::regtype::oid,'int8'::regtype::oid]=ARRAY[21,23,20]::oid[]
    """).fetchone() == (True,), "unexpected sequence inventory")


def observe(db, sql):
    from psycopg import Error
    from psycopg.sql import SQL, Identifier
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
            rows = db.execute("""
                SELECT n.nspname, c.relname, pg_get_userbyid(c.relowner), c.relpersistence,
                       s.seqtypid::regtype::text,s.seqincrement,s.seqmin,s.seqmax,s.seqstart,
                       s.seqcache,s.seqcycle,c.relacl IS NULL,
                       NOT EXISTS (SELECT FROM pg_depend d WHERE d.classid='pg_class'::regclass
                          AND d.objid=c.oid AND d.refclassid='pg_class'::regclass AND d.deptype IN ('a','i'))
                FROM pg_sequence s JOIN pg_class c ON c.oid=s.seqrelid
                  JOIN pg_namespace n ON n.oid=c.relnamespace
            """).fetchall()
            if sql.startswith("ALTER SEQUENCE "):
                require(not rows, ("expected skip", sql, rows))
                return "00000", "missing-target", None
            (ns, name, owner, persistence, typ, inc, low, high, start, cache, cycle, acl, detached), = rows
            require(ns == "public" and owner == "sqlean_test" and acl and detached, (sql, rows))
            last, called = db.execute(SQL("SELECT last_value, is_called FROM {}").format(
                Identifier(ns, name))).fetchone()
            params = dict(type=typ, increment=inc, min=low, max=high, start=start, last=last, called=called,
                          cache=cache, cycle=cycle)
            return "00000", "create", dict(id=dict(schema=ns, name=name), owner=owner, params=params,
                                            ownedBy=None, identity=False, persistence=persistence)
    except Error as exc:
        return exc.sqlstate, "persistence" if exc.sqlstate == "42P16" else "sequence-check", None


def native(bins, texts, docs):
    records = []
    with local_cluster(bins.resolve()) as db:
        inventory(db)
        for source, doc in zip(texts, docs, strict=True):
            a, b = (observe(db, q) for q in (source, doc["canonical"]))
            require(a == b, ("unstable native form", source, a, b))
            records.append(a)
        inventory(db)
    return records


def restore(report, state, rule):
    """Check the decision, then return the exact previous symbolic request."""
    require(report["assurance"] == "declarative" and report["externalConditions"] and
            report["controlSequence"] == dict(rule=rule, sqlstate=None if state == "00000" else state) and
            report["priorDiagnostic"]["code"] == "sequence.catalog" and
            "outputCatalog" not in report and "outputSequenceState" not in report, (state, rule, report))
    if state == "00000":
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation" and
                report["outputColumns"] == report["outputCollations"] == [] and "diagnostic" not in report and
                report.get("catalogUnchanged", False) == report.get("skipped", False) == (rule == "missing-target")
                and ("outputSequence" in report) == (rule == "create"), report)
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none" and
                report["diagnostic"]["code"] == "postgresql." + state and
                not any(k.startswith("output") for k in report), report)
    prior = dict(assurance="declarative", profile=report["profile"], diagnostic=report["priorDiagnostic"],
                 evidence="none", status="unsupported")
    if "staticContract" in report:
        plan = report["staticContract"]
        require(plan["kind"] == "sequence-prerequisites" and plan["status"] == "unsupported"
                and plan["conditions"] and plan["obligations"], plan)
        prior["staticContract"] = plan
    return prior


def compare(binary, path, texts, fresh, observations, compact):
    schema = {"tables": []} if compact else None
    rendered = [doc["canonical"] for doc in fresh]
    left = typed(binary, path, texts, schema) if compact else fresh
    right = typed(binary, path, rendered, schema)
    if compact:
        raw = typed(binary, path, texts, dict(tables=[], rawModeVariables=[]))
        require([d["static"] for d in left] == [d["static"] for d in raw], "empty variable scope changed")
    previous = []
    changed = Counter()
    for text, init, a, b, obs in zip(texts, fresh, left, right, observations, strict=True):
        state, rule, effect = obs
        require(a["canonical"] == b["canonical"] == init["canonical"] and a["ast"] == b["ast"] == init["ast"]
                and a["static"] == b["static"], ("unstable form", text))
        report = a["static"]
        if "controlSequence" not in report:
            previous.append(report)
            require(report["status"] != "unsupported", ("sequence left open", text, report))
            if not compact:
                require(rule == "missing-target" and report["status"] == "valid" and report["skipped"] and
                        report["catalogUnchanged"], (text, report))
            elif report["diagnostic"]["code"].startswith("postgresql."):
                require(report["diagnostic"]["code"] == "postgresql." + state, (text, report, obs))
            continue
        old = restore(report, state, rule)
        require(("staticContract" in old) == compact and report.get("outputSequence") == effect,
                ("counter mismatch", text, report, obs))
        changed[rule] += 1
        previous.append(old)
        checked = dict(report, assurance="executable", status="checked" if state == "00000" else "rejected")
        if state == "00000":
            checked.update(evidence="checker-acceptance", typePrecision="family")
        for sql in (text, a["canonical"]):
            for level, expected in (("contract", report), ("checked", checked)):
                response = assurance(binary, sql, level, path if compact else None)
                require(response == expected, ("assurance", sql, compact, level, response, expected))
    require(fingerprint(previous) == (COMPACT if compact else FRESH),
            ("changed prior evidence", compact, fingerprint(previous)))
    require(sum(changed.values()) == (19 if compact else 50), (compact, changed))
    return changed


def run(binary, bins, path):
    before = digest(binary)
    texts, docs = review(binary, path)
    observations = native(bins, texts, docs)
    require(fingerprint(observations) == NATIVE, ("changed native states", fingerprint(observations)))
    fresh = compare(binary, path, texts, docs, observations, False)
    compact = compare(binary, path, texts, docs, observations, True)
    occupied = dict(tables=[dict(name="tick", schema="public", columns=[dict(name="x", type="int")])])
    for schema, pin in ((dict(tables=[], rawModeVariables=["custom"]), VARIABLES), (occupied, COMPACT)):
        prior = [doc["static"] for doc in typed(binary, path, texts, schema)]
        require(fingerprint(prior) == pin, ("supplied catalog changed", schema, fingerprint(prior)))
    require(before == digest(binary), "parser changed during replay")
    return dict(binarySha256=before, postgresSha256=digest(bins / "postgres"), serverVersion=160015,
                pairs=len(texts), reviewedSha256=REVIEWED, nativeSha256=NATIVE, freshPriorSha256=FRESH,
                compactPriorSha256=COMPACT, suppliedChecks=2 * len(texts),
                native=Counter(r[0] for r in observations), fresh=fresh, compact=compact,
                assuranceChecks=4 * (sum(fresh.values()) + sum(compact.values())))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Stock sequence checks passed", json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
