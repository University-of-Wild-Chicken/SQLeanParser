#!/usr/bin/env python3
"""Compare catalog domain queries to PostgreSQL 16.15 Parse and Describe.

The original driver source contains a client placeholder. Analyze the exact
SQL as written, and separately check the form with an actual name literal.
Never use client interpolation with the raw-parse observations.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_queries_cli import direct

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-28-session-queries/session-open.json"
INDEX = "2c04303a90bee7de9451ea9122c3eeaf2bceab4a0b30a87963c79808ef692288"
PREVIOUS_BINARY = "8a8a5cdbcd380c96498a50305ced61648531d22129bdb8c0488294d0213491ef"

COLLATION = """
            SELECT pg_collation_for((SELECT array_agg(pg_get_constraintdef(c.oid))
                     FROM pg_constraint c WHERE false))='"default"'
            """.strip()


def examples():
    require(digest(BASE) == INDEX, "changed prior inventory")
    raw = json.loads(BASE.read_bytes())
    orig = raw["records"][0]
    full = orig["source"]
    require(raw["binarySha256"] == PREVIOUS_BINARY and orig["open"] == {"fresh.outer": "system_catalog_snapshot"}
            and sha(full) == orig["statementSha256"] and full.count("%s") == 1, "changed driver query")
    literal = full.replace("%s", "'weight'")
    arg = "array_agg(pg_get_constraintdef(c.oid))"
    child = f"(SELECT {arg} FROM pg_constraint c WHERE c.contypid=p.oid)"
    query = f"SELECT p.typname, {child} AS checks FROM pg_type p"
    qualified = ("SELECT pg_catalog.pg_type.oid AS object_id, "
                 "(SELECT pg_catalog.array_agg(pg_catalog.pg_get_constraintdef(pg_constraint.oid,true)) AS definitions "
                 "FROM pg_catalog.pg_constraint WHERE pg_constraint.contypid=pg_type.oid) FROM pg_catalog.pg_type")
    cases = [
        full, literal, literal.replace("'weight'", "'hue'").replace("t.", "src.").replace("pg_type t", "pg_type src"),
        literal.replace("'public'", "'no_such_ns'"), literal.replace("a.typname,", "a.typname AS companion,"),
        literal.replace("t.typtypmod", "typtypmod"), literal.replace("t.typnotnull", "t.unknown_col"),
        literal.replace("contypid=t.oid", "missing=t.oid"), literal.replace("t.typarray", "x.typarray"),
        literal.replace("pg_type a", "pg_type t"), full.replace("%s", "%t.oid"),
        full.replace("%s", "%oid"), full.replace("%s", "%missing_var"),
        query, qualified, query.replace("p.typname", "p.typdefault, p.typtypmod, p.typnotnull"),
        query.replace("c.oid", "oid").replace("c.contypid", "contypid"),
        query.replace("c.oid", "c.oid, false"), query.replace("c.oid", "c.bad_attribute"),
        query.replace("p.oid", "absent.oid"), query.replace("c.contypid=p.oid", "c.contypid=oid"),
        query.replace("pg_constraint c", "pg_constraint p").replace("c.", "p."),
        query.replace("pg_constraint c", "pg_constraint p").replace("c.", "p.").replace("=p.oid", "=p.typrelid"),
        query.replace("p.oid", "typrelid"), query.replace("p.oid", "p.oid AND c.contype='c'"),
        query.replace("p.typname", 'p.typname AS "Title"').replace("checks", '"Checks"'),
        query.replace("p.typname", "p.oid").replace(" AS checks", ""),
        query.replace(" AS checks", " AS first_copy, " + child + " AS second_copy"),
        query.replace("p.typname", "pg_type.typname"), query.replace("c.oid", "pg_constraint.oid"),
        literal.replace("t.typname='weight'", "t.typname='d' OR a.typname IS NOT NULL"),
        # Deliberately outside this extension, or already decided.
        query.replace("c.oid", "p.oid"), query.replace("c.oid", "c.conname"), query + " ORDER BY 1",
        query.replace("pg_type p", "other.pg_type p"), query.replace("pg_constraint c", "other.pg_constraint c"),
        query.replace("array_agg", "other.array_agg"), query.replace("pg_get_constraintdef", "other.pg_get_constraintdef"),
        query.replace(arg, "count(*)"), query.replace(arg, "array_agg(c.oid)"),
        query.replace("p.typname", "p.xmin"), query.replace("c.oid", "c.tableoid"),
        literal.replace("t.typname='weight'", "t.typname=$1"), literal.replace("JOIN", "LEFT JOIN"),
        "SELECT p.typname FROM pg_catalog.pg_type p", "SELECT 1",
    ]
    plain = COLLATION.split("=", 1)[0]
    cases.extend([COLLATION, plain, plain + " AS collation_name", plain + "<>'unrelated'",
                  plain + "=42", plain.replace("pg_collation_for", "other.pg_collation_for")])
    return orig, cases


PAIRS = "9dbd1a511995b5f09017cfe126740d7019b96fb72be853cf3e9a7fb30897dc5f"
NATIVE = "002a9b778b45128224ca0c30812aa16773f0c9de44f137621b0d8f42796d8548"
PRIOR = "3310b997143c9ac71d8f52dd974d5381d62f5a8de4a911fb56991578a22565f7"
RETAINED = "0be50a130a1b0b251f7a3209ddf402dd45107616cff6c6b0dfadc72fe5368e4e"
CHANGED = {0, 1, 2, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 46, 47, 48, 49}
TYPES = {16: ("bool", False, None), 19: ("name", False, "C"), 23: ("int32", False, None),
         25: ("text", True, "C"), 26: ("oid", False, None), 1009: ("text[]", True, "default")}


def native(bins, forms):
    with local_cluster(bins) as conn:
        # Parse and Describe do not report expression collation or column
        # nullability. Verify the live fields in this projection separately.
        attrs = conn.execute("""
            SELECT attname,atttypid,attnotnull,attcollation FROM pg_attribute
            WHERE attrelid='pg_catalog.pg_type'::regclass
              AND attname IN ('oid','typbasetype','typtypmod','typnotnull','typdefault','typname')
            """).fetchall()
        require(set(attrs) == {("oid", 26, True, 0), ("typbasetype", 26, True, 0), ("typtypmod", 23, True, 0),
                               ("typnotnull", 16, True, 0), ("typdefault", 25, False, 950),
                               ("typname", 19, True, 950)}, attrs)
        sigs = conn.execute("""
            SELECT oid,proname,prokind,proargtypes::text,prorettype
            FROM pg_proc WHERE oid IN (2335,1387,2508) AND pronamespace=11
            """).fetchall()
        require(set(sigs) == {(2335, "array_agg", "a", "2776", 2277),
                              (1387, "pg_get_constraintdef", "f", "26", 25),
                              (2508, "pg_get_constraintdef", "f", "26 16", 25)}, sigs)
        require(conn.execute(COLLATION).fetchone() == (True,), "array_agg collation")
        observations = [describe(conn, sql) for sql in forms]
        require(fingerprint(observations) == NATIVE, "native descriptors changed")
        return observations


def compare(answer, obs, wrapper):
    state, fields = obs
    require(answer["profile"] == "sqlean-pg16-domain-metadata-v0.1" and answer["assurance"] == "declarative"
            and answer["priorDiagnostic"]["code"] == "system_catalog_snapshot"
            and "without client substitution" in " ".join(answer["externalConditions"])
            and answer["domainMetadata"]["fields"] == [dict(name=name, typeOid=t) for name, t in fields], answer)
    if state == "00000":
        types = {16: ("bool", True, None), 25: ("text", True, "default")} if wrapper else TYPES
        columns = [dict(name=name, type=types[t][0], nullable=types[t][1]) for name, t in fields]
        require(answer["status"] == "valid" and answer["typePrecision"] == "exact" and answer["catalogUnchanged"]
                and answer["evidence"] == "declarative-derivation" and "diagnostic" not in answer
                and answer["outputColumns"] == columns
                and answer["outputCollations"] == [types[t][2] for _, t in fields], (obs, answer))
    else:
        require(answer["status"] == "invalid" and answer["diagnostic"]["code"] == "postgresql." + state
                and answer["evidence"] == "none" and not any(k.startswith("output") for k in answer), (obs, answer))


def prior(row):
    old = dict(assurance="declarative", status="unsupported", evidence="none",
               profile="sqlean-pg16-system-catalog-v0.1", diagnostic=row["static"]["priorDiagnostic"],
               externalConditions=["A fresh PostgreSQL 16.15 database with the default search path, an empty "
                                   "public schema, stock catalogs, and no session objects or loaded extensions "
                                   "beyond plpgsql."])
    return dict(row, static=old)


def run(opts, path):
    binary = opts.binary.resolve()
    before = digest(binary)
    orig, texts = examples()
    rendered = typed(binary, path, texts, None)
    require(fingerprint(rendered[0]["ast"]) == orig["astSha256"] and rendered[0]["canonical"] == orig["canonical"],
            "changed driver syntax")
    pairs = [(s, it["canonical"]) for s, it in zip(texts, rendered, strict=True)]
    require(fingerprint(pairs) == PAIRS, "unreviewed source or rendering")
    forms = [q for pair in pairs for q in pair]
    observed = native(opts.local_bin, forms)
    states, kept, previous, records = Counter(), [], [], []
    for schema in (None, dict(tables=[]), dict(tables=[], rawModeVariables=["v"])):
        rows = typed(binary, path, forms, schema)
        restored = []
        for i, (src, canonical) in enumerate(pairs):
            a, b = rows[2*i:2*i+2]
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == canonical,
                    ("typed spelling drift", i))
            if schema or i not in CHANGED:
                kept.extend([a, b])
                restored.extend([a, b])
                continue
            obs = observed[2*i]
            require(obs == observed[2*i+1] and a["static"] == b["static"], ("static spelling drift", i))
            compare(a["static"], obs, i >= 46)
            for sql, item in ((src, a), (canonical, b)):
                direct(binary, None, sql, item["static"])
                restored.append(prior(item))
            states[obs[0]] += 1
            records.append(dict(source=src, canonical=canonical, statementSha256=sha(src),
                                astSha256=fingerprint(a["ast"]), sqlstate=obs[0], fields=obs[1],
                                original=i == 0, collations=a["static"].get("outputCollations")))
        previous.append(restored)
    require(fingerprint(kept) == RETAINED and fingerprint(previous) == PRIOR,
            ("previous reports changed", fingerprint(kept), fingerprint(previous)))
    require(len(records) == len(CHANGED) and digest(binary) == before, "scope or executable changed")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), priorBinarySha256=PREVIOUS_BINARY,
                postgresSha256=digest(opts.local_bin / "postgres"), serverVersion=160015, inputSha256=INDEX,
                pairsSha256=PAIRS, nativeSha256=NATIVE, previousSha256=PRIOR, retainedSha256=RETAINED,
                pairs=len(pairs), newlyDecided=len(records), retainedReports=len(kept),
                assuranceChecks=4*len(records), states=states, records=records)


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.parent.mkdir(exist_ok=True, parents=True)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["newlyDecided"], "domain metadata decisions,", report["assuranceChecks"],
          "direct checks,", report["retainedReports"], "unchanged controls")
