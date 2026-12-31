#!/usr/bin/env python3
"""Check parameterized SQL body contracts and preserve prior invocation reports.

The controls use PostgreSQL 16.15 Parse and Describe with concrete parameter
OIDs. They never bind or execute a body or install a declaration. The ordinary
family replay checks actual calls separately. SHA-256 binds both spellings,
the exact earlier CLI replies and the new conditional evidence.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import check_initial_control_bodies_cli as control
from check_sql_polymorphic_projection_cli import check_body, family_body
from check_assurance_cli import EXE, ROOT
from check_domain_production_pairs_cli import typed as typed_script
from check_invocation_supplements_cli import ORIGINAL, SOURCES, source
from check_polymorphic_source_calls import COMMIT, population
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import (
    UNNEST2_COMMA, UNNEST2_CROSS, UNNEST2_SOURCE, assurance, definition,
)
from sql_family_context import invocation

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/sql-source-bodies.json"
# These pins include the complete MAX partitions for the two packed bodies
# and their controls. The upstream and native records embed printed SQL.
LEGACY = [
    "2f8f5c1d37a5708238c12bbc014cd36f77e4a627f759aa138fcf7746e17ac583",
    "243ffbe1ba03b99c081410d1d15daac740b73d7ae3586161219ba3ee34ea59f9",
    "a5d78caa3dc84f762ecddd44ce63b72a01addc28be4f0b834f8e427fcf6bd99b",
]
NATIVE = "225d4615f43470bef241e51906a1c5ab4614813f1d13e05f8e938dc6d0c98445"
COMMA_UPSTREAM = "99f141dd26d169e4d9e14842da3ab67f2054cddc5f4a9b91849cd2ef03153157"
COMMA_NATIVE = "d3768cbc7f9cd0944db30878c1cd3813b93ceadd4501d04ef1b4393ba7fa41ed"
EXPECTED = "9216b0d1a223501277101bd127700237471a65eaa9b6eda800f53e9df5a9c239"

# Five controls gained separate creation and first-use judgments. The two
# hashes below bind the full new replies for both spellings. Keep the older
# compact, rich and concrete invocation replies independently pinned.
SPECIALIZED = {10: "position", 11: "boolean", 13: "field", 14: "variadic", 16: "identity"}
DEFAULT_BODIES = "54019c1d352f0ae97514fbbcd98bf7fd94c7180d5070aefa69895254909780bd"
COMPACT_BODIES = "f4aa0b334dff0fa1bd41d9c91a337693f1ea838430edaec499fc68540b84230c"
COMPACT_PRIOR = "29a930213ba8e0e3c227a96578caede382258be4c4f46d8f621c78c28d30d809"
RICH_PRIOR = "d71e33f39ef4006742de32853a092d928e3a87d88ad69818c631228baa0230fe"
INVOCATION_PRIOR = "4c3d2e3cd7634869ccf45ee7483c073c9b1a055657fb63b4339fb1defbe8ad40"

# Both axes are resolved independently. Multiranges must be tied to the
# same underlying range and subtype. These are resolved slot OIDs, never
# the uncoerced argument types of a particular invocation.
RANGES = {23: (3904, 4451), 20: (3926, 4536), 1700: (3906, 4532)}
ARRAYS = {23: 1007, 20: 1016, 1700: 1231, 16: 1000, 114: 199}
FIXED = {"integer": 23, "integer[]": 1007, "boolean": 16, "text": 25}
CONTROLS = [
    "CREATE FUNCTION vary(a anyelement, b anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $2'",
    "CREATE FUNCTION vary(a anyelement, b anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT a'",
    "CREATE FUNCTION vary(anyarray) RETURNS anyarray LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION vary(anycompatiblerange) RETURNS anycompatiblerange LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION vary(anycompatible,anycompatible) RETURNS anycompatible LANGUAGE sql AS 'SELECT $1+$2'",
    "CREATE FUNCTION vary(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1+$1'",
    "CREATE FUNCTION vary(anyelement DEFAULT 'abc'::text) RETURNS text LANGUAGE sql AS 'SELECT $1::text'",
    "CREATE FUNCTION vary(anyarray) RETURNS SETOF record LANGUAGE sql AS 'SELECT j,$1[j] FROM generate_subscripts($1,1) x(j)'",
    "CREATE FUNCTION vary(VARIADIC anyarray) RETURNS anyelement LANGUAGE sql AS 'SELECT greatest($1[1],max($1[j])) FROM generate_subscripts($1,1,false) x(j)'",
    "CREATE FUNCTION vary(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT a FROM another_missing_table'",
    "CREATE FUNCTION vary(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $2'",
    "CREATE FUNCTION vary(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT false'",
    "CREATE FUNCTION vary(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1; SELECT true'",
    "CREATE FUNCTION vary(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT missing FROM pg_class'",
    "CREATE FUNCTION vary(VARIADIC anyarray) RETURNS anyelement LANGUAGE sql AS 'SELECT greatest($1[1],max($1[j])) FROM generate_subscripts($1,2,false) x(j)'",
    "CREATE FUNCTION vary(VARIADIC anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION vary(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1' SET search_path = hidden",
    "CREATE FUNCTION vary(integer) RETURNS integer LANGUAGE sql AS 'SELECT $1'",
]


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()


def typed(binary, sql, path=None):
    args = [binary, "--postgres-typed", *(["--schema", path] if path else [])]
    proc = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=60)
    require(proc.returncode == 0 and not proc.stderr, (sql, proc))
    item, = json.loads(proc.stdout)["statements"]
    return item


def check_scope(doc, sql, scope, tier):
    entry = scope in ("entry", "missing")
    require(("familyContext" in doc) == (scope in ("family", "entry")) and
            ("polymorphicEntry" in doc) == entry, ("changed SQL body coverage", sql, scope, doc))
    if scope:
        success, failure = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
        require(doc["status"] == (failure if scope == "missing" else success), (scope, sql, doc))


def body_pair(binary, sql, covered):
    left = typed(binary, sql)
    right = typed(binary, left["canonical"])
    require(left["ast"] == right["ast"] and left["canonical"] == right["canonical"], sql)
    evidence = []
    for item in (left, right):
        judgment = item["static"].get("bodyAssurance", {})
        check_scope(judgment, sql, covered, "contract")
        body = invocation(judgment)
        if covered:
            if judgment.get("polymorphicEntry", {}).get("installation") == "supplied-schema":
                require(item["static"]["status"] == "invalid" and
                        item["static"]["diagnostic"]["code"] == "postgresql.3F000", sql)
            else:
                require(item["static"]["status"] == "valid", sql)
            # Preserve the original public replies for the independent legacy hashes.
            item["static"]["bodyAssurance"] = body
        proof = body.pop("staticContract", None)
        if proof is not None:
            require(item["definitionBody"]["stage"] == "polymorphic-raw-body" and
                    body["status"] == "unsupported" and body["stage"] == "sql-body" and body["evidence"] == "none"
                    and body["diagnostic"]["code"] == "routine_polymorphic_invocation", (sql, body))
            require(proof["kind"] == "polymorphic" and proof["stage"] == "conditional-sql-body" and
                    proof["conditions"] and proof["obligations"] and proof["inputs"] and
                    proof["specialization"]["callerSupplied"] is False and
                    proof["specialization"]["resolver"] == "invocationRoutine" and
                    proof["specialization"]["provenance"] == "resolved-declaration-slots", (sql, proof))
        evidence.append(proof)
    require(evidence[0] == evidence[1], (sql, evidence))
    legacy = dict(q=sql, c=left["canonical"], source=left["static"], printed=right["static"])
    return legacy, evidence[0]


def inspect(binary, sql, empty, covered):
    record, proof = body_pair(binary, sql, covered)
    require(proof, ("no polymorphic obligation", sql))
    for side, text in (("source", sql), ("printed", record["c"])):
        result = record[side]
        claim = assurance(binary, text, "contract")
        checked = assurance(binary, text, "checked")
        for doc, tier in ((claim, "contract"), (checked, "checked")):
            check_scope(doc, text, covered, tier)
            if covered:
                require(doc["invocationAssurance"]["staticContract"] == proof,
                        ("direct stock body proof", text, doc))
        claim_entry = claim.get("polymorphicEntry")
        claim, checked = invocation(claim), invocation(checked)
        direct = dict(claim)
        creation = direct.pop("creationAssurance")
        require(result == dict(creation, bodyAssurance=direct), ("direct and script disagree", text))
        require(checked["status"] == claim["status"] and checked["diagnostic"] == claim["diagnostic"]
                and "staticContract" not in checked and "staticContract" not in claim, text)
        supplied = [typed(binary, text, empty)["static"], assurance(binary, text, "contract", empty),
                    assurance(binary, text, "checked", empty)]
        require(all("familyContext" not in doc for doc in supplied), ("inherited stock profile", text))
        # Preserve the exact previous caller replies in the independent
        # invocation field when the body accepts every admissible frame.
        family = result["bodyAssurance"].get("polymorphicFamily", {})
        if covered in ("entry", "missing"):
            expected = dict(claim_entry, installation="assumed")
            require(all(d["polymorphicEntry"] == expected for d in supplied), ("supplied entry", text))
            supplied = [invocation(d) for d in supplied]
        elif ops := family_body(family):
            supplied = [check_body(doc, tier, ops) for doc, tier in
                        zip(supplied, ("contract", "contract", "checked"), strict=True)]
        # The supplied table list also exposes the declaration-level proof.
        # Compare it before hashing the original response fields below.
        for report in supplied:
            require(report.pop("staticContract", None) == proof, ("supplied obligation", text, report))
        require(all(s["status"] == "unsupported" and
                    s["diagnostic"] == claim["diagnostic"] for s in supplied), (text, supplied))
        record[side] = [result, claim, checked, *supplied]
    return record, proof


def earlier_control(binary, sql, path, tag, result):
    """Check the seven concrete alternatives before recovering the old obligation."""
    body = result["bodyAssurance"]
    if tag == "final-boolean":
        # Only the final SELECT supplies the result. The separate stock
        # routine replay invokes this definition at all seven types.
        rule, error = tag, None
        analysis = dict(bindings=[
            dict(input=t, recordField=None, sqlstate="00000" if t in ("boolean", "text") else "42P13")
            for t in control.TYPES
        ])
    else:
        calls = [dict(sqlstate=error) for _, error in control.bindings(tag)]
        rule, analysis, error = control.expected(tag, calls)
    control.proof(result, "sql-creation", "sqlean-pg16-language-routines-v0.1")
    control.proof(body, "sql-body", "sqlean-pg16-routine-body-v0.1", error)
    require(body["controlBody"] == dict(rule=rule, analysis=analysis) and
            body["priorDiagnostic"]["code"] == "routine_polymorphic_invocation", (sql, body))
    control.tiers(binary, path, sql, result)
    pending = dict(assurance=body["assurance"], evidence="none", status="unsupported",
                   profile=body["profile"], diagnostic=body["priorDiagnostic"])
    if path is not None or tag == "identity":
        # A supplied table list and a configured function previously had a
        # single unresolved judgment, with no separate registration report.
        require(result["priorDiagnostic"] == pending["diagnostic"], (sql, result))
        return pending
    pending["stage"] = body["stage"]
    if tag == "variadic":
        family = body["polymorphicFamily"]
        require(all(family[key] == value for key, value in analysis.items()), (sql, family))
        pending["polymorphicFamily"] = family
    return dict(result, bodyAssurance=pending)


def control_boundaries(binary, empty, controls):
    forms = [(i, record, side, record[key]) for side, key in (("source", "q"), ("printed", "c"))
             for i, (record, _) in enumerate(controls)]
    texts = [sql for _, _, _, sql in forms]
    compact = [doc["static"] for doc in typed_script(binary, empty, texts, dict(tables=[]))]
    default_reports, compact_reports, explicit = [], [], []
    for j, (i, record, side, sql) in enumerate(forms):
        if i == 12:
            record[side] = earlier_control(binary, sql, None, "final-boolean", record[side])
            compact[j] = earlier_control(binary, sql, empty, "final-boolean", compact[j])
            continue
        if i not in SPECIALIZED:
            continue
        tag = SPECIALIZED[i]
        default_reports.append(record[side])
        compact_reports.append(compact[j])
        record[side] = earlier_control(binary, sql, None, tag, record[side])
        compact[j] = earlier_control(binary, sql, empty, tag, compact[j])
        explicit.extend((sql, dict(tables=[], **ctx)) for ctx, _ in control.bindings(tag))
    require(digest(default_reports) == DEFAULT_BODIES and digest(compact_reports) == COMPACT_BODIES,
            ("changed specialized replies", digest(default_reports), digest(compact_reports)))
    require(digest(compact) == COMPACT_PRIOR, ("changed compact caller", digest(compact)))
    supplied = empty.with_name("supplied.json")
    rich = dict(tables=[dict(name="u", columns=[dict(name="x", type="int")])])
    rich_rows = [doc["static"] for doc in typed_script(binary, supplied, texts, rich)]
    contexts = dict(statementContexts=[ctx for _, ctx in explicit])
    bound = [doc["static"] for doc in typed_script(binary, supplied, [sql for sql, _ in explicit], contexts)]
    require(digest(rich_rows) == RICH_PRIOR and digest(bound) == INVOCATION_PRIOR,
            ("changed supplied caller", digest(rich_rows), digest(bound)))


def capture(binary, tmp):
    baseline = json.loads(BASE.read_text())
    require(baseline["postgresCommit"] == COMMIT, "changed source commit")
    selected = population(baseline, "sql")
    reviewed = [(source(*location), "family" if name in ORIGINAL else "missing" if name == "missing" else "entry")
                for name, location in SOURCES.items() if name != "temporary"]
    require(len(reviewed) == 12 and len(selected) == 90, "changed polymorphic cohort")
    sqls = reviewed + [(definition(row), "family") for row in selected]
    empty = tmp / "empty.json"
    empty.write_text('{"tables":[]}')
    with ThreadPoolExecutor(max_workers=3) as pool:
        samples = list(pool.map(lambda case: inspect(binary, case[0], empty, case[1]), sqls))
        # Controls also vary the default, index name, scan order and missing relation.
        scopes = ["family"] * 6 + ["entry", "family", "entry", "missing"] + [None] * 8
        controls = list(pool.map(lambda case: body_pair(binary, *case), zip(CONTROLS, scopes, strict=True)))
    control_boundaries(binary, empty, controls)
    return validate(samples, controls)


def spelling_pins(samples):
    """Pair the complete CLI and Parse/Describe hashes for each unnest2 spelling."""
    record, _ = samples[12 + 3]
    require(hashlib.sha256(record["q"].encode()).hexdigest() == UNNEST2_SOURCE, "changed unnest2 source")
    rendered = hashlib.sha256(record["c"].encode()).hexdigest()
    if rendered == UNNEST2_CROSS:
        return LEGACY, NATIVE
    require(rendered == UNNEST2_COMMA, ("changed unnest2 spelling", rendered))
    return [LEGACY[0], COMMA_UPSTREAM, LEGACY[2]], COMMA_NATIVE


def validate(samples, controls):
    records = [r for r, _ in samples]
    digests = [digest(records[:12]), digest(records[12:]), digest([r for r, _ in controls])]
    require(digests == spelling_pins(samples)[0], ("changed prior API or fixture", digests))
    require(len(controls) == 18 and all((proof is not None) == (i < 10)
                                      for i, (_, proof) in enumerate(controls)), "control boundary changed")
    for i, (record, proof) in enumerate(samples):
        static = record["source"][0]
        require([x["position"] for x in proof["inputs"]] == list(range(1, len(proof["inputs"]) + 1)), proof)
        require(proof["callerRecord"] == ("caller-record-descriptor" in proof["obligations"]), proof)
        if i in (0, 11):
            require(static["status"] == "invalid" and static["diagnostic"]["code"] == "postgresql.3F000"
                    and proof["specialization"]["schema"] == "app", (record["q"], proof))
        else:
            proc = static["outputRoutine"]
            require(static["status"] == "valid" and proof["setReturning"] == proc["setResult"]
                    and len(proof["inputs"]) == len(proc["args"]) and
                    (proof["routineKind"] == "procedure") == (proc["kind"] == "p"), (proc, proof))
        if i >= 12:
            # The finite family remains independent. Require the symbolic
            # descriptors and operations to agree with both earlier reports.
            family = static["bodyAssurance"]["polymorphicFamily"]
            shape = family["outputShape"]
            require(proof["resultTypes"] == shape["resultTypes"], (record["q"], shape, proof))
            tokens = family["symbolicBody"]["tokens"]
            if proof["rule"] == "projection":
                require(proof["derivation"]["inputPositions"] == family["parametricProjection"]["parameterPositions"],
                        (record["q"], family, proof))
            elif proof["rule"] == "guarded":
                require(tokens == [proof["derivation"]["operation"]], (record["q"], tokens, proof))
            else:
                require(tokens == proof["derivation"]["operations"], (record["q"], tokens, proof))
    proofs = [proof for _, proof in samples + controls]
    require(digest(proofs) == EXPECTED, ("changed parametric derivations", digest(proofs)))
    return samples, dict(legacy_sha256=digests, obligations_sha256=digest(proofs),
                         controls=len(controls), reviewed=len(records[:12]), upstream=len(records[12:]),
                         rules=dict(Counter(p["rule"] for p in proofs[:len(samples)])))


def stock(conn):
    ranges = conn.execute("""
        SELECT rngsubtype, rngtypid, rngmultitypid FROM pg_catalog.pg_range
        WHERE rngsubtype IN (23,20,1700)
    """).fetchall()
    arrays = conn.execute("""
        SELECT oid, typarray FROM pg_catalog.pg_type
        WHERE oid IN (23,20,1700,16,114)
    """).fetchall()
    require({oid: (single, multi) for oid, single, multi in ranges} == RANGES and dict(arrays) == ARRAYS,
            (ranges, arrays))


def describe(conn, text, slots):
    from psycopg import pq
    parsed = conn.pgconn.prepare(b"", text.encode(), slots)
    if parsed.status == pq.ExecStatus.FATAL_ERROR:
        return parsed.error_field(pq.DiagnosticField.SQLSTATE).decode(), []
    require(parsed.status == pq.ExecStatus.COMMAND_OK, (text, slots))
    desc = conn.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK and
            [desc.param_type(i) for i in range(desc.nparams)] == slots, (text, slots))
    return "00000", [desc.ftype(i) for i in range(desc.nfields)]


def resolved(shape, simple, common):
    if shape in FIXED:
        return FIXED[shape]
    element = common if shape.startswith("anycompatible") else simple
    if shape.endswith("multirange"):
        return RANGES[element][1]
    if shape.endswith("range"):
        return RANGES[element][0]
    if shape.endswith("array"):
        return ARRAYS[element]
    require(shape in ("anyelement", "anycompatible"), shape)
    return element


def source_body(text, creation, proof):
    if "outputRoutine" not in creation:
        # The two missing-schema declarations use plain quoted SELECTs.
        term = re.search(r"\bAS\s+'(SELECT [^']*)'\s*;?\s*$", text, re.I)
        require(term, text)
        return term[1]
    sql = creation["outputRoutine"]["source"].strip()
    # SQL parameter names in these reviewed, source-free projections
    # denote the corresponding positional slot. No strings, FROM scopes
    # or dollar parameters occur in those expressions.
    if "$" not in sql and proof["rule"] not in ("missing-range", "discard"):
        require("'" not in sql and not re.search(r"\bFROM\b", sql, re.I), (text, sql))
        for arg in proof["inputs"]:
            name = arg["name"]
            require(name and re.fullmatch("[a-dxyz]", name), (text, name))
            sql = re.sub(rf'"{name}"|\b{name}\b', "$" + str(arg["position"]), sql)
    return sql


def native(conn, samples):
    require(conn.info.server_version == 160015, conn.info.server_version)
    stock(conn)
    records, totals = [], Counter()
    for record, proof in samples:
        cases = [(23, 23), (20, 1700), (1700, 20)]
        terms = proof["obligations"]
        if "integer-assignment" in terms:
            # An OUT assignment applies after evaluating the SELECT.
            cases = [(23, 23)]
        ordered = "homogeneous-max-and-order" in terms or "homogeneous-min-and-order" in terms
        if ordered:
            cases.extend([(16, 16), (114, 114)])
        bodies = [source_body(text, record[key][0], proof)
                  for text, key in ((record["q"], "source"), (record["c"], "printed"))]
        for simple, common in cases:
            slots = [resolved(x["type"], simple, common) for x in proof["inputs"]]
            native = [describe(conn, text, slots) for text in bodies]
            if proof["rule"] == "missing-range":
                expected = ("42P01", [])
            elif ordered and simple in (16, 114):
                expected = ("42883", [])
            elif proof["rule"] == "discard":
                # The SQL body returns int4, the procedure discards it.
                expected = ("00000", [23])
            else:
                expected = ("00000", [resolved(s, simple, common) for s in proof["resultTypes"]])
            require(native[0] == native[1] == expected, (bodies, slots, expected, native))
            records.append([bodies, slots, native[0]])
            totals[expected[0]] += 1
    require(digest(records) == spelling_pins(samples)[1], ("changed native bindings", digest(records)))
    return dict(native_sha256=digest(records), bindings=dict(totals), spellings=2 * len(records))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    before = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp:
        samples, report = capture(args.binary, Path(tmp))
    with connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as conn:
        report.update(native(conn, samples))
    require(hashlib.sha256(args.binary.read_bytes()).hexdigest() == before, "changed binary")
    print(json.dumps(dict(binary_sha256=before, **report), sort_keys=True))


if __name__ == "__main__":
    main()
