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

from check_assurance_cli import EXE, ROOT
from check_invocation_supplements_cli import SOURCES, source
from check_polymorphic_source_calls import COMMIT, population
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, definition

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/sql-source-bodies.json"
LEGACY = [
    "1c5e5c4f7fa077c9d344568f508370111dfde2765b5bf63fc945a4fa19d11d70",
    "243ffbe1ba03b99c081410d1d15daac740b73d7ae3586161219ba3ee34ea59f9",
    "edb6f493aaf720f361beb1dfe48c1d0c65afc01f76ea142d7d8418f352683bb8",
]
NATIVE = "225d4615f43470bef241e51906a1c5ab4614813f1d13e05f8e938dc6d0c98445"
EXPECTED = "9216b0d1a223501277101bd127700237471a65eaa9b6eda800f53e9df5a9c239"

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


def body_pair(binary, sql):
    left = typed(binary, sql)
    right = typed(binary, left["canonical"])
    require(left["ast"] == right["ast"] and left["canonical"] == right["canonical"], sql)
    evidence = []
    for item in (left, right):
        body = item["static"].get("bodyAssurance", {})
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


def inspect(binary, sql, empty):
    record, proof = body_pair(binary, sql)
    require(proof, ("no polymorphic obligation", sql))
    for side, text in (("source", sql), ("printed", record["c"])):
        result = record[side]
        claim = assurance(binary, text, "contract")
        checked = assurance(binary, text, "checked")
        direct = dict(claim)
        creation = direct.pop("creationAssurance")
        require(result == dict(creation, bodyAssurance=direct), ("direct and script disagree", text))
        require(checked["status"] == claim["status"] and checked["diagnostic"] == claim["diagnostic"]
                and "staticContract" not in checked and "staticContract" not in claim, text)
        supplied = [typed(binary, text, empty)["static"], assurance(binary, text, "contract", empty),
                    assurance(binary, text, "checked", empty)]
        require(all(s["status"] == "unsupported" and "staticContract" not in s and
                    s["diagnostic"] == claim["diagnostic"] for s in supplied), (text, supplied))
        record[side] = [result, claim, checked, *supplied]
    return record, proof


def capture(binary, tmp):
    baseline = json.loads(BASE.read_text())
    require(baseline["postgresCommit"] == COMMIT, "changed source commit")
    selected = population(baseline, "sql")
    reviewed = [source(*location) for name, location in SOURCES.items() if name != "temporary"]
    require(len(reviewed) == 12 and len(selected) == 90, "changed polymorphic cohort")
    sqls = reviewed + [definition(row) for row in selected]
    empty = tmp / "empty.json"
    empty.write_text('{"tables":[]}')
    with ThreadPoolExecutor(max_workers=3) as pool:
        samples = list(pool.map(lambda sql: inspect(binary, sql, empty), sqls))
        controls = list(pool.map(lambda sql: body_pair(binary, sql), CONTROLS))
    return validate(samples, controls)


def validate(samples, controls):
    records = [r for r, _ in samples]
    digests = [digest(records[:12]), digest(records[12:]), digest([r for r, _ in controls])]
    require(digests == LEGACY, ("changed prior API or fixture", digests))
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
    require(digest(records) == NATIVE, ("changed native bindings", digest(records)))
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
