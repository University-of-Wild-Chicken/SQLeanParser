#!/usr/bin/env python3
"""Compare all SQL-standard definitions in PostgreSQL 16.15 system_functions.sql.

Validate CREATE and inspect pg_proc inside a private, rolled-back transaction
per definition. Never call a newly defined function. Pin source and canonical
text before passing either spelling to PostgreSQL.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_postgresql_cli import ROOT, connection
from check_postgresql_grammar_cli import COMMIT, require, strict_json
from check_procedure_call_cli import native
from extract_extended_type_corpus import sql_code
from extract_statement_corpus import statement_spans

SOURCE = ROOT / "fixtures/postgresql_scalar_catalog/system_functions.sql"
SOURCE_SHA = "56b935b41d653a9dd7282b7d0871b37a4ecccd72bbfe03e79a89e05e0131347c"
ORIGINALS_SHA = "a4194ff355621826e9e31ed68da1d158601e40806a02fc7e09ef8c24e6a402b3"
CANONICAL_SHA = "de9aca0fe1fb8acc05445c51cf363f33dafc9aaddcd6e2c3742b620ab51b340a"
PROFILE = "sqlean-pg16-routine-body-v0.1"
OFFSET_LINES = {100, 253}
CATALOG_LINES = OFFSET_LINES | {259, 265, 285, 291, 303, 314, 322, 331, 372}
DEBUG_OUTPUTS = [
    ("alias", "text"), ("description", "text"), ("token", "text"),
    ("dictionaries", "regdictionary[]"), ("dictionary", "regdictionary"), ("lexemes", "text[]"),
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def snapshot(items):
    return digest(json.dumps(items, separators=(",", ":"), sort_keys=True).encode())


def definitions():
    raw = SOURCE.read_bytes()
    require(digest(raw) == SOURCE_SHA, "system_functions.sql drift")
    src = raw.decode()
    found = {}
    for start, end in statement_spans(src):
        sql = src[start:end]
        code = sql_code(sql)
        if re.search(r'(?i)\blanguage\s+sql\b', code):
            require(re.match(r'(?i)create\s+or\s+replace\s+function\b', code), sql)
            found[src.count("\n", 0, start) + 1] = sql
    require(len(found) == 46 and snapshot(list(found.values())) == ORIGINALS_SHA, "SQL definition spans drift")
    return found


# Use unrelated declaration and binding names to exercise the same OID rules.
ADJACENT = (
    "(varbit) RETURNS int LANGUAGE sql RETURN length($1)",
    "(bit) RETURNS int LANGUAGE sql RETURN octet_length($1)",
    "(path) RETURNS float8 LANGUAGE sql RETURN length($1)",
    "(lseg) RETURNS float8 LANGUAGE sql RETURN length($1)",
    "(pg_lsn,numeric) RETURNS pg_lsn LANGUAGE sql RETURN $1 - $2",
    "(inet,bigint) RETURNS inet LANGUAGE sql RETURN $2 + $1",
    "(inet,bigint) RETURNS inet LANGUAGE sql RETURN $1 - $2",
    "(pg_lsn,pg_lsn) RETURNS numeric LANGUAGE sql RETURN $1 - $2",
    "(inet,inet) RETURNS bigint LANGUAGE sql RETURN $1 - $2",
    "(numeric) RETURNS void LANGUAGE sql RETURN pg_sleep($1)",
    "(text,xml) RETURNS xml[] LANGUAGE sql RETURN pg_catalog.xpath($1,$2,'{}'::text[])",
    "(regclass,text) RETURNS bigint LANGUAGE sql RETURN pg_catalog.pg_relation_size($1,$2)",
    "(oid,name) RETURNS text LANGUAGE sql BEGIN ATOMIC "
    "SELECT d.description FROM pg_catalog.pg_shdescription AS d WHERE d.objoid=$1 AND "
    "d.classoid=(SELECT c.oid FROM pg_class c WHERE c.relname=$2 AND c.relnamespace='public'::regnamespace); END",
    "(regconfig,text,OUT k int,OUT word text) RETURNS SETOF record LANGUAGE sql BEGIN ATOMIC "
    "SELECT * FROM ts_parse((SELECT cfgparser FROM pg_ts_config WHERE oid=$1),$2) AS x; END",
    "(regconfig,text) RETURNS regdictionary[] LANGUAGE sql BEGIN ATOMIC "
    "SELECT ARRAY(SELECT z.mapdict::regdictionary FROM pg_ts_config_map AS z WHERE "
    "z.mapcfg=$1 AND z.maptokentype = word.tokid ORDER BY z.mapseqno) "
    "FROM ts_parse((SELECT cfgparser FROM pg_ts_config WHERE oid=$1),$2) AS word; END",
)

OFFSET_GUARDS = (
    ("(inet,numeric) RETURNS inet LANGUAGE sql RETURN $1+$2", "42883"),
    ("(pg_lsn,pg_lsn) RETURNS pg_lsn LANGUAGE sql RETURN $1+$2", "42883"),
    ("(numeric,pg_lsn) RETURNS pg_lsn LANGUAGE sql RETURN $1-$2", "42883"),
    ("(inet,bigint) RETURNS inet LANGUAGE sql RETURN $2-$1", "42883"),
)

# Each first failure must have its exact SQLSTATE under the initial
# catalog. Compact input retains the original pending diagnostic alongside
# the separate conditional decision.
GUARDS = (
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT nope FROM pg_description WHERE objoid=$1; END", "42703"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_description "
     "WHERE objoid=$1 AND classoid='missing_class'::regclass; END", "42P01"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_description WHERE objoid=$2; END", "42P02"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_description d, pg_shdescription s; END", "42702"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_description d "
     "WHERE pg_description.objoid=$1; END", "42P01"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_description "
     "WHERE objoid=$1 ORDER BY missing; END", "42703"),
    ("(regclass) RETURNS bigint LANGUAGE sql RETURN pg_relation_size($1,42)", "42883"),
    ("(text,xml) RETURNS bool LANGUAGE sql RETURN xpath_exists($1,$2,'bad'::text[])", "22P02"),
    ("(regconfig) RETURNS regdictionary[] LANGUAGE sql BEGIN ATOMIC "
     "SELECT ARRAY(SELECT m.mapdict,m.mapseqno FROM pg_ts_config_map AS m) FROM pg_ts_config; END", "42601"),
    ("(regconfig,text,OUT a text,OUT b int) RETURNS SETOF record LANGUAGE sql BEGIN ATOMIC "
     "SELECT * FROM ts_debug($1,$2); END", "42P13"),
    ("(regconfig,text) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT z.token FROM ts_parse("
     "(SELECT cfgparser FROM pg_ts_config WHERE oid=$1),$2) z WHERE "
     "z.tokid=(SELECT m.maptokentype FROM pg_ts_config_map m WHERE m.mapcfg=$1 AND m.mapseqno=z.nope); END", "42703"),
)


# Exercise the same order of catalog lookups under changed aliases and
# arguments. Each expected SQLSTATE is checked against the pinned server.
NEIGHBORS = (
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT x.no_such_attr FROM pg_catalog.pg_shdescription x; END", "42703"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT unknown_field FROM pg_description "
     "WHERE classoid='absent_class'::regclass; END", "42703"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_shdescription "
     "WHERE classoid='absent_class'::pg_catalog.regclass; END", "42P01"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_description d "
     "WHERE d.objoid=$3 ORDER BY unknown_attr; END", "42P02"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT objoid FROM pg_shdescription x, pg_description y; END", "42702"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT pg_shdescription.description "
     "FROM pg_shdescription AS visible_name; END", "42P01"),
    ("(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT d.description AS value "
     "FROM pg_description AS d ORDER BY no_col DESC; END", "42703"),
    ("(regclass,int) RETURNS bigint LANGUAGE sql RETURN pg_catalog.pg_relation_size($1,$2)", "42883"),
    ("(text,xml) RETURNS xml[] LANGUAGE sql RETURN pg_catalog.xpath($1,$2,'not_an_array'::text[])", "22P02"),
    ("(regconfig) RETURNS regdictionary[] LANGUAGE sql BEGIN ATOMIC "
     "SELECT ARRAY(SELECT x.mapseqno,x.maptokentype FROM pg_ts_config_map x) FROM pg_ts_config AS c; END", "42601"),
    ("(regconfig,text,OUT one text, OUT two text, OUT three text) RETURNS SETOF record LANGUAGE sql "
     "BEGIN ATOMIC SELECT * FROM pg_catalog.ts_debug($1,$2) t; END", "42P13"),
    ("(regconfig,text) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT tok.token FROM ts_parse("
     "(SELECT cfgparser FROM pg_ts_config WHERE oid=$1),$2) tok WHERE "
     "tok.tokid=(SELECT q.maptokentype FROM pg_ts_config_map q WHERE q.mapcfg=$1 AND q.mapseqno=tok.unknown_id); END", "42703"),
)

OTHER_OFFSETS = (
    ("(numeric,inet) RETURNS inet LANGUAGE sql RETURN $1+$2", "42883"),
    ("(pg_lsn,inet) RETURNS pg_lsn LANGUAGE sql RETURN $1-$2", "42883"),
    ("(inet,inet) RETURNS inet LANGUAGE sql RETURN $1+$2", "42883"),
    ("(bigint,pg_lsn) RETURNS pg_lsn LANGUAGE sql RETURN $1-$2", "42883"),
    ("(inet,numeric) RETURNS inet LANGUAGE sql RETURN $1-$2", "42883"),
)

# Native accepts these qualifications, referenced aliases, named input
# parameters, catalog names and explicit conversions. Keep them outside the
# negative judgment even if the declaration OIDs are recognized.
BOUNDARY = (
    "(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description AS missing FROM pg_description "
    "WHERE objoid=$1 ORDER BY missing; END",
    "(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT relkind::text FROM pg_class WHERE oid=$1; END",
    "(oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_description "
    "WHERE objoid='pg_attribute'::regclass; END",
    "(who oid) RETURNS text LANGUAGE sql BEGIN ATOMIC SELECT description FROM pg_description WHERE objoid=who; END",
    "(regclass) RETURNS bigint LANGUAGE sql RETURN pg_relation_size($1,42::text)",
    "(text,xml) RETURNS bool LANGUAGE sql RETURN xpath_exists($1,$2,'{a,b}'::text[])",
)


def control(body):
    return "CREATE FUNCTION catalog_sql_probe" + body + ";"


# Compare public registrations against the original pg_catalog OIDs and
# parameter order. No generated routine is used in a SELECT.
OBSERVE = """
SELECT json_build_array(p.proname, p.proargtypes::text, p.prorettype, p.proretset,
    p.proallargtypes, p.proargmodes, p.proargnames, p.prosqlbody IS NOT NULL, p.provolatile,
    p.proisstrict, p.proparallel, p.procost,
    (SELECT count(*) FROM pg_catalog.pg_proc c WHERE c.pronamespace='pg_catalog'::regnamespace
       AND c.proname=p.proname AND c.proargtypes=p.proargtypes AND c.prorettype=p.prorettype
       AND c.proretset=p.proretset AND c.proallargtypes IS NOT DISTINCT FROM p.proallargtypes
       AND c.proargmodes IS NOT DISTINCT FROM p.proargmodes
       AND c.proargnames IS NOT DISTINCT FROM p.proargnames))
FROM pg_catalog.pg_proc p
WHERE p.pronamespace='public'::regnamespace AND p.prolang=(SELECT oid FROM pg_catalog.pg_language WHERE lanname='sql');
"""


ADJACENT_SHA = "2d8e39711885cc04976e424c68dd6f778380cc0529e762cefd2b0841b6fe4a5c"
BOUNDARY_SHA = "b0f4939a3af16d4b046a83fd55f5af1ea29a3af310669cbef6bba5333e0e4524"
NEGATIVE_SHA = "e8bf9eee6329a8d01d17198f2e852be7749d5789d8a920357a55612edee5d366"
METADATA_SHA = "e9e038a0af95eaa157934b1f37f2b7b3938b7a30fcefea115b8c8606868ffa87"
MATRIX_SHA = "c4bb037edd3d0d833fde23afa5aef10f5caa74b137addbc825646480430f91da"

# Read plain projections so the catalogs used by the proof are themselves
# covered by the public query descriptor judgment. Normalize ordering and
# the few fixed pg_proc array literals before computing the inventory hash.
def catalog_metadata(psql):
    def read(sql):
        result = native(psql, "BEGIN READ ONLY;\n" + sql + ";\nROLLBACK;")
        return [line.split("|") for line in result.splitlines()]

    generic = {int(oid) for oid, in read("SELECT oid FROM pg_catalog.pg_type WHERE typtype='p'")}
    operators = [[symbol, int(a), int(b), int(result)] for symbol, a, b, result in read(
        "SELECT oprname,oprleft,oprright,oprresult FROM pg_catalog.pg_operator "
        "WHERE oprname IN ('+','-') AND oprkind='b' AND oprnamespace='pg_catalog'::regnamespace")]
    casts = [[int(a), int(b)] for a, b in read(
        "SELECT castsource,casttarget FROM pg_catalog.pg_cast WHERE castcontext='i'")
        if int(a) in OFFSET_TYPES]

    def fields(raw, cast=str):
        if not raw:
            return None
        require(raw.startswith("{") and raw.endswith("}") and '"' not in raw, raw)
        return list(map(cast, raw[1:-1].split(",")))

    procedures = [[name, args, int(result), multiple == "t", fields(ids, int), fields(modes), fields(labels)]
                  for name, args, result, multiple, ids, modes, labels in read(
        "SELECT proname,proargtypes,prorettype,proretset,proallargtypes,proargmodes,proargnames "
        "FROM pg_catalog.pg_proc WHERE proname IN "
        "('ts_parse','ts_token_type','ts_debug','pg_relation_size','xpath','xpath_exists') "
        "AND pronamespace='pg_catalog'::regnamespace")]
    names = dict(read("SELECT oid,relname FROM pg_catalog.pg_class WHERE relname IN "
                      "('pg_description','pg_shdescription','pg_ts_config','pg_ts_config_map','pg_class') "
                      "AND relnamespace='pg_catalog'::regnamespace"))
    positions = [(names[oid], int(pos), name, int(typ)) for oid, name, typ, pos in read(
        "SELECT attrelid,attname,atttypid,attnum FROM pg_catalog.pg_attribute WHERE attnum>0 AND NOT attisdropped")
        if oid in names and (names[oid] != "pg_class" or name in ("oid", "relname", "relnamespace", "relkind"))]
    return {
        "operators": sorted(row for row in operators if {869, 3220}.intersection(row[1:3])),
        "generic": sorted(row[:3] for row in operators if generic.intersection(row[1:3])),
        "casts": sorted(casts),
        "functions": sorted(procedures, key=lambda row: (row[0], tuple(map(int, row[1].split())))),
        "relations": [[rel, field, typ] for rel, _, field, typ in sorted(positions)],
    }


# All represented operand pairs with at least one INET or PG_LSN.
# Candidate and result OIDs come from pg_operator and pg_cast. The only
# generic overloads are for ranges or multiranges.
OFFSET_TYPES = {20: "bigint", 23: "integer", 869: "inet", 1700: "numeric", 3220: "pg_lsn"}


def offset_matrix(metadata):
    require(metadata["generic"] == [[op, t, t] for op in "+-" for t in (3831, 4537)], metadata["generic"])
    casts = metadata["casts"]
    require(all(source not in (869, 3220) for source, _ in casts), casts)
    for symbol in "+-":
        for lhs, left in OFFSET_TYPES.items():
            for rhs, right in OFFSET_TYPES.items():
                if not {869, 3220}.intersection((lhs, rhs)):
                    continue
                candidates = [result for op, a, b, result in metadata["operators"]
                              if op == symbol and (lhs == a or [lhs, a] in casts)
                              and (rhs == b or [rhs, b] in casts)]
                require(len(candidates) <= 1, (symbol, lhs, rhs, candidates))
                result = candidates[0] if candidates else lhs
                text = (f"CREATE FUNCTION offset_choice({left},{right}) RETURNS {OFFSET_TYPES[result]} "
                        f"LANGUAGE sql RETURN $1 {symbol} $2;")
                yield text, "00000" if candidates else "42883", result


def created(psql, sql):
    data = native(psql, "BEGIN; SET LOCAL check_function_bodies=on;\n" + sql + "\n" + OBSERVE + "\nROLLBACK;")
    record = strict_json(data)
    require(len(record) == 13 and record[7] is True, (sql, record))
    return record


def registered_pair(psql, source, rendered, result=None):
    entry = created(psql, source)
    require(created(psql, rendered) == entry and (result is None or int(entry[2]) == result),
            (source, rendered, entry, result))


def refusal(psql, source, rendered, sqlstate):
    for text in (source, rendered):
        native(psql, "BEGIN; SET LOCAL check_function_bodies=on;\n" + text + "\nROLLBACK;", sqlstate)


def validate_native(args, originals, rendered, adjacent, boundary, negatives):
    evidence = {}
    with connection(args) as psql:
        require(native(psql, "SHOW server_version_num") == "160015", "PostgreSQL 16.15 required")
        metadata = catalog_metadata(psql)
        require(snapshot(metadata) == METADATA_SHA, ("catalog overloads or fields changed", metadata))
        matrix = [(text, paired(args.binary.resolve(), text), code, oid) for text, code, oid in offset_matrix(metadata)]
        require(len(matrix) == 32 and snapshot(matrix) == MATRIX_SHA, "unreviewed offset definitions")
        for line, sql in originals.items():
            orig = created(psql, sql)
            require(orig[-1] == 1 and created(psql, rendered[line]) == orig, ("catalog mismatch", line, orig))
            evidence[line] = orig
        for a, b in adjacent + boundary:
            registered_pair(psql, a, b)
        for a, b, code in negatives:
            refusal(psql, a, b, code)
        for a, b, code, oid in matrix:
            if code == "00000":
                registered_pair(psql, a, b, oid)
            else:
                refusal(psql, a, b, code)
    return evidence, matrix


def cli(binary, sql, channel="typed", schema=None):
    flags = ["--postgres-typed"] if channel == "typed" else ["--assurance", channel]
    if schema is not None:
        flags.extend(["--schema", schema])
    proc = subprocess.run([binary, *flags], input=sql.encode(), capture_output=True, timeout=60)
    doc = strict_json(proc.stdout)
    if channel == "typed":
        require(proc.returncode == 0 and doc["status"] == "typed" and len(doc["statements"]) == 1, (sql, doc))
        item = doc["statements"][0]
        require(set(item["ast"]) == {"routine"} and item["canonical"], (sql, item))
        return item
    require(proc.returncode == EXIT_CODES[doc["status"]], (sql, doc))
    return doc


def valid(doc, tier, line=None, pg=None):
    status, evidence = ("checked", "checker-acceptance") if tier == "checked" else ("valid", "declarative-derivation")
    require((doc["status"], doc["profile"], doc["evidence"]) == (status, PROFILE, evidence), (line, tier, doc))
    require(doc["outputColumns"] == [] and "outputRoutineRegistry" not in doc, (line, doc))
    if pg is not None:
        require(doc["functionVolatility"] == {"s": "stable", "i": "immutable", "v": "volatile"}[pg[8]]
                and doc["strictOnNullInput"] is pg[9] and doc["parallelSafety"] == "safe" and pg[10] == "s"
                and doc["plannerCost"] == pg[11], (line, doc, pg))
        if line in CATALOG_LINES:
            require(doc["stage"] == "sql-body", (line, doc))
        if line in (331, 372):
            out = doc["routineOutputColumns"]
            require([(c["name"], c["type"]) for c in out] == DEBUG_OUTPUTS and all(c["nullable"] for c in out),
                    (line, out, pg))


def compact(doc, prior, code="00000", pg=None):
    facts = doc["initialSql"]
    require(facts["priorDiagnostic"]["code"] == prior and facts["analysis"] == "catalog"
            and facts["validator"] == 2248 and doc["externalConditions"], doc)
    if code == "00000":
        valid(doc, "typed")
        row = doc["outputRoutine"]
        require(row["schema"] == "public" and row["language"] == 14 and row["source"] == ""
                and row["args"] == facts["inputs"] and row["result"] == facts["result"]
                and doc["stage"] == "sql-creation" and doc["catalogUnchanged"] is False, doc)
        if pg is not None:
            require((row["name"], row["args"], row["result"], row["setResult"]) ==
                    (pg[0], list(map(int, pg[1].split())), int(pg[2]), pg[3]), (doc, pg))
    else:
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code
                and doc["stage"] == "sql-body" and "outputRoutine" not in doc, doc)


def paired(binary, source):
    entry = cli(binary, source)
    rendered = entry["canonical"]
    other = cli(binary, rendered)
    require(entry["ast"] == other["ast"] and other["canonical"] == rendered, (source, rendered))
    return rendered


def controls(binary):
    def approved(rows, sha):
        result = [(control(body), paired(binary, control(body))) for body in rows]
        require(snapshot(result) == sha, "unreviewed positive catalog bodies")
        return result

    adjacent = approved(ADJACENT, ADJACENT_SHA)
    boundary = approved(BOUNDARY, BOUNDARY_SHA)
    bad = GUARDS + NEIGHBORS + OFFSET_GUARDS + OTHER_OFFSETS
    negatives = [(control(body), paired(binary, control(body)), code) for body, code in bad]
    require(snapshot(negatives) == NEGATIVE_SHA, "unreviewed negative catalog bodies")
    return adjacent, boundary, negatives


def compare_control(binary, pair, empty, code="00000", rule=None, prior=None):
    for text in pair:
        if prior:
            compact(cli(binary, text, schema=empty)["static"], prior, code)
        for tier in ("typed", "contract", "checked"):
            result = cli(binary, text, tier)
            if tier == "typed":
                result = result["static"]
            if code == "00000":
                valid(result, tier)
                require("catalogSQLFailure" not in result, result)
                continue
            require(result["status"] == ("rejected" if tier == "checked" else "invalid") and
                    result["profile"] == PROFILE and result["stage"] == "sql-body" and
                    result["diagnostic"]["code"] == "postgresql." + code and
                    result["catalogSQLFailure"] == rule and result["externalConditions"] and
                    "outputRoutine" not in result and "outputRoutineRegistry" not in result, (text, result))


def check_controls(binary, adjacent, boundary, negatives, matrix, empty):
    for pair in adjacent:
        compare_control(binary, pair, empty)
    for pair in boundary:
        compare_control(binary, pair, empty, prior="routine_signature")
    original = ["unbound-column", "regclass-input", "input-position", "ambiguous-column", "hidden-range",
                "unbound-column", "relation-size-overload", "array-input", "array-width", "result-width",
                "unbound-column"]
    rules = original + ["unbound-column"] + original + ["offset-overload"] * (len(OFFSET_GUARDS) + len(OTHER_OFFSETS))
    for (a, b, state), rule in zip(negatives, rules, strict=True):
        prior = "operator_signature" if rule == "offset-overload" else "routine_signature"
        compare_control(binary, (a, b), empty, state, rule, prior)
    for a, b, code, _ in matrix:
        compare_control(binary, (a, b), empty, code, "offset-overload", "operator_signature")
    require(Counter(item[2] for item in matrix) == {"42883": 15, "00000": 17}, matrix)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    binary = args.binary.resolve()
    postgres = args.local_bin / "postgres"
    hashes = {"parser": digest(binary.read_bytes()), "postgres": digest(postgres.read_bytes()),
              "checker": digest(Path(__file__).read_bytes()), "source": SOURCE_SHA,
              "inputs": ORIGINALS_SHA, "canonical": CANONICAL_SHA}
    originals = definitions()
    typed = {n: cli(binary, sql) for n, sql in originals.items()}
    rendered = {n: entry["canonical"] for n, entry in typed.items()}
    require(snapshot(list(rendered.values())) == CANONICAL_SHA, "new rendering needs review before CREATE")
    adjacent, boundary, negatives = controls(binary)
    pg, matrix = validate_native(args, originals, rendered, adjacent, boundary, negatives)
    hashes.update({"metadata": METADATA_SHA, "offsetMatrix": MATRIX_SHA, "rejections": NEGATIVE_SHA,
                   "acceptedControls": ADJACENT_SHA, "acceptedNeighbors": BOUNDARY_SHA})
    hashes["nativeRegistrations"] = snapshot(pg)
    hashes["adjacentAndGuards"] = snapshot([ADJACENT, GUARDS, OFFSET_GUARDS])
    hashes["typedOriginals"] = snapshot(typed)
    outcomes = Counter()
    with TemporaryDirectory() as temp:
        empty = Path(temp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for n, sql in originals.items():
            for text, item in ((sql, typed[n]), (rendered[n], cli(binary, rendered[n]))):
                require(item["canonical"] == rendered[n] and item["ast"] == typed[n]["ast"], (n, item))
                valid(item["static"], "typed", n, pg[n])
                for tier in ("contract", "checked"):
                    valid(cli(binary, text, tier), tier, n, pg[n])
                outcomes["acceptedSpellings"] += 1
                if n in CATALOG_LINES:
                    code = "operator_signature" if n in OFFSET_LINES else "routine_signature"
                    compact(cli(binary, text, schema=empty)["static"], code, pg=pg[n])
                    outcomes["compactRegistrations"] += 1
        check_controls(binary, adjacent, boundary, negatives, matrix, empty)
    require(outcomes == {"acceptedSpellings": 92, "compactRegistrations": 22}, outcomes)
    require(hashes["parser"] == digest(binary.read_bytes()) and hashes["postgres"] == digest(postgres.read_bytes())
            and definitions() == originals, "input or binary changed during replay")
    print(json.dumps({"postgresqlVersion": 160015, "postgresqlCommit": COMMIT, "sha256": hashes,
                      "sqlDefinitions": len(originals), **outcomes, "adjacent": len(ADJACENT),
                      "rejectedInvalidGuards": len(GUARDS + OFFSET_GUARDS), "unsupportedInvalidGuards": 0,
                      "rejectedNeighbors": len(NEIGHBORS + OTHER_OFFSETS), "acceptedNeighbors": len(boundary),
                      "offsetMatrix": {"accepted": 17, "rejected": 15}, "functionInvocations": 0}, sort_keys=True))


if __name__ == "__main__":
    main()
