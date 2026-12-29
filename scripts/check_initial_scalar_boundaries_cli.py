#!/usr/bin/env python3
"""Check stock scalar analysis through Parse and Describe only.

Never bind or execute any of these statements. In particular an accepted
descriptor does not establish callability in an event-trigger context.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_scalar_calls_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-initial-scalar-boundaries-v0.1"
TYPE = {
    (16, -1): "bool", (23, -1): "int32", (2205, -1): "regclass", (3802, -1): "jsonb",
    (1186, 268435462): "interval second(6)", (1187, 470286342): "interval day to second(6)[]",
    (1186, 469762054): "interval hour to second(6)", (1187, 402653190): "interval minute to second(6)[]",
}
# Each pin is a Parse SQLSTATE or a tuple of fields (name, OID, typmod)
# and inferred parameter OIDs. For the extension setup script the SELECT
# is a standalone statement in a fresh catalog with no preceding CREATE.
PAIRS = "8ea1678b72ceb65a61c1a70643721164cc90f5b6aa7a556fa35725209fa29f54"
CASES = [
    ("SELECT ('[1,2]'::JSONB)[1]",
     'subscripts', ((('jsonb', 3802, -1),), ())),
    ('SELECT $1::regclass AS result',
     'registry', ((('result', 2205, -1),), (2205,))),
    ("SELECT '4294900000'::regclass AS result",
     'registry', ((('result', 2205, -1),), ())),
    ("SELECT '(0,0)'::point IN ('(0,0,1)'::box, point(0,0))",
     'geometry', '22P02'),
    ("SELECT ('[]'::jsonb)[1][1][1][1][1][1][1]",
     'subscripts', ((('jsonb', 3802, -1),), ())),
    ('SELECT (ARRAY[1])[1][1][1][1][1][1][bad()]',
     'subscripts', '42883'),
    ('SELECT (ARRAY[1])[TRUE][1][1][1][1][1][1]',
     'subscripts', '42804'),
    ("SELECT pg_catalog.pg_extension_config_dump('cfg','WHERE x > 0');",
     'call-input', '42P01'),
    ("SELECT '0'::money * '1e308xyz'",
     'contextual-float', '22P02'),
    ('SELECT pg_advisory_xact_lock($2)',
     'backend-parameters', '42P18'),
    ('SELECT pg_advisory_xact_lock($1), $1::boolean',
     'backend-parameters', '42846'),
    ('SELECT pg_notify($1::text,$2::text) WHERE $3::text',
     'backend-parameters', '42804'),
    ('SELECT \'a\' COLLATE "en-x-icu" = \'b\' COLLATE "sv-x-icu", \'c\' COLLATE absent',
     'collation-order', '42704'),
    ('SELECT \'a\' COLLATE "en-x-icu" = \'b\' COLLATE "sv-x-icu"',
     'collation-order', '42P21'),
    ('SELECT pg_event_trigger_table_rewrite_oid()::regclass,pg_event_trigger_table_rewrite_reason()',
     'rewrite-descriptor', ((('pg_event_trigger_table_rewrite_oid', 2205, -1), ('pg_event_trigger_table_rewrite_reason', 23, -1)), ())),
    ("with v(x) as (values(x'00'),(x'ff')) select * from (select missing::integer::no_type::float4 as f from v offset 0) q",
     'nested-cast', '42704'),
    ("SELECT to_regtype('box')::oid=603 AND to_regtype('public.box')::oid<>603\n                       AND to_regtype('box[]')::oid=1020 AND to_regtype('public.box[]')::oid<>1020",
     'registry', ((('?column?', 16, -1),), ())),
    ("SELECT INTERVAL '1' SECOND(7)",
     'interval', ((('interval', 1186, 268435462),), ())),
    ('SELECT NULL::INTERVAL DAY TO SECOND(7)[]',
     'interval', ((('interval', 1187, 470286342),), ())),
    ("SELECT INTERVAL '1' MONTH + TRUE",
     'interval', '42883'),
    ('SELECT 1 ORDER BY 1 USING OPERATOR(public.<^)',
     'sort-operator', '42883'),
    ("SELECT tg_hub_adjustslots('hub'::bpchar,3,1);",
     'call-input', '42883'),
    ("SELECT pg_typeof('off'::bool)::oid = 'alias_shadow.bool'::regtype",
     'registry', '3F000'),
    ("SELECT pg_typeof('1'::int4)::oid = 'alias_shadow.int4'::regtype",
     'registry', '3F000'),
    ("SELECT 'bad'::numeric(5,'2')",
     'written-type', '22P02'),
    ("SELECT 'bad'::time(10)",
     'written-type', '22007'),
    ('SELECT TREAT(1 AS custom(missing_name))',
     'written-type', '42883'),
    ('SELECT CAST(DEFAULT AS SETOF int)',
     'written-type', '42601'),
    ('SELECT FROM XMLTABLE(1.25 PASSING 1.25 COLUMNS c SETOF int ARRAY NULL)',
     'xml-document', '42804'),
    # Additional argument, identifier, projection and spelling variants.
    ("SELECT ('[true]'::jsonb)[0][2] AS a",
     'subscripts', ((('a', 3802, -1),), ())),
    ("SELECT '983456'::pg_catalog.regclass AS r",
     'registry', ((('r', 2205, -1),), ())),
    ("SELECT '(5,6)'::point IN ('(1,-2,3)'::box)",
     'geometry', '22P02'),
    ('SELECT (ARRAY[2,3])[1][1][1][1][1][1][no_integer()][FALSE] AS z',
     'subscripts', '42883'),
    ('SELECT (ARRAY[3])[1][1][FALSE][1][1][1][unavailable()]',
     'subscripts', '42804'),
    ("SELECT pg_extension_config_dump('not_configured','')",
     'call-input', '42P01'),
    ("SELECT '10'::money * '2e307X'",
     'contextual-float', '22P02'),
    ('SELECT pg_catalog.pg_advisory_xact_lock($3) AS l',
     'backend-parameters', '42P18'),
    ('SELECT pg_advisory_xact_lock($2) AS l, $2::boolean AS b',
     'backend-parameters', '42846'),
    ('SELECT pg_notify($1::text, $1::text) WHERE $1::text',
     'backend-parameters', '42804'),
    ('SELECT \'x\' COLLATE "sv-x-icu" = \'y\' COLLATE "en-x-icu", \'z\' COLLATE no_such_collation',
     'collation-order', '42704'),
    ('SELECT \'x\' COLLATE pg_catalog."sv-x-icu" = \'y\' COLLATE "en-x-icu" AS result',
     'collation-order', '42P21'),
    ('SELECT pg_catalog.pg_event_trigger_table_rewrite_reason() AS r, pg_catalog.pg_event_trigger_table_rewrite_oid()::regclass AS id',
     'rewrite-descriptor', ((('r', 23, -1), ('id', 2205, -1)), ())),
    ("WITH vals(a) AS (VALUES (X'FF')) SELECT * FROM (SELECT a::no_such_datatype::float4 FROM vals) z",
     'nested-cast', '42704'),
    ("SELECT to_regtype('public.flag')::oid <> 25 AS differs",
     'registry', ((('differs', 16, -1),), ())),
    ("SELECT INTERVAL '23' HOUR TO SECOND(9) AS span",
     'interval', ((('span', 1186, 469762054),), ())),
    ('SELECT NULL::INTERVAL MINUTE TO SECOND(8)[] AS spans',
     'interval', ((('spans', 1187, 402653190),), ())),
    ("SELECT INTERVAL '2' YEAR + FALSE",
     'interval', '42883'),
    ('SELECT 9 ORDER BY 1 USING OPERATOR(public.<)',
     'sort-operator', '42883'),
    ("SELECT no_cursor_function('id'::bpchar,5,6)",
     'call-input', '42883'),
    ("SELECT pg_typeof('true'::bool)::oid = 'not_installed.abc'::regtype",
     'registry', '3F000'),
    ("SELECT 'oops'::numeric(4,'3')",
     'written-type', '22P02'),
    ("SELECT 'junk'::time(9)",
     'written-type', '22007'),
    ('SELECT TREAT(12 AS not_registered(modifier))',
     'written-type', '42883'),
    ('SELECT CAST(DEFAULT AS SETOF integer) AS a',
     'written-type', '42601'),
    ('SELECT FROM XMLTABLE(2.5 PASSING 1.25 COLUMNS x SETOF int ARRAY NULL)',
     'xml-document', '42804'),
]


def describe(conn, sql):
    from psycopg import pq
    statement = conn.pgconn.prepare(b"", sql.encode())
    if statement.status == pq.ExecStatus.FATAL_ERROR:
        return statement.error_field(pq.DiagnosticField.SQLSTATE).decode()
    require(statement.status == pq.ExecStatus.COMMAND_OK, sql)
    fields = conn.pgconn.describe_prepared(b"")
    require(fields.status == pq.ExecStatus.COMMAND_OK, sql)
    return (tuple((fields.fname(i).decode(), fields.ftype(i), fields.fmod(i)) for i in range(fields.nfields)),
            tuple(fields.param_type(i) for i in range(fields.nparams)))


def compare(model, expected, rule, tier, sql):
    require(model["profile"] == PROFILE and model["scalarRule"] == rule and
            any("Extended Parse" in item for item in model["externalConditions"]), (sql, model))
    checked = tier == "checked"
    if isinstance(expected, str):
        require(model["status"] == ("rejected" if checked else "invalid") and
                model["diagnostic"]["code"] == "postgresql." + expected and
                model["evidence"] == "none" and "outputColumns" not in model, (sql, model))
        return
    columns, params = expected
    require(model["status"] == ("checked" if checked else "valid") and
            model["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"), (sql, model))
    out = model["outputColumns"]
    require([(c["name"], c["type"]) for c in out] ==
            [(name, TYPE[oid, mod]) for name, oid, mod in columns], (sql, out, columns))
    require(model["inferredParameterTypes"] == [TYPE[oid, -1] for oid in params], (sql, params, model))


def controls(binary, conn, empty):
    sources = [sql for sql, _, _ in CASES]
    require(len(set(sources)) == len(CASES) == 55, "incomplete scalar controls")
    original = list(typed(binary, sources))
    canonical = [row["canonical"] for row in original]
    pairs = list(zip(sources, canonical, strict=True))
    require(hashlib.sha256(json.dumps(pairs).encode()).hexdigest() == PAIRS, "changed scalar query spellings")
    replay = list(typed(binary, canonical))
    empty.write_text('{"tables":[]}')
    scoped = list(typed(binary, sources, empty))
    require(sum('standaloneCalls' in item['static'] for item in scoped) == 49, 'changed conditional scope')
    for (sql, rule, expected), left, right, alternate in zip(CASES, original, replay, scoped, strict=True):
        require(left["ast"] == right["ast"] and left["canonical"] == right["canonical"] and
                left["static"] == right["static"], ("unstable rendering", sql))
        require(alternate["static"]["profile"] != PROFILE, ("ignored supplied catalog", sql))
        conditional = alternate["static"]
        if "standaloneCalls" in conditional:
            proof = conditional["standaloneCalls"]
            require(proof["rule"] == rule and proof["profile"] == PROFILE and proof["priorDiagnostic"]
                    and conditional["externalConditions"] and all(
                        conditional.get(k) == left["static"].get(k) for k in
                        ("status", "outputColumns", "outputCollations", "inferredParameterTypes", "diagnostic")),
                    (sql, conditional, left["static"]))
        for text, item in [(sql, left), (left["canonical"], right)]:
            observed = describe(conn, text)
            require(observed == expected, (text, expected, observed))
            compare(item["static"], observed, rule, "typed", text)
            for tier in ("contract", "checked"):
                p = subprocess.run([binary, "--assurance", tier], input=text, text=True,
                                   capture_output=True, timeout=30)
                require(p.returncode == int(isinstance(expected, str)) and not p.stderr, (text, p.stdout, p.stderr))
                compare(json.loads(p.stdout), observed, rule, tier, text)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-scalars-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c default_transaction_read_only=on") as conn:
            require(conn.info.server_version == 160015, "requires PostgreSQL 16.15")
            controls(args.binary, conn, Path(tmp) / "empty.json")
    print(f"PASS {len(CASES)} scalar pairs, three assurance modes and 49 conditional proofs")


if __name__ == "__main__":
    main()
