#!/usr/bin/env python3
"""Check missing PL/pgSQL signature types and separate conditional transfer facts."""
import argparse
from pathlib import Path
import json
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance
from plpgsql_signature_context import signature_caller


PAIRS = "f9f817d896fb9e8eb7ea18bfb5bc8aebd632197a9a6f81b75e3c226bc7453be8"
ARRAY = "CREATE FUNCTION f() RETURNS void[] LANGUAGE plpgsql AS $$BEGIN RETURN NULL; END$$"
COMPARE = """CREATE FUNCTION myinteq(myint, myint) RETURNS bool AS $$
begin
  if $1 is null and $2 is null then
    return true;
  else
    return $1::int = $2::int;
  end if;
end;
$$ LANGUAGE plpgsql IMMUTABLE"""


def controls():
    source = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/expressions.sql"
    lines = source.read_text().splitlines()
    a, b, c = ("\n".join(lines[n-1:n+8]) for n in (155, 228, 265))
    # The function name, missing type, both-null result and single-null
    # replacement are independent expectations for each declaration.
    cases = [
        (ARRAY, "f", "void", None, None),
        (COMPARE, "myinteq", "myint", True, None),
        (a, "myinteq", "myint", True, None),
        (b, "myinteq", "myint", False, None),
        (c, "myinteq", "myint", False, 0),
        (ARRAY.replace("FUNCTION f", "FUNCTION public.other"), "other", "void", None, None),
        (COMPARE.replace("myint, myint", "label_t, label_t").replace("myinteq", "public.label_eq"),
         "label_eq", "label_t", True, None),
        (c.replace("myinteq", "probe").replace("myint", "intlike").replace(",0)", ",7)").replace(", 0)", ", 7)"),
         "probe", "intlike", False, 7),
    ]
    excluded = [
        ARRAY.replace("void[]", "int[]"), ARRAY.replace("RETURN NULL", "RETURN 2"),
        COMPARE.replace("myint, myint", "int, int"), COMPARE.replace("myint, myint", "myint, other"),
        COMPARE.replace("IMMUTABLE", "STRICT"), COMPARE.replace("$1::int = $2::int", "$1::int = $1::int"),
        c.replace(",0)", ",2)"),
    ]
    return cases, excluded


def native(conn, text, name, missing, both, fallback):
    import psycopg
    from psycopg import sql

    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='1500ms'")
        try:
            with conn.transaction():
                conn.execute(text)
        except psycopg.Error as exc:
            require(exc.sqlstate == "42704" and missing in exc.diag.message_primary, (name, exc.sqlstate))
        else:
            raise AssertionError(("expected a missing type at registration", name))

        # A distinct declaration with a concrete integer payload is the
        # witness. Never install a cast, shell type or extension.
        literal = r'(?<!\w)"?' + re.escape(missing) + r'"?(?!\w)'
        replacement, count = re.subn(literal, "integer", text)
        require(count == (1 if both is None else 2), (text, replacement))
        conn.execute(replacement)
        call = sql.SQL("SELECT public.{}").format(sql.Identifier(name))
        if both is None:
            require(conn.execute(call + sql.SQL("()")).fetchall() == [(None,)], name)
        else:
            statement = call + sql.SQL("""(x,y) FROM (VALUES
              (1,NULL::integer,NULL::integer),(2,2,2),(3,1,2),(4,NULL,0),(5,7,NULL),
              (6,(-2147483647-1),2147483647)) v(i,x,y) ORDER BY i""")
            rows = conn.execute(statement).fetchall()
            expected = [(both,), (True,), (False,), (None if fallback is None else fallback == 0,),
                        (None if fallback is None else fallback == 7,), (False,)]
            require(rows == expected, (name, rows, expected))
        return {"registration": "42704", "concreteInput": "integer[]" if both is None else "integer"}


def replay(bins, pairs, cases):
    require(digest(encoded(pairs)) == PAIRS, "unreviewed registration commands")
    receipts = []
    with local_cluster(bins) as conn:
        require(conn.execute("""
            SELECT current_schemas(true)='{pg_catalog,public}'::name[]
              AND current_setting('check_function_bodies')='on'
              AND NOT EXISTS(TABLE pg_event_trigger)
              AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
              AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
              AND (SELECT typarray=0 FROM pg_type WHERE oid=2278 AND typname='void')
            """).fetchone() == (True,), "unexpected initial signature catalog")
        for pair, (_, *expected) in zip(pairs, cases, strict=True):
            a, b = (native(conn, text, *expected) for text in pair)
            require(a == b, pair)
            receipts.append(a)
        require(conn.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone()
                == (0,), "a declaration escaped rollback")
    return receipts


def check_registration(initial, direct, checked, supplied, expected):
    _, name, missing, both, fallback = expected
    require(initial["stage"] == "plpgsql-creation" and initial["status"] == "invalid" and
            initial["diagnostic"]["code"] == "postgresql.42704" and "outputRoutine" not in initial, name)
    installed = initial["bodyAssurance"]
    require(direct["creationAssurance"] == {k: v for k, v in initial.items() if k != "bodyAssurance"}
            and {k: v for k, v in direct.items() if k != "creationAssurance"} == installed
            and installed["signatureEntry"] == checked["signatureEntry"]
            and installed["externalConditions"] == checked["externalConditions"], name)
    body = signature_caller(installed)
    checked = signature_caller(checked)
    require(body["stage"] == "plpgsql-body" and body["status"] == "unsupported" and
            body["diagnostic"]["code"] == "routine_signature" and body["evidence"] == "none", name)
    require(checked["status"] == "unsupported" and checked["diagnostic"] == body["diagnostic"] and
            checked["creationAssurance"]["status"] == "rejected" and
            checked["creationAssurance"]["diagnostic"]["code"] == "postgresql.42704" and
            checked["staticContract"] == body["staticContract"], name)
    from plpgsql_body_context import symbolic_body
    explicit = symbolic_body(supplied["bodyAssurance"])
    if both is None:
        require(supplied["status"] == "invalid" and supplied["diagnostic"]["code"] == "postgresql.42704"
                and explicit["status"] == "valid" and explicit["priorDiagnostic"] == body["diagnostic"]
                and explicit["standaloneEntry"] == dict(installed["signatureEntry"], stage="separate-installation")
                and "staticContract" not in explicit, ("separate domain installation", name, explicit))
    else:
        require(explicit["status"] == "unsupported" and explicit["diagnostic"] == body["diagnostic"] and
                explicit["evidence"] == "none", ("implicit catalog used with supplied state", name))
        pending = explicit["staticContract"]
        require(pending["kind"] == "scalar-input" and pending["type"] == missing
                and pending["stage"] == "function-invocation" and pending["invocation"] == "unresolved"
                and pending["rule"] == "integer-equality" and pending["bothNull"] is both
                and pending["fallback"] == fallback and pending["conditions"] and pending["obligations"]
                and "registration" not in pending and "missingType" not in pending,
                ("incorrect conditional equality", name, pending))
    contract = body["staticContract"]
    require(contract["kind"] == contract["stage"] == "signature" and
            contract["registration"] == {"status": "invalid", "sqlstate": "42704"} and
            contract["evidence"] == "declarative-derivation" and contract["invocation"] == "unresolved" and
            all(contract[key] and all(isinstance(v, str) and v for v in contract[key])
                for key in ("conditions", "obligations")), contract)
    if both is None:
        typ = dict(position="result", name="void", array=True)
        result = dict(rule="return-null", reachesReturn=True, value=None)
    else:
        typ = dict(position="inputs", arguments=[1, 2], name=missing, array=False)
        result = dict(rule="integer-equality", comparisonTypeOid=23, resultTypeOid=16,
                      bothNull=both, singleNullReplacement=fallback)
    require(contract["missingType"] == typ and contract["conditionalResult"] == result, (typ, result, contract))
    return contract


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    cases, excluded = controls()
    pairs = [(q, typed(args.binary, q)[1]) for q, *_ in cases]
    receipts = replay(args.local_bin, pairs, cases)
    with TemporaryDirectory() as folder:
        explicit = Path(folder) / "empty.json"
        explicit.write_text('{"tables":[]}')
        for case, pair, receipt in zip(cases, pairs, receipts, strict=True):
            observations = []
            for form in pair:
                initial, canonical = typed(args.binary, form)
                require(canonical == pair[1], (form, canonical))
                observations.append(check_registration(
                    initial, assurance(args.binary, form, "contract"), assurance(args.binary, form, "checked"),
                    typed(args.binary, form, explicit)[0], case))
            require(observations[0] == observations[1], pair)
            receipt["staticContract"] = observations[0]
        for source in excluded:
            first, canonical = typed(args.binary, source)
            for item in (first, typed(args.binary, canonical)[0]):
                require("staticContract" not in item["bodyAssurance"] and "signatureEntry" not in item["bodyAssurance"],
                        ("unproved signature obligation", source))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed binary during signature checks")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "pairsSha256": PAIRS, "pairs": pairs, "observations": receipts}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(pairs)} paired signature rejections and conditional transfers, {len(excluded)} exclusions")


if __name__ == "__main__":
    main()
