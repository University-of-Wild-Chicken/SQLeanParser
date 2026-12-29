#!/usr/bin/env python3
"""Check conditional SQL range bodies separately from CREATE and concrete invocation.

The native oracle validates each fixed signature with the original AS text.
No created routine is executed. The last negative control admits some
elements, so accepting just the first successful assignment would be unsound.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_catalog_sql_bodies_cli import cli
from check_information_sql_bodies_cli import (
    ELEMENTS, REGISTRATION, array_body, describe_sql, fixed_signature, registration,
)
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint, sha, sources
from check_postgresql_grammar_cli import require

SOURCE = "information_schema.sql"
PAIRS = "f2cd3e33cb8ae18d065d4f34df5921f1c521b45a04b6c487ba36846ac0948b4b"
FIXED = "1b538d441f557c00cbf9868535c43445f4a58ba2bcfed526fbabfcd34ab1e962"
NATIVE = "a3b94d31932f44c489a2ef08a2290b427cc279b448e26bef5a2995a26ecd2199"


def sample(expr, lower="1", stop="2", step="1", alias="position"):
    return ("CREATE FUNCTION public.walk_values(anyarray, OUT item anyelement, OUT ordinal int) "
            "RETURNS SETOF record LANGUAGE SQL AS 'SELECT " + expr +
            f" FROM pg_catalog.generate_series({lower},{stop},{step}) AS walk({alias})';")


CONTROLS = [
    sample("$1[position], position"),
    sample("$1[i], i OPERATOR(pg_catalog.+) 2", "pg_catalog.array_lower($1,1)",
           "pg_catalog.array_upper($1,1)", "2", "i"),
    sample("$1[ord], 9", "2", "2", "2", "ord"),
    sample("$1[bad], position"),
    sample("$1[position], $2"),
    sample("$1[position], position OPERATOR(pg_catalog.#@#) 1"),
    sample("$1[position], true"),
    sample("$1[position], position", step="false"),
    sample("position, position"),
]
EXPECTED = [["00000"] * 7 for _ in range(4)] + [
    [state] * 7 for state in ("42703", "42P02", "42883", "42P13", "42883")
] + [["00000", "00000", "00000", "42P13", "00000", "42P13", "42P13"]]


def pairs(binary, bins):
    source, = [x["sql"] for x in sources(bins) if x["line"] == 43 and x["source"] == SOURCE]
    texts = [[q, cli(binary, q)["canonical"]] for q in [source] + CONTROLS]
    concrete = [[fixed_signature(q, t) for q in pair] for pair in texts for _, _, t in ELEMENTS]
    require(fingerprint(texts) == PAIRS and fingerprint(concrete) == FIXED, "array SQL pairs changed")
    return texts, concrete


def observe(db, sql, valid):
    with db.transaction(force_rollback=True):
        db.execute(sql)
        row, = db.execute(REGISTRATION).fetchone()
        require(row["set"] and row["result"] == "2249" and row["modes"] == ["i", "o", "o"]
                and row["args"] == ["2277", "2283", "23"] and not row["inline"], row)
        text, = db.execute("SELECT prosrc FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone()
        if valid:
            row["descriptors"] = describe_sql(db, 43, row["inputs"])
        return row, sha(text)


def specialize(db, sql, arr, elem):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            row, = db.execute(REGISTRATION).fetchone()
            require(row["inputs"] == [str(arr)] and row["args"] == [str(arr), str(elem), "23"]
                    and row["result"] == "2249" and row["set"], row)
            return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def native(bins, texts, concrete):
    records = []
    with local_cluster(bins) as db:
        require(db.execute("""
            SELECT current_schemas(true)='{pg_catalog,public}'::name[] AND current_schema()='public'
                AND current_setting('check_function_bodies')='on'
                AND (SELECT lanvalidator::oid=2248 FROM pg_language WHERE lanname='sql')
                AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
        """).fetchone() == (True,), "SQL creation profile")
        for i, (pair, states) in enumerate(zip(texts, EXPECTED, strict=True)):
            (row, a), (again, b) = [observe(db, q, i < 4) for q in pair]
            require(row == again and row["stock"] == (i == 0), (i, row, again))
            calls = []
            for j, (arr, elem, name) in enumerate(ELEMENTS):
                result = [specialize(db, q, arr, elem) for q in concrete[i * len(ELEMENTS) + j]]
                require(result == [states[j], states[j]], (i, name, result))
                calls.append(dict(argument=name + "[]", oids=[arr, elem, 23], sqlstate=result[0]))
            records.append(dict(line=43 if i == 0 else None, control=i or None, row=row,
                                sqlSha256=sha(pair[0]), canonicalSha256=sha(pair[1]),
                                storedSha256=[a, b], specializations=calls))
        require(not db.execute(REGISTRATION).fetchall(), "public functions survived rollback")
    require(fingerprint(records) == NATIVE, ("unexpected native array results", fingerprint(records)))
    return records


def overrides(binary, path, pair):
    controls = [
        (dict(tables=[], routineInvocationTypes=[]), "routine_polymorphic_invocation"),
        (dict(tables=[], routineInvocationTypes=["integer"]), "routine_polymorphic_binding"),
        (dict(tables=[], languageRoutineState={}), "language_routine.catalog"),
        (dict(tables=[dict(schema="public", name="t", columns=[])]), "routine_polymorphic_invocation"),
        (dict(tables=[], routineInvocationTypes=["integer[]"]), None),
    ]
    for context, code in controls:
        path.write_text(json.dumps(context))
        for text in pair:
            for tier in ("typed", "contract", "checked"):
                doc = cli(binary, text, tier, path)
                view = doc["static"] if tier == "typed" else doc
                require(not {"arrayRangeBody", "familyContext", "creationAssurance"}.intersection(view), view)
                if code:
                    require(view["diagnostic"]["code"] == code, (context, view))
                else:
                    require(view["status"] == ("checked" if tier == "checked" else "valid")
                            and [x["type"] for x in view["routineOutputColumns"]] == ["int32", "int32"], view)


def replay(binary, path, texts, records):
    path.write_text('{"tables":[]}')
    for i, (pair, record) in enumerate(zip(texts, records, strict=True)):
        original = cli(binary, pair[0])["ast"]
        for text, digest in zip(pair, record["storedSha256"], strict=True):
            for schema in (None, path):
                item = cli(binary, text, schema=schema)
                require(item["ast"] == original and item["canonical"] == pair[1], (i, text))
                for tier in ("typed", "contract", "checked"):
                    doc = item["static"] if tier == "typed" else cli(binary, text, tier, schema)
                    if i < 4:
                        if schema is None:
                            registration(doc, record["row"], digest, tier)
                        else:
                            array_body(doc, record["row"]["names"][1:], tier, False)
                    else:
                        body = doc.get("bodyAssurance", doc)
                        require("arrayRangeBody" not in body
                                and body.get("staticContract", {}).get("rule") != "array-range", (i, body))
                        if i in (4, 5):
                            # An unknown column or an out-of-range parameter
                            # fails for every concrete array specialization.
                            state = EXPECTED[i][0]
                            require(all(c["sqlstate"] == state for c in record["specializations"])
                                    and body["status"] == ("rejected" if tier == "checked" else "invalid")
                                    and body["diagnostic"]["code"] == "postgresql." + state
                                    and body["priorDiagnostic"]["code"] == "routine_polymorphic_invocation"
                                    and body["controlBody"] == dict(rule="invocation-error",
                                        analysis=dict(elements=[name for _, _, name in ELEMENTS], sqlstate=state)),
                                    (i, body))
                        else:
                            require(body["status"] == "unsupported"
                                    and body["diagnostic"]["code"] == "routine_polymorphic_invocation", (i, body))
                        if schema is None:
                            creation = doc if tier == "typed" else doc["creationAssurance"]
                            require(creation["status"] == ("checked" if tier == "checked" else "valid")
                                    and sha(creation["outputRoutine"]["source"]) == digest, creation)
    overrides(binary, path, texts[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres", Path(__file__),
             Path(__file__).with_name("check_information_sql_bodies_cli.py")]
    hashes = [sha256(p.read_bytes()).hexdigest() for p in files]
    texts, concrete = pairs(args.binary, args.local_bin)
    records = native(args.local_bin, texts, concrete)
    with TemporaryDirectory() as tmp:
        replay(args.binary, Path(tmp) / "context.json", texts, records)
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in files], "changed inputs")
    report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], driverSha256=hashes[2],
                  informationDriverSha256=hashes[3], source=SOURCE, serverVersion=160015,
                  pairsSha256=PAIRS, fixedSha256=FIXED, nativeSha256=NATIVE,
                  inputs=1, controls=len(CONTROLS), records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PostgreSQL 16.15 verified 10 array declarations and 70 specialized signatures in both spellings.")


if __name__ == "__main__":
    main()
