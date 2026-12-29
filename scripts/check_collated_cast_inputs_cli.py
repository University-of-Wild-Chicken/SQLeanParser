#!/usr/bin/env python3
"""Check COLLATE on unknown cast inputs against PostgreSQL 16.15.

Use Parse/Describe only. An intermediate explicit text cast can postpone
input conversion until execution, so evaluating query values would answer a
different question. An unresolved collation can precede an input error.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

OK = "00000"


class Case(NamedTuple):
    group: str
    sql: str
    state: str
    target: str = "bool"
    pending: str = ""


def cases():
    for target, bad, state, good in (
        ("numeric", "bad", "22P02", "1.25"),
        ("date", "2001-02-29", "22008", "2000-02-29"),
        ("bytea", r"\x123", "22023", r"\x4142"),
        ("jsonb", "{", "22P02", "{}"),
    ):
        # IS NULL keeps these examples on the scalar expression path.
        for typ in (target, "pg_catalog." + target):
            yield Case("invalid", f"""SELECT ('{bad}' COLLATE "C")::{typ} IS NULL AS v""", state)
            yield Case("valid", f"""SELECT ('{good}' COLLATE "C")::{typ} IS NULL AS v""", OK)
        yield Case("chain", f"""SELECT ('{bad}' COLLATE "C" COLLATE pg_catalog."POSIX")::pg_catalog.{target} IS NULL AS v""", state)
        yield Case("typed", f"""SELECT ('{bad}'::text COLLATE "C")::pg_catalog.{target} IS NULL AS v""", OK)
    for collation in ('"C"', '"POSIX"', 'pg_catalog."C"', 'pg_catalog."POSIX"'):
        yield Case("function", f"""SELECT pg_catalog.to_char(('bad' COLLATE {collation})::pg_catalog.numeric,'9') AS v""", "22P02", "text")
    yield Case("function", r"""SELECT pg_catalog.encode(('\x123' COLLATE "C")::pg_catalog.bytea,'hex') AS v""", "22023", "text")
    yield Case("function", """SELECT pg_catalog.to_char(('1' COLLATE "C")::pg_catalog.numeric,'9') AS v""", OK, "text")
    yield Case("chain", """SELECT ('bad' COLLATE "C" COLLATE "C")::pg_catalog.numeric IS NULL AS v""", "22P02")
    yield Case("chain", """SELECT ('1' COLLATE "C" COLLATE "POSIX")::pg_catalog.numeric IS NULL AS v""", OK)
    yield Case("null", """SELECT (NULL COLLATE "C")::pg_catalog.numeric IS NULL AS v""", OK)
    yield Case("typed", """SELECT ('bad'::pg_catalog.text COLLATE "C")::pg_catalog.numeric IS NULL AS v""", OK)
    yield Case("typed", """SELECT ('bad'::varchar COLLATE "C")::pg_catalog.numeric IS NULL AS v""", OK)
    yield Case("typed", """SELECT ('bad' COLLATE "C")::pg_catalog.text::pg_catalog.numeric IS NULL AS v""", OK)
    yield Case("typed", """SELECT pg_catalog.to_char(('bad'::text COLLATE "C")::pg_catalog.numeric,'9') AS v""", OK, "text")
    for path in ('"default"', 'pg_catalog."default"'):
        yield Case("default", f"""SELECT ('bad' COLLATE {path})::pg_catalog.numeric IS NULL AS v""",
                   "22P02")
        yield Case("default", f"""SELECT ('1' COLLATE {path})::pg_catalog.numeric IS NULL AS v""", OK)
    yield Case("projection", """SELECT CAST('bad' COLLATE "C" AS numeric) AS v""", "22P02", "numeric")
    yield Case("projection", """SELECT CAST('42' COLLATE "C" AS numeric) AS v""", OK, "numeric")
    yield Case("projection", """SELECT CAST('abc' COLLATE "C" AS text) AS v""", OK, "text")
    # A direct projection used to stop at nominal type lookup. Check all
    # twelve unmodified qualified cast targets and their actual result OIDs.
    for target, good, bad, state in (
        ("numeric", "25.0", "bad", "22P02"),
        ("date", "2000-02-29", "2001-02-29", "22008"),
        ("time", "22:10", "25:10", "22008"),
        ("timestamp", "2000-02-29 12:00", "2001-02-29 12:00", "22008"),
        ("interval", "1 day", "bad", "22007"),
        ("bytea", r"\x4142", r"\x123", "22023"),
        ("json", "{}", "{", "22P02"),
        ("jsonb", "[]", "[", "22P02"),
        ("uuid", "12345678-1234-1234-1234-123456789abc", "x", "22P02"),
    ):
        yield Case("qualified", f"""SELECT ('{good}' COLLATE "C")::pg_catalog.{target} AS v""", OK, target)
        yield Case("qualified", f"""SELECT ('{bad}' COLLATE "C")::pg_catalog.{target} AS v""", state, target)
    for target in ("text", "name", "varchar"):
        yield Case("qualified", f"""SELECT ('abc' COLLATE "C")::pg_catalog.{target} AS v""", OK, target)
    yield Case("direct", "SELECT 'bad'::pg_catalog.numeric AS v", "22P02", "numeric")
    yield Case("direct", "SELECT 'bad'::pg_catalog.text::pg_catalog.numeric AS v", OK, "numeric")
    # An absent collation fails before input conversion. The supplied
    # empty table inventory does not close the collation namespace.
    for path in ('"absent_collation"', 'pg_catalog."absent_collation"',
                 '"absent_collation" COLLATE "C"', '"C" COLLATE "absent_collation"'):
        yield Case("missing", f"""SELECT ('bad' COLLATE {path})::pg_catalog.numeric IS NULL AS v""",
                   "42704", pending="literal_input")
    yield Case("missing", """SELECT ('1' COLLATE "absent_collation")::pg_catalog.numeric IS NULL AS v""",
               "42704", pending="collation_environment")
    for target in ("text", "numeric"):
        yield Case("descriptor", f"""SELECT v FROM json_to_record('{{}}') AS t(v pg_catalog.{target})""", OK, target)


SOURCES = "32d171eae5990d8c16381b3d25f8d06c5a5ab9c3a83c9e3244919871e27cf610"
SYNTAX = "1c440f8ec620a6101812f6f2142898f4aa402f550e6096508128ed170febdbd3"
NATIVE = "189779820fc5a9fcd5d8a02d818d6a9e81238b419b4ab42ceb0a410530f334c0"
TYPE_OIDS = {"bool": 16, "bytea": 17, "name": 19, "text": 25, "json": 114, "varchar": 1043,
             "date": 1082, "time": 1083, "timestamp": 1114, "interval": 1186, "numeric": 1700,
             "uuid": 2950, "jsonb": 3802}


def oracle(bins, items, rendered):
    observations = []
    with local_cluster(bins) as db:
        for case, alt in zip(items, rendered, strict=True):
            fields = [("v", TYPE_OIDS[case.target])] if case.state == OK else []
            answer = describe(db, case.sql)
            alternate = describe(db, alt)
            require(answer == alternate == (case.state, fields), (case, alt, answer, alternate))
            observations.append(answer)
    require(fingerprint(observations) == NATIVE, "PostgreSQL collation observations changed")
    return observations


def check_projection(case, doc, checked):
    column = dict(name="v", type=case.target, nullable=case.group in ("function", "typed", "descriptor")
                  and case.target != "bool")
    collation = None
    if case.target in ("text", "varchar", "name"):
        collation = "C" if case.group in ("projection", "qualified") else "default"
    require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
            and doc["typePrecision"] == "exact" and doc["catalogUnchanged"]
            and doc["outputColumns"] == [column] and doc["outputCollations"] == [collation], (case, doc))
    # The expanded checker projects a NUMERIC result descriptor as the real family.
    if case.target == "numeric" and checked["profile"] == "sqlean-expanded-v0":
        column = dict(column, type="real")
    require(checked["status"] == "checked" and checked["evidence"] == "checker-acceptance"
            and checked["typePrecision"] == "family" and checked["outputColumns"] == [column],
            (case, checked))


def verify(case, native, doc, checked):
    state, fields = native
    require(doc["assurance"] == "declarative" and checked["assurance"] == "executable", (case, doc, checked))
    if state == OK:
        require(fields == [("v", TYPE_OIDS[case.target])] and not case.pending, (case, native))
        check_projection(case, doc, checked)
        return
    require(doc["evidence"] == checked["evidence"] == "none"
            and "outputColumns" not in doc and "outputColumns" not in checked, (case, doc, checked))
    if case.pending and doc["status"] == "unsupported":
        # The stock server lacks this name. Neither a literal conversion
        # failure nor a successful binding follows from an open catalog.
        require(state == "42704" and doc["diagnostic"]["code"] == case.pending
                and checked["status"] == "rejected" and checked["diagnostic"]["code"] == "expanded.rejected",
                (case, native, doc, checked))
    else:
        require(doc["status"] == "invalid" and checked["status"] == "rejected"
                and doc["diagnostic"]["code"] == checked["diagnostic"]["code"] == "postgresql." + state,
                (case, native, doc, checked))


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    before = digest(binary)
    items = list(cases())
    sources = [c.sql for c in items]
    require(len(set(sources)) == len(sources) == 74 and fingerprint(items) == SOURCES,
            "collated cast population changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", {"tables": []})):
        rows = typed(binary, path, sources, schema)
        syntax = [(r["ast"], r["canonical"]) for r in rows]
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(syntax) == SYNTAX and len(set(rendered)) == len(items), "cast syntax changed")
        if mode == "fresh":
            observations = oracle(bins, items, rendered)
        alternate = typed(binary, path, rendered, schema)
        require([(r["ast"], r["canonical"]) for r in alternate] == syntax, "cast renderings changed")
        statuses, reasons, checked_statuses = Counter(), Counter(), Counter()
        reports = []
        for case, native, original, alt in zip(items, observations, rows, alternate, strict=True):
            pair = []
            for sql, row in ((case.sql, original), (original["canonical"], alt)):
                require(row["source"] == sql.removesuffix(";"), (case, row["source"]))
                supplied = path if schema else None
                doc = assurance(binary, sql, "contract", supplied)
                checked = assurance(binary, sql, "checked", supplied)
                require(doc == row["static"], (sql, doc, row["static"]))
                verify(case, native, doc, checked)
                pair.append((doc, checked))
            require(pair[0] == pair[1], ("cast assurance changed on rendering", case, pair))
            doc, checked = pair[0]
            statuses[doc["status"]] += 1
            checked_statuses[checked["status"]] += 1
            if doc["status"] == "unsupported":
                reasons[doc["diagnostic"]["code"]] += 1
            reports.append(pair)
        profiles[mode] = dict(statuses=statuses, checked=checked_statuses, pending=reasons,
                              reportsSha256=fingerprint(reports))
    require(before == digest(binary), "parser changed during collated cast replay")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(bins / "postgres"), cases=len(items), spellings=2 * len(items),
                groups=Counter(c.group for c in items), sqlstates=Counter(s for s, _ in observations),
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE, profiles=profiles)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as temp:
        report = run(opts, Path(temp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["cases"], "collated cast cases per profile,", report["spellings"], "native spellings,",
          report["profiles"]["fresh"]["statuses"])
