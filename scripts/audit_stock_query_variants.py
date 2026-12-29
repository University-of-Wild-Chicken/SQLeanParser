#!/usr/bin/env python3
"""Replay related queries with changed argument types, names, bounds and grouping keys.

Compare newly discharged obligations with PG16 Parse and Describe using a
private cluster. Retain decisions that were already settled in either input
environment. Unchanged unsupported reports stay separate from decisions.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_stock_query_analysis_cli import compare, MODES

PAIRS = "7f87ad3b2f82110efe391e15a2216a17f5697b6ee5200e6a804abc905bd6373b"
NATIVE = "f6e403ce40e4ab2953c6de45f99cfe9710df9f03b5b4e246e346f35f5d6d9e58"


def controls():
    for col in ["f1", "f2", "f3"]:
        for style in ["", "ALL "]:
            for row in ["1,2,3", "true,8,false", "0,2147483648,4"]:
                yield "field", f"SELECT {col}({style}ROW({row})) AS answer"
    for lower, k in [(-2147483648, 1), (-2147483647, 2), (-500, 4), (0, 2), (1, 4), (2147483645, 2)]:
        rhs = ",".join(str(-i) for i in range(k))
        for call in ("array_dims", "pg_catalog.array_dims"):
            yield "bounds", f"SELECT {call}('[{lower}:{lower+k-1}]={{{rhs}}}'::integer[]) AS result"
    for q in ("", "pg_catalog."):
        for n in ["nextval", "currval", "setval"]:
            for r in ["13452", "pg_class", "pg_catalog.pg_type", "public.missing", "pg_temp.missing"]:
                suffix = ", 9846" if n == "setval" else ""
                yield "sequence", f"SELECT {q}{n}('{r}'{suffix}) AS label"
        for v in ["intdict_xyz", "plain_dict", "english_stem", "123456", "public.simple"]:
            for a in ["NULL", "'two'"]:
                yield "dictionary", f"SELECT {q}ts_lexize('{v}',{a}) AS tokens"
        for v in ["to_regprocedure", "to_regnamespace", "to_regclass", "to_regtype"]:
            for term in ["'pg_type'", "'nonesuch()'", "NULL"]:
                yield "lookup", f"SELECT {q}{v}({term}) AS found"
    for ty, raws in [
        (
            "regclass",
            [
                "pg_type",
                "pg_catalog.pg_proc",
                "pg_temp.w",
                "public.w",
                "abc.def.ghi",
                '"f"',
                '"pg_type"',
                '"PG_TYPE"',
            ],
        ),
        (
            "regtype",
            [
                "pg_catalog.int8",
                "text",
                "int",
                "integer",
                "integer[]",
                "app.widget",
                "public.bool",
                "refcursor",
                '"invalid"',
            ],
        ),
        (
            "regprocedure",
            [
                "lower(text)",
                "upper(text)",
                "age(xid)",
                "textin(cstring)",
                "foo(int)",
                "foo(other.bad)",
                "public.abs(int)",
            ],
        ),
    ]:
        for raw in raws:
            for end in ["", "::oid"]:
                yield "registry", f"SELECT '{raw}'::{ty}{end} AS probe"
    for f in ["some_obj", "public.some_obj", "other.some_obj"]:
        for x in ["1", "TRUE", "NULL::missing", "NULL::numeric(7,3)", "ARRAY[ARRAY[1,2],ARRAY[3,4]]"]:
            yield "named", f"SELECT {f}(arg => {x}) AS got"
            yield "range", f"SELECT * FROM {f}(arg => {x})"
    for n in ["every", "bool_or", "bool_and"]:
        for tg in ["i", "i % 3", "s.i"]:
            for gp in ["1", "s.i", "s.i%3", "2"]:
                yield "group", f"SELECT {tg} AS z, {n}(i>0) AS predicate FROM (VALUES (4)) s(i) GROUP BY {gp}"
    for n in ["1", "-2", "10"]:
        for t in ["'[]'::jsonb", "'{oops}'::jsonb", "42"]:
            yield "subscript", f"SELECT ({t})[{n}][2][3][4][5][6][no_slot()] AS part"
    for role in ["reader", "analyst", "owner"]:
        yield "role", f"SELECT makeaclitem('{role}'::regrole, 'sqlean_test'::regrole,'SELECT',true)"


def observe(local_bin, pairs):
    require(fingerprint(pairs) == PAIRS, "review the query spellings before Parse")
    observations = []
    with local_cluster(local_bin) as db:
        for original, rendered in pairs:
            result = describe(db, original)
            require(describe(db, rendered) == result, ("rendered query drift", original))
            observations.append(result)
    require(fingerprint(observations) == NATIVE, "changed PostgreSQL observations")
    return observations


def run(args, path):
    before, after = digest(args.prior_binary), digest(args.binary)
    cases = list(controls())
    queries = [s for _, s in cases]
    require(len(set(queries)) == len(cases) == 230, "changed query count")
    terms = typed(args.binary, path, queries, None)
    canon = [x["canonical"] for x in terms]
    facts = observe(args.local_bin, list(zip(queries, canon, strict=True)))
    profiles, decisions, changed, pending = {}, [], set(), {}
    for mode, schema in MODES.items():
        source = typed(args.binary, path, queries, schema) if schema else terms
        old = typed(args.prior_binary, path, queries, schema)
        replay = typed(args.binary, path, canon, schema)
        families = Counter()
        unchanged = Counter()
        states = Counter()
        for (family, sql), cur, prior, printed, (state, fields) in zip(
            cases, source, old, replay, facts, strict=True
        ):
            key = sha(sql)
            require(
                cur["ast"] == prior["ast"] == printed["ast"]
                and cur["canonical"] == prior["canonical"] == printed["canonical"]
                and cur["static"] == printed["static"],
                ("syntax or rendering changed", key),
            )
            doc, last = cur["static"], prior["static"]
            decisions.append((mode, key, last, doc))
            if doc == last:
                unchanged[last["status"]] += 1
                if mode != "rich" and last["status"] == "unsupported":
                    row = pending.setdefault(
                        key,
                        dict(
                            source=sql,
                            canonical=cur["canonical"],
                            family=family,
                            sqlstate=state,
                            fields=fields,
                            reasons={},
                        ),
                    )
                    row["reasons"][mode] = last["diagnostic"]["code"]
                continue
            require(
                mode != "rich"
                and last["status"] == "unsupported"
                and doc["priorDiagnostic"] == last["diagnostic"],
                ("prior decision changed", mode, key),
            )
            compare(
                doc,
                last["diagnostic"]["code"],
                dict(occurrence=key, sqlstate=state, fields=[list(f) for f in fields]),
            )
            families[family] += 1
            states[state] += 1
            changed.add(key)
        profiles[mode] = dict(resolvedByFamily=families, states=states, unchanged=unchanged)
    require(digest(args.prior_binary) == before and digest(args.binary) == after, "parser changed")
    return dict(
        driverSha256=digest(Path(__file__)),
        serverVersion=160015,
        postgresSha256=digest(args.local_bin / "postgres"),
        priorBinarySha256=before,
        binarySha256=after,
        pairs=len(cases),
        pairsSha256=PAIRS,
        nativeSha256=NATIVE,
        profiles=profiles,
        distinctResolved=len(changed),
        reportsSha256=fingerprint(decisions),
        pending=pending,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    opts = parser.parse_args()
    with TemporaryDirectory() as directory:
        summary = run(opts, Path(directory) / "schema.json")
    opts.report_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(summary["pairs"], "pairs,", summary["distinctResolved"], "distinct texts with new decisions")
