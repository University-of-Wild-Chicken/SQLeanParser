#!/usr/bin/env python3
"""Required named cast types in the PostgreSQL 16.15 regression corpus.

The input set is fixed independently of the checker. Send only Parse to
PostgreSQL, never Bind or Execute for an upstream query.
"""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus, observe

PROFILE = "sqlean-pg16-required-cast-types-v0.1"
MISSING = "select.missing_cast_type"
PATH = ["pg_catalog", "public"]
CLOSED = dict(searchPath=PATH, closedNamespaces=PATH, enums=[], relations=[])
ENV = dict(tables=[], typeCatalog=CLOSED)

# Inclusive indices in the pinned sorted corpus. The previous compact
# profile deferred 993 SELECTs for cast_type and 451 for type_catalog_missing.
INDICES = """
15354 15364 15370 15380 15404 15406-15407 15411-15426 15428 15434 15437 15439-15441 15454-15553
15556-15559 15581-15627 15631-15652 15656-15670 15672-15675 15679-15691 15693-15766 15769-15775
15777-15786 15789-15804 15806-15808 15810-15811 15813-15828 15844-15865 15869-15870 15872
15882-15893 15897-15900 15905-15908 15917-15942 15945-15950 15952 15955-15969 15972 15987 15992
16002-16009 16019 16021-16038 16044 16051-16052 16055-16077 16079-16158 16162-16165 16167-16168
16185-16189 16227-16230 16232-16233 16241-16249 16294 16307 16312 16324 16329-16342 16344-16345
16350-16362 16365 16374-16375 16379 16390-16397 16410-16415 16446-16452 16454-16457 16477-16478
16480-16482 16526-16527 17341 17888 18002 18054-18060 18068-18069 18947 19036 19038-19041
19046-19049 19088-19092 19095-19099 19102 19118-19166 19541-19545 19550-19589 19594-19602
19617-19618 19625-19638 19662-19665 19866 19890-19893 19942 19950-19960 20307-20309 20339-20366
20423 20497-20514 20567 20570-20572 20577-20578 20851-20854 20856 20858-20860 20865-20868
20972-20974 21369 21374-21391 21517 21622 21650 21775-21784 21828-21836 21849-21856 21858
21878-21882 21898-21905 21913-21917 22021 22027-22029 22031-22036 22126-22132 22212-22213
22238-22241 22303-22308 22329-22330 22338-22343 22615-22618 22694-22695 22699 22701-22702
22965-22967 23005-23007 23025-23027 23184-23187 23191-23194 23204 23425 23433-23435 23438 23451
23596-23605 23649-23650 23652 23695-23699 23761-23763 25170 25185 32582-32584 32586-32603
32612-32623 32625-32643 32658-32662 32667 32670-32678 32693-32716 32719-32751 32757 32780-32785
32831-32839 32842-32853 32855-32863 32865-32882 32888 32890 32895-32898 32907 33224-33234 33442
33446 34293-34296 34299 34350 34387-34391 34398 34487 34517 34520 34525 34555 34619-34620
34674-34675 34922-34936 35010 35032-35035 35038 35201 35203 35354-35367 35383-35384 35387 35392
36171 36177-36180 36240 36290-36299 36303-36304 36402-36403 36414-36415 36500-36503 36630-36680
36683 36732-36735 36941-36944 37222 37283 37796-37799
"""


def indices():
    for token in INDICES.split():
        bounds = token.split("-")
        yield from range(int(bounds[0]), int(bounds[-1]) + 1)


def inspect(row):
    require(row["status"] == "invalid" and row["profile"] == PROFILE and
            code(row) == MISSING and row["refutation"] == "select-cast-type" and
            row["evidence"] == "none" and
            not {"outputColumns", "outputCatalog", "skipped", "catalogUnchanged"} & row.keys(), row)
    plan = row["staticContract"]
    ns = plan["schema"]
    require(plan["status"] == "invalid" and plan["stage"] == "catalog-check" and
            plan["firstError"] is False and plan["lookupPath"] == ([ns] if ns else PATH), plan)
    return plan["missingType"]


def upstream(args, path, db):
    sql = corpus()
    ids = list(indices())
    require(len(ids) == 1444 and ids == sorted(set(ids)), "cast corpus changed")
    source = [sql[i] for i in ids]
    forms, rows = paired(args.binary, path, ENV, source)
    cases = list(zip(ids, source, forms, strict=True))
    forms_pin = ("174c49a26cc2fcd0af04bc5542d30f8ddaf9824e29fe40d9b767a2c38eda5645"
                 if args.baseline else
                 "be74503c5b2c35959f7c6027603afe841d8fb9bfc6a5a50736e0aa3bcd96b517")
    require(digest(cases) == forms_pin, "cast inputs or renderings changed")
    states = [(i, observe(db, q), observe(db, form)) for i, q, form in cases]
    require(all(a == b for _, a, b in states) and
            digest(states) == "89bc56776d9818534fc328d672f14c89d5a4aea6bd4ff32abfea1ff4f92eaae6",
            "PostgreSQL cast outcomes changed")
    if args.baseline:
        require(digest(rows) == "3a275be74fa05f89b3ffa8c020ac2ff147626f8f07ae4845c55a152791bf5764" and
                all(row["status"] == "unsupported" for row in rows), "prior cast contracts changed")
        print("Prior closed type inventory", dict(Counter(map(code, rows))))
        return

    held, missing, samples = [], [], {}
    for case, row, (_, state, _) in zip(cases, rows, states, strict=True):
        i = case[0]
        if code(row) != MISSING:
            held.append((i, row))
            continue
        name = inspect(row)
        require(state == "42704", (i, state, row))
        missing.append((i, name))
        samples.setdefault(name, (case, row))
    require(len(missing) == 1382 and
            digest(missing) == "5d546dd93b06c90406cb1ab52f1af619d0796eb8d68f396fb40aace117e0e42c",
            ("missing type witnesses changed", len(missing)))
    require(len(held) == 62 and
            digest(held) == "fbfb178e5b0c4073332e4a4a7080b08cc5188871ef8865b482e9d088b974f6ab",
            ("unrelated type contracts changed", len(held)))
    # Check both direct assurance interfaces for every distinct missing name.
    direct(args.binary, path, *zip(*samples.values()))
    print("PostgreSQL 16.15 closed type inventory", len(missing), "rejections,",
          len(samples), "names,", len(held), "unchanged, native", dict(Counter(a for _, a, _ in states)))


def controls(binary, path, db):
    sql = [
        "SELECT NULL::cell",
        "SELECT NULL::public.cell[]",
        "SELECT 1 WHERE false AND NULL::cell IS NULL",
        "SELECT (NULL::cell <@ 'x')",
        "SELECT NULL::cell IS JSON",
        "SELECT CASE WHEN false THEN NULL::cell END",
        "WITH cell AS (SELECT 1) SELECT NULL::cell",
        "SELECT * FROM unlisted(1, NULL::cell)",
        "SELECT ARRAY[NULL::cell]::text[]",
    ]
    forms, rows = paired(binary, path, ENV, sql)
    for index, (text, form, row) in enumerate(zip(sql, forms, rows, strict=True)):
        require(inspect(row) == "cell" and observe(db, text) == observe(db, form) == "42704",
                (index, text, row))
    direct(binary, path, list(zip(range(len(sql)), sql, forms)), rows)
    require((forms, rows) == paired(binary, path, dict(ENV, rawModeVariables=[]), sql),
            "empty raw variables changed cast lookup")

    key = dict(schema="public", name="cell")
    # An explicitly qualified lookup needs only its own namespace closed.
    partial = dict(ENV, typeCatalog=dict(CLOSED, closedNamespaces=["public"]))
    _, reports = paired(binary, path, partial, sql[:2])
    require(reports[0]["status"] == "unsupported" and inspect(reports[1]) == "cell", reports)
    for env in [dict(tables=[]), dict(ENV, typeCatalog=dict(CLOSED, closedNamespaces=[])),
                dict(ENV, typeCatalog=dict(CLOSED, otherTypes=[key])),
                dict(ENV, typeCatalog=dict(CLOSED, relations=[key])),
                dict(ENV, tables=[dict(name="cell", columns=[dict(name="x", type="int")])])]:
        _, reports = paired(binary, path, env, sql[:2])
        if env == dict(tables=[]):
            require(all(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.42704"
                        and row["expressionResolution"]["name"] == "cell" and row["externalConditions"]
                        for row in reports), reports)
        else:
            require(all(row["status"] == "unsupported" for row in reports), (env, reports))

    # Installing a type makes the same lookup succeed.
    db.execute("CREATE TYPE public.cell AS ENUM ('ready')")
    match = dict(ENV, typeCatalog=dict(CLOSED, enums=[dict(key, labels=["ready"])]))
    forms, rows = paired(binary, path, match, sql[:2])
    for q, form, row in zip(sql[:2], forms, rows, strict=True):
        require(row["status"] == "valid" and observe(db, q) == observe(db, form) == "00000",
                (q, row))
    _, keep = paired(binary, path, match, [
        "SELECT NULL::xml", "SELECT NULL::pg_class", "SELECT NULL::_cell",
        "SELECT NULL::pg_temp.cell", "SELECT NULL::unlisted.cell",
    ])
    require(all(code(row) != MISSING for row in keep), keep)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        upstream(args, path, db)
        if not args.baseline:
            controls(args.binary, path, db)


if __name__ == "__main__":
    main()
