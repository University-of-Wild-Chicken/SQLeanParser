#!/usr/bin/env python3
"""Compare DROP TYPE and DOMAIN with closed and incomplete type inventories."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_object_removal_effects_cli import PROFILE, effect, prior, sources
from check_postgresql_grammar_cli import require
from check_required_types_cli import CLOSED, ENV, PATH
from check_select_requirements_cli import COMBINED

# Source and spelling pins precede any execution on the private cluster.
INPUTS = "71f162d53646722032891ff4330135068fa354f975cca468db8b3ef9e4532804"
SPELLINGS = "9785462f7cc3e5e493396c42a536e6d6ca3094e819f7c01fbc68a67e9cdfd2c1"
BEFORE = "19f45d61ec48d83a1acae97d0cdf3cb365fda92d7447e36c5d65fc024b34bf17"
APP = ["no_such_schema", "testns"]
UNOBSERVED = {8722, 8743, 10285}
ARRAY_NAME = 29897
GUARDED = {8722, 8723, 10285, 10286}
EXTENDED = dict(tables=[], typeCatalog=dict(CLOSED, searchPath=PATH + APP, closedNamespaces=PATH + APP))


def inspect(doc, paths, skip):
    plan = doc["staticContract"]
    require(doc["profile"] == PROFILE and "objectEffect" not in doc and "outputObjectDropState" not in doc
            and doc["externalConditions"] == plan["conditions"] and plan["conditions"] and
            plan["resolution"] == "closed-types" and plan["catalog"] == "pg_type" and
            plan["targetCount"] == len(paths) and plan["absentPaths"] == paths and
            plan["ifExists"] == skip and plan["obligations"] == [] and plan["status"] == doc["status"], doc)
    if skip:
        require(doc["status"] == "valid" and doc["catalogUnchanged"] and doc["skipped"] and
                doc["resolvedObjectAddresses"] == [None] * len(paths) and doc["removedAddresses"] == []
                and doc["outputColumns"] == doc["outputCollations"] == [] and "diagnostic" not in doc, doc)
    else:
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42704" and
                doc["refutation"] == "closed-drop-type" and "catalogUnchanged" not in doc and
                "resolvedObjectAddresses" not in doc and "removedAddresses" not in doc, doc)


def compare(args, path, rows, env, extra):
    left = typed(args.binary, path, list(rows.values()), env)
    triples = [(i, text, item["canonical"]) for (i, text), item in zip(rows.items(), left, strict=True)]
    require(digest(triples) == SPELLINGS, "unreviewed DROP forms")
    right = typed(args.binary, path, [q for _, _, q in triples], dict(env, rawModeVariables=[]))
    previous = []
    counts = Counter()
    for (i, q, form), a, b in zip(triples, left, right, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and
                a["static"] == b["static"], (i, a, b))
        doc = a["static"]
        req = effect(a["ast"])
        require(req["ifExists"] == (i in GUARDED), (i, req))
        if args.baseline or i == ARRAY_NAME or (not extra and i in UNOBSERVED):
            old = prior(doc["staticContract"])
            require(doc == old, (q, doc))
            previous.append(doc)
        else:
            inspect(doc, req["paths"], i in GUARDED)
            if i in GUARDED or len(req["paths"]) > 1 or i == 8743:
                for text in (q, form):
                    checked_report(args.binary, path, text, doc)
        counts[doc["status"]] += 1
    if args.baseline:
        require(digest(previous) == BEFORE, digest(previous))
    else:
        expected = dict(valid=4, invalid=126, unsupported=1) if extra else dict(valid=2, invalid=125, unsupported=4)
        require(counts == expected, counts)
    print("Extended" if extra else "Standard", list(env), dict(counts))
    return triples


def boundaries(args, path):
    ident = dict(schema="public", name="taken")
    envs = [
        dict(CLOSED, closedNamespaces=["pg_catalog"]),
        dict(CLOSED, closedNamespaces=["public"]),
        dict(CLOSED, searchPath=["early"] + PATH),
        dict(CLOSED, otherTypes=[ident]),
        dict(CLOSED, relations=[ident]),
        dict(CLOSED, enums=[dict(ident, labels=["red"])]),
    ]
    texts = ["DROP DOMAIN taken", "DROP TYPE IF EXISTS taken", "DROP TYPE IF EXISTS gone, taken"]
    for cat in envs:
        for item in typed(args.binary, path, texts, dict(tables=[], typeCatalog=cat)):
            doc = item["static"]
            require(doc == prior(doc["staticContract"]), (cat, item))
    cases = ["DROP TYPE integer", "DROP DOMAIN IF EXISTS pg_catalog.int4",
             "DROP TYPE IF EXISTS pg_temp.gone", "DROP TYPE IF EXISTS gone[]",
             "DROP TYPE _generated", "DROP TYPE IF EXISTS other.gone"]
    for item in typed(args.binary, path, cases, ENV):
        doc = item["static"]
        require(doc == prior(doc["staticContract"]), item)
    if args.baseline:
        return
    # A live name in another namespace may shadow an unqualified lookup.
    # An explicit reference to public can still be proved absent.
    cat = dict(CLOSED, searchPath=["early"] + PATH, closedNamespaces=["early"] + PATH,
               otherTypes=[dict(schema="early", name="taken")])
    sql = ['DROP TYPE IF EXISTS public.taken, public.taken, "two.parts" CASCADE',
           'DROP DOMAIN public.taken', 'DROP DOMAIN taken']
    a, b, c = typed(args.binary, path, sql, dict(tables=[], typeCatalog=cat))
    inspect(a["static"], [["public", "taken"], ["public", "taken"], ["two.parts"]], True)
    inspect(b["static"], [["public", "taken"]], False)
    require(c["static"]["status"] == "unsupported", c)


def observe(db, text, before):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text, prepare=False)
            require(db_count(db) == before,
                    "a guarded miss removed a type")
        return "00000"
    except psycopg.Error as e:
        return e.sqlstate


def db_count(db):
    return db.execute("SELECT count(*) FROM pg_type").fetchone()[0]


def native(args, triples):
    with local_cluster(args.local_bin) as db:
        db.execute("CREATE ROLE drop_reader")
        db.execute("GRANT USAGE ON SCHEMA public TO drop_reader")
        for extra in (False, True):
            with db.transaction(force_rollback=True):
                if extra:
                    db.execute("CREATE SCHEMA no_such_schema")
                    db.execute("CREATE SCHEMA testns")
                    db.execute("GRANT USAGE ON SCHEMA no_such_schema, testns TO drop_reader")
                db.execute("SET LOCAL ROLE drop_reader")
                db.execute("SET LOCAL search_path = pg_catalog, public" + (", no_such_schema, testns" if extra else ""))
                require(db.execute("SELECT current_schemas(true)").fetchone()[0] == PATH + (APP if extra else []),
                        "unexpected type path")
                n = db_count(db)
                counts = Counter()
                for i, q, form in triples:
                    for text in (q, form):
                        state = observe(db, text, n)
                        expected = "00000" if i in GUARDED else "3F000" if i == 8743 and not extra else "42704"
                        require(state == expected, (q, extra, state, expected))
                        counts[state] += 1
                require(db_count(db) == n and sum(counts.values()) == 262, counts)
                print("PostgreSQL 16.15", "extended" if extra else "standard", dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    rows = {i: q for i, q in sources().items() if re.match(r"DROP\s+(TYPE|DOMAIN)\b", q, re.I)}
    require(len(rows) == 131 and digest(list(rows.items())) == INPUTS, "unreviewed type drops")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "snapshot.json"
        pairs = compare(args, path, rows, ENV, False)
        require(compare(args, path, rows, COMBINED, False) == pairs, "registry changed the commands")
        require(compare(args, path, rows, EXTENDED, True) == pairs, "extended catalog changed the commands")
        boundaries(args, path)
        native(args, pairs)


if __name__ == "__main__":
    main()
