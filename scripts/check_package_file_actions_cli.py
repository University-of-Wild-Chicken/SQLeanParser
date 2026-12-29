#!/usr/bin/env python3
"""Compare extension paths and ordered ALTER SYSTEM file edits on a private PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus
from check_system_config_cli import CATALOG

# Pinned spellings are checked before executing DDL in the disposable instance.
EXTENSIONS = [
    114, 115, 119, 120, 129, 131, 133, 135, 137, 142, 144, 146, 148, 150, 2427, 2428, 2429, 2430, 2431,
    2432, 3108, 3109, 3110, 3111, 3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123,
    3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137, 3138, 3139, 3140,
    3141, 3142, 3143, 3144, 3145, 3146, 3147, 3148, 3149, 3150, 3151, 3152, 3153, 3154, 3155, 3156, 3157,
    3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171, 3172, 3173, 3174,
    3175, 3176, 3177, 3178, 3179, 3180, 3181, 25288, 26254, 26255, 26256, 26257, 26258, 26259,
]
SETTINGS = [
    930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950,
    951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962,
]
INDICES = EXTENSIONS + SETTINGS
TREES = "3f29cde9bcf08c0fa751cb59f1a36d8f03fc66240f8eb2b13af88735de2b7f4e"
PAIRS = "8fd97d4bc75de2f74c5a412760ca5e316e1c59aa7c24641e67135287de2f622d"
PRIOR = "50b8797e49aec3abb23879e8687b7a8f8edd4f5f6e7ba774cd138881572c8eb9"
UPGRADES = {"pageinspect": ["1.8", "1.9"], "pg_walinspect": ["1.0", "1.1"],
            "pg_stat_statements": [f"1.{i}" for i in range(4, 11)]}
MISSING = {"extension.catalog": "Supply closed extension package, member, permission and namespace facts",
           "alter_system.catalog": "Supply effective parameter privileges and auto-configuration file entries"}


def previous(row):
    name = "extension.catalog" if "packageAction" in row else "alter_system.catalog"
    return dict(assurance="declarative", diagnostic=dict(code=name, message=MISSING[name]), evidence="none",
                profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def native(db, text):
    try:
        db.execute(text)
        return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def installed(db):
    return [dict(name=n, owner=o, schema=s, version=v, relocatable=r, requires=deps, comment=c, config=[])
            for n, o, s, v, r, deps, c in db.execute("""
        SELECT extname, pg_get_userbyid(extowner), ns.nspname, extversion, extrelocatable,
            ARRAY(SELECT x.extname FROM pg_depend d JOIN pg_extension x ON d.refobjid=x.oid
                WHERE d.classid='pg_extension'::regclass AND d.objid=e.oid
                AND d.refclassid='pg_extension'::regclass AND d.deptype='n' ORDER BY x.extname),
            obj_description(e.oid,'pg_extension')
        FROM pg_extension e JOIN pg_namespace ns ON ns.oid=e.extnamespace
        WHERE extname <> 'plpgsql' ORDER BY e.oid""")]


def extension(db, query, request):
    name = request["name"]
    with db.transaction(force_rollback=True):
        available = db.execute("SELECT EXISTS(SELECT FROM pg_available_extensions WHERE name=%s)", (name,)).fetchone()[0]
        if request["operation"] == "update" and name in UPGRADES:
            versions = UPGRADES[name]
            pos = versions.index(request["versions"][0])
            require(pos > 0, request)
            old = versions[pos-1]
            db.execute(sql.SQL("CREATE EXTENSION {} VERSION {}").format(sql.Identifier(name), sql.Literal(old)))
        before = installed(db)
        with db.transaction():
            try:
                with db.transaction():
                    db.execute(query)
                state = "00000"
            except psycopg.Error as exc:
                state = exc.sqlstate
        after = installed(db)
        require(db.execute("SELECT count(*) FROM pg_extension WHERE extconfig IS NOT NULL "
                           "OR extcondition IS NOT NULL").fetchone() == (0,), query)
        return dict(state=state, controlAvailable=available, before=before, after=after)


def configuration(db, query):
    result = []
    for setup in [[], ["ALTER SYSTEM SET application_name = 'preserve_me'",
                       "ALTER SYSTEM SET work_mem = 4096", "ALTER SYSTEM SET enable_seqscan = off"]]:
        db.execute("ALTER SYSTEM RESET ALL")
        for text in setup:
            db.execute(text)
        before = db.execute(CATALOG).fetchone()[0]
        state = native(db, query)
        after = db.execute(CATALOG).fetchone()[0]
        if state != "00000":
            require(before == after, (query, before, after))
        result.append(dict(state=state, before=before, after=after))
    db.execute("ALTER SYSTEM RESET ALL")
    require(result[0]["state"] == result[1]["state"], (query, result))
    return dict(state=result[0]["state"], files=result)


def observations(db, pairs, rows):
    values = []
    for (i, text, form), row in zip(pairs, rows, strict=True):
        def probe(q):
            if i in EXTENSIONS:
                return extension(db, q, row["staticContract"])
            return configuration(db, q)
        result = probe(text)
        require(result == probe(form), (text, form, result))
        values.append(result)
    return values


NATIVE = "83990bfb9b122c0766d27ad0d5039216c170841e85569f48f9f065920f971eda"
ERRORS = {
    "42704": [119, 120, 129, 131, 133, 135, 137, 142, 144, 146, 148, 150, 3123, 25288, 958, 959, 960, 961],
    "55P02": [936, 937, 943, 950, 951, 957],
    "0A000": [3112, 3121, 3122, 3127, 3128, 3129, 3133, 3148, 3149, 3153, 3154, 3155, 3156, 3157,
              3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171,
              3172, 3173, 3174, 3175, 3176, 3177, 3180, 26256, 26257, 26258, 26259],
    "3F000": [3115, 26254],
}


def expected(i):
    return next((k for k, indices in ERRORS.items() if i in indices), "00000")


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) if expected(i) == "00000" else
            ("invalid", "postgresql." + expected(i)) for i in INDICES}


def inspect_package(db, row, actual):
    entry = row["packageAction"]
    require(entry["kind"] == "extension-version-path" and entry["name"] == row["staticContract"]["name"]
            and all(entry[k] == actual[k] for k in ("controlAvailable", "before", "after")), (entry, actual))
    paths = entry["paths"]
    require(len(paths) == len(actual["after"]), (paths, actual))
    for (name, versions), output in zip(paths, actual["after"], strict=True):
        require(versions and name == output["name"] and versions[-1] == output["version"], (versions, output))
        if actual["before"]:
            require(versions == [actual["before"][0]["version"], output["version"]], entry)
        for left, right in zip(versions, versions[1:]):
            step = db.execute("SELECT path FROM pg_extension_update_paths(%s) WHERE source=%s AND target=%s",
                              (name, left, right)).fetchone()
            require(step == (left + "--" + right,), (name, left, right, step))


def inspect_file(row, actual):
    plan = row["fileAction"]
    edit = plan["write"]
    target = row["staticContract"]["target"]
    key = ".".join(target).lower()
    require(plan["kind"] == "auto-configuration-edit" and plan["closedLookup"] is True, plan)
    require([p["name"] for p in plan["parameters"]] == ([key] if target and actual["state"] != "42704" else []),
            (target, plan))
    if edit is None:
        require(actual["state"] != "00000", actual)
        return
    require(actual["state"] == "00000" and edit["clearAll"] == (not target) and edit["remove"] == target, edit)
    for case in actual["files"]:
        keep = [p for p in case["before"] if not edit["clearAll"] and p[0].lower() != key]
        require(keep + edit["append"] == case["after"], (case, edit))


def controls(args, db, path):
    texts = ["CREATE EXTENSION earthdistance CASCADE", "CREATE EXTENSION cube SCHEMA extras",
             "CREATE EXTENSION earthdistance", "ALTER SYSTEM SET work_mem TO 63",
             "ALTER SYSTEM SET work_mem TO 64", "ALTER SYSTEM SET work_mem TO '12MB'"]
    forms, rows = paired(args.binary, path, EMPTY, texts)
    if not args.baseline:
        require([r["status"] for r in rows] == ["valid", "invalid", "invalid", "invalid", "valid", "valid"], rows)
        memory = rows[-1]["resourceAnalysis"]
        require(memory["kilobytes"] == 12288 and memory["append"] == [["work_mem", "12MB"]]
                and not memory["sessionChanged"], memory)
        require([code(r) for r in rows[1:4]] == ["postgresql.3F000", "postgresql.42704", "postgresql.22023"], rows)
        for extra in [dict(rawModeVariables=["x"]), dict(extra=True), dict(tables=[dict(name="x", columns=[])])]:
            other = paired(args.binary, path, {**EMPTY, **extra}, texts)[1]
            require(not any("fileAction" in r or "packageAction" in r or "resourceAnalysis" in r for r in other), other)
            require(other[-1]["status"] == "unsupported" and code(other[-1]) == "alter_system.catalog", other[-1])
    for seq in [texts, forms]:
        with db.transaction(force_rollback=True):
            db.execute(seq[0])
            require([r["name"] for r in installed(db)] == ["cube", "earthdistance"], seq)
        with db.transaction(force_rollback=True):
            db.execute("CREATE SCHEMA extras")
            db.execute(seq[1])
            db.execute("SET LOCAL search_path = extras, public")
            db.execute(seq[2])
        require([native(db, q) for q in seq[3:]] == ["22023", "00000", "00000"], seq)
        db.execute("ALTER SYSTEM RESET ALL")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    texts = corpus()
    source = [texts[i] for i in INDICES]
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "context.json"
        docs = typed(args.binary, path, source, EMPTY)
        rows = [d["static"] for d in docs]
        pairs = [(i, q, d["canonical"]) for i, q, d in zip(INDICES, source, docs, strict=True)]
        require(len(set(source)) == 134 and digest(pairs) == PAIRS and digest([d["ast"] for d in docs]) == TREES,
                "unreviewed extension or file actions")
        require(digest(rows if args.baseline else [previous(row) for row in rows]) == PRIOR,
                "prior package and parameter obligations changed")
        require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), source)[1] == rows, "raw context drift")
        path.write_text(json.dumps(EMPTY))
        direct(args.binary, path, pairs, rows)
        outcomes = observations(db, pairs, rows)
        require(digest(outcomes) == NATIVE, ("native server actions", digest(outcomes)))
        records = []
        for (i, q, form), row, actual in zip(pairs, rows, outcomes, strict=True):
            require(expected(i) == actual["state"], (i, actual))
            if not args.baseline:
                good = actual["state"] == "00000"
                require(row["status"] == ("valid" if good else "invalid") and row["externalConditions"] and
                        code(row) == (None if good else "postgresql." + actual["state"]), (i, row))
                if i in EXTENSIONS:
                    inspect_package(db, row, actual)
                else:
                    inspect_file(row, actual)
            records.append(dict(index=i, sql=q, canonical=form, static=row, native=actual))
        controls(args, db, path)
    require(sha256(args.binary.read_bytes()).hexdigest() == binary, "parser changed")
    counts = Counter(r["status"] for r in rows)
    print("PostgreSQL 16.15 extension and configuration checks", counts)
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(baseline=args.baseline, parserSha256=binary, postgres=160015,
            counts=counts, nativeSha256=NATIVE, pairSha256=PAIRS, treeSha256=TREES, records=records),
            sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
