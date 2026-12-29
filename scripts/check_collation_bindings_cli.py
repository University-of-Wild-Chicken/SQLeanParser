#!/usr/bin/env python3
"""Cross-check collation registrations and bound SELECTs on a private PostgreSQL 16.15 server."""
from argparse import ArgumentParser
from collections import Counter
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, observe
from check_stock_call_inputs_cli import ids

CREATE = ids("2988-2989 2991 2993 2995 2997-2998 3000 3003-3034")
READ = ids("""15951 15973 16011-16018 16020 16159 16166 16169-16171 16192-16195
              16203-16212 16458-16459 22291-22296 22931 22933""")
REVIEWED = CREATE + READ
# Independent statements, including the reference to test0 before any application setup.
REFUSED = {2988: "22023", 2995: "42601", 2997: "42601", 2998: "42601", 3000: "42601",
           3006: "0A000", 3014: "42P17", 3017: "42P17", 3018: "42P17", 3019: "42704",
           3020: "42704", 3023: "XX000", 3028: "XX000", 3031: "22023"}
INSTALL = ids("2991 2993 3010-3011 3021-3022 3024-3026 3029-3030")
PROFILE = "sqlean-pg16-select-collation-bindings-v0.1"
DDL_PROFILE = "sqlean-pg16-create-collation-v0.1"
PAIRS = "8d252be555ca78d7c340ea4deff4878ad774ec31e95ecd02b0c9cd186f3d8e1f"
TREES = "0703503495f31f088005198135bc9c5722b0e09a722f39e419d7e1c4c3986034"
PRIOR = "015878f05c79ac42c2ba943db7ee0d4af10c423fa577f9d9f0483558baf315aa"
NATIVE = "2ac960aa1d4735905157215c36c655eb170d913a62f11db6ee8a029e4820c336"
CURRENT = "76885a101dd0b99a98b0dfeb3519b33c0af70b2838534c919bf676db1535bfc5"
CURRENT_READS = "84ea92271d8ee6a57b08470f694ed4d05847de96cd9e0785e4cc19c6d49b6551"


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", "postgresql." + REFUSED[i]) if i in REFUSED else ("valid", None)
            for i in REVIEWED}


def previous(row):
    ddl = row["profile"] == DDL_PROFILE
    require(ddl or row["profile"] == PROFILE, row)
    diagnostic = (dict(code="create_collation.catalog", message="Supply collationDefinitionState") if ddl else
                  dict(code="collation_environment",
                       message="The supplied collation snapshot does not resolve this exact name"))
    out = dict(assurance="declarative", diagnostic=diagnostic, evidence="none",
               profile=DDL_PROFILE if ddl else "sqlean-basic-select-v0.37")
    if ddl:
        out.update(staticContract=row["staticContract"])
    out.update(status="unsupported")
    return out


def verify_reads(indexed):
    require([i for i, _ in indexed] == READ and digest(indexed) == CURRENT_READS,
            ("conditional collation SELECTs changed", len(indexed), digest(indexed)))


def verify_changed(indexed):
    require([i for i, _ in indexed] == REVIEWED and digest(indexed) == CURRENT,
            ("conditional collation reports changed", len(indexed), digest(indexed)))
    verify_reads([(i, row) for i, row in indexed if i in READ])


@contextmanager
def cluster(bins, tmp):
    # LOCPATH is scoped to the private postmaster. Never mutate the system archive.
    for name in ("en_US", "sv_SE", "tr_TR"):
        subprocess.run(["localedef", "--no-archive", "-i", name, "-f", "UTF-8", str(tmp / (name + ".utf8"))],
                       check=True, capture_output=True)
    with patch.dict(os.environ, LOCPATH=str(tmp)), local_cluster(bins) as db:
        db.execute("SET search_path = public")
        for name in ("en_US", "sv_SE", "tr_TR"):
            db.execute(f"""CREATE COLLATION IF NOT EXISTS pg_catalog."{name}"
                            (provider=libc, locale='{name}.utf8')""")
        require(db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"],
                "unexpected search path")
        db.execute("CREATE SCHEMA s")
        yield db


def registration(db, text):
    import psycopg
    before = [oid for oid, in db.execute("""
        SELECT oid FROM pg_collation WHERE collnamespace IN ('public'::regnamespace, 's'::regnamespace)""")]
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            (schema, name, owner, provider, deterministic, encoding, collate, ctype, icu, rules, version), = db.execute("""
                SELECT n.nspname, c.collname, pg_get_userbyid(c.collowner), c.collprovider, c.collisdeterministic,
                       CASE WHEN c.collencoding >= 0 THEN pg_encoding_to_char(c.collencoding) END,
                       c.collcollate, c.collctype, c.colliculocale, c.collicurules, c.collversion
                  FROM pg_collation c JOIN pg_namespace n ON n.oid=c.collnamespace
                 WHERE n.nspname IN ('public','s') AND c.oid <> ALL(%s::oid[])""", (before,)).fetchall()
            locale = dict(provider=provider, deterministic=deterministic, encoding=encoding,
                          collate=collate, ctype=ctype, icu=icu, rules=rules, version=version)
            row = dict(schema=schema, name=name, owner=owner, locale=locale)
            return dict(kind="collation-registration", sqlstate=None, inserted=row)
    except psycopg.Error as error:
        require(error.sqlstate, error)
        return dict(kind="collation-registration", sqlstate=error.sqlstate, inserted=None)


def query(db, text):
    from psycopg import pq
    with db.transaction(force_rollback=True):
        require(observe(db, text) == "00000", text)
        desc = db.pgconn.describe_prepared(b"")
        require(desc.status == pq.ExecStatus.COMMAND_OK and desc.nfields, text)
        names = [desc.fname(i).decode() for i in range(desc.nfields)]
        aliases = ",".join("c" + str(i) for i in range(len(names)))
        db.execute(f"CREATE TEMP VIEW coll_demo ({aliases}) AS " + text)
        attrs = db.execute("""
            SELECT t.typname,a.atttypmod,a.attcollation,w.ev_action::text
              FROM pg_rewrite w JOIN pg_attribute a ON a.attrelid=w.ev_class AND a.attnum>0
              JOIN pg_type t ON t.oid=a.atttypid
             WHERE w.ev_class='pg_temp.coll_demo'::regclass AND w.rulename='_RETURN'
             ORDER BY a.attnum""").fetchall()
        keys = list(dict.fromkeys(int(k) for k in re.findall(r":collOid ([0-9]+)", attrs[0][3])))
        require(keys, (text, attrs[0][3]))
        entries = {}
        for oid in keys:
            schema, name, encoding, deterministic, visible = db.execute("""
                SELECT n.nspname,c.collname,CASE WHEN c.collencoding >= 0 THEN pg_encoding_to_char(c.collencoding) END,
                       c.collisdeterministic,pg_collation_is_visible(c.oid)
                FROM pg_collation c JOIN pg_namespace n ON n.oid=c.collnamespace WHERE c.oid=%s""", (oid,)).fetchone()
            require(visible, (text, schema, name))
            entries[oid] = dict(schema=schema, name=name, encoding=encoding, deterministic=deterministic,
                                identity=f"custom:{schema}.{name}")
        columns, collations = [], []
        for name, (typ, mod, oid, _) in zip(names, attrs, strict=True):
            require(mod == -1 and typ in ("bool", "text", "_text"), (text, typ, mod))
            columns.append(dict(name=name, type="text[]" if typ == "_text" else typ))
            collations.append(entries[oid]["identity"] if oid else None)
        return dict(binding=dict(kind="visible-collations", entries=list(entries.values())),
                    columns=columns, collations=collations)


def compare(row, actual):
    ddl = "inserted" in actual
    require(row["profile"] == (DDL_PROFILE if ddl else PROFILE) and row["externalConditions"]
            and row["collationBinding"] == (actual if ddl else actual["binding"]), (actual, row))
    code = actual.get("sqlstate")
    if code:
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                and row["evidence"] == "none" and not {"outputColumns", "outputCollations"} & row.keys(), row)
        return
    require(row["status"] == "valid" and row["evidence"] == "declarative-derivation"
            and row["typePrecision"] == "exact" and "diagnostic" not in row, row)
    require(row["outputCollations"] == actual.get("collations", [])
            and row.get("catalogUnchanged", False) == (not ddl), (actual, row))
    for c, col in zip(row["outputColumns"], actual.get("columns", []), strict=True):
        require(c["name"] == col["name"] and c["type"] == col["type"] and type(c["nullable"]) is bool, (actual, row))


def controls(args, path, db):
    creates = ['CREATE COLLATION public."moved" FROM pg_catalog."POSIX"',
               "CREATE COLLATION IF NOT EXISTS copied FROM absent",
               "CREATE COLLATION copied (FROM=public.absent)",
               "CREATE COLLATION s.remapped (locale='en', provider=icu, deterministic=false)"]
    reads = ['''SELECT 'Y' > 'X' COLLATE "sv_SE" AS cmp''',
             '''SELECT 'i' ILIKE 'İ' COLLATE "tr-x-icu" AS matches''',
             "SELECT 'x' <= 'Y' COLLATE case_insensitive AS test",
             "SELECT string_to_array('A|a' COLLATE case_sensitive, '|', 'a')"]
    texts = creates + reads
    forms, rows = paired(args.binary, path, EMPTY, texts)
    triples = list(zip(range(len(texts)), texts, forms, strict=True))
    for i, text, form in triples:
        check = registration if i < len(creates) else query
        actual = check(db, text)
        require(actual == check(db, form), (i, text, actual))
        if not args.baseline:
            compare(rows[i], actual)
    if not args.baseline:
        direct(args.binary, path, triples, rows)
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), texts) == (forms, rows),
            "raw variables changed collation decisions")
    for schema in [None, dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, typeCatalog={}),
                   dict(tables=[dict(name="x", columns=[])])]:
        for r in paired(args.binary, path, schema, texts)[1]:
            require("collationBinding" not in r, (schema, r))
    outside = ["CREATE COLLATION c (provider=icu, locale='und-u-ks-level3')",
               "CREATE COLLATION copied FROM other.source",
               "CREATE COLLATION copied (FROM=information_schema.demo)",
               "SELECT 'x' = 'X' COLLATE unknown_binding",
               "SELECT 'x' = 'X' COLLATE case_insensitive WHERE true"]
    for r in paired(args.binary, path, EMPTY, outside)[1]:
        require("collationBinding" not in r, r)
    require(registration(db, outside[2])["sqlstate"] == "42704", "information_schema must exist")


def replay(args, path, db):
    texts = corpus()
    sqls = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, sqls)
    pairs = list(zip(REVIEWED, sqls, forms, strict=True))
    require(len(CREATE) == len(READ) == 40 and digest(pairs) == PAIRS, "collation cohort drift")
    trees = [item["ast"] for item in typed(args.binary, path, sqls, EMPTY)]
    require(digest(trees) == TREES, "collation AST drift")
    prior = rows if args.baseline else [previous(row) for row in rows]
    require(digest(prior) == PRIOR, ("prior collation report drift", digest(prior)))
    if not args.baseline:
        verify_changed(list(zip(REVIEWED, rows, strict=True)))
        direct(args.binary, path, pairs, rows)
    # The compact query profile requires the specified public objects.
    # Establish the missing lookup before installing the matching declarations.
    setup = [texts[index] for index in INSTALL]
    require(observe(db, "SELECT 'x' = 'X' COLLATE case_insensitive") == "42704",
            "unexpected application collation")
    records = []
    for (i, text, form), row in zip(pairs, rows, strict=True):
        if i == READ[0]:
            for ddl in setup:
                db.execute(ddl)
        check = registration if i in CREATE else query
        actual = check(db, text)
        require(actual == check(db, form) and actual.get("sqlstate") == REFUSED.get(i), (i, text, actual))
        if not args.baseline:
            compare(row, actual)
        records.append(dict(index=i, sql=text, canonical=form, native=actual, static=row))
    native = digest([(r["index"], r["native"]) for r in records])
    require(native == NATIVE, ("native collation results changed", native))
    controls(args, path, db)
    return records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, cluster(args.local_bin, Path(tmp)) as db:
        records = replay(args, Path(tmp) / "schema.json", db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during collation checks")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("40 collation declarations and 40 bound queries", dict(counts))


if __name__ == "__main__":
    main()
