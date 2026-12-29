#!/usr/bin/env python3
"""Check catalog-derived collation commands in PostgreSQL 16.15 DO blocks."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources

PINS = [
    (363, "src/test/regress/sql/collate.icu.utf8.sql", "test0", "icu",
     "608d0e510a6b17b9cd7dcb76de9e2500cadf9658bfe3c1720d70718f7a7affcc",
     "3303bb661e8b3ef8b744ef669993eef07f19d1cad2d8bce10d7e8a589ee6dc53"),
    (370, "src/test/regress/sql/collate.icu.utf8.sql", "test1", "icu",
     "4f4e1f1e2be32b9aaa9957ada2db7848fa8524578080aa6abec71637c1ca30ba",
     "4484e5a69a18f9719c491b1f1318c05b985a2ce698212d20ebc1b7b606b047dc"),
    (362, "src/test/regress/sql/collate.linux.utf8.sql", "test0", "libc",
     "829823b1365c6abfa7f762ceffc8067e78d71b55a9c99809c453d858911fc2f6",
     "d70a6c2868bb49a01b853b5b895b5d9b4973ff753451744ce51b6e900b87ecbd"),
    (371, "src/test/regress/sql/collate.linux.utf8.sql", "test1", "lc_collate+lc_ctype",
     "5570154e97e1729c163430bc11c82a66633ab49382991c5e3ac64cec4727931b",
     "45a719fc5e6ae287181ee2db47327eff71333d89386639a5a480c0b5fdfe27fc"),
]


def programs():
    paths = {source: path for source, path, _ in vendored_sources()}
    for line, source, name, mode, raw_hash, canonical_hash in PINS:
        text = paths[source].read_text()
        raw, = (text[a:b] for kind, a, b in source_spans(text)
                if kind == "sql" and text.count("\n", 0, a) + 1 == line)
        assert hashlib.sha256(raw.encode()).hexdigest() == raw_hash
        printed = canonical(raw)
        assert hashlib.sha256(printed.encode()).hexdigest() == canonical_hash
        yield name, mode, raw, printed


BEGIN = "BEGIN; SET LOCAL search_path TO public; "
DATABASE = """
SELECT json_build_object('database',datname,'encoding',pg_encoding_to_char(encoding),
    'provider',datlocprovider,'collate',datcollate,'ctype',datctype,'icu',daticulocale)
  FROM pg_database WHERE datname=current_database()
"""
PROBE = """
CREATE COLLATION provider_probe (provider=icu, locale='C');
SELECT json_build_object('canonical',colliculocale,'version',pg_collation_actual_version(c.oid))
  FROM pg_collation c JOIN pg_namespace n ON n.oid=c.collnamespace
  WHERE nspname='public' AND collname='provider_probe';
ROLLBACK;
"""
ROW = """
SELECT json_build_object('oid', c.oid::bigint, 'schema', n.nspname, 'name', collname,
    'owner',pg_get_userbyid(collowner), 'locale',json_build_object(
    'encoding',CASE WHEN collencoding>=0 THEN pg_encoding_to_char(collencoding) END,
    'provider',collprovider,'collate',collcollate,'ctype',collctype,'icu',colliculocale,
    'rules',collicurules,'deterministic',collisdeterministic,'version',collversion))
  FROM pg_collation c JOIN pg_namespace n ON n.oid=c.collnamespace
  WHERE nspname='public' AND collname='{name}';
ROLLBACK;
"""


def inventory(pg):
    assert native(pg, "SHOW server_version_num") == "160015"
    db = json.loads(native(pg, DATABASE))
    assert (db["collate"], db["ctype"], db["provider"], db["encoding"]) == ("C", "C", "c", "UTF8")
    assert native(pg, "SHOW is_superuser") == "on"
    names = dict(database=db["database"], actor=native(pg, "SELECT current_user"), superuser=True,
                 schemas=["public"], usable=["public"], writable=["public"], searchPath=["public"],
                 creationSchema="public")
    observed = json.loads(native(pg, BEGIN + PROBE))
    provider = dict(provider="i", collate=None, ctype=None, icu="C", rules=None,
                    canonicalIcu=observed["canonical"], actualVersion=observed["version"],
                    encodingCompatible=True, loadError=None)
    assert provider["canonicalIcu"] and provider["actualVersion"]
    return db, names, provider


def observe(pg, sql, name):
    cmd = BEGIN + sql.rstrip(";") + "; "
    row = json.loads(native(pg, cmd + ROW.format(name=name)))
    assert row["oid"] >= 16384
    # The supplied allocator chooses the formal identifier. Transaction-local
    # backend OIDs are not reproducible, so compare every other attribute.
    row["oid"] = 20000
    native(pg, cmd + sql.rstrip(";") + "; ROLLBACK;", "42710")
    return row


def variants(name, mode, db, names, provider, row):
    facts = [provider] if mode == "icu" else []
    state = dict(names=names, encoding=db["encoding"], closedNames=[name],
                 rows=[], providers=facts, fresh=[20000])

    def context(database=db, **updates):
        return dict(tables=[], plpgsqlDatabaseLocale=database,
                    collationDefinitionState={**state, **updates})

    yield {"tables": []}, "open", None
    yield context(), "create", {**state, "rows": [row], "fresh": []}
    yield context(rows=[row], fresh=[20001]), "duplicate", None
    yield context({**db, "database": "other"}), "guard", None
    yield context({**db, "collate": "C'"}), "guard", None
    yield context(closedNames=[]), "guard", None
    yield context(fresh=[]), "guard", None
    yield context(names={**names, "searchPath": []}), "guard", None
    if mode == "icu":
        yield context(providers=[]), "guard", None
        yield context(providers=[{**provider, "actualVersion": None}]), "guard", None


COMMANDS = {
    "icu": "(provider = icu, locale = 'C')",
    "libc": "(locale = 'C')",
    "lc_collate+lc_ctype": "(lc_collate = 'C', lc_ctype = 'C')",
}


def verify(path, name, mode, sql, schema, kind, expected):
    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    for tier in ("contract", "checked"):
        result = invoke(["--assurance", tier, *flags], stdin=sql)
        value = json.loads(result.stdout)
        if kind == "open":
            status = "valid" if tier == "contract" else "checked"
            assert value["outputColumns"] == [], value
            assert value["externalConditions"] and "staticContract" not in value
        elif kind == "create":
            status = "valid" if tier == "contract" else "checked"
            assert value.get("outputCollationDefinitionState") == expected, value
        else:
            assert "outputCollationDefinitionState" not in value
            if kind == "duplicate":
                status = "invalid" if tier == "contract" else "rejected"
                assert value["diagnostic"]["code"] == "postgresql.42710", value
            else:
                status = "unsupported"
                assert value["diagnostic"]["code"] == "plpgsql_dynamic_sql", value
        assert (value["status"], result.returncode) == (status, EXIT_CODES[status]), value
        if kind == "open":
            contract = value["inlineTransition"]["requirements"]
            assert (contract["kind"], contract["stage"], contract["target"], contract["mode"]) == (
                "database-locale", "inline-execution", name, mode)
            assert contract["obligations"] and contract["conditions"]
        else:
            assert "staticContract" not in value, value
        if kind in {"create", "duplicate"}:
            assert value["dynamicCollation"] == dict(
                target=name, mode=mode, sql=f"CREATE COLLATION {name} {COMMANDS[mode]};")
            assert value["externalConditions"]
        else:
            assert "dynamicCollation" not in value
        if tier == "contract":
            body = value
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    entry, = json.loads(typed.stdout)["statements"]
    compilation = entry["static"]["inlineCompilation"]
    assert (compilation["stage"], compilation["status"]) == ("plpgsql-inline-compilation", "valid")
    assert entry["static"] == {**body, "inlineCompilation": compilation}, entry


def exercise(pg, path):
    db, names, provider = inventory(pg)
    native_outcomes = guards = 0
    for name, mode, raw, printed in programs():
        for sql in (raw, printed):
            row = observe(pg, sql, name)
            for schema, kind, expected in variants(name, mode, db, names, provider, row):
                verify(path, name, mode, sql, schema, kind, expected)
                if kind in {"create", "duplicate"}:
                    native_outcomes += 1
                else:
                    guards += 1
        # Changing the lookup invalidates the expression proof. Never execute mutations.
        changed = raw.replace("current_database()", "current_schema()")
        assert changed != raw
        for sql in (changed, canonical(changed)):
            verify(path, name, mode, sql, {"tables": []}, "guard", None)
            guards += 1
    return native_outcomes, guards


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        calls, guards = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked four database locale DO blocks, {calls} native outcomes and {guards} open or excluded forms.")


if __name__ == "__main__":
    main()
