#!/usr/bin/env python3
"""Check current_catalog formatting and current-owner/absent-role proofs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_database_ddl_cli import snapshot
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources

MISSING = "regress_priv_group2"
OWNER = "sqlean_test"
PINS = {
    MISSING: ("ce15033ce41385493032efa5cc8bec4013c1c5b4bae85537c2e9f8f10c1a3159",
              "93aa822e2443250ad9b368f058a9624e2c5a1d80980dc28ba5e57609f7e17ba9"),
    OWNER: ("01c2ac19eb412801ec3d777547759f30004c420b951ef6da7c07d7351a4abdeb",
            "7143b9fc796e26b2cef20827f00e04de2181c331b3c7d2803186fcb4df5df340"),
}


def source():
    paths = {source: path for source, path, _ in vendored_sources()}
    text = paths["src/test/regress/sql/privileges.sql"].read_text()
    raw, = (text[a:b] for kind, a, b in source_spans(text)
            if kind == "sql" and text.count("\n", 0, a) + 1 == 1479)
    assert hashlib.sha256(raw.encode()).hexdigest() == PINS[MISSING][0]
    assert raw.count(MISSING) == 1
    return raw


def setup(pg):
    assert native(pg, "SHOW server_version_num") == "160015"
    assert native(pg, "SHOW quote_all_identifiers") == "off"
    context = snapshot(pg, None)
    del context["application"]
    sc = context["schemaState"]
    assert sc["currentUser"] == sc["sessionUser"] == OWNER
    assert MISSING not in sc["roles"] and "pg_monitor" in sc["roles"]
    db = context["roleCatalog"]["settings"]["databaseInfo"]
    entry, = (d for d in db["entries"] if d["name"] == db["current"])
    assert entry["owner"] == OWNER and db["current"] == "postgres"
    return context


def observe(pg, sql, target):
    # The only controls are an absent recipient and the verified current owner.
    # No transfer to another role is ever issued, even in the private cluster.
    assert hashlib.sha256(sql.encode()).hexdigest() in PINS[target]
    assert native(pg, f"""SELECT pg_get_userbyid(datdba)='{OWNER}'
        AND NOT EXISTS (SELECT FROM pg_roles WHERE rolname='{MISSING}')
        FROM pg_database WHERE datname=current_catalog""") == "t"
    command = native(pg, f"SELECT format('ALTER DATABASE %I OWNER TO {target}', current_catalog)")
    row = "SELECT row_to_json(d) FROM pg_database d WHERE datname=current_catalog;"
    rollback = "ROLLBACK TO SAVEPOINT command;" if target == MISSING else ""
    result = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=0", "-v", "VERBOSITY=verbose"],
                            input=(f"BEGIN; {row} SAVEPOINT command; {sql.rstrip(';')}; "
                                   f"{rollback} {row} ROLLBACK;"),
                            text=True, capture_output=True, timeout=30)
    assert not result.returncode, result
    before, after = map(json.loads, result.stdout.splitlines())
    assert before == after
    errors = re.findall(r"(?m)^ERROR:  ([A-Z0-9]{5}):", result.stderr)
    if target == MISSING:
        assert errors == ["42704"] and f'role "{target}" does not exist' in result.stderr
        assert f'CONTEXT:  SQL statement "{command}"' in result.stderr
    else:
        assert target == OWNER and not errors
    return command


def guards(context):
    roles = context["roleCatalog"]
    settings = roles["settings"]
    db = settings["databaseInfo"]
    yield dict(tables=[], schemaState=context["schemaState"])
    yield dict(tables=[], roleCatalog=roles)
    yield {**context, "roleCatalog": {k: v for k, v in roles.items() if k != "settings"}}
    for inventory in ({**db, "current": "absent"}, {**db, "entries": []}):
        yield {**context, "roleCatalog": {**roles, "settings": {**settings, "databaseInfo": inventory}}}
    yield {**context, "unexpected": True}


def verify(path, target, sql, schema, kind, command=None):
    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    for tier in ("contract", "checked"):
        result = invoke(["--assurance", tier, *flags], stdin=sql)
        value = json.loads(result.stdout)
        if kind == "open" and target == MISSING:
            status = "invalid" if tier == "contract" else "rejected"
            assert value["diagnostic"]["code"] == "postgresql.42704", value
            assert value["externalConditions"] and "staticContract" not in value
        elif kind == "unchanged":
            status = "valid" if tier == "contract" else "checked"
            assert value["catalogUnchanged"] and value["outputColumns"] == []
        else:
            assert "catalogUnchanged" not in value
            if kind == "absent":
                status = "invalid" if tier == "contract" else "rejected"
                assert value["diagnostic"]["code"] == "postgresql.42704", value
            else:
                status = "unsupported"
                assert value["diagnostic"]["code"] == "plpgsql_dynamic_sql", value
        assert (value["status"], result.returncode) == (status, EXIT_CODES[status]), value
        if kind == "open":
            contract = value["inlineTransition"]["requirements"] if target == MISSING else value["staticContract"]
            assert (contract["kind"], contract["stage"], contract["targetRole"]) == (
                "current-database-owner", "inline-execution", target)
            assert contract["conditions"] and contract["obligations"]
        else:
            assert "staticContract" not in value
        if kind in {"unchanged", "absent"}:
            assert value["dynamicDatabase"] == dict(stage="inline-execution", database="postgres",
                targetRole=target, owner=OWNER, sql=command)
            assert value["externalConditions"]
        else:
            assert "dynamicDatabase" not in value
        if tier == "contract":
            body = value
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    entry, = json.loads(typed.stdout)["statements"]
    compilation = entry["static"]["inlineCompilation"]
    assert (compilation["stage"], compilation["status"]) == ("plpgsql-inline-compilation", "valid")
    assert entry["static"] == {**body, "inlineCompilation": compilation}, entry


def exercise(pg, path):
    context = setup(pg)
    source_sql = source()
    calls = controls = 0
    for target in (MISSING, OWNER):
        raw = source_sql.replace(MISSING, target)
        for sql in (raw, canonical(raw)):
            command = observe(pg, sql, target)
            verify(path, target, sql, context, "absent" if target == MISSING else "unchanged", command)
            calls += 1
            verify(path, target, sql, {"tables": []}, "open")
            controls += 1
            for schema in guards(context):
                verify(path, target, sql, schema, "guard")
                controls += 1
    # An actual transfer, or changing the format string or projected value,
    # is deliberately outside the certificate. Check these without execution.
    for changed in (source_sql.replace(MISSING, "pg_monitor"), source_sql.replace("%I", "%s"),
                    source_sql.replace("current_catalog", "current_schema")):
        assert changed != source_sql
        for sql in (changed, canonical(changed)):
            verify(path, None, sql, context, "guard")
            controls += 1
    assert calls == 4
    return calls, controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        calls, controls = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked database-owner formatting with {calls} native outcomes and {controls} controls.")


if __name__ == "__main__":
    main()
