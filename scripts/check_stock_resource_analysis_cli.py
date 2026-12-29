#!/usr/bin/env python3
"""Check auto-configuration spelling and a literal C module in a disposable PostgreSQL cluster."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance
from check_stock_routine_entry_cli import MODES, SOURCE, check_items, reviewed

RICH = "9fa8283dbc7d0b36d4133be469f8cbbad319383f67e8ea67aeda36db7d68a95e"


def observe(db, setting, definition):
    import psycopg
    before = db.execute("SHOW work_mem").fetchone()
    db.execute("ALTER SYSTEM SET application_name = 'preserve_me'")
    try:
        db.execute("ALTER SYSTEM SET work_mem = '4MB'")
        db.execute(setting)
        entries = db.execute("""
            SELECT name,setting FROM pg_file_settings
            WHERE sourcefile = current_setting('data_directory') || '/postgresql.auto.conf'
            AND error IS NULL ORDER BY seqno""").fetchall()
        require(entries == [("application_name", "preserve_me"), ("work_mem", "12MB")]
                and db.execute("SHOW work_mem").fetchone() == before, entries)
    finally:
        db.execute("ALTER SYSTEM RESET ALL")
    # This is the literal template spelling. Never substitute or load the fixture library.
    try:
        with db.transaction(force_rollback=True):
            db.execute(definition)
    except psycopg.Error as error:
        require(error.sqlstate == "58P01" and '"%s"' in error.diag.message_primary, error.sqlstate)
        return dict(entries=entries, declaration=error.sqlstate, sessionUnchanged=True)
    raise AssertionError("unexpected literal module")


def check(args, path):
    rows = reviewed([125, 126])
    with local_cluster(args.local_bin) as db:
        lib = args.local_bin.parent / "lib"
        data = Path(db.execute("SHOW data_directory").fetchone()[0])
        require(db.execute("SHOW dynamic_library_path").fetchone() == ("$libdir",) and
                all(p.is_dir() and not any("%" in child.name for child in p.iterdir()) for p in (lib, data)),
                "module absence not established")
        a, b = [observe(db, rows[125][form], rows[126][form]) for form in ("source", "canonical")]
        require(a == b, (a, b))
    checks, profiles = 0, {}
    for mode, schema in MODES.items():
        for form in ("source", "canonical"):
            result = check_items(args.binary, path, mode, rows, form)
            if mode == "rich":
                require(fingerprint(result) == RICH, ("changed richer catalog", form))
                continue
            for (i, row), static in zip(rows.items(), result, strict=True):
                require(static["priorDiagnostic"]["code"] == row["open"][mode+".outer"], i)
                facts = static["resourceAnalysis"]
                if i == 125:
                    require(static["status"] == "valid" and not static["catalogUnchanged"]
                            and facts["kilobytes"] == 12288 and not facts["sessionChanged"]
                            and facts["append"] == [list(a["entries"][-1])]
                            and ("staticContract" in static) == (mode == "explicit"), static)
                else:
                    require(static["status"] == "invalid" and static["diagnostic"]["code"] == "postgresql.58P01"
                            and facts == dict(stage="c-validator", file="%s", symbol="sqlean_raw_parse",
                                              validatorOid=2247, schema="pg_temp", name="raw_accept",
                                              inputOids=[25], resultOid=2278), static)
                for tier in ("contract", "checked"):
                    direct = assurance(args.binary, row[form], tier, path if schema else None)
                    expected = static["status"] if tier == "contract" else ("checked" if i == 125 else "rejected")
                    require(direct["status"] == expected and direct["resourceAnalysis"] == facts
                            and direct.get("diagnostic") == static.get("diagnostic")
                            and direct["externalConditions"] == static["externalConditions"], (i, tier))
                    checks += 1
        profiles[mode] = dict(resolved=0 if mode == "rich" else 2, retained=2 if mode == "rich" else 0)
    require(checks == 16, checks)
    return dict(binarySha256=digest(args.binary), driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), pairs=len(rows), openStatementsSha256=SOURCE,
                observations=a, profiles=profiles, assuranceChecks=checks)


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as temp:
        summary = check(args, Path(temp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(summary, sort_keys=True, indent=2) + "\n")
    print(summary["pairs"], "pairs,", summary["assuranceChecks"], "direct checks")
