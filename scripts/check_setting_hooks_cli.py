#!/usr/bin/env python3
"""Compare stock USERSET string checks with PostgreSQL 16.15 and incomplete snapshots."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_initial_database_transitions_cli import local_cluster
from check_named_identity_effects_cli import check_plan
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired
from check_stock_settings_cli import compare, observe
from check_vendored_guc_contracts import snapshot, targets, with_hooks
from check_vendored_postgresql_cli import collect

ORIGINAL = [
    "SET restrict_nonsystem_relation_kind TO 'foreign-table';",
    "set restrict_nonsystem_relation_kind to 'view';",
    "SET createrole_self_grant = 'set, inherit';",
    "SET default_table_access_method = '';",
    "SET default_table_access_method = 'btree';",
    "SET default_table_access_method = 'heap';",
    "SET default_tablespace TO pg_global;",
    "SET default_tablespace TO 'pg_default';",
    "SET default_tablespace TO '';",
    "SET lc_numeric = 'C';",
]
GUARDS = ["SET default_tablespace TO regress_tblspace", "SET default_table_access_method TO 'heap2'",
          "SET default_table_access_method TO 'HEAP'", "SET lc_numeric = 'C.UTF-8'", "SET lc_time TO 'tr_TR'",
          "SET lc_messages = 'C'", "SET lc_numeric FROM CURRENT", "SET ROLE witness_1",
          "SET createrole_self_grant FROM CURRENT", "SET restrict_nonsystem_relation_kind = 'vïew'"]


def statements():
    require(set(ORIGINAL).issubset(collect()[2]), "stock setting sources changed")
    yield from ORIGINAL
    for key, a, b in [("createrole_self_grant", "set", "inherit"),
                      ("restrict_nonsystem_relation_kind", "view", "foreign-table")]:
        for v in ("", "  ", a, b, a.upper(), f'"{b.upper()}"', f" {a}, {b} ", f"{b},{a},{a}",
                  f'\t{a} , "{b}"', f"{a}\n,{b}", f"{a},", f",{a}", ",", f"{a}, ,{b}",
                  f'"{a},{b}"', f'"{a}"x', f'"{a}', f'"{a}""{b}"', f'" {a} "', "table", "admin", "0"):
            yield f"SET LOCAL {key} TO '{v}'"
        yield f"SET {key} TO '{a}', '{b}'"
        yield f"SET {key} TO '{a}', ''"
        yield f"SET {key} TO 1"
    for key, values in [
            ("default_table_access_method", ["", "heap", "btree", "hash", "gin", "gist", "brin", "spgist"]),
            ("default_tablespace", ["", "pg_default", "pg_global"]),
            *[(n, ["C", "POSIX"]) for n in ("lc_time", "lc_monetary", "lc_numeric")]]:
        for v in values:
            yield f"SET LOCAL {key} = '{v}'"
        yield f"SET {key} TO 'x', 'y'"
    for key in sorted({next(iter(targets(q))) for q in ORIGINAL} | {"lc_time", "lc_monetary"}):
        yield f'RESET "{key.upper()}"'
        yield f"SET SESSION {key} TO DEFAULT"


def supplied(args, db, path):
    pg = [str(args.local_bin / "psql"), "-h", db.info.host, "-U", db.info.user, "-d", db.info.dbname]
    queries = ["SET default_table_access_method = heap", "SET default_tablespace = pg_default",
               "SET lc_numeric = 'C'"]
    state = with_hooks(pg, snapshot(pg, [{"sql": q} for q in queries + ["SET ROLE NONE"]]))
    # A supplied session owns these facts. Removing an observed locale
    # leaves that hook unresolved. Negative observations must still win.
    hooks = state["hooks"]
    hooks.update(indexMethods=hooks["indexMethods"] + ["heap"], tableMethods=[], tablespaces=[], locales=[])
    for locales, expected in [([], "unsupported"), ([dict(setting="lc_numeric", spelling="C", installed=False)], "22023")]:
        hooks["locales"] = locales
        _, rows = paired(args.binary, path, dict(tables=[], sessionSettings=state), queries)
        for q, r, code in zip(queries, rows, ["55000", "22023", expected], strict=True):
            if code == "unsupported":
                require(r["status"] == code, (q, r))
            else:
                require(r["status"] == "invalid" and r["diagnostic"]["code"] == "postgresql." + code, (q, r))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    queries = list(statements())
    require(len(queries) == len(set(queries)), "duplicate hook command")
    records = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        schema = dict(tables=[])
        canonical, rows = paired(args.binary, path, schema, queries)
        sample = [(i, q, canonical[i]) for i, q in enumerate(queries) if i < len(ORIGINAL) or i % 11 == 0]
        direct(args.binary, path, sample, [rows[i] for i, _, _ in sample])
        for i, q, _ in sample:
            checked_report(args.binary, path, q, rows[i])
        for q, c, r in zip(queries, canonical, rows, strict=True):
            key, = targets(q)
            finish = "COMMIT" if q.startswith("SET LOCAL") or q in ORIGINAL else "ROLLBACK"
            result = observe(db, key, q, finish=finish)
            require(result == observe(db, key, c, finish=finish), ("hook rendering", q, c))
            compare(args, db, key, q[:3].upper() + q[3:], r, result, finish)
            records.append((q, c, finish, *result[:3]))
        forms, controls = paired(args.binary, path, schema, GUARDS)
        for q, c, r in zip(GUARDS, forms, controls, strict=True):
            if not args.baseline and q == "SET lc_messages = 'C'":
                compare(args, db, "lc_messages", q, r, observe(db, "lc_messages", q), "ROLLBACK")
                require(any("SUSET" in t for t in r["externalConditions"]), (q, r))
            elif not args.baseline and q in {GUARDS[i] for i in (0, 1, 2, 4, 6, 8)}:
                from check_setting_prerequisites_cli import idle_lookup
                idle_lookup(db, q, c, r)
            elif not args.baseline and q in {GUARDS[3], GUARDS[9]}:
                from check_initial_control_settings_cli import compact_control
                compact_control(db, q.split()[1], q, c, r)
            elif q == "SET ROLE witness_1":
                check_plan(r, q, False, "witness_1", "implicit", baseline=False)
            else:
                require(r["status"] == "unsupported", ("missing hook facts", q))
        supplied(args, db, path)
    counts = dict(sorted(Counter(x[3] for x in records).items()))
    require(len(records) == 96 and counts == {"00000": 54, "22023": 35, "55000": 7}
            and digest(records) == "af8cf40546506e47ac84c0af797eab361661594655a7557b5e5e95d17fc2425e",
            ("hook replay drift", counts, digest(records)))
    print("Setting hooks", len(records), counts, digest(records))


if __name__ == "__main__":
    main()
