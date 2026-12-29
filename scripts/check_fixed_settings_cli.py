#!/usr/bin/env python3
"""Replay stock PG16 settings that cannot be changed in a running backend."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import digest, direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require


def observe(db, sql):
    import psycopg
    db.execute("BEGIN")
    try:
        db.execute(sql)
    except psycopg.Error as exc:
        return exc.sqlstate
    finally:
        db.execute("ROLLBACK")
    raise AssertionError(("unexpected session write", sql))


def check(row, key, sql, code, baseline):
    plan = row["staticContract"]
    require(plan["operation"] == sql.split()[0] and plan["settings"] == [key]
            and plan["status"] == row["status"] and "outputSessionSettings" not in row, (sql, row))
    if baseline or not code:
        require(row["status"] == "unsupported" and plan["resolution"] == "registration"
                and plan["obligations"] and "action" not in plan, (sql, row))
        return
    require(row["status"] == "invalid" and plan["resolution"] == row["refutation"] == "stock-setting"
            and plan["key"] == key and not plan["obligations"] and "outputColumns" not in row
            and row["diagnostic"]["code"] == "postgresql." + code
            and plan["action"] == dict(kind="refuse", sqlState=code)
            and plan["conditions"] == row["externalConditions"], (sql, row))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        inventory = db.execute("""SELECT lower(name), context FROM pg_settings
            WHERE context NOT IN ('user','superuser') ORDER BY 1""").fetchall()
        require(Counter(c for _, c in inventory) == {"sighup": 95, "postmaster": 57, "internal": 18,
                                                    "backend": 2, "superuser-backend": 4}, inventory)
        cases = [(name, fmt.format(name)) for name, _ in inventory for fmt in
                 ("SET {} = 1", "SET SESSION {} TO DEFAULT", "RESET {}", "SET LOCAL {} FROM CURRENT",
                  "SET {} TO a, b")]
        path = Path(tmp) / "schema.json"
        left = typed(args.binary, path, [sql for _, sql in cases], {"tables": []})
        right = typed(args.binary, path, [r["canonical"] for r in left], {"tables": []})
        sample = list(range(0, len(cases), 47))
        direct(args.binary, path, [(i, cases[i][1], left[i]["canonical"]) for i in sample],
               [left[i]["static"] for i in sample])
        db.execute("CREATE ROLE ordinary")
        events = []
        counts = Counter()
        for (key, sql), a, b in zip(cases, left, right, strict=True):
            canonical = a["canonical"]
            require((a["ast"], a["static"], canonical) == (b["ast"], b["static"], b["canonical"]), sql)
            codes = []
            for role in ("sqlean_test", "ordinary"):
                db.execute("SET ROLE " + role)
                state = observe(db, sql)
                require(state == observe(db, canonical), (sql, canonical, role))
                codes.append(state)
                db.execute("RESET ROLE")
            events.append([sql, canonical, codes])
            code = codes[0] if codes[0] == codes[1] else None
            if not code:
                require(sql.endswith("FROM CURRENT") and codes == ["55P02", "42501"], (sql, codes))
            row = a["static"]
            if not args.baseline and not code and key == "jit_provider":
                # The idle projection fixes the privileged actor. A different
                # actor can fail the read permission check before the write.
                from check_setting_prerequisites_cli import idle_lookup
                require(row["diagnostic"]["code"] == "postgresql." + codes[0], row)
                row = idle_lookup(db, sql, canonical, row)
            check(row, key, sql, code, args.baseline)
            counts[code] += 1
        require(counts == {"55P02": 692, "22023": 170, None: 18}, counts)
        signature = digest([inventory, events])
        require(signature == "b66826ede48cccf746e18218e0c1ce557d394d21709ebb1aefac3ba689c81c13", signature)
    print("fixed settings: 176 names, 862 refusals (692 context, 170 list), 18 read controls, "
          "two roles, original and canonical, " + signature)


if __name__ == "__main__":
    main()
