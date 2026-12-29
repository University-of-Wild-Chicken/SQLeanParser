#!/usr/bin/env python3
"""Verify utility input rejections, role defaults and no-op PL/pgSQL updates.

Both spellings of each pinned command run in their own rollback-only backend
on PostgreSQL 16.15. A richer input must not inherit the standalone premises.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import initial_packages as stock
from check_domain_production_pairs_cli import typed, digest as tree_hash
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import fingerprint
from check_initial_extension_opclass_cli import arguments
from check_initial_routine_options_cli import assurance
from check_initial_type_inputs_cli import files as dictionaries
from check_initial_utility_environment_cli import files
from check_postgresql_bootstrap_cli import sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

CASES = [
    ("CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=unverified_file)", "F0000"),
    ("CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=custom)", "F0000"),
    ("CREATE TEXT SEARCH DICTIONARY lexi (template=pg_catalog.simple,accept=off,stopwords='not_installed')", "F0000"),
    ("CREATE TEXT SEARCH DICTIONARY dict_second (stopwords=missing_list,template=simple,accept=true)", "F0000"),
    ("CREATE USER fresh VALID UNTIL 'localtime'", "22007"),
    ("CREATE ROLE expiring VALID UNTIL 'LOCALTIME'", "22007"),
    ("CREATE USER another VALID UNTIL 'LocalTime'", "22007"),
    ("ALTER ROLE CURRENT_USER SET auto_explain.bogus = 'granted'", "00000"),
    ("ALTER ROLE CURRENT_USER SET auto_explain.sample = 'a=b'", "00000"),
    ("ALTER ROLE SESSION_USER SET auto_explain.another = 'two words'", "00000"),
    ("ALTER USER sqlean_test SET auto_explain.note = 'can''t'", "00000"),
    ("ALTER EXTENSION plpgsql UPDATE", "00000"),
    ("ALTER EXTENSION plpgsql UPDATE TO '1.0'", "00000"),
]
RICH = "ec3706118592afe85c789f8dcfd7f7392d0f171636ce9ceb50de9e19177af478"
OBLIGATIONS = "a8c5668961ce38b872cf0d97aeb8821124e22d947cdf0deed0b8775def721bee"
PAIRS = "7e820cacdab3242736849acb2ea70a5f4ca3061220b83bcc7723a69173fae8d6"
TREES = "b675c44d8e5e98017cf361e78a6910c7be06f7cdcf4f58a6459c6c373d70d4aa"


def extension(db):
    row, = db.execute("""
        SELECT extname, pg_get_userbyid(extowner), extnamespace::regnamespace::text, extversion,
               extrelocatable, obj_description(oid,'pg_extension'), extconfig, extcondition,
               (SELECT default_version FROM pg_available_extensions WHERE name=extname),
               EXISTS(SELECT FROM pg_depend WHERE classid='pg_extension'::regclass
                       AND objid=e.oid AND refclassid='pg_extension'::regclass AND deptype='n')
        FROM pg_extension e
    """).fetchall()
    require(row[0] == "plpgsql" and row[3] == row[8] and row[6:8] == (None, None) and not row[9], row)
    return dict(name=row[0], owner=row[1], schema=row[2], version=row[3], relocatable=row[4],
                comment=row[5], config=[], requires=[])


def observe(db, sql):
    import psycopg
    prior = extension(db)
    require(not db.execute("SELECT * FROM pg_db_role_setting").fetchall(), "preexisting defaults")
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            rows = db.execute("""
                SELECT setdatabase, setrole::regrole::text, setconfig FROM pg_db_role_setting
            """).fetchall()
            require(extension(db) == prior, "unexpected extension delta")
            if rows:
                (oid, role, config), = rows
                require(oid == 0 and role == "sqlean_test" and len(config) == 1, rows)
                return "00000", dict(database=None, role=role, values=[config[0].split("=", 1)])
            return "00000", prior
    except psycopg.Error as exc:
        return exc.sqlstate, None


def check_state(doc, tree, code, effect):
    if code == "F0000":
        opts = tree["searchDefinition"]["command"]["options"]
        value, = [o["value"] for o in opts if o["name"] == "stopwords"]
        file = value["name"]["parts"][0] if "name" in value else value["string"]["value"]
        require(doc["utilityState"]["kind"] == "missing-stop-list" and
                doc["utilityState"]["file"] == file + ".stop", doc)
    elif code == "22007":
        target = tree["roleDDL"]["command"]["edit"]["declaration"]["target"]
        require(doc["utilityState"]["kind"] == "invalid-expiration" and
                doc["utilityState"]["role"] == target["named"]["name"], doc)
    elif "roleDDL" in tree:
        plan = doc["roleTransition"]
        require(not plan["additionalRoles"] and plan["edits"] == dict(defaults=[effect], removed=[],
                written=[], addedGrants=[], removedGrants=[]), plan)
    else:
        plan = doc["packageAction"]
        require(doc["catalogUnchanged"] and plan["before"] == plan["after"] == [effect] and
                plan["controlAvailable"] and plan["paths"] == [["plpgsql", [effect["version"]]]], plan)


def check(args, path):
    sqls = [q for q, _ in CASES]
    empty = {"tables": []}
    source = typed(args.binary, path, sqls, empty)
    canon = [s["canonical"] for s in source]
    pairs = [(code, q, c) for (q, code), c in zip(CASES, canon, strict=True)]
    require(fingerprint(pairs) == PAIRS and tree_hash([s["ast"] for s in source]) == TREES,
            "changed utility pairs or trees")
    printed = typed(args.binary, path, canon, empty)
    fresh = typed(args.binary, path, sqls, None)
    rich = typed(args.binary, path, sqls + canon, dict(empty, rawModeVariables=["v"]))
    require(tree_hash([r["static"]["staticContract"] for r in source]) == OBLIGATIONS,
            "changed symbolic input obligations")
    require(tree_hash([r["static"] for r in rich[:len(pairs)]]) == RICH,
            "changed richer-input fallback")
    path.write_text(json.dumps(empty))
    records = []
    with local_cluster(args.local_bin) as pg:
        stock.check_installation(pg)
        dictionaries(pg)
        files(pg)
        for i, (code, sql, rendered) in enumerate(pairs):
            a, b = source[i], printed[i]
            doc, tree = a["static"], a["ast"]
            ok = code == "00000"
            require(tree == b["ast"] == fresh[i]["ast"] and rendered == b["canonical"] and
                    doc == b["static"] and doc["status"] == fresh[i]["static"]["status"] ==
                    ("valid" if ok else "invalid") and doc["externalConditions"], sql)
            for j, text in enumerate((sql, rendered)):
                fallback = rich[i + j * len(pairs)]["static"]
                require(fallback["status"] == "unsupported" and fallback == rich[i]["static"]
                        and not {"utilityState", "packageAction", "roleTransition"}.intersection(fallback), text)
                if not ok:
                    require(doc["utilityState"]["priorDiagnostic"] == fallback["diagnostic"] and
                            doc["diagnostic"]["code"] == fresh[i]["static"]["diagnostic"]["code"] ==
                            "postgresql." + code and doc["utilityState"]["sqlstate"] == code, text)
                require(assurance(args.binary, text, "contract", path) == doc, text)
                checked = assurance(args.binary, text, "checked", path)
                require(checked["status"] == ("checked" if ok else "rejected") and all(
                    doc.get(k) == checked.get(k) for k in ("diagnostic", "staticContract", "utilityState",
                    "packageAction", "roleTransition", "catalogUnchanged", "externalConditions")), text)
                with stock.fresh(pg) as db:
                    observed, effect = observe(db, text)
                require(code == observed, (text, code, observed))
                check_state(doc, tree, code, effect)
            records.append(dict(sqlSha256=sha(sql), canonicalSha256=sha(rendered), sqlstate=code,
                                status=doc["status"], staticSha256=tree_hash(doc)))
    return records


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = check(args, Path(tmp) / "schema.json")
    report = dict(serverVersion=160015, pairsSha256=PAIRS, treesSha256=TREES,
                  richerSha256=RICH, obligationsSha256=OBLIGATIONS,
                  binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                  counts=Counter(r["sqlstate"] for r in records), records=records)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"Verified {len(records)} dictionary, role and extension pairs with richer-input controls.")


if __name__ == "__main__":
    main()
