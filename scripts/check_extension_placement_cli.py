#!/usr/bin/env python3
"""Check ALTER EXTENSION SET SCHEMA using the existing extension snapshot."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import check_object_prerequisites_cli as fixture
from check_assurance_cli import EXE
from check_object_dependencies_cli import paired
from check_partial_moves_cli import native
from check_postgresql_grammar_cli import require

base = fixture.base
NAMES = ["witness_1", "plpgsql", "missing"]
TARGETS = ["app", "witness_1", "mine", "inside_ext", "missing", "pg_catalog"]


def snapshot(db):
    state = base.read(db, """
        SELECT json_build_object('database',current_database(),'actor',current_user,'superuser',rolsuper,
          'databaseCreate',has_database_privilege(current_database(),'CREATE'),
          'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY oid),
          'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY oid),
          'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY oid),
          'searchPath',current_schemas(true),'creationSchema',current_schema())
        FROM pg_roles WHERE rolname=current_user""")
    state.update(packages=[], closedPackages=[], closedObjects=[])
    state["installed"] = base.read(db, """
        SELECT json_agg(json_build_object('name',extname,'owner',pg_get_userbyid(extowner),
          'schema',nspname,'version',extversion,'relocatable',extrelocatable,
          'comment',obj_description(e.oid,'pg_extension'),'config',e.extconfig,'requires',
          ARRAY(SELECT t.extname FROM pg_depend d JOIN pg_extension t ON t.oid=d.refobjid
             WHERE d.classid='pg_extension'::regclass AND d.objid=e.oid
               AND d.refclassid='pg_extension'::regclass AND d.deptype='n')) ORDER BY e.oid)
        FROM pg_extension e JOIN pg_namespace n ON e.extnamespace=n.oid""")
    for installed in state["installed"]:
        require(installed["config"] is None, "unreviewed configuration tables")
        installed["config"] = []
    state["objects"] = db.execute("""
        SELECT json_agg(json_build_object('object',json_build_object('catalog','pg_namespace',
           'oid',n.oid::bigint,'name',nspname,'schema',null,'owner',pg_get_userbyid(nspowner),
           'relkind',null,'columns',ARRAY[]::text[]),'extension',e.extname,
           'acl',CASE WHEN nspacl IS NULL THEN '[]'::json
             ELSE json_build_array(json_build_object('subId',0,'items',nspacl::text[])) END,
           'initialAcl',coalesce((SELECT json_agg(json_build_object('subId',objsubid,'items',initprivs::text[]))
             FROM pg_init_privs WHERE classoid='pg_namespace'::regclass AND objoid=n.oid AND privtype='e'),'[]'))
           ORDER BY n.oid)
        FROM pg_namespace n LEFT JOIN pg_depend d ON d.classid='pg_namespace'::regclass AND d.objid=n.oid
          AND d.refclassid='pg_extension'::regclass AND d.deptype='e'
        LEFT JOIN pg_extension e ON d.refobjid=e.oid WHERE nspname=ANY(%s)""", (TARGETS,)).fetchone()[0]
    return state


def replay(db, args, path, role, with_extension, results):
    state = snapshot(db)
    schema = dict(tables=[], extensionState=state)
    texts = [f"ALTER EXTENSION {e} SET SCHEMA {dst}" for e in NAMES for dst in TARGETS]
    for i, (q, c, row) in enumerate(paired(args, path, schema, texts)):
        code = native(db, q)
        case = role, with_extension, q, c, code
        require(code == native(db, c), case)
        # A relocation to a different schema still needs the physical dependency scan.
        pending = with_extension and "EXTENSION witness_1 " in q and (
            (role is None and code == "00000" and not q.endswith(" witness_1")))
        expected = "unsupported" if args.baseline or pending else ("valid" if code == "00000" else "invalid")
        require(row["status"] == expected, (case, expected, row))
        if not pending:
            results.append(case)
        if expected == "unsupported":
            require("refutation" not in row and "catalogUnchanged" not in row, case)
            continue
        require(row["externalConditions"] and "outputNamespaces" not in row, case)
        if code == "00000":
            require(row["catalogUnchanged"] and row["outputColumns"] == [], case)
            for sql in (q, c):
                with db.transaction(force_rollback=True):
                    db.execute(sql)
                    require(snapshot(db) == state, (case, "changed extension"))
        else:
            require(row["diagnostic"]["code"] == "postgresql." + code and
                    row["refutation"] == "extension-placement", (case, row))
        if i in (0, 1, 3, 6, 11, 12):
            for sql in (q, c):
                base.checked_report(args.binary, path, sql, row)
    if with_extension and role is None:
        for context, text in [
            (schema, "ALTER EXTENSION witness_1 SET SCHEMA pg_temp"),
            (dict(schema, objectOwners={}), texts[1]),
            (dict(schema, extensionState=dict(state, objects=[])), texts[3]),
            (dict(schema, extensionState=dict(state, installed=2*state["installed"])), texts[6]),
        ]:
            row, = base.typed(args.binary, path, [text], context)
            require(row["static"]["status"] == "unsupported", (text, row["static"]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    results = []
    with TemporaryDirectory() as tmp, fixture.local(args.local_bin) as db:
        path = Path(tmp) / "extension.json"
        db.execute("CREATE ROLE reader; CREATE ROLE owner_role; CREATE SCHEMA app; CREATE SCHEMA witness_1;"
                   "CREATE SCHEMA mine AUTHORIZATION reader; CREATE SCHEMA inside_ext")
        for installed in (False, True):
            with db.transaction(force_rollback=True):
                if installed:
                    db.execute("CREATE EXTENSION witness_1 SCHEMA witness_1;"
                               "ALTER EXTENSION witness_1 ADD SCHEMA inside_ext")
                for role in (None, "reader", "owner_role"):
                    with db.transaction(force_rollback=True):
                        if role == "owner_role" and installed:
                            db.execute("ALTER ROLE owner_role SUPERUSER; DROP EXTENSION witness_1;"
                                       "CREATE SCHEMA inside_ext; SET LOCAL ROLE owner_role;"
                                       "CREATE EXTENSION witness_1 SCHEMA witness_1; RESET ROLE;"
                                       "ALTER ROLE owner_role NOSUPERUSER")
                        if role:
                            db.execute(f"SET LOCAL ROLE {role}")
                        replay(db, args, path, role, installed, results)
    counts = dict(sorted(Counter(r[-1] for r in results).items()))
    require(len(results) == 105 and counts == {
        "00000": 3, "0A000": 8, "3F000": 9, "42501": 30, "42704": 54, "55000": 1,
    } and base.digest(results) == "cdb81e2ffbb17c2b9a302ed19948d625e162f298602ef7a49c11542266520ef2",
            ("extension placement drift", counts, base.digest(results)))
    print("Extension placement", len(results), counts, base.digest(results))


if __name__ == "__main__":
    main()
