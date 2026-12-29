#!/usr/bin/env python3
"""Check CREATE privilege and membership precedence on ALTER EXTENSION SET SCHEMA."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_extension_placement_cli import base, fixture, native, paired, snapshot
from check_postgresql_grammar_cli import require


SETUP = """
CREATE ROLE ext_owner SUPERUSER;
CREATE ROLE delegate;
CREATE ROLE "grant=s/""r";
CREATE ROLE "PUBLIC";
GRANT ext_owner TO delegate;
GRANT "grant=s/""r" TO ext_owner;
CREATE SCHEMA witness_1 AUTHORIZATION ext_owner;
CREATE SCHEMA inside_ext AUTHORIZATION "grant=s/""r";
CREATE SCHEMA app;
SET LOCAL ROLE ext_owner;
CREATE EXTENSION witness_1 SCHEMA witness_1;
ALTER EXTENSION witness_1 ADD SCHEMA inside_ext;
RESET ROLE;
ALTER ROLE ext_owner NOSUPERUSER
"""
# Include both the default ACL (no row) and a stored ACL with zero items.
GRANTS = {
    "default": None,
    "empty": "",
    "usage": "GRANT USAGE ON SCHEMA witness_1,inside_ext TO ext_owner",
    "direct": "GRANT CREATE ON SCHEMA witness_1,inside_ext TO ext_owner",
    "options": "GRANT ALL ON SCHEMA witness_1,inside_ext TO ext_owner WITH GRANT OPTION",
    "public": "GRANT CREATE ON SCHEMA witness_1,inside_ext TO PUBLIC",
    "named": 'GRANT CREATE ON SCHEMA witness_1,inside_ext TO "PUBLIC"',
    "inherited": 'GRANT CREATE ON SCHEMA witness_1,inside_ext TO "grant=s/""r"',
    "split": 'GRANT USAGE ON SCHEMA witness_1,inside_ext TO PUBLIC; '
             'GRANT CREATE ON SCHEMA witness_1,inside_ext TO "grant=s/""r" WITH GRANT OPTION',
    "no-inherit": 'GRANT CREATE ON SCHEMA witness_1,inside_ext TO "grant=s/""r"; '
                  'GRANT "grant=s/""r" TO ext_owner WITH INHERIT FALSE',
}
DESTINATIONS = ["witness_1", "inside_ext", "app", "pg_catalog"]


def replay(args, db, path, role, label, results):
    state = snapshot(db)
    sql = [f"ALTER EXTENSION witness_1 SET SCHEMA {dst}" for dst in DESTINATIONS]
    ctx = {"tables": [], "extensionState": state}
    for dst, (q, c, row) in zip(DESTINATIONS, paired(args, path, ctx, sql), strict=True):
        create, = db.execute("SELECT has_schema_privilege(%s,'CREATE')", (dst,)).fetchone()
        code = native(db, q)
        case = (label, role, q, c, create, code)
        require(code == native(db, c) == (("00000" if dst == "witness_1" else "55000") if create else "42501"),
                case)
        if args.baseline:
            require(row["status"] == "unsupported", (case, row))
        else:
            if code == "00000":
                require(row["status"] == "valid" and row["catalogUnchanged"] and row["outputColumns"] == [], case)
                for text in (q, c):
                    with db.transaction(force_rollback=True):
                        db.execute(text)
                        require(snapshot(db) == state, case)
            else:
                require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                        and row["refutation"] == "extension-placement", (case, row))
            require(row["externalConditions"] and "outputNamespaces" not in row, case)
            if dst == "witness_1":
                for text in (q, c):
                    base.checked_report(args.binary, path, text, row)
        results.append(case)
    if label == "default" and role == "ext_owner":
        member, = (x for x in state["objects"] if x["object"]["name"] == "witness_1")
        for item in ['"bad=UC/owner', '=C*/owner', 'other=Q/owner', 'other=U/x/y', 'n=UC/']:
            member["acl"] = [{"subId": 0, "items": [item]}]
            control, = base.typed(args.binary, path, sql[:1], ctx)
            require(control["static"]["status"] == "unsupported", (item, control["static"]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    results = []
    with TemporaryDirectory() as tmp, fixture.local(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        db.execute(SETUP)
        for label, sql in GRANTS.items():
            with db.transaction(force_rollback=True):
                if sql is not None:
                    db.execute('REVOKE ALL ON SCHEMA witness_1 FROM ext_owner; '
                               'REVOKE ALL ON SCHEMA inside_ext FROM "grant=s/""r"')
                if sql:
                    db.execute(sql)
                for role in ("ext_owner", "delegate"):
                    with db.transaction(force_rollback=True):
                        db.execute(f"SET LOCAL ROLE {role}")
                        replay(args, db, path, role, label, results)
    counts = dict(sorted(Counter(r[-1] for r in results).items()))
    require(len(results) == 80 and counts == {'00000': 12, '42501': 56, '55000': 12}
            and base.digest(results) == "0feb3ac9fd756b8da782a98ae3b6cc6c16d23eaeda8793a6cd4cf5d6e7bd8ec0",
            ("PostgreSQL replay drift", counts, base.digest(results)))
    print("Schema CREATE for extension placement", len(results), counts, base.digest(results))


if __name__ == "__main__":
    main()
