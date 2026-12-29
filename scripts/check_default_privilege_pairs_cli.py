#!/usr/bin/env python3
"""Check PostgreSQL 16.15 default template changes for the public grammar pairs."""
import argparse
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_default_privileges_cli import PROFILE, TEMPLATES
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_membership_cli import SNAP, FREE
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes

IDS = [19, *range(3347, 3391)]
REVIEWED = "53cfd1352b7b7048dce5bb413b36101e441e2347ce1da6f85cd277efdb8250e0"
SHAPE = {3350: "42601", **{i: "0LP01" for i in [3358, 3359, 3369, 3370, 3381, 3382]}}
NAMED = {3351, 3353}
DIAGNOSTICS = {
    "42601": "default_privileges.scope",
    "0LP01": "default_privileges.privilege",
    "3F000": "default_privileges.namespace",
}
SEED = """CREATE SCHEMA witness_1; CREATE ROLE m_editor; SET LOCAL ROLE m_editor;
ALTER DEFAULT PRIVILEGES GRANT ALL ON TABLES TO CURRENT_ROLE WITH GRANT OPTION;
ALTER DEFAULT PRIVILEGES GRANT ALL ON ROUTINES TO CURRENT_ROLE WITH GRANT OPTION;
ALTER DEFAULT PRIVILEGES GRANT ALL ON SEQUENCES TO CURRENT_ROLE WITH GRANT OPTION;
ALTER DEFAULT PRIVILEGES GRANT ALL ON TYPES TO CURRENT_ROLE WITH GRANT OPTION;
ALTER DEFAULT PRIVILEGES GRANT ALL ON SCHEMAS TO CURRENT_ROLE WITH GRANT OPTION;"""


def normalized(env):
    templates = env["defaultPrivilegeState"]
    templates["rows"].sort(key=lambda r: (r["key"]["owner"], r["key"]["schema"] or "", r["key"]["kind"]))
    for row in templates["rows"]:
        row["acl"].sort(key=lambda a: (a["grantee"] or "", a["privilege"]))
    return env


def snapshot(db):
    # No role has an external dependency-clearance assertion in this projection.
    env = db.execute(SNAP.replace(FREE, "ARRAY[]::text[]")).fetchone()[0]
    env["defaultPrivilegeState"] = db.execute(
        TEMPLATES.replace("ARRAY['m_spare']", "ARRAY[]::text[]")
    ).fetchone()[0]
    return normalized(env)


def observe(db, sql):
    import psycopg

    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return "00000", snapshot(db)
    except psycopg.Error as exc:
        return exc.sqlstate, None


def compare(i, row, status, diagnostic):
    require(
        row["profile"] == PROFILE and row["assurance"] == "declarative" and row["status"] == status,
        (i, status, row.get("diagnostic")),
    )
    if status != "valid":
        require(
            row["diagnostic"]["code"] == diagnostic
            and row["evidence"] == "none"
            and not any(k.startswith("output") for k in row),
            (i, diagnostic, row),
        )


def compact(i, cmd, row):
    if i in NAMED:
        from check_privilege_lookup_cli import generated
        row = generated(i, row)
    issue = SHAPE.get(i)
    status = "invalid" if issue else "unsupported" if i in NAMED else "valid"
    compare(i, row, status, DIAGNOSTICS[issue] if issue else "default_privileges.catalog")
    contract = row["staticContract"]
    resolution = "template-refutation" if issue else "registration" if i in NAMED else "template-successor"
    require(
        contract["kind"] == "default-privilege-prerequisites"
        and contract["status"] == status
        and contract["stage"] == "catalog-check"
        and contract["resolution"] == resolution
        and contract["currentRoleOnly"] == (resolution == "template-successor")
        and contract["conditions"]
        and contract["obligations"]
        == [
            dict(field="schemaState", type="SchemaContract.Context"),
            dict(field="roleCatalog", type="RoleContract.Catalog"),
            dict(field="defaultPrivilegeState", type="DefaultPrivilegeContract.Registry"),
        ],
        (i, contract),
    )
    if status == "valid":
        effect = row["defaultPrivilegeAction"]
        require(
            row["evidence"] == "declarative-derivation" and row["externalConditions"]
            and "outputCatalog" not in row and "catalogUnchanged" not in row
            and effect["kind"] == cmd["kind"] and effect["edit"] == contract["edit"]
            and effect["owners"] == ["current"] * (len(cmd["scopes"][0]["roles"]["names"])
                                                   if cmd["scopes"] else 1)
            and effect["schemas"] == [None] and effect["grantees"] == ["current"] * len(cmd["grantees"]),
            (i, row),
        )
    else:
        require("defaultPrivilegeAction" not in row, (i, row))
    if issue:
        require(
            row["refutation"] == "default-privilege" and row["externalConditions"] == contract["conditions"],
            (i, row),
        )
    scopes = []
    for clause in cmd["scopes"]:
        if "roles" in clause:
            scopes.append(dict(roles=["CURRENT_ROLE"] * len(clause["roles"]["names"])))
        else:
            scopes.append(dict(schemas=clause["schemas"]["names"]))
    require(
        contract["target"] == dict(catalog="pg_default_acl", kind=cmd["kind"].upper(), scopes=scopes)
        and contract["grantees"] == ["CURRENT_ROLE"] * len(cmd["grantees"]),
        (i, contract),
    )
    edit, payload = next(iter(cmd["edit"].items()))
    require(contract["edit"] == dict(payload, operation=edit), (i, contract))
    if "all" in cmd["privileges"]:
        require(
            contract["privileges"] == dict(all=True, columns=cmd["privileges"]["all"]["columns"]), (i, contract)
        )
    else:
        require(
            contract["privileges"] == dict(all=False, items=cmd["privileges"]["listed"]["privileges"]),
            (i, contract),
        )


def verify(binary, path, forms, env, expected=None):
    left = typed(binary, path, [sql for i, sql in forms], env)
    pairs = [(i, q, row["canonical"]) for (i, q), row in zip(forms, left, strict=True)]
    require(len(pairs) == 45 and digest(pairs) == REVIEWED, "unreviewed template commands")
    right = typed(binary, path, [c for i, q, c in pairs], env)
    controls = []
    checked = []
    for (i, q, c), a, b in zip(pairs, left, right, strict=True):
        require(
            a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and a["static"] == b["static"],
            ("round trip", i),
        )
        row = a["static"]
        if expected is None:
            compact(i, a["ast"]["defaultPrivileges"]["command"], row)
        else:
            require("staticContract" not in row, ("inventory precedence", i))
            code, after = expected[i]
            if after is None:
                compare(i, row, "invalid", DIAGNOSTICS[code])
            else:
                compare(i, row, "valid", None)
                require(normalized(deepcopy(row["outputCatalog"])) == after, ("default ACL successor", i))
        if i in {19, 3350, 3353, 3358, 3373, 3386}:
            controls.append((i, q, c))
            checked.append(row)
    direct(binary, path, controls, checked)
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    source = probes()
    require(all(source[i]["mode"] == "default" for i in IDS), IDS)
    forms = [(i, source[i]["sql"]) for i in IDS]
    with TemporaryDirectory() as root:
        path = Path(root) / "input.json"
        pairs = verify(args.binary, path, forms, dict(tables=[], rawModeVariables=[]))
        with local_cluster(args.local_bin) as db:
            for setup in ["", SEED]:
                with db.transaction(force_rollback=True):
                    if setup:
                        db.execute(setup)
                    before = snapshot(db)
                    require(
                        len(before["defaultPrivilegeState"]["rows"]) == (5 if setup else 0), "prior templates"
                    )
                    observed = {}
                    for i, q, c in pairs:
                        result = observe(db, q)
                        expected = SHAPE.get(i, "3F000" if not setup and i in NAMED else "00000")
                        require(
                            result[0] == expected and result == observe(db, c),
                            ("native defaults", i, expected, result[0]),
                        )
                        observed[i] = result
                    verify(args.binary, path, forms, before, observed)
                    partial = dict(tables=[], schemaState=before["schemaState"])
                    for _, q, c in [p for p in pairs if p[0] == 3350]:
                        for row in typed(args.binary, path, [q, c], partial):
                            compare(3350, row["static"], "unsupported", "default_privileges.catalog")
                            require("staticContract" not in row["static"], "partial registration")
    print(
        "Passed 45 default privilege pairs under two role and template inventories, both spellings. "
        "Seven compact refusals, 36 current-role transitions and two schema lookups."
    )


if __name__ == "__main__":
    main()
