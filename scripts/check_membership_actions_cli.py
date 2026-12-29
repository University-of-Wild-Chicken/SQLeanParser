#!/usr/bin/env python3
"""Check conditional role edges on PostgreSQL 16.15, rolling back every change."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, compare_typed, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_initial_roles_cli import check_initial, comparable, eligible, fingerprint, inventory
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import PENDING, PROFILE
from check_select_dependencies_cli import EMPTY, corpus

REVIEWED = [*range(334, 338), *range(11606, 11664), *range(15011, 15019), 15102, 15103, 15104,
            15123, *range(15153, 15169)]
EXCLUDED = {11606, 11640}
HELD = {11639}
PAIRS = "cad0fa2965d061bc3e6b76ec2e3f2b5cbba956c97f74d07802dc29b2a90d85eb"
TREES = "23b402e22eb4dd746aa61b6145f0bb4e8f9fb32f8c2d4ef238db54bb0e1b1aa5"
PRIOR = "aa30fc53d880ebe12388cacfc6940d0ba45aafa411341bea5f354538eb39a262"
ACTOR = "sqlean_test"


def changed():
    texts = corpus()
    return {texts[i]: (("invalid", "role.no_transition") if i in EXCLUDED else ("valid", None))
            for i in REVIEWED if i not in HELD}


def prerequisites(ast):
    edit = ast["roleDDL"]["command"]["edit"]
    if "groupMembers" in edit:
        group = edit["groupMembers"]
        roles, members = [group["target"]["named"]["name"]], group["members"]
        revoke, grantor = not group["add"], None
    elif "membershipList" in edit:
        cmd = edit["membershipList"]["command"]
        roles, members = [r["name"] for r in cmd["targets"]], cmd["members"]
        revoke, grantor = "revoke" in cmd["options"], cmd["grantor"]
    else:
        cmd = edit["membership"]["command"]
        roles, members = [cmd["role"]], [cmd["member"]]
        revoke, grantor = "revoke" in cmd["edit"], cmd["grantor"]
    members = [m["named"]["name"] for m in members]
    issuer = grantor["named"]["name"] if isinstance(grantor, dict) else ACTOR
    names = list(dict.fromkeys(n for n in roles + members + [issuer] if n != ACTOR and not n.startswith("pg_")))
    grants = []

    def admin(role, member, by):
        grants.append(dict(role=role, member=member, grantor=by, admin=True, inherit=True, set=True))

    if issuer != ACTOR and issuer not in roles:
        for role in roles:
            admin(role, issuer, ACTOR)
    if revoke:
        for role in roles:
            for member in members:
                admin(role, member, issuer)
    return names, issuer, grants


def edges(state):
    return state["roleCatalog"]["memberships"]["edges"]


def native(db, statement, names, grants):
    import psycopg
    from psycopg import sql
    with db.transaction(force_rollback=True):
        for n in names:
            db.execute(sql.SQL("CREATE ROLE {}").format(sql.Identifier(n)))
        for r in grants:
            db.execute(sql.SQL("GRANT {} TO {} WITH ADMIN OPTION GRANTED BY {}").format(
                *(sql.Identifier(r[k]) for k in ["role", "member", "grantor"])))
        before = inventory(db)
        try:
            db.execute(statement, prepare=True)
        except psycopg.Error as exc:
            require(exc.sqlstate, "missing SQLSTATE")
            return before, None, exc.sqlstate
        return before, inventory(db), "00000"


def check_action(row, before, after, names, issuer, grants):
    effect = row["roleEffect"]
    require(row["profile"] == PROFILE and row["status"] == "valid"
            and row["evidence"] == "declarative-derivation" and row["outputColumns"] == []
            and not {"outputCatalog", "diagnostic", "catalogUnchanged"} & row.keys()
            and len(row["externalConditions"]) == 3, row)
    require(effect == dict(kind="membership", bootstrap=ACTOR, roles=names, issuer=issuer, requiredGrants=grants,
                           remove=effect["remove"], insert=effect["insert"]), effect)

    def edge_key(edge):
        return tuple(sorted(edge.items()))

    require(sorted(effect["remove"], key=edge_key) == sorted([x for x in edges(before) if x not in edges(after)], key=edge_key)
            and sorted(effect["insert"], key=edge_key) == sorted([x for x in edges(after) if x not in edges(before)], key=edge_key),
            (effect, edges(before), edges(after)))


def previous(row):
    contract = row.get("rolePrerequisites", row.get("staticContract"))
    require(contract["kind"] == "role-resolution", row)
    return {**PENDING, "staticContract": contract}


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    triples = list(zip(REVIEWED, queries, forms, strict=True))
    asts = [r["ast"] for r in compare_typed(args.binary, path, queries)]
    require(len(triples) == 90 and digest(triples) == PAIRS and digest(asts) == TREES,
            "review membership commands before native replay")
    require(all(eligible(t) for _, q, form in triples for t in (q, form)), "non-role commands in cohort")
    legacy = rows if args.baseline else [previous(r) for r in rows]
    legacy = [dict(sorted(r.items())) for r in legacy]
    require(digest(legacy) == PRIOR, ("older role resolution plans drifted", digest(legacy)))
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries)[1] == rows, "raw variables drift")
    path.write_text(json.dumps(EMPTY))
    direct(args.binary, path, triples, rows)
    check_initial(db)
    records = []
    for (i, q, form), row, ast in zip(triples, rows, asts, strict=True):
        names, issuer, grants = prerequisites(ast)
        observed = native(db, q, names, grants)
        require(native(db, form, names, grants) == observed, ("native drift", i))
        before, after, state = observed
        require(state == ("XX000" if i in EXCLUDED else "42501" if i in HELD else "00000"), (i, state))
        if args.baseline:
            require(row["status"] == "unsupported" and code(row) == "role.catalog", (i, row))
        elif i in HELD:
            # The named issuer is absent on the stock cluster. The separate
            # trial above installs it without granting ADMIN OPTION.
            from check_role_transitions_cli import inspect, probe
            missing = probe(db, q, [])
            require(missing["state"] == "42704" and missing == probe(db, form, []), (i, missing))
            inspect(i, row, missing, False)
        elif i in EXCLUDED:
            require(row["status"] == "invalid" and code(row) == "role.no_transition"
                    and row.get("roleExclusion") == "implicit-database-owner", row)
        else:
            check_action(row, before, after, names, issuer, grants)
            bound, = paired(args.binary, path, before, [q])[1]
            require(bound["status"] == "valid" and comparable(bound["outputCatalog"]) == after,
                    ("completed role transition", i, bound.get("diagnostic")))
        records.append(dict(index=i, sql=q, canonical=form, static=row, native=state,
                            before=fingerprint(before), after=fingerprint(after) if after else None))
    check_initial(db)
    return records


def controls(args, path, db):
    """Supply real inventories that agree or conflict with the displayed preconditions."""
    import psycopg
    plain = "GRANT group_name TO receiver"
    explicit = plain + " GRANTED BY issuer"
    create = "CREATE ROLE receiver"
    roles = create + "; CREATE ROLE issuer"
    for setup, stmt, failure, native_state in (
        (create + " NOINHERIT", plain, None, "00000"),
        (create + "; GRANT receiver TO group_name", plain, "membership.cycle", "0LP01"),
        (roles, explicit, "role.privilege", "42501"),
        (roles + "; GRANT group_name TO issuer WITH ADMIN OPTION", explicit, None, "00000"),
        ("", plain, "postgresql.42704", "42704"),
    ):
        with db.transaction(force_rollback=True):
            db.execute("CREATE ROLE group_name")
            if setup:
                db.execute(setup)
            before = inventory(db)
            plan, = paired(args.binary, path, EMPTY, [stmt])[1]
            require(plan["status"] == "valid" and plan["roleEffect"]["insert"][0]["inherit"], plan)
            partial = dict(EMPTY, schemaState=before["schemaState"])
            row, = paired(args.binary, path, partial, [stmt])[1]
            require("roleEffect" not in row and code(row) == ("role.catalog" if setup else failure), row)
            bound, = paired(args.binary, path, before, [stmt])[1]
            require("roleEffect" not in bound and code(bound) == failure and
                    bound["status"] == ("invalid" if failure else "valid"), bound)
            try:
                db.execute(stmt, prepare=True)
            except psycopg.Error as exc:
                require(failure and exc.sqlstate == native_state, (stmt, exc.sqlstate))
            else:
                after = inventory(db)
                require(not failure and after == comparable(bound["outputCatalog"]), (stmt, bound))
                new, = [r for r in edges(after) if r not in edges(before)]
                require(new["inherit"] == ("NOINHERIT" not in setup), new)
    check_initial(db)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as temp, local_cluster(args.local_bin) as db:
        path = Path(temp) / "roles.json"
        records = replay(args, path, db)
        if not args.baseline:
            controls(args, path, db)
    counts = Counter(r["static"]["status"] for r in records)
    require(binary == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during membership replay")
    report = dict(parserSha256=binary, postgres=160015, baseline=args.baseline, counts=counts,
                  pairSha256=PAIRS, treeSha256=TREES, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PostgreSQL 16.15 membership actions", dict(counts), Counter(r["native"] for r in records))


if __name__ == "__main__":
    main()
