#!/usr/bin/env python3
"""Check stock aggregate, operator and base-type resolutions against PostgreSQL 16.15."""

from check_definition_prerequisites_cli import CALL_PROFILE, TYPE_PROFILE, code, paired, snapshot
from check_initial_callable_cli import SPEC, stock, stored_definition
from check_postgresql_grammar_cli import require
from transition_replay import EMPTY, changed_inputs, replay, verdict

INDICES = [2136, 2137, 2138, 2879, 2880, 2881, 2882, 2883, 2884, 2885, 2947, 2948, 2949, 2950, 2951, 2960,
           2961, 2965, 2966, 2979, 4125, 4128, 4138, 4142, 4147, 4149, 4188, 4191, 7717, 7718, 7722, 7723,
           7724, 7726, 7727, 7728, 7741, 7742, 7748, 7751, 7752, 7763, 7764, 7770, 7778, 7779, 7790, 26135,
           26137, 26140, 26142, 26143, 26145, 26146, 26149, 26150, 26893, 28799, 28800, 28801, 28802, 28814,
           28815, 28846, 28847, 28848, 28849]
GENERATED = [89, 2670, 2959, 2960, 2961, 2962, 2963]
ERRORS = {
    "42704": [2136, 2137, 2138, 2960, 2961, 4125, 26142, 26143, 26149],
    "42710": [7717, 7722, 7723, 7726, 7728, 7741, 7751, 7764, 7778, 7790, 28799, 28801, 28814, 28846, 28848],
    "42883": [2881, 2882, 2883, 2884, 2885, 2948, 2950, 2951, 2965, 2979, 4142, 4149, 26135, 26137, 26140, 26150],
    "42P13": [2879, 2880, 2949, 4147],
}
PINS = (
    "d4ef5fdbae2352fb44456cb4b653f147afa9f875def72e0f63ff90882279c66a",
    "67f298ce4264670bf09bf482574639df1437af4d7ffca74507a9d1763a860845",
    "3fa0a82bc0668e6335d76e32db91702678df6317d126d66481f73112538817ec",
    "aa6f4b18006a93b865a2a2ebdb047d68831ff7f2c59656d7d4aee3fce8783193",
)


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "definitionLookup" not in row:
        return row
    require(row["profile"] in (TYPE_PROFILE, CALL_PROFILE), row)
    issue = ({"code": "base_type.coverage", "message": "Supply baseTypeState"}
             if row["profile"] == TYPE_PROFILE else
             {"code": "callable_definition.coverage", "message": "Supply callableDefinitionState"})
    old = dict(assurance="declarative", status="unsupported", diagnostic=issue,
               evidence="none", profile=row["profile"])
    if "staticContract" in row:
        old["staticContract"] = row["staticContract"]
    # The byte-level replay pin preserves the parser's JSON field order.
    return dict(sorted(old.items()))


def observe(db, ast, sql):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            cmd = db.execute(sql, prepare=False).statusmessage
        except psycopg.Error as exc:
            return dict(state=exc.sqlstate, effect=None, origin=exc.diag.source_function)
        if cmd == "CREATE TYPE":
            shell, = db.execute("""
                SELECT jsonb_build_object('name',typname,'schema',nspname,'owner',pg_get_userbyid(typowner),
                    'kind',typtype,'defined',typisdefined,'input',typinput::oid::int,'output',typoutput::oid::int)
                FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace WHERE nspname='public'
            """).fetchone()
            require(not shell["defined"] and shell["kind"] == "p" and
                    ast["baseType"]["command"]["target"][-1] == shell["name"], shell)
            return dict(state="00000", effect=dict(shell=shell))
        require(cmd in ("CREATE AGGREGATE", "CREATE OPERATOR") and "callableDefinition" in ast, sql)
        return dict(state="00000", effect=stored_definition(db))


def inspect(row, native):
    state = native["state"]
    require(row["externalConditions"] and row["profile"] in (CALL_PROFILE, TYPE_PROFILE)
            and (row["status"], code(row)) == verdict(state), row)
    require(row["definitionLookup"] == dict(effect=native["effect"],
            sqlstate=None if state == "00000" else state), (row, native))
    if state == "00000":
        require(row["evidence"] == "declarative-derivation" and not row.get("catalogUnchanged")
                and row["outputColumns"] == row["outputCollations"] == [], row)
    else:
        require(row["evidence"] == "none" and "outputColumns" not in row, row)


def controls(args, db, path):
    rendered = SPEC.read_text().split("-- BEGIN stock inventory\n")[1].split("-- END stock inventory")[0]
    require(stock(db) == rendered, "PostgreSQL type, support or operator inventory changed")
    q = "CREATE TYPE witness_1"
    forms, bare = paired(args.binary, path, EMPTY, [q])
    require(forms == ['CREATE TYPE "witness_1";'], forms)
    if not args.baseline:
        require(bare[0]["definitionLookup"]["effect"]["shell"]["name"] == "witness_1", bare)
    # A supplied catalog with an existing shell must override stock assumptions.
    with db.transaction(force_rollback=True):
        db.execute(q)
        inventory = snapshot(db)
        seen = observe(db, {}, q)
        require(seen["state"] == "42710", seen)
        _, rows = paired(args.binary, path, inventory, [q])
        require(code(rows[0]) == "postgresql.42710" and "definitionLookup" not in rows[0], rows)
    for env in [dict(tables=[], rawModeVariables=["x"]), dict(tables=[], currentDatabase="postgres"),
                dict(tables=[dict(name="other", columns=[])])]:
        _, rows = paired(args.binary, path, env, [q])
        require(rows[0]["status"] == "unsupported" and "definitionLookup" not in rows[0], rows)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
