#!/usr/bin/env python3
"""SQL membership commands run in order under an explicit effective-role graph."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_membership_cli import setup, SNAP, normalized
from check_initial_sql_bodies_cli import sources, PROBES, digest, invoke as native_call
from check_postgresql_cli import connection


def cases():
    grant = "GRANT m_target TO m_member"
    revoke = "REVOKE m_target FROM m_member"
    other = "GRANT m_other TO m_target"
    absent = "GRANT missing_role TO m_leaf"
    cycle = "GRANT m_member TO m_target"
    restricted = "REVOKE m_chain FROM m_admin RESTRICT"
    for commands, state, completed in [
        ([grant], None, 1), ([grant, grant], None, 2), ([grant, revoke], None, 2),
        ([grant, revoke, cycle], None, 3), ([grant, other], None, 2),
        ([grant, cycle], "0LP01", 1), ([grant, cycle, absent], "0LP01", 1),
        ([grant, absent, cycle], "42704", 1), ([absent], "42704", 0),
        ([revoke, grant, absent], "42704", 2),
        (["GRANT m_target TO missing_user"], "42704", 0),
        (["GRANT m_target, m_other TO m_member, m_noinherit WITH ADMIN TRUE, INHERIT FALSE, SET TRUE"], None, 1),
        ([restricted], "2BP01", 0), (["REVOKE m_chain FROM m_admin CASCADE"], None, 1),
    ]:
        yield None, False, commands, state, completed
    yield "m_admin", False, [grant], None, 1
    yield "m_member", False, [other], "42501", 0
    yield "m_member", True, [other], None, 1
    yield "m_member", True, [grant, absent], "42704", 1


def program(commands, definer, procedure):
    prefix = "PROCEDURE member_probe()" if procedure else "FUNCTION member_probe() RETURNS void"
    return ("CREATE " + prefix + (" SECURITY DEFINER" if definer else "") +
            " LANGUAGE sql AS $$" + "; ".join(commands) + "$$")


def scenarios(pg):
    # Reuse only the two pinned role commands. Their missing targets
    # are checked under a supplied graph as well as the fresh database.
    upstream = sources()
    for key in ("874f63ba7abc845af8275df6a25553a349681e4c3b0154ec7b20a412684a48a7",
                "9e144df445c90609bbcb35e64bfcd08a49bab20384b9413d07ada06cbe6c62d5"):
        source = upstream[key]
        rendered = canonical(source)
        expected, _, state, _ = PROBES[key]
        assert digest(source) == key and digest(rendered) == expected and state == "42704"
        snapshot = json.loads(native(pg, SNAP))
        if "SECURITY DEFINER" in source.upper():
            snapshot["routineOwner"] = snapshot["schemaState"]["currentUser"]
        for sql in (source,rendered):
            native_call(pg,sql,key,expected,state)
            yield sql, snapshot, 1, 0, state, None

    for role, definer, commands, state, completed in cases():
        prefix = f"SET ROLE {role};" if role else ""
        before = json.loads(native(pg, ("" if definer else prefix) + SNAP))
        if definer:
            before["routineOwner"] = before["schemaState"]["currentUser"]
        for procedure in (False, True):
            sql = program(commands, definer, procedure)
            call = "CALL member_probe()" if procedure else "SELECT member_probe()"
            for text in (sql,canonical(sql)):
                start = "BEGIN;" + text.rstrip(";") + ";" + prefix
                native(pg, start + "ROLLBACK")
                if state:
                    native(pg, start + call, state)
                    after = None
                else:
                    observed = native(pg, start + call + "; RESET ROLE;" +
                                      ("" if definer else prefix) + SNAP + ";ROLLBACK")
                    after = json.loads(observed.strip().splitlines()[-1])
                yield text, before, len(commands), completed, state, after


def check(text, n, completed, state, after, report, tier):
    good, bad = ("valid","invalid") if tier == "contract" else ("checked","rejected")
    assert report["status"] == (bad if state else good) and report["stage"] == "sql-body", (text,report)
    assert (report["membershipCommands"],report["membershipCompleted"]) == (n,completed), (text,report)
    if state:
        assert report["diagnostic"]["code"] == "postgresql." + state and report["failurePhase"] == "invocation", report
        assert "membershipAfter" not in report and "outputCatalog" not in report
    else:
        assert normalized({"tables": [], **report["membershipAfter"]}) == normalized(after), (text,report,after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        setup(pg)
        path = Path(tmp)/"roles.json"
        count = 0
        for text, before, n, completed, state, after in scenarios(pg):
            path.write_text(json.dumps(before))
            for tier in ("contract", "checked"):
                proc = invoke(["--assurance",tier,"--schema",str(path)],stdin=text)
                report = json.loads(proc.stdout)
                assert proc.returncode == EXIT_CODES[report["status"]] and not proc.stderr, (text,proc)
                check(text,n,completed,state,after,report,tier)
            proc = invoke(["--postgres-typed","--schema",str(path)], stdin=text)
            item, = json.loads(proc.stdout)["statements"]
            assert proc.returncode == 0 and item["canonical"] and not proc.stderr, (text,proc)
            check(text,n,completed,state,after,item["static"],"contract")
            if "routineOwner" in before:
                for other in (None,"m_member"):
                    changed = dict(before)
                    if other is None:
                        changed.pop("routineOwner")
                    else:
                        changed["routineOwner"] = other
                    path.write_text(json.dumps(changed))
                    proc = invoke(["--assurance","contract","--schema",str(path)],stdin=text)
                    assert proc.returncode == 3 and "membershipAfter" not in json.loads(proc.stdout), (text,proc)
            count += 1
        assert count == 76
        print("PASS",count,"SQL function and procedure forms with invocation graphs and first errors")


if __name__ == "__main__":
    main()
