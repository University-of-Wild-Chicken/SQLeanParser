#!/usr/bin/env python3
"""Check site-independent trigger fallthrough against PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_trigger_bodies_cli import definition
from check_plpgsql_trigger_transfer_cli import sources
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from plpgsql_installed_context import installed_caller
from check_sql_polymorphic_families_cli import assurance


UPSTREAM = {
    ("object_address", 36): "addr_nsp.trig",
    ("triggers", 1402): "my_trigger_function",
    ("triggers", 1413): "trigger_nothing",
    ("triggers", 2751): "trigger_parted_trigfunc",
}
SILENT = (
    "NULL;",
    "NULL; NULL;",
    "IF TRUE THEN NULL; ELSE RETURN NEW; END IF;",
    "IF FALSE THEN RETURN OLD; END IF; NULL;",
    "IF FALSE THEN RAISE EXCEPTION 'unreached'; ELSE NULL; END IF;",
    "IF TG_OP = 'UPDATE' THEN NULL; ELSE NULL; END IF;",
    "IF TG_LEVEL = 'STATEMENT' THEN NULL; ELSE NULL; END IF;",
    "IF TG_WHEN = 'AFTER' THEN NULL; ELSE NULL; END IF;",
    "IF TG_OP = 'DELETE' THEN IF FALSE THEN RETURN OLD; END IF; "
    "ELSE IF TRUE THEN NULL; ELSE RETURN NEW; END IF; END IF; NULL;",
)
# A possible fallthrough alone cannot establish a universal failure.
OPEN = (
    "IF TG_OP = 'INSERT' THEN RETURN NEW; END IF;",
    "IF TG_WHEN = 'AFTER' THEN RETURN NULL; END IF;",
    "IF TG_LEVEL = 'ROW' THEN RETURN OLD; END IF;",
    "IF TRUE THEN RETURN NULL; END IF;",
    "IF TRUE THEN NULL; END IF; IF TG_OP = 'UPDATE' THEN RETURN NEW; END IF;",
    "IF NEW.id = 0 THEN NULL; END IF;",
)
EMPTY = {"tables": []}
TABLES = {"tables": [dict(schema="public", name="base", exposeUnqualified=True,
                          columns=[dict(name="id", type="integer", nullable=True)])]}
SITE = dict(TABLES, triggerInvocation=dict(schema="public", table="base", timing="before",
                                           operation="insert", rowLevel=True))
PIN = "9e7f6f093f025be72afd035229be4287017395cf21ee52396d66fa048d6e1714"
OBSERVED = "055347fc0f820d3abb6f903872c2fd7797da3de03da040b286beca97fb1e786b"


def definitions():
    sql = sources()
    for key, function in UPSTREAM.items():
        yield "upstream", function, sql[key]
    for mode, commands in (("silent", SILENT), ("open", OPEN)):
        for body in commands:
            yield mode, "f", definition("BEGIN " + body + " END")


def verify(args, path, forms, env, mode):
    from check_plpgsql_creation_actions_cli import check_registration

    left, right = typed(args.binary, path, forms, env)
    require(left["ast"] == right["ast"] and left["static"]["bodyAssurance"] == right["static"]["bodyAssurance"], (forms, left, right))
    for text, record in zip(forms, (left, right), strict=True):
        for tier, bad in (("contract", "invalid"), ("checked", "rejected")):
            body = assurance(args.binary, text, tier, path if env else None)
            creation = body.pop("creationAssurance")
            if tier == "contract":
                direct = dict(body)
                if env is None and "addr_nsp" in text and args.baseline:
                    pending = left["static"]["bodyAssurance"]["staticContract"]
                    require(pending["kind"] == "trigger-end" and body["staticContract"]["kind"] == "trigger-transfer", text)
                    direct["staticContract"] = pending
                require(dict(creation, bodyAssurance=direct) == record["static"], (text, body, record))
            require(body["stage"] == "plpgsql-body" and creation["stage"] == "plpgsql-creation", body)
            code = body["diagnostic"]["code"]
            if env is None:
                if "addr_nsp" in text:
                    if not args.baseline:
                        require(body["status"] == bad and code == "postgresql.2F005"
                                and body["directContract"]["kind"] == "trigger-transfer"
                                and installed_caller(body)["staticContract"]["kind"] == "trigger-end", body)
                        body = installed_caller(body, direct=True)
                    require(creation["status"] == bad and creation["diagnostic"]["code"] == "postgresql.3F000"
                            and body["status"] == "unsupported" and body["independentBody"]["sqlstate"] == "2F005",
                            (text, body, creation))
                else:
                    require(creation["status"] == ("valid" if tier == "contract" else "checked")
                            and body["status"] == bad and code == "postgresql.2F005", (text, body))
                require("triggerFallthrough" not in body, body)
                continue
            if args.baseline:
                require(creation["status"] == "unsupported", (text, creation))
            else:
                check_registration(args.binary, env, text, creation)
            require(body["evidence"] == "none", (text, creation, body))
            if env == SITE:
                require(body["status"] == bad and code == "postgresql.2F005" and body["triggerInvocationChecked"]
                        and "triggerFallthrough" not in body, body)
            elif args.baseline or mode == "open":
                expected = "plpgsql_expression" if "NEW.id" in forms[0] else "routine_plpgsql_fallthrough"
                require(body["status"] == "unsupported" and code == expected
                        and "triggerFallthrough" not in body, (text, env, body))
            else:
                result = body["triggerFallthrough"]
                require(body["status"] == bad and code == "postgresql.2F005" and body["externalConditions"]
                        and "triggerInvocationChecked" not in body and "staticContract" not in body
                        and result == dict(control=result["control"], scope="every-entry", stage="trigger-firing",
                                           frameUnchanged=True, sqlstate="2F005")
                        and isinstance(result["control"], list), (text, body))
                if mode == "upstream":
                    require(result["control"] == [], body)


def sites():
    for timing in ("BEFORE", "AFTER", "INSTEAD OF"):
        table = "probe" if timing == "INSTEAD OF" else "base"
        for level in ("ROW", "STATEMENT"):
            if level == "STATEMENT" and timing == "INSTEAD OF":
                continue
            for event, cmd in (
                ("INSERT", f"INSERT INTO {table} VALUES (2)"),
                ("UPDATE", f"UPDATE {table} SET id = 2"),
                ("DELETE", f"DELETE FROM {table}"),
                ("TRUNCATE", f"TRUNCATE {table}"),
            ):
                if level == "ROW" and event == "TRUNCATE":
                    continue
                yield f"{timing} {event} ON {table} FOR EACH {level}", cmd


def observe(db, function, text):
    results = []
    with db.transaction(force_rollback=True):
        if function == "addr_nsp.trig":
            try:
                with db.transaction():
                    db.execute(text)
            except psycopg.Error as exc:
                require(exc.sqlstate == "3F000", exc)
            else:
                raise AssertionError("missing schema unexpectedly accepted")
            db.execute("CREATE SCHEMA addr_nsp")
        db.execute(text)
        db.execute("CREATE TABLE base(id integer)")
        db.execute("INSERT INTO base VALUES (1)")
        db.execute("CREATE VIEW probe AS SELECT * FROM base")
        for site, command in sites():
            with db.transaction(force_rollback=True):
                db.execute(f"CREATE TRIGGER test {site} EXECUTE FUNCTION {function}('one', 'two')")
                try:
                    with db.transaction():
                        db.execute(command)
                except psycopg.Error as exc:
                    require(exc.sqlstate == "2F005", (text, site, command, exc))
                    results.append((site, command, exc.sqlstate))
                else:
                    raise AssertionError((text, site, command, "missing trigger failure"))
                require(db.execute("SELECT * FROM base").fetchall() == [(1,)], site)
        # Successful registration and an event do not entail body entry.
        db.execute(f"CREATE TRIGGER skipped BEFORE INSERT ON base FOR EACH ROW "
                   f"WHEN (false) EXECUTE FUNCTION {function}()")
        require(db.execute("INSERT INTO base VALUES (2) RETURNING id").fetchone() == (2,), text)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    inputs, outcomes, counts = [], [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "trigger.json"
        for mode, name, text in definitions():
            source, = typed(args.binary, path, [text], EMPTY)
            forms = [text, source["canonical"]]
            inputs.append((mode, name, forms))
            counts[mode] += 1
            for env in (EMPTY, TABLES):
                verify(args, path, forms, env, mode)
            if mode == "upstream":
                verify(args, path, forms, None, mode)
            if mode == "open":
                continue
            if mode == "silent" and text == definition("BEGIN NULL; END"):
                verify(args, path, forms, SITE, mode)
            left, right = [observe(db, name, q) for q in forms]
            require(left == right and len(left) == 17, (forms, left, right))
            outcomes.extend([left, right])
    inputs_hash = digest(encoded((inputs, EMPTY, TABLES, SITE)))
    observations_hash = digest(encoded(outcomes))
    print("PL/pgSQL trigger fallthrough", dict(counts), sum(map(len, outcomes)), "firings",
          len(outcomes), "skipped", inputs_hash, observations_hash)
    require(inputs_hash == PIN and observations_hash == OBSERVED, "changed trigger population or outcomes")


if __name__ == "__main__":
    main()
