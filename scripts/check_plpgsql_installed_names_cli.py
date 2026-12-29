#!/usr/bin/env python3
"""Check PL/pgSQL keyword shadowing, record fields and nonempty silent triggers.

The original and canonical programs can produce the same AST but different
compiler and firing outcomes. Pin the exact spellings before any native replay.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from psycopg import sql

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance, typed
from check_plpgsql_signature_entry_cli import stock
from check_postgresql_grammar_cli import require
from plpgsql_composite_context import same
from plpgsql_installed_context import installed_caller
from plpgsql_installed_replay import _attempt, _composite, _expect, _proc, _type

PAIR_DIGEST = "d84ebf2f87bda012bf658a28a3cbefc292409b07d865d4e2f00ab25d0a60d5eb"
FIELDS = ("begin", "by", "declare", "execute", "foreach", "if", "loop", "strict", "while")
SILENT = {"skip": "NULL;", "branch": "IF TG_OP = 'INSERT' THEN NULL; ELSE NULL; END IF;"}


def trigger(commands):
    return ("CREATE FUNCTION logspace.record_event() RETURNS trigger AS $$BEGIN "
            + commands + " END;$$ LANGUAGE plpgsql;")


def examples():
    # A single quoted reference is enough to allocate a field datum shared
    # by both occurrences. A quoted-looking comment has no such effect.
    for name in FIELDS:
        for mode in ("bare", "write", "read", "both"):
            left = f'"{name}"' if mode in ("write", "both") else name
            right = f'"{name}"' if mode in ("read", "both") else name
            yield "append", name, mode, trigger(f"NEW.{left} := NEW.{right} || 'x'; RETURN NEW;")
    yield "append", "strict", "comment", trigger(
        """NEW.strict := NEW.strict /* NEW."strict" */ || 'x'; RETURN NEW;""")
    for name in ("diagnostics", "current", "x"):
        for mode, get in (("plain", "GET"), ("explicit", "GET CURRENT"),
                          ("comment", "GET /* keyword follows */ CURRENT")):
            yield "target", name, mode, (
                f"CREATE FUNCTION read_count({name} counter_type) RETURNS void AS "
                f"$$BEGIN {get} DIAGNOSTICS {name} = ROW_COUNT; RETURN; END;$$ LANGUAGE plpgsql;")
    for mode, commands in SILENT.items():
        yield "silent", "record_event", mode, trigger(commands)


def programs(binary):
    pairs, items = [], {}
    for kind, name, mode, text in examples():
        item = items[text] = typed(binary, text)
        rendered = item["canonical"]
        if rendered not in items:
            items[rendered] = typed(binary, rendered)
        second = items[rendered]
        require(second["canonical"] == rendered and same(second["ast"], item["ast"]), text)
        pairs.append((kind, name, mode, text, rendered))
    digest = sha256(json.dumps(pairs).encode()).hexdigest()
    require(digest == PAIR_DIGEST, ("unexpected PL/pgSQL name controls or rendering", digest))
    return pairs, items


def shadow(kind, name, mode, canonical):
    if kind == "append":
        return not canonical and mode in ("bare", "comment")
    # Rendering erases the optional CURRENT, but retains the parameter.
    return kind == "target" and (name == "diagnostics" or
                                 (not canonical and name == "current" and mode != "plain"))


def diagnostics(db, text, name, hidden):
    """Observe scalar and composite validation of the exact same text."""
    def failure(diag):
        if hidden:
            _expect(diag, "42601", "plpgsql_yyerror")
            message = f'syntax error at or near "{name.upper()}"'
        else:
            _expect(diag, "42601", "plpgsql_yyparse")
            message = f'"{name}" is not a scalar variable'
        require(diag.message_primary == message, (text, diag.message_primary))

    with db.transaction(force_rollback=True):
        db.execute("CREATE DOMAIN counter_type AS integer")
        domain, _ = _type(db, "counter_type", "d", 23)
        if hidden:
            failure(_attempt(db, text))
        else:
            db.execute(text)
            _, args = _proc(db, text, "public", "read_count", [domain], 2278)
            require(args == [name], args)
            db.execute("SELECT read_count(1::counter_type)")
    record = _composite(db, "counter_type", ["i"])
    failure(_attempt(db, text))
    db.execute("SET LOCAL check_function_bodies=off")
    db.execute(text)
    oid, args = _proc(db, text, "public", "read_count", [record], 2278, validate=False)
    require(args == [name], args)
    db.execute("SET LOCAL check_function_bodies=on")
    failure(_attempt(db, "SELECT pg_catalog.plpgsql_validator(%s::oid)", (oid,)))
    failure(_attempt(db, "SELECT read_count(ROW(1)::counter_type)"))
    return dict(state="42601", scalar="42601" if hidden else None,
                origin="plpgsql_yyerror" if hidden else "plpgsql_yyparse")


def fire(db, kind, name, hidden):
    if kind == "silent":
        db.execute("CREATE TABLE probe (i int)")
        db.execute("INSERT INTO probe VALUES (1)")
        db.execute("CREATE TRIGGER tg BEFORE INSERT OR UPDATE ON probe FOR EACH ROW "
                   "EXECUTE FUNCTION logspace.record_event()")
        # Exercise each TG_OP branch. Neither failed statement may change the table.
        for command in ("INSERT INTO probe VALUES (2)", "UPDATE probe SET i=3"):
            _expect(_attempt(db, command), "2F005", "plpgsql_exec_trigger")
            require(db.execute("TABLE probe").fetchall() == [(1,)], command)
        return dict(state="2F005", events=["insert", "update"])
    db.execute(sql.SQL("CREATE TABLE probe ({} text)").format(sql.Identifier(name)))
    db.execute("CREATE TRIGGER tg BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION logspace.record_event()")
    results = []
    for value in (None, "雪"):
        command = "INSERT INTO probe VALUES (%s) RETURNING *"
        if hidden:
            diag = _attempt(db, command, (value,))
            _expect(diag, "42703", "resolve_column_ref")
            require(diag.message_primary == f'record "new" has no field "{name}"', diag.message_primary)
            require(db.execute("TABLE probe").fetchall() == [], name)
        else:
            (value_out,), = db.execute(command, (value,)).fetchall()
            require(value_out == (None if value is None else value + "x"), (name, value, value_out))
            results.append(value_out)
    return dict(state="42703" if hidden else None, results=results)


def native(db, text, kind, name, hidden):
    stock(db)
    with db.transaction(force_rollback=True):
        initial = _attempt(db, text)
        if kind == "target":
            refused = _expect(initial, "42704", "interpret_function_parameter_list")
            require("counter_type" in initial.message_primary, initial.message_primary)
            result = diagnostics(db, text, name, hidden)
        else:
            refused = _expect(initial, "3F000", "get_namespace_oid")
            require('schema "logspace" does not exist' == initial.message_primary, initial.message_primary)
            db.execute("CREATE SCHEMA logspace")
            db.execute(text)
            _proc(db, text, "logspace", "record_event", [], 2279)
            result = fire(db, kind, name, hidden)
    stock(db)
    return dict(stock=refused, **result)


def judgment(body, creation, tier, kind, name, mode, hidden, observation, *, direct=False):
    level, good, bad = (("declarative", "valid", "invalid") if tier == "contract"
                        else ("executable", "checked", "rejected"))
    require(creation["assurance"] == level and creation["stage"] == "plpgsql-creation"
            and creation["status"] == bad and "installedBody" not in creation
            and creation["diagnostic"]["code"] == "postgresql." + observation["stock"], creation)
    require(body["assurance"] == level and body["stage"] == "plpgsql-body", body)
    prior = {"append": "plpgsql_field_assignment", "target": "routine_signature",
             "silent": "routine_plpgsql_fallthrough"}[kind]
    installed_caller(body, direct=direct)
    state = observation["state"]
    require(body["status"] == (bad if state else good) and body["externalConditions"]
            and (body["diagnostic"]["code"] == "postgresql." + state if state else "diagnostic" not in body),
            body)
    old = body["invocationAssurance"]
    proof, entry = old["staticContract"], body["installedBody"]
    require(old["assurance"] == level and old["status"] == "unsupported"
            and old["diagnostic"]["code"] == prior and proof["obligations"] and proof["conditions"]
            and entry["sqlstate"] == state, body)
    if kind == "target":
        require(proof["kind"] == "input-binding" and proof["missingType"] == "counter_type"
                and entry["target"] == name and entry["item"] == "ROW_COUNT"
                and entry["validator"] == entry["firstCompilation"] == "postgresql.42601"
                and entry["deferredRegistration"] == "valid", body)
        if hidden:
            require(observation["scalar"] == "42601" and entry["shadowedKeyword"] == name
                    and same(entry["domainControl"], dict(baseTypeOid=23, compiled=False, sqlstate="42601")), body)
        else:
            require(observation["scalar"] is None and "shadowedKeyword" not in entry
                    and same(entry["domainControl"], dict(baseTypeOid=23, compiled=True)), body)
        return
    require(entry["initialSqlstate"] == "3F000" and entry["validated"] is True
            and entry["schema"] == "logspace" and entry["routine"] == "record_event", entry)
    if kind == "append" and hidden:
        require(entry["kind"] == "trigger-field-binding" and entry["fieldDatum"] is False
                and proof["kind"] == "trigger-append" and entry["field"] == proof["field"] == name
                and entry["suffix"] == proof["suffix"] == "x" and observation["results"] == []
                and body["directContract"]["kind"] == "trigger-fields", body)
    elif kind == "append":
        require(entry["kind"] == proof["kind"] == "trigger-append" and entry["field"] == proof["field"] == name
                and entry["suffix"] == proof["suffix"] == "x" and entry["nullPreserved"] is True
                and entry["returns"] == "NEW" and observation["results"] == [None, "雪x"]
                and body["directContract"]["kind"] == "trigger-fields", body)
    else:
        control = [] if mode == "skip" else ["if", "else", "end-if"]
        require("independentBody" not in body and "independentBody" not in old
                and "directContract" not in body and proof["kind"] == "trigger-transfer"
                and proof["control"] == control and "conditionalSqlstate" not in proof
                and entry["kind"] == "trigger-end" and same(entry["firing"], dict(
                    stage="trigger-firing", scope="every-entry", sqlstate="2F005",
                    frameUnchanged=True, control=control)), body)


def inspect(item, replies, kind, name, mode, hidden, observation):
    static = dict(item["static"])
    body = static.pop("bodyAssurance")
    args = kind, name, mode, hidden, observation
    judgment(body, static, "contract", *args)
    for tier, reply in replies.items():
        result = dict(reply)
        creation = result.pop("creationAssurance")
        judgment(result, creation, tier, *args, direct=True)
        if tier == "contract":
            require(same(creation, static), (creation, static))
            require(same(body, result), (body, result))
        require(same(body.get("installedBody"), result.get("installedBody")), (body, result))
    return body["status"]


def digest(text):
    return sha256(text.encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    pairs, items = programs(args.binary)
    # Several sources render to the same canonical form. Check each distinct
    # text on all three CLI paths, and each occurrence in a new transaction.
    direct = {text: {tier: assurance(args.binary, text, tier) for tier in ("contract", "checked")}
              for text in items}
    rows, counts = [], Counter()
    with local_cluster(args.local_bin) as db:
        for kind, name, mode, source, rendered in pairs:
            row = dict(kind=kind, name=name, mode=mode)
            for spelling, text in (("source", source), ("canonical", rendered)):
                hidden = shadow(kind, name, mode, spelling == "canonical")
                observation = native(db, text, kind, name, hidden)
                status = inspect(items[text], direct[text], kind, name, mode, hidden, observation)
                row[spelling] = dict(sqlSha256=digest(text), observation=observation, status=status)
                counts[status] += 1
            rows.append(row)
    require(counts == {"valid": 64, "invalid": 32}, counts)
    if args.report_json:
        report = dict(binarySha256=sha256(args.binary.read_bytes()).hexdigest(), postgresql=160015,
                      pairsSha256=PAIR_DIGEST, distinctTexts=len(items), outcomes=counts, rows=rows)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Checked {len(rows)} PL/pgSQL keyword and trigger pairs ({len(items)} distinct texts) "
          "against PostgreSQL 16.15, typed statements and both direct assurance tiers.")


if __name__ == "__main__":
    main()
