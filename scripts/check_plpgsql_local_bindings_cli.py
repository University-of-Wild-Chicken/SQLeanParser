#!/usr/bin/env python3
"""Named PL/pgSQL locals, signed numeric scales and compile-time target checks."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed
from check_plpgsql_resolved_locals_cli import INLINE_TYPES, PINS, domain
from check_plpgsql_source_bodies import complete_definitions
from check_postgresql_grammar_cli import require

PL = "src/test/regress/sql/plpgsql.sql"
ADDED = {
    ("contrib/hstore/sql/hstore.sql", 387): "686596d912b6796b6acafab3cbd8a338377e8f774dd946cc5f61e976b9105443",
    (PL, 3025): "b94e36f9bc03975a74a7757f3d5eba8eea826c4b4454d984aecc94bf2fbf5160",
    (PL, 4752): "2759b8c35884bc8b695c935ea319b46c2c9bd13fe049845a5b08d1336ce5610e",
}
TYPES = {387: "hstore", 666: "mynums", 679: "mynums2", 709: "orderedpair",
         2686: "test_01", 2696: "test_01", 3025: "refcursor", 3199: "compostype",
         4350: "plpgsql_domain", 4357: "plpgsql_domain", 4372: "plpgsql_arr_domain",
         4380: "plpgsql_arr_domain", 4752: "wslot"}


def sources(binary):
    pins = {**PINS, **ADDED}
    pairs = {}
    for (source, _, line, sql), *_ in complete_definitions([])[2]:
        if (source, line) not in pins:
            continue
        require(hashlib.sha256(sql.encode()).hexdigest() == pins[source, line], (source, line))
        a = typed(binary, sql)
        b = typed(binary, a["canonical"])
        require(line not in pairs and a["ast"] == b["ast"] and b["canonical"] == a["canonical"], line)
        pairs[line] = sql, a["canonical"]
    require(len(pairs) == len(pins), pairs.keys())
    return pairs


def check(path, text, env, status, field, values):
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text(json.dumps(env))
    flags = ["--schema", str(path)]
    inline = text.lstrip().lower().startswith("do ")
    for tier in ("contract", "checked"):
        p = invoke(["--assurance", tier, *flags], stdin=text)
        doc = json.loads(p.stdout)
        want = status if tier == "contract" else {"valid": "checked", "invalid": "rejected"}.get(status, status)
        require(p.returncode == EXIT_CODES[doc["status"]], doc)
        if field == "staticContract":
            from plpgsql_body_context import symbolic_body
            require(doc["bodyContext"]["site"] in {"compilation", "composite-target"}
                    and doc["diagnostic"]["code"] == ("postgresql.42601" if values["kind"] == "compile-binding"
                                                        else "postgresql.42704"), doc)
            require(symbolic_body(doc)["status"] == want, doc)
        else:
            require(doc["status"] == want, (text, env, doc))
        if field:
            fact = doc[field]
            if field == "inlineType":
                plan = fact["requirements"]
                require(plan["kind"] == "local-type" and plan["conditions"] and plan["obligations"], plan)
                fact = fact["resolvedLocal"]
            require(all(fact.get(k, object()) == v for k, v in values.items()), (text, env, doc, values))
            if status == "unsupported":
                require(fact["invocation"] == "unresolved" and fact["conditions"] and fact["obligations"]
                        and "missingType" not in fact and "registration" not in fact, fact)
            else:
                require(doc["externalConditions"], doc)
                if status == "invalid":
                    require(doc["diagnostic"]["code"] == "postgresql." + values["sqlstate"], doc)
        else:
            require("compileBinding" not in doc and "resolvedLocal" not in doc, doc)
        if tier == "contract":
            if inline:
                expected = doc
            else:
                creation = doc.pop("creationAssurance")
                check_registration(EXE, env, text, creation)
                expected = {**creation, "bodyAssurance": doc}
    raw = invoke(["--postgres-typed", *flags], stdin=text)
    item, = json.loads(raw.stdout)["statements"]
    if inline:
        require(item["static"].pop("inlineCompilation")["status"] == ("valid" if field == "inlineType" else "unsupported"), item)
    require(raw.returncode == 0 and item["static"] == expected, (text, env, item, expected))


def execute(db, sql, args=None):
    import psycopg
    try:
        with db.transaction():
            result = db.execute(sql, args)
            return (None, result.fetchone()[0] if result.description else None)
    except psycopg.Error as exc:
        require(exc.sqlstate in ("22003", "23514", "42601", "42704"), (sql, exc))
        return (exc.sqlstate, None)


def numerics(db, pairs, record):
    cases = [(1, -1), (3, -2), (1, -1000), (2, 4), (1000, 1000), (1000, 0), (38, 8), (9, 9)]
    values = [None, 0, 5, -5, 49.9, 50, -50, 99949.5, 99950, 0.00015, -0.00015, 0.00995]
    for line in (666, 679):
        layers = ["mynums"] if line == 666 else ["mynums2", "mynums"]
        for p, s in cases:
            with db.transaction(force_rollback=True):
                db.execute(f"CREATE DOMAIN mynums AS numeric({p},{s})[]")
                if line == 679:
                    db.execute("CREATE DOMAIN mynums2 AS mynums")
                mod = db.execute("SELECT typtypmod FROM pg_type WHERE typname='mynums'").fetchone()[0]
                require(mod == p * 65536 + (s & 2047) + 4, mod)
                binding = domain(layers, 1231, mod)
                for text in pairs[line]:
                    with db.transaction(force_rollback=True):
                        db.execute(text)
                        for v in values:
                            env = dict(tables=[], plpgsqlLocalBinding=binding, routineInvocationArguments=[v])
                            state, out = execute(db, "SELECT array_elem_check(%s::numeric)::text", [v])
                            record(text, env, "invalid" if state else "valid", "resolvedLocal",
                                   dict(type=layers[0], rule="numeric-cell", sqlstate=state,
                                        failedWrite=1 if state else None, value=out))
        for mod in (4, 65536+1001+4, 65536+1047+4, 65536+2048+4, 1001*65536+4):
            env = dict(tables=[], routineInvocationArguments=[1], plpgsqlLocalBinding=domain(layers, 1231, mod))
            for text in pairs[line]:
                record(text, env, "unsupported", None, {})


def comparisons(db, pairs, record):
    for line in (4350, 4357, 4372, 4380):
        array = line >= 4372
        base = "int[]" if array else "int"
        name = TYPES[line]
        arg = "v[1]" if array else "v"
        written = {4350: [1], 4357: [1, 0], 4372: [1, 1], 4380: [1, 0]}[line]
        for tests, match in [([], lambda x: True), ([">= 0"], lambda x: True),
                             (["= 1"], lambda x: x == 1), (["<> 0"], lambda x: x != 0),
                             (["< 1"], lambda x: x < 1), (["> 1"], lambda x: x > 1),
                             (["> 0", "<= 1"], lambda x: 0 < x <= 1)]:
            with db.transaction(force_rollback=True):
                helpers = []
                clauses = []
                for i, predicate in enumerate(tests):
                    helper = (f"CREATE FUNCTION pred_{i}(v {base}) RETURNS boolean LANGUAGE plpgsql IMMUTABLE "
                              f"AS $$ BEGIN RETURN {arg} {predicate}; END; $$")
                    db.execute(helper)
                    helpers.append(helper)
                    clauses.append(f"CHECK (pred_{i}(value))")
                db.execute(f"CREATE DOMAIN {name} AS {base} " + " ".join(clauses))
                bad = next((i for i, x in enumerate(written, 1) if not match(x)), None)
                env = dict(tables=[], plpgsqlLocalBinding=domain([name], 1007 if array else 23, checks=helpers))
                for text in pairs[line]:
                    code, _ = execute(db, text)
                    require(code == ("23514" if bad else None), (text, helpers, code))
                    record(text, env, "invalid" if code else "valid", "resolvedLocal",
                           dict(type=name, rule="integer-checks", sqlstate=code, failedWrite=bad))


def extension(db, pairs, record):
    with db.transaction(force_rollback=True):
        db.execute("CREATE EXTENSION hstore")
        version, schema, handler = db.execute("""
            SELECT e.extversion,n.nspname,t.typsubscript::regproc::text FROM pg_extension e
            JOIN pg_namespace n ON n.oid=e.extnamespace JOIN pg_type t ON t.typnamespace=n.oid
            WHERE t.typname='hstore' AND e.extname='hstore'
        """).fetchone()
        binding = dict(name="hstore", schema=schema, handler=handler, extension="hstore", version=version)
        notices = []

        def capture(diag):
            notices.append(diag.message_primary)

        db.add_notice_handler(capture)
        try:
            for text in pairs[387]:
                notices.clear()
                db.execute(text)
                require(notices == ['h = "a"=>"b", h[a] = b'], (text, notices))
                record(text, dict(tables=[], plpgsqlLocalBinding=binding), "valid", "resolvedLocal",
                       dict(type="hstore", rule="hstore-read", sqlstate=None, value="b"))
                for key in binding:
                    record(text, dict(tables=[], plpgsqlLocalBinding=dict(binding, **{key: "other"})),
                           "unsupported", None, {})
        finally:
            db.remove_notice_handler(capture)


def compilation(db, pairs, record):
    desc = dict(schema="public", name="wslot", exposeUnqualified=True, columns=[dict(name="i", type="integer")])
    cur = dict(schema="pg_catalog", name="refcursor", oid=1790)
    with db.transaction(force_rollback=True):
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "validator disabled")
        require(db.execute("SELECT 'refcursor'::regtype::oid").fetchone() == (cur["oid"],), cur)
        for text in pairs[3025]:
            state, _ = execute(db, text)
            require(state == "42601", (text, state))
            record(text, dict(tables=[], plpgsqlLocalBinding=cur), "invalid", "compileBinding",
                   dict(type="refcursor", stage="compilation", sqlstate=state))
            record(text, dict(tables=[], plpgsqlLocalBinding=dict(cur, oid=23)), "unsupported", None, {})
        for text in pairs[4752]:
            require(execute(db, text)[0] == "42704", text)
            for ddl, env in [("CREATE TYPE wslot AS (i int)", dict(tables=[], plpgsqlCompositeTypes=[desc])),
                             ("CREATE TABLE wslot (i int)", dict(tables=[desc]))]:
                with db.transaction(force_rollback=True):
                    db.execute(ddl)
                    state, _ = execute(db, text)
                    require(state == "42601", (text, state))
                    record(text, env, "invalid", "compileBinding", dict(type="wslot", stage="compilation", sqlstate=state))
            record(text, dict(tables=[], plpgsqlCompositeTypes=[dict(desc, name="elsewhere")]), "unsupported", None, {})


def exercise(db, pairs, record):
    for line, name in TYPES.items():
        for text in pairs[line]:
            if line in INLINE_TYPES:
                rule, issue, failed = INLINE_TYPES[line]
                record(text, dict(tables=[]), "invalid" if issue else "valid", "inlineType",
                       dict(type=name, rule=rule, sqlstate=issue, failedWrite=failed))
                continue
            kind = "compile-binding" if line in (3025, 4752) else "local-type"
            record(text, dict(tables=[]), "unsupported", "staticContract", dict(kind=kind, type=name))
    numerics(db, pairs, record)
    comparisons(db, pairs, record)
    extension(db, pairs, record)
    compilation(db, pairs, record)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = sources(EXE)
    counts = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        def record(text, env, status, field, values):
            check(Path(tmp) / "schema.json", text, env, status, field, values)
            counts[status] += 1

        exercise(db, pairs, record)
    require(counts == {"valid": 320, "invalid": 142, "unsupported": 46}, counts)
    print("PL/pgSQL local and compilation checks", dict(counts))


if __name__ == "__main__":
    main()
