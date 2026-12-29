#!/usr/bin/env python3
"""Check PL/pgSQL catalog observations, handler outcomes and first-use requirements."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, EXE, invoke
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed
from check_plpgsql_source_bodies import complete_definitions
from check_postgresql_grammar_cli import require


PINS = {
    11: ("security", "extension-entry"), 253: ("matview", "view-sequence"),
    256: ("truncate", "full-join-return"), 257: ("xml", "xpath-text"),
    978: ("polymorphism", "named-lookup"), 1302: ("privileges", "protected-call"),
    1453: ("privileges", "strict-backend-call"), 1663: ("alter_table", "rewrite-check"),
    3945: ("plpgsql", "self-comment"),
}
PAIRS = "42af6dfc206bcf69445efe4b8e5cbda736f9fecf7c0dd10587854b247992f739"


def forms():
    out = {}
    for (source, _, line, text), *_ in complete_definitions([])[2]:
        if line in PINS and Path(source).stem == PINS[line][0]:
            item = typed(EXE, text)
            rendered = item["canonical"]
            again = typed(EXE, rendered)
            require(line not in out and again["ast"] == item["ast"] and again["canonical"] == rendered, line)
            out[line] = text, rendered
    digest = hashlib.sha256(json.dumps(sorted(out.items()), separators=(",", ":")).encode()).hexdigest()
    require(digest == PAIRS, ("unreviewed entry observations", digest))
    return out


def check(path, text, fact, code, expected, inline_status):
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text(json.dumps({"tables": [], **({} if fact is None else {"plpgsqlEntry": fact})}))
    inline = inline_status is not None
    for tier in ("contract", "checked"):
        flags = ["--assurance", tier, "--schema", str(path)]
        reply = invoke(flags, stdin=text)
        doc = json.loads(reply.stdout)
        state = "unsupported" if code in ("open", "outside") else "invalid" if code else "valid"
        projected = code == "open" and expected == "xpath-text"
        if code == "open" and expected == "named-lookup":
            state = "invalid"
            require(doc["diagnostic"]["code"] == "postgresql.42883" and doc["bodyLookup"]["rule"] == "named-argument"
                    and doc["externalConditions"], doc)
        if projected:
            state = "valid"
        want = state if tier == "contract" else {"valid": "checked", "invalid": "rejected"}.get(state, state)
        require(reply.returncode == EXIT_CODES[doc["status"]], doc)
        if "bodyContext" in doc:
            from plpgsql_body_context import symbolic_body
            require(code == "open" and fact is None and not inline, (text, doc))
            require(symbolic_body(doc)["status"] == want, (text, doc))
        else:
            require(doc["status"] == want, (text, fact, code, doc))
        if code == "open":
            if projected:
                action = doc["inlineType"]
                require(doc["externalConditions"] and action["entryObservation"]["xpathEvaluated"], action)
                plan = action["requirements"]
            else:
                plan = doc["staticContract"]
            require(plan["kind"] == expected and plan["conditions"] and plan["obligations"]
                    and plan["invocation"] == "unresolved" and "registration" not in plan, plan)
            require("entryObservation" not in doc, doc)
        elif code == "outside":
            require("entryObservation" not in doc and "staticContract" not in doc, doc)
        else:
            require(doc["entryObservation"] == expected and doc["externalConditions"]
                    and "staticContract" not in doc, (text, fact, doc, expected))
            if code:
                require(doc["diagnostic"]["code"] == "postgresql." + code, doc)
        if tier == "contract":
            if inline:
                result = doc
            else:
                creation = doc.pop("creationAssurance")
                check_registration(EXE, path, text, creation)
                result = {**creation, "bodyAssurance": doc}
    item = json.loads(invoke(["--postgres-typed", "--schema", str(path)], stdin=text).stdout)["statements"][0]
    if inline:
        compilation = item["static"].pop("inlineCompilation")
        require(compilation["status"] == ("valid" if projected else inline_status), (text, compilation))
    require(item["static"] == result, (text, fact, item, result))


def observe(db, sql, code=None, params=None):
    import psycopg
    try:
        with db.transaction():
            cur = db.execute(sql, params)
            value = cur.fetchall() if cur.description else []
    except psycopg.Error as exc:
        require(code and code == exc.sqlstate, (sql, code, exc.sqlstate, str(exc)))
        return None
    require(not code, (sql, code, value))
    return value


def activity(db, queries, record):
    for i, pair in queries.items():
        for text in pair:
            record(text, None, "open", PINS[i][1])
            record(text, {}, "outside", None)

    def sample(text, fact, code=None, value=None, **data):
        record(text, fact, code, dict(value=value, sqlstate=code, **data))
        record(text, {**fact, "unknown": True}, "outside", None)

    for q in queries[253]:
        for collision, denied in [(None, False), ("mvtest1", False), ("mvtest2", False), (None, True)]:
            with db.transaction(force_rollback=True):
                db.execute(q)
                if collision:
                    db.execute("CREATE TABLE " + collision + "(a int)")
                if denied:
                    db.execute("CREATE ROLE entry_reader")
                    db.execute("SET LOCAL ROLE entry_reader")
                code = "42501" if denied else "42P07" if collision else None
                observe(db, "SELECT mvtest_func()", code)
                rows = db.execute("""SELECT c.relname,a.attname,c.relispopulated FROM pg_class c
                        JOIN pg_attribute a ON c.oid=a.attrelid AND a.attnum=1
                        WHERE c.relkind='m' AND c.relname IN ('mvtest1','mvtest2') ORDER BY 1""").fetchall()
                created = [dict(name=name, column=col, integer=1, populated=pop) for name, col, pop in rows]
                require(len(rows) == (0 if code else 2), (q, rows))
                if not code:
                    require(db.execute("SELECT x FROM mvtest1").fetchall() == [(1,)], rows)
                    observe(db, "SELECT * FROM mvtest2", "55000")
                extras = dict(collision=collision) if collision else {} if denied else dict(created=created)
                sample(q, dict(canCreate=not denied, occupied=[collision] if collision else []), code, **extras)

    for q in queries[3945]:
        for owner in (True, False):
            with db.transaction(force_rollback=True):
                db.execute(q)
                if not owner:
                    db.execute("CREATE ROLE entry_reader")
                    db.execute("SET LOCAL ROLE entry_reader")
                code = None if owner else "42501"
                rows = observe(db, "SELECT unreserved_test()", code)
                comment = db.execute("SELECT obj_description('unreserved_test()'::regprocedure,'pg_proc')").fetchone()[0]
                require((comment == "this is a test" and rows == [(42,)]) if owner else comment is None, (rows, comment))
                sample(q, dict(visibleSelf="unreserved_test", owner=owner), code,
                       42 if owner else None, **(dict(comment=comment) if owner else {}))

    for q in queries[1663]:
        for ddl in ("ALTER TABLE public.probe ADD COLUMN j integer", "TRUNCATE public.probe",
                    "DROP TABLE public.probe"):
            with db.transaction(force_rollback=True):
                db.execute("CREATE TABLE public.probe(i integer)")
                db.execute(q)
                oid = db.execute("SELECT 'probe'::regclass::oid").fetchone()[0]

                def file():
                    return db.execute("SELECT (SELECT relfilenode FROM pg_class WHERE oid=%s)", (oid,)).fetchone()[0]
                before = file()
                value = observe(db, "SELECT check_ddl_rewrite('probe',%s)", params=[ddl])[0][0]
                after = file()
                require(value == (None if after is None else before != after), (ddl, before, after, value))
                sample(q, dict(before=before, after=after, commandSucceeded=True), value=value)

    for q in queries[256]:
        for left, right in [(None, None), ([], None), ([], []), ([], [3, 1]), ([5], []),
                            ([4, 1, 1, -1], [1, 1, 5, 0]), ([-2147483648, 4], [2147483647, 4])]:
            with db.transaction(force_rollback=True):
                db.execute(q)
                for name, xs in (("truncprim", left), ("truncpart", right)):
                    if xs is not None:
                        db.execute("CREATE TABLE " + name + "(a int NOT NULL)")
                        db.execute("INSERT INTO " + name + " SELECT unnest(%s::int[])", [xs])
                code = "42P01" if left is None or right is None else None
                value = observe(db, "SELECT pktb::text,pkval,fktb::text,fkval FROM tp_chk_data()", code)
                sample(q, dict(left="truncprim", right="truncpart", key="a", leftKeys=left, rightKeys=right),
                       code, None if code else [list(row) for row in value])

    for q in queries[978]:
        for resolution in ("missing", "int4-identity"):
            with db.transaction(force_rollback=True):
                info = []

                def capture(diag):
                    info.append(diag.message_primary)
                db.add_notice_handler(capture)
                try:
                    code = "42883" if resolution == "missing" else None
                    if not code:
                        db.execute("CREATE FUNCTION dfunc(a int) RETURNS int LANGUAGE sql AS 'SELECT $1'")
                    observe(db, q, code)
                    require(info == ([] if code else ["r = 1"]), info)
                finally:
                    db.remove_notice_handler(capture)
                sample(q, dict(callee="dfunc", parameter="a", resolution=resolution), code, None if code else 1)

    for q in queries[1302]:
        for status in ("missing", "completed", "division-by-zero"):
            with db.transaction(force_rollback=True):
                if status == "completed":
                    db.execute("CREATE FUNCTION unwanted_grant() RETURNS int LANGUAGE sql AS 'SELECT 1'")
                elif status == "division-by-zero":
                    db.execute("CREATE FUNCTION unwanted_grant() RETURNS int LANGUAGE sql AS 'SELECT 1/0'")
                db.execute(q)
                result = observe(db, "SELECT unwanted_grant_nofail(3)")[0][0]
                require(result == (1 if status == "completed" else 2), status)
                sample(q, dict(callee="unwanted_grant", outcome=status), value=result, caught=result == 2)

    for q in queries[1453]:
        with db.transaction(force_rollback=True):
            require(db.execute("SELECT bool_and(proisstrict) FROM pg_proc WHERE proname='pg_terminate_backend'")
                    .fetchone() == (True,), "expected strict builtin")
            db.execute(q)
            require(observe(db, "SELECT terminate_nothrow(NULL)") == [(None,)], q)
            sample(q, dict(pid=None, stockStrict=True), operationInvoked=False)
            record(q, dict(pid=1, stockStrict=True), "outside", None)

    for q in queries[257]:
        require(db.execute("SHOW server_encoding").fetchone() == ("UTF8",), "encoding")
        observe(db, q)
        sample(q, dict(encoding="UTF8", stockXml=True), xpathEvaluated=True)

    import psycopg
    db.execute("CREATE DATABASE entry_latin1 TEMPLATE template0 ENCODING 'LATIN1' LC_COLLATE 'C' LC_CTYPE 'C'")
    with psycopg.connect(host=db.info.host, port=db.info.port, user=db.info.user,
                         dbname="entry_latin1", autocommit=True) as latin:
        require(latin.execute("SHOW server_encoding").fetchone() == ("LATIN1",), "encoding")
        for q in queries[257]:
            observe(latin, q)
            sample(q, dict(encoding="LATIN1", stockXml=True), xpathEvaluated=False)

    # Observe only the first statement of the extension fixture. No extension update is executed.
    with db.transaction(force_rollback=True):
        db.execute("CREATE EXTENSION seg")
        observe(db, "CREATE EXTENSION seg VERSION '1.2'", "42710")
        for q in queries[11]:
            sample(q, dict(installedExtension="seg"), "42710")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    counts = Counter()
    with TemporaryDirectory() as temp, local_cluster(args.local_bin) as db:
        queries = forms()
        # The named call is deferred until execution. Only the compact XML
        # projection supplies the compilation catalog as well as an encoding.
        inline = {text: state for line, state in [(978, "valid"), (257, "unsupported")]
                  for text in queries[line]}

        def record(text, fact, code, expected):
            check(Path(temp) / "entry.json", text, fact, code, expected, inline.get(text))
            counts[code or "valid"] += 1
        activity(db, queries, record)
    require(counts == {"valid": 34, "outside": 70, "open": 18, "42P07": 4, "42501": 4,
                       "42P01": 4, "42883": 2, "42710": 2}, counts)
    print("PostgreSQL 16.15 PL/pgSQL first-use observations", dict(counts))


if __name__ == "__main__":
    main()

