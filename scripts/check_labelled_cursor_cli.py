#!/usr/bin/env python3
"""Check labelled PL/pgSQL cursors, lexical collisions and registration on PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_fresh_registration_cli import ENV, direct
from check_plpgsql_motion_counts_cli import fingerprint, parse
from check_postgresql_grammar_cli import COMMIT, ROOT, inventory, require, strict_json, validate_report

PROBE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/labelled-cursor-probe.json"
PROBE_SHA = "b6b8c3b0002531e65f73859b23bc7a6d1cf6f21c05de88b34074865d366d3829"
PIN = "96993bda453a8c9187a8cdc5947fb4863a3572eb7947dbd94a4c3f2882f125bd"


def cases():
    data = PROBE.read_bytes()
    require(sha256(data).hexdigest() == PROBE_SHA, "historical labelled cursor probe changed")
    original = strict_json(data)["cases"]
    for row in original:
        yield row["name"], row["sql"], row["native"]["create"]
    sources = {r["name"]: r["sql"] for r in original}
    first, loop = sources["qualified"], sources["loop"]
    for token in ["user", "check", "join", "next"]:
        yield token, first.replace("select", token), "00000"
    yield "case-fold", first.replace("src.select", "Src.SELECT"), "00000"
    all_qualified = first.replace("OPEN select", "OPEN src.select").replace("CLOSE select", "CLOSE src.select")
    yield "all-qualified", all_qualified, "00000"
    yield "wrong-case", first.replace("src.select", 'src."Select"'), "42601"
    yield "wrong-label-loop", loop.replace("src.select", "other.select"), "42601"
    yield "overlap", first.replace("DECLARE", "DECLARE src record;"), "42804"
    shadow = "BEGIN DECLARE select int := 8; BEGIN "
    yield "shadow-loop", loop.replace("BEGIN FOR", shadow + "FOR").replace("RETURN 0;", "END; RETURN 0;"), "00000"
    args = loop.replace("select CURSOR FOR VALUES (10)", "select CURSOR(x int) FOR VALUES (x)")
    yield "positional", args.replace("src.select", "src.select(10)"), "00000"
    yield "named", args.replace("src.select", "src.select(x := 10)"), "00000"
    yield "missing", args, "42601"
    yield "excess", loop.replace("src.select", "src.select(10)"), "42601"
    nested = all_qualified.replace("BEGIN OPEN", shadow + "OPEN").replace("RETURN n;", "END; RETURN n;")
    yield "nested-shadow", nested, "00000"
    yield "quoted-dot", first.replace("select", '"x.y"'), "00000"


def quoted(sql):
    # Only replace the unquoted cursor component. SELECT after a block
    # name and "select" must resolve to the same PL/pgSQL datum.
    for word in ["select", "SELECT", "fetch", "limit", "join", "user", "check"]:
        sql = sql.replace("." + word, '."' + word.lower() + '"')
    return sql


def check_static(args, path, name, sql, state, item, rendered):
    static = item["static"]
    body = static["bodyAssurance"]
    require(static["stage"] == "plpgsql-creation" and body["stage"] == "plpgsql-body", static)
    expected = {
        "wrong-label": ("invalid", "postgresql.42601"),
        "wrong-case": ("unsupported", "plpgsql_cursor_binding"),
        "overlap": ("unsupported", "plpgsql_record_scope"),
        "wrong-label-loop": ("unsupported", "plpgsql_qualified_loop"),
        "missing": ("invalid", "plpgsql_cursor_arguments"),
        "excess": ("invalid", "plpgsql_cursor_arguments"),
    }
    if args.baseline:
        expected["quoted-loop"] = ("unsupported", "plpgsql_qualified_loop")
    require((body["status"], code(body)) == expected.get(name, ("valid", None)), (name, body))
    if args.baseline or name in {"shadow-loop", "nested-shadow", "wrong-label", "wrong-case",
                                "wrong-label-loop", "overlap"}:
        require(static["status"] == "unsupported" and code(static) == "plpgsql.creation_catalog",
                (name, static))
    elif state == "00000":
        require(static["status"] == "valid" and static["externalConditions"] and
                static["routineCompilation"] == dict(name="p", args=[], schema="public",
                                                     result=23, set=False, kind="f"), (name, static))
    else:
        require(static["status"] == "invalid" and code(static) == "postgresql." + state and
                "routineCompilation" not in static, (name, static))
    if args.baseline and name == "unqualified":
        require(rendered["status"] == "valid" and rendered["bodyAssurance"] == body, rendered)
    else:
        require(rendered == static, (name, "static drift after rendering", static, rendered))
    direct(args, path, sql, static)
    return dict(creation=static["status"], creationCode=code(static), body=body["status"],
                bodyCode=code(body), renderedCreation=rendered["status"])


def inspect(args, path, domain, name, sql, state):
    grammar = parse(args.binary, None, sql)
    validate_report(grammar, sql, family="CreateFunctionStmt", domain=domain)
    item = parse(args.binary, path, sql)
    ref = parse(args.binary, path, quoted(sql)) if quoted(sql) != sql else item
    require((ref is not None) == (name != "from"), name)
    require((item is None) == (name == "from" or (args.baseline and quoted(sql) != sql)), name)
    form, tree = (ref["canonical"], fingerprint(ref["ast"])) if ref else (None, None)
    row = dict(name=name, sql=sql, grammar=grammar["status"], typed="typed" if item else "typed-unavailable")
    if item:
        require(item["ast"] == ref["ast"] and item["canonical"] == form and item["static"] == ref["static"], name)
        again = parse(args.binary, path, form)
        require(again and again["ast"] == item["ast"] and again["canonical"] == form, name)
        row.update(assurance=check_static(args, path, name, sql, state, item, again["static"]),
                   canonical=form, astSha256=tree, exactRoundTrip=True)
    return row, (name, sql, form, tree)


def observe(db, state, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as exc:
            require(exc.sqlstate == state, (sql, exc.sqlstate, exc.diag.message_primary))
            return dict(create=exc.sqlstate)
        require(state == "00000", ("unexpected registration", sql))
        value, = db.execute("SELECT p()").fetchone()
        require(value == 10, (sql, value))
        return dict(create="00000", invoke="00000", value=value)


def compare(args, path):
    parser = sha256(args.binary.read_bytes()).hexdigest()
    path.write_text(json.dumps(ENV))
    domain = inventory()
    inputs = list(cases())
    require(len(inputs) == len({n for n, _, _ in inputs}) == len({s for _, s, _ in inputs}), "duplicate case")
    rows, pairs = zip(*(inspect(args, path, domain, *c) for c in inputs), strict=True)
    require(sha256(args.binary.read_bytes()).hexdigest() == parser, "parser changed")
    require(fingerprint(pairs) == PIN, ("review source, canonical forms and trees", fingerprint(pairs)))
    with local_cluster(args.local_bin.resolve()) as db, db.transaction(force_rollback=True):
        db.execute("CREATE ROLE regular NOLOGIN")
        db.execute("GRANT CREATE ON SCHEMA public TO regular")
        db.execute("SET LOCAL ROLE regular")
        db.execute("SET LOCAL search_path = public")
        require(db.execute("SELECT current_user, current_setting('is_superuser'), "
                           "current_setting('check_function_bodies')").fetchone() ==
                ("regular", "off", "on"), "unexpected role or function checks")
        for (_, sql, state), row in zip(inputs, rows, strict=True):
            row["native"] = observe(db, state, sql)
            if "canonical" in row:
                row["rendered"] = observe(db, state, row["canonical"])
                require(row["rendered"] == row["native"], row)
            require(db.execute("SELECT count(*) FROM pg_proc WHERE proowner = current_user::regrole")
                    .fetchone() == (0,), "probe survived rollback")
        server = db.info.server_version
    accepted = [r for r in rows if r["native"]["create"] == "00000"]
    counts = dict(accepted=dict(Counter(r["typed"] for r in accepted)),
                  body=dict(Counter(r.get("assurance", {}).get("body", "unavailable") for r in accepted)),
                  registration=dict(Counter(r.get("assurance", {}).get("creation", "unavailable") for r in accepted)),
                  negativeControls=dict(Counter(state for _, _, state in inputs if state != "00000")))
    print("Labelled cursors", len(rows), counts, flush=True)
    return dict(postgres=server, postgresCommit=COMMIT, parserSha256=parser, baseline=args.baseline,
                ordinaryRole="regular", checkFunctionBodies=True, snapshot=ENV,
                counts=counts, cases=rows, pin=PIN)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    args.binary = args.binary.resolve()
    with TemporaryDirectory() as work:
        report = compare(args, Path(work) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
