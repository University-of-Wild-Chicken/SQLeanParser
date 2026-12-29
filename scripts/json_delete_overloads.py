"""Competing PostgreSQL 16.15 JSON deletion and extraction signatures."""
from collections import Counter
from pathlib import Path

from array_json_overloads import JsonReplay, stock_body, typed_report
from check_array_dimensions_cli import programs
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_range_literal_bodies_cli import native as native_body
from check_session_parameters_cli import direct, observe

# Name, first argument type and stock result OID. The public competitors
# accept varchar[] variadically and all return integer (OID 23).
FUNCTIONS = (
    ("jsonb_delete", "jsonb", 3802),
    ("json_extract_path", "json", 114),
    ("json_extract_path_text", "json", 25),
    ("jsonb_extract_path", "jsonb", 3802),
    ("jsonb_extract_path_text", "jsonb", 25),
)
TYPES = {25: "text", 114: "json", 3802: "jsonb"}
SOURCES = "d57730b9de827e9713c44fdfcf1e8a0156fe4373063bfab18755b16ef9a4384b"
NATIVE = "a82fb7d574457f42d6771cfc9c037af0378fb1c647f6c5013ea51920059dbec2"


def definitions(namespace):
    signatures = [(name, typ, "VARIADIC varchar[]") for name, typ, _ in FUNCTIONS]
    signatures += [("jsonb_delete", "jsonb", typ) for typ in ("varchar", "smallint", "text[]", "integer")]
    return [f"CREATE FUNCTION {namespace}.{name}({typ},{tail}) RETURNS integer LANGUAGE SQL AS $$SELECT 99$$"
            for name, typ, tail in signatures]


def calls():
    # The ordinary array has no stock match. The scalar smallint and
    # varchar beat implicit conversion to integer and text respectively.
    yield "scalar", "jsonb_delete", "'{}'::jsonb,'a'::varchar", 3802
    yield "index", "jsonb_delete", "'[1]'::jsonb,0::smallint", 3802
    yield "array", "jsonb_delete", "'{}'::jsonb,ARRAY['a']", None
    for name, typ, oid in FUNCTIONS:
        obj = """'{"a":{"b":"x"}}'::""" + typ
        yield "expanded", name, f"{obj},'a'::varchar,'b'::varchar", oid
        yield "variadic", name, f"{obj},VARIADIC ARRAY['a'::varchar,'b'::varchar]", oid


def batches():
    visible, hidden, first = [], [], []
    for form, name, args, oid in calls():
        call = f"{name}({args})"
        quoted = f'"{name}"({args})'
        for group, value in (("visible", call), ("quoted", quoted), ("nested", f"pg_catalog.abs({call})")):
            visible.append((group, "select", f"SELECT {value} AS v", 23))
        visible.append(("qualified", "select", f"SELECT pg_catalog.{call} AS v", oid))
        hidden.append(("hidden", "select", f"SELECT {call} AS v", oid))
        if form == "variadic":
            visible.append(("literal", "select", f"SELECT $${call}$$::text AS v", 25))
        if form not in ("scalar", "array", "variadic"):
            continue
        # A successful addition distinguishes an integer competitor from
        # the stock result even in a PERFORM that discards its value.
        for kind, sql in programs("integer", call + " + 1"):
            if kind != "select":
                visible.append(("visible", kind, sql, 23))
        if oid is not None:
            for kind, sql in programs(TYPES[oid], "pg_catalog." + call):
                if kind != "select":
                    visible.append(("qualified", kind, sql, oid))
            for kind, sql in programs(TYPES[oid], call):
                if kind != "select":
                    hidden.append(("hidden", kind, sql, oid))
    # Identical signatures depend on whether pg_catalog is implicit
    # (first) or explicitly placed after public.
    for args in ("'[0]'::jsonb,0", "'{}'::jsonb,VARIADIC ARRAY['a']"):
        sql = f"SELECT jsonb_delete({args}) AS v"
        visible.append(("catalogFirst", "select", sql, 3802))
        first.append(("publicFirst", "select", sql, 23))
    yield ["public"], definitions("public"), visible
    yield ["public"], definitions("alt"), hidden
    yield ["public", "pg_catalog"], definitions("public"), first


def oracle(db, group, kind, sql, oid):
    if kind == "select":
        with db.transaction(force_rollback=True):
            observed = observe(db, sql)
        expected = ("42883", [], []) if oid is None else ("00000", [], [("v", oid)])
    else:
        observed = native_body(db, kind, sql)
        expected = ("00000", None if kind == "do" else "00000")
    require(observed == expected, (group, kind, sql, observed, expected))
    return observed


def verify(report, group, kind, oid, checked, sql):
    require(report["assurance"] == ("executable" if checked else "declarative"), (sql, report))
    if oid is None:
        require(report["status"] == ("rejected" if checked else "invalid") and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql.42883" and "outputColumns" not in report,
                (sql, report))
    else:
        columns = [("v", TYPES[oid])] if kind == "select" else []
        require(report["status"] == ("checked" if checked else "valid")
                and report["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
                and report["typePrecision"] == ("family" if checked else "exact")
                and [(c["name"], c["type"]) for c in report["outputColumns"]] == columns,
                (sql, report))


def check(binary: Path, bins: Path, path: Path) -> dict:
    groups, bodies, contexts = Counter(), Counter(), Counter()
    native, replay, samples = [], JsonReplay(), list(batches())
    require(fingerprint(samples) == SOURCES, "changed JSON overload controls")
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        for search, definitions_sql, entries in samples:
            schema = dict(tables=[], routineRegistry=dict(searchPath=search, definitions=definitions_sql))
            rows = typed(binary, path, [e[2] for e in entries], schema)
            rendered = typed(binary, path, [a["canonical"] for a in rows], schema)
            with db.transaction(force_rollback=True):
                db.execute("CREATE SCHEMA alt")
                db.execute("SET LOCAL search_path = " + ", ".join(search))
                # Run the identical body in public before installing the
                # competing signatures. Its failure must be type-related.
                for (group, kind, sql, _), row in zip(entries, rows, strict=True):
                    if group == "visible" and kind != "select":
                        for text in (sql, row["canonical"]):
                            native.append(stock_body(db, kind, text))
                for definition in definitions_sql:
                    db.execute(definition)
                cache = {}
                for entry, a, b in zip(entries, rows, rendered, strict=True):
                    group, kind, sql, oid = entry
                    competing = group in ("visible", "quoted", "nested", "catalogFirst", "publicFirst")
                    require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
                    if kind == "select":
                        groups[group] += 1
                    else:
                        bodies[group] += 1
                        contexts[kind] += 1
                    for text, row in ((sql, a), (a["canonical"], b)):
                        native.append(oracle(db, group, kind, text, oid))
                        contract = direct(binary, path, text, "contract")
                        checked = direct(binary, path, text, "checked")
                        if not competing:
                            verify(contract, group, kind, oid, False, text)
                            verify(checked, group, kind, oid, True, text)
                        typed_report(kind, "resolved" if competing else group, row, contract)
                        replay.record(db, cache, entry, kind, oid, competing, text, row, contract, checked)
    require(groups == dict(visible=13, quoted=13, nested=13, qualified=13, hidden=13,
                           literal=5, catalogFirst=2, publicFirst=2), groups)
    require(bodies == dict(visible=49, qualified=42, hidden=42)
            and len(contexts) == 7 and set(contexts.values()) == {19}, (bodies, contexts))
    require(fingerprint(native) == NATIVE, ("native JSON overload drift", fingerprint(native)))
    history = replay.summary(
        publication="2026-12-29-visible-overloads/json-key-calls.json",
        sha="05f45ef1fdb04c6676e3a04a559092a7892125920d8b934b12ae8a130067ce93",
        syntax="c3202de8a23a8f04445755c32bd35733bb8ed83c634a839e4d05422402e18f94",
        guards="7056af76c629b1e32228ac5f200a9c787f75783aed740326fb75c3fdfab924ab",
        bindings="9f5d4e9d926d8c38f253ac8aaded46685a78677b51c30d9c558e6b5b7a1a4721",
        samples=samples, native=native, resolved=92)
    return dict(helperSha256=digest(Path(__file__)), groups=groups, bodyGroups=bodies, bodyKinds=contexts,
                queryContexts=sum(groups.values()), bodyContexts=sum(bodies.values()),
                contexts=sum(groups.values()) + sum(bodies.values()), sourcesSha256=SOURCES,
                nativeSha256=NATIVE, **history)
