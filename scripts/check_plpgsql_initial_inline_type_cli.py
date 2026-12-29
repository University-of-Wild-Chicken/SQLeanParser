#!/usr/bin/env python3
"""Replay first-declaration exclusions separately from entry with supplied types."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, ROOT
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_pl_bodies_cli import INLINE_LOCAL_TYPES, sha
from check_initial_pl_inline_cli import REVIEWED, STAGE, direct_body
from check_inline_types_cli import inspect, observe
from check_postgresql_grammar_cli import require
from plpgsql_installed_context import installed_caller
from check_sql_polymorphic_families_cli import assurance
from check_vendored_postgresql_cli import source_spans, vendored_sources


def reviewed():
    cases = {}
    for file, path, _ in vendored_sources():
        if file not in ("contrib/hstore/sql/hstore.sql", "src/test/regress/sql/plpgsql.sql"):
            continue
        text = path.read_text()
        statements = ((a, b) for kind, a, b in source_spans(text) if kind == "sql")
        for pos, (start, end) in enumerate(statements, 1):
            sql = text[start:end]
            key = sha(sql)
            if key in REVIEWED:
                require(key not in cases, (file, pos))
                cases[key] = (file, pos, sql)
    require(cases.keys() == REVIEWED.keys() == INLINE_LOCAL_TYPES.keys(), "changed inline corpus")
    return cases


def inventory(db):
    text = (ROOT / "SQLean/InitialCatalog/Types.lean").read_text()
    names = json.loads(re.search(r"def catalogNames : List String :=\s*(\[[^\]]*\])", text)[1])
    path, = db.execute("SELECT current_schemas(true)").fetchone()
    visible = db.execute("""SELECT n.nspname, t.typname FROM pg_type t
        JOIN pg_namespace n ON n.oid = t.typnamespace WHERE n.nspname = ANY(current_schemas(true))
        ORDER BY t.typname::text COLLATE "C" """).fetchall()
    require(path == ["pg_catalog", "public"] and visible == [("pg_catalog", n) for n in names],
            "changed initial type inventory")
    return digest(visible)


def native(db, text, state, missing=None):
    try:
        with db.transaction(force_rollback=True):
            db.execute("SET TRANSACTION READ ONLY")
            db.execute(text)
    except psycopg.Error as exc:
        require(exc.sqlstate == state, (text, state, exc))
        if missing:
            require(exc.diag.source_function == "typenameType" and
                    exc.diag.message_primary == f'type "{missing}" does not exist', (text, exc))
        return
    require(state == "00000", (text, state))


def exclusion(args, db, text, doc, compilation=None):
    decl = doc["ast"]["doBlock"]["body"]["locals"][0]["scalar"]["decl"]
    name = decl["type"]["name"]["named"]["identifier"]
    require(decl["type"] == dict(name=dict(named=dict(identifier=name, schema=None)), modifiers=[])
            and not decl["constant"] and not decl["notNull"], decl)
    fact = dict(kind="missing-local-type", stage=STAGE, sqlstate="42704", position=1,
                variable=decl["name"], type=name, initializer=decl["initializer"] is not None,
                searchPath=["pg_catalog", "public"], entry="unreachable")
    static = doc["static"].copy()
    comp = static.pop("inlineCompilation")
    body = installed_caller(static["bodyAssurance"])
    require(static["stage"] == comp["stage"] == STAGE and comp["status"] == "invalid" and
            comp["diagnostic"] == static["diagnostic"] and static["diagnostic"]["code"] == "postgresql.42704"
            and "initialInlineType" not in body and "inlineType" not in static, static)
    if compilation is None:
        require(body["status"] == "unsupported" and body["diagnostic"]["code"] == "plpgsql_local_type", body)
    else:
        require(body == compilation and body["priorDiagnostic"]["code"] == "plpgsql_local_type", body)
    static["bodyAssurance"] = direct_body(text, static["bodyAssurance"])
    for mode, expected in [("contract", "invalid"), ("checked", "rejected")]:
        result = assurance(args.binary, text, mode)
        caller = installed_caller(result["bodyAssurance"])
        if compilation is None:
            require(caller["status"] == "unsupported", caller)
        else:
            require(caller == dict(compilation, assurance=result["assurance"], status=expected), caller)
        require(result["status"] == expected and result["stage"] == STAGE and
                result["diagnostic"] == comp["diagnostic"]
                and result["externalConditions"] and result["evidence"] == "none", result)
        require("initialInlineType" not in result if args.baseline else result["initialInlineType"] == fact, result)
        if mode == "contract":
            require(result == static, (result, static))
    native(db, text, "42704", name)
    return static.get("initialInlineType")


def replay(args, db, path):
    cases = reviewed()
    texts = [sql for _, _, sql in cases.values()]
    original = typed(args.binary, path, texts, None)
    canonical = [d["canonical"].removesuffix(";") for d in original]
    require([sha(t) for t in canonical] == [REVIEWED[k] for k in cases], "changed DO rendering")
    rendered = typed(args.binary, path, canonical, None)
    supplied = typed(args.binary, path, texts + canonical, {"tables": []})
    # Alternate the two contexts to catch leakage from adjacent statements.
    contexts = [{"tables": [], "plpgsqlLocalBinding": {}}, {"tables": []}] * len(texts)
    mixed = typed(args.binary, path, [q for q in texts for _ in range(2)], {"statementContexts": contexts})
    rows = []
    for i, (key, (file, pos, sql)) in enumerate(cases.items()):
        a, b = original[i], rendered[i]
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], (file, pos))
        opened = mixed[2*i]["static"]
        require(opened["status"] == opened["inlineCompilation"]["status"] == "unsupported" and
                opened["diagnostic"]["code"] == "plpgsql_local_type" and "initialInlineType" not in opened and
                mixed[2*i+1]["static"] == supplied[i]["static"], (file, pos, opened))
        results = []
        for text, doc, explicit in [(sql, a, supplied[i]), (canonical[i], b, supplied[len(texts)+i])]:
            fact = exclusion(args, db, text, doc)
            body = installed_caller(doc["static"]["bodyAssurance"])
            require(body["staticContract"]["invocation"] == "unresolved" and
                    body["independentBody"]["stage"] == "inline-entry", body)
            compact = explicit["static"]
            require(explicit["ast"] == doc["ast"] and "initialInlineType" not in compact and
                    compact["inlineCompilation"]["status"] == "valid", compact)
            entry = observe(db, explicit["ast"], text)
            inspect(compact, entry)
            require(entry["state"] == (INLINE_LOCAL_TYPES[key] or "00000"), entry)
            results.append(dict(initialInlineType=fact, initialCompilation="42704",
                                initialBody=body["status"], suppliedTypeEntry=entry))
        require(results[0] == results[1], results)
        rows.append(dict(source=file, statement=pos, sqlSha256=key, canonicalSha256=REVIEWED[key], **results[0]))
    return rows


def declaration_controls(binary, path, pairs, spellings):
    # In the fresh profile the independently checked declaration is nested
    # under the original compilation failure. An explicit empty catalog
    # reports it directly. A caller with variables keeps the prior obligation.
    locations = {
        0: (1, "x", None, "absent_type"), 1: (1, "X", None, "Absent_T"),
        2: (1, "v", None, "absent_t"), 3: (2, "y", None, "absent_t"),
        5: (1, "x", "public", "absent_t"), 6: (1, "x", None, "absent_table"),
    }
    rich_pins = ["b9fa078dc862748401c690adb2d6ee3c433cf1cd246195cd32704bad3496599f",
                 "35aefe7660e3ca3bd98413a18a89901874bb1af2498b812fadcfdd6437ae8411"]
    checked = {}
    for column, docs in enumerate(spellings):
        texts = [pair[column] for pair in pairs]
        rich = typed(binary, path, texts, dict(tables=[], rawModeVariables=["v"]))
        compact = typed(binary, path, texts, dict(tables=[]))
        require(digest([r["static"] for r in rich]) == rich_pins[column], "changed explicit variable context")
        for i, (position, name, namespace, target) in locations.items():
            old = rich[i]["static"]
            require(old["status"] == old["inlineCompilation"]["status"] == "unsupported", old)
            state = "42P01" if i == 6 else "42704"
            reason = "plpgsql_row_type" if i == 6 else "plpgsql_local_type"
            lookup = (dict(relation=target, schema=namespace, column=None) if i == 6 else
                      dict(type=target, schema=namespace, array=False, typeRef=False))
            facts = dict(lookup=lookup, position=position, variable=name, sqlstate=state, stage="compilation")
            analysis = dict(rule="local-declaration", stage=STAGE, sqlstate=state, facts=facts)
            require(docs[i]["ast"] == rich[i]["ast"] == compact[i]["ast"], texts[i])
            result = compact[i]["static"].copy()
            comp = result.pop("inlineCompilation")
            require(comp == docs[i]["static"]["inlineCompilation"] and comp["status"] == "invalid"
                    and comp["diagnostic"]["code"] == "postgresql." + state, comp)
            require(result == docs[i]["static"]["bodyAssurance"] and result["stage"] == STAGE
                    and result["profile"] == "sqlean-pg16-routine-analysis-v0.1"
                    and result["status"] == "invalid" and result["evidence"] == "none"
                    and result["diagnostic"]["code"] == "postgresql." + state
                    and result["priorDiagnostic"] == old["diagnostic"] and old["diagnostic"]["code"] == reason
                    and result["routineAnalysis"] == analysis, result)
            conditions = " ".join(result["externalConditions"])
            require("default settings and search path" in conditions and "empty public schema" in conditions,
                    conditions)
            require(checked.setdefault(i, result) == result, texts[i])
    return checked


def controls(args, db, path):
    # The first three must fail before a second lookup, initialization or RAISE.
    examples = [
        ("DO $$ DECLARE x absent_type := 1/0; y another_type; BEGIN NULL; END $$", "42704"),
        ('DO $$ DECLARE "X" "Absent_T" := 1; BEGIN NULL; END $$', "42704"),
        ("DO $$ DECLARE v absent_t; BEGIN RAISE EXCEPTION 'not reached'; END $$", "42704"),
        ("DO $$ DECLARE x int; y absent_t; BEGIN NULL; END $$", "42704"),
        ("DO $$ DECLARE x pg_catalog.oid; BEGIN NULL; END $$", "00000"),
        ("DO $$ DECLARE x public.absent_t; BEGIN NULL; END $$", "42704"),
        ("DO $$ DECLARE x absent_table%ROWTYPE; BEGIN NULL; END $$", "42P01"),
        ("DO $$ DECLARE x int := 1/0; BEGIN NULL; END $$", "22012"),
        ("DO $$ DECLARE x int; BEGIN RAISE EXCEPTION 'reached'; END $$", "P0001"),
    ]
    first = typed(args.binary, path, [sql for sql, _ in examples], None)
    pairs = [(sql, d["canonical"]) for (sql, _), d in zip(examples, first, strict=True)]
    pin = digest(pairs)
    require(pin == "f1db559f7406e4f6362dec3fe14ec067df2109d60c44df01e241dfd80864abf6", pin)
    second = typed(args.binary, path, [t for _, t in pairs], None)
    lookups = {} if args.baseline else declaration_controls(args.binary, path, pairs, (first, second))
    for i, ((sql, state), a, b) in enumerate(zip(examples, first, second, strict=True)):
        for text, doc in [(sql, a), (a["canonical"], b)]:
            if i < 3:
                exclusion(args, db, text, doc, lookups.get(i))
            else:
                comp = doc["static"]["inlineCompilation"]
                require("initialInlineType" not in doc["static"] and
                        comp["status"] == ("invalid" if state in ("42704", "42P01") else "valid"), doc)
                native(db, text, state)
    return dict(count=len(pairs), sha256=pin)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "schema.json"
        names = inventory(db)
        rows = replay(args, db, path)
        checks = controls(args, db, path)
        require(inventory(db) == names, "supplied type escaped rollback")
        report = dict(binarySha256=sha256(args.binary.read_bytes()).hexdigest(), baseline=args.baseline,
                      postgresql=db.info.server_version, inventorySha256=names, pairs=rows, controls=checks)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Matched {len(rows)} stock inline failures and separate supplied-type entries, "
          f"{checks['count']} controls, both spellings. Baseline = {args.baseline}.")


if __name__ == "__main__":
    main()
