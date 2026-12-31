#!/usr/bin/env python3
"""Replay SELECT call actions against a disposable PostgreSQL 16.15 catalog.

Check upstream scalar headers with inert SQL definitions. Never install
upstream bodies and never Bind or Execute the reviewed source SELECTs.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-call-actions-v0.1"
SPEC = ROOT / "SQLean/SelectContract/CallActions.lean"
EXTENSIONS = {"adminpack": "2.1", "amcheck": "1.3", "cube": "1.5", "dblink": "1.2", "hstore": "1.8",
              "intarray": "1.5", "ltree": "1.2", "pg_trgm": "1.6", "pgstattuple": "1.5",
              "pg_visibility": "1.2", "postgres_fdw": "1.1", "pageinspect": "1.12",
              "xml2": "1.1", "uuid-ossp": "1.1", "pg_stat_statements": "1.10"}
NAMES = {
    "adminpack": "pg_file_sync pg_file_write pg_logdir_ls",
    "amcheck": "bt_index_check bt_index_parent_check",
    "cube": "cube cube_distance cube_subset",
    "dblink": "dblink_build_sql_delete dblink_build_sql_insert dblink_build_sql_update dblink_connect dblink_exec dblink_get_connections",
    "hstore": "akeys avals defined exist hstore hstore_to_json hstore_to_json_loose hstore_to_jsonb hstore_to_jsonb_loose",
    "intarray": "icount idx intset sort sort_asc sort_desc subarray uniq",
    "ltree": "lca ltree2text nlevel subltree text2ltree",
    "pageinspect": "fsm_page_contents get_raw_page gin_leafpage_items gin_metapage_info gin_page_opaque_info page_checksum page_header",
    "pg_catalog": "ascii brin_summarize_new_values current_setting currval gin_clean_pending_list nextval pg_partition_root pg_relation_size",
    "pg_stat_statements": "pg_stat_statements_reset",
    "pg_trgm": "set_limit",
    "pg_visibility": "pg_check_frozen pg_truncate_visibility_map pg_visibility pg_visibility_map pg_visibility_map_summary",
    "pgstattuple": "pg_relpages pgstatginindex pgstathashindex pgstatindex pgstattuple pgstattuple_approx",
    "postgres_fdw": "postgres_fdw_disconnect postgres_fdw_disconnect_all",
    "uuid-ossp": "uuid_generate_v1 uuid_generate_v1mc uuid_generate_v4",
    "xml2": "xpath_nodeset xslt_process",
}
# Indices into the sorted unique vendored SQL corpus. Only a header is
# consumed, never its language, file path, settings or function body.
HEADERS = ids("""
    3319-3320 3329 3345 3351 3360-3361 3370 3373 3382 3395-3398 3400-3403 3425 3432-3434 3458-3461 3464-3465
    3485 3520 3526 3533 3552-3554 3557-3558 3564-3565 3567 3574 3578 3580 3584 3591 3604 3606 3610 3615-3617
    3631-3633 3635 3638 3641 3644 3648-3653 3656-3658 3685 3700 3711-3716 3718-3721 3723-3724 3727 3729
    4196-4197 4207 26301 26316-26319 26328 26361 26363-26366 26371-26373 26401 26414 26421 26439 26455
    26465-26466 26471-26473 26475 26491 26495 26525 26528 26532 26534-26535 26537 26539 26541 26550-26551
    26553 26555-26556 26559 26564 26571 26575 26579 26628 26633 26938-26939 26943 26959 26966 26972 26981
    27024 27043
""")
REVIEWED = ids("""
    16217 16328 16343 16612 17195 17248-17254 17784 18109 18115-18117 18147 18417-18418 18488 18493-18500
    18776-18779 18814-18815 18851-18858 18884-18886 18980 18991-18997 19018-19021 19023-19029 19031-19035
    19101 19106-19111 19186 19465 19471-19472 19498-19505 19509-19511 19619-19624 19659 19802 19804 19808
    19810 19814 19816 19824-19826 19828-19830 19864 19872-19874 19900-19910 19940-19941 19967-19969 19972-19991
    20069 20086-20093 20155 20161 20164-20172 20203-20205 20210 20212 20214 20216 20303 20367 20396 20479
    20680-20686 20855 20863-20864 20882-20883 20894-20899 20929-20931 20934-20939 20955-20958 20961-20971
    20979 21277 21281 21284 21304-21309 21348-21351 21364-21365 21510 21525-21537 21544-21549 21627-21628
    21648-21649 21651 21655-21658 21713-21716 21725-21729 21785 21943 22039 22043 22075-22100 22118 22156-22166
    22180 22189-22190 22222-22226 22237 22271-22272 22315-22318 22331-22333 22614 22696-22698 22700 22703-22740
    22756-22758 22765-22786 22792 23176 23213 23383-23384 23411 23414-23415 23420-23424 23492-23495 23497
    23500-23502 23532 23638 23764-23766 32909-32911 32963-32964 33142 33331 34297-34298 34418 34470 34482
    34485-34486 34488 34491-34502 34515-34516 34518-34519 34558-34561 34595 34603-34607 34617-34618 34660-34664
    34676-34680 34694-34695 34719-34720 34722 34742 34890-34895 34897 34904 34917-34920 34967-34971 34976-34987
    35006-35007 35026-35031 35037 35039-35040 35042-35043 35045-35053 35068-35097 35105-35114 35172-35175
    35178 35180 35200 35202 35204-35206 35208-35209 35273 35275 35281-35283 35353 35368-35382 35385 35388-35391
    35393 35438-35444 35603 36014-36016 36085-36086 36126 36130-36135 36139-36151 36159-36166 36246-36247
    36284-36288 36300-36301 36380 36391-36392 36394-36399 36419 36426-36469 36473-36477 36479-36498 36529-36530
    36532-36538 36570-36571 36581-36584 36606-36621 36623 36712-36715 36717 36726-36727 36736-36741 36770-36771
    36798 36869 36924 36926-36927 36929-36933 36937-36940 36945-36948 36983 37093-37096 37098 37131-37132
    37140 37212 37238 37244 37248 37253 37267 37270-37271 37274 37281-37282
""")
RESOLVED = ids("""
    16217 16328 16343 18493-18500 18851-18858 18884-18886 18980 18991-18997 19018-19021 19023-19029 19031-19035
    19106-19111 19186 19471-19472 19500-19505 19509 19511 19659 19802 19804 19808 19810 19814 19816 19824-19826
    19828-19830 19864 19900 19972-19991 20086-20093 20155 20161 20164-20172 20204 20210 20212 20214 20216
    20367 20396 20479 20680-20683 20685-20686 20855 20864 20894 20899 20955-20958 20961-20963 20969-20971
    21277 21281 21304-21309 21348-21351 21364-21365 21510 21525-21537 21544-21546 21548-21549 21627-21628
    21648-21649 21655-21658 21714-21716 21725-21728 21785 21943 22039 22075-22080 22082-22100 22180 22189-22190
    22222-22226 22237 22271-22272 22315-22318 22696-22698 22700 22703 22706 22709-22715 22717-22739 22792
    23176 23213 23383-23384 23411 23414-23415 23420-23424 23492-23495 23497 23500-23502 23764-23766 34486
    34603 34618 34660-34664 34676-34680 34722 34904 34917-34920 35039-35040 35045-35048 35050-35053 35068-35069
    35072-35085 35087-35097 35172 35200 35273 35281-35283 35368-35382 35438-35440 35442 36126 36131 36145-36147
    36159-36165 36246-36247 36284-36288 36380 36394-36399 36426-36469 36473-36477 36479 36532-36534 36581
    36584 36606-36621 36712-36715 36727 36736-36740 36770-36771 36798 36924 36927 36983 37096 37140 37282
""")
INVALID = set(ids("""
    16217 16328 16343 18991-18997 19018-19021 19023-19025 19027-19029 19031-19034 19106-19111 19659 20955-20958
    20961-20963 20969-20970 21525-21537 21544-21546 21548-21549 34904 35281-35283 36164 36284-36288 36394-36399
    36426-36456 36473-36477
"""))
PAIRS = "0b4ffdd4eb49468e0fd623592e6681ad85884a2a0dbe577dbd7a7bd9ee6f0356"
TREES = "14195e644b47c7b170d61adc0e6d34d85188a0b71e867724b4da2146c58a9c16"
# Current syntax distinguishes comma-separated FROM items from CROSS JOIN.
LIST_PAIRS = "377a84087d6ef89be04e851fd9892e4a378f6a2c3a87737d00efad48ed8860a8"
LIST_TREES = "d6fb4955fc7de0f4409790040cade8af0108315df2f69cf2825e664234979494"
ALL_PRIOR = "f43afc79ec2f0d8f69d1294486931201f4dea550c8bf1c8a40427b8f794faab1"
PRIOR = "8fdbd6bc4169e42897089c4a82d76e57ea43f05c9e1f6d938092e56f8425dee9"
NATIVE = "c646ce7290288345f817d74d2640234fa00d5b434316ec6404307f689be8b6a1"
PLAN = "b094f754902b1b08b08a03cab5b54d79351f451b4ee091a0d25a324469bf944f"

ALIASES = {"integer": "int4", "int": "int4", "smallint": "int2", "bigint": "int8", "boolean": "bool",
           "real": "float4"}
TYPES = set("int4 int2 int8 bool float4 float8 numeric text name jsonb json date regclass bytea hstore "
            "varchar void uuid varbit oid money".split())
LABEL = {"int4": "int32", "int8": "bigint", "int2": "smallint", "float4": "real", "float8": "double precision",
         "_int4": "int32[]", "_text": "text[]", "_float4": "real[]", "_float8": "double precision[]",
         "_hstore": "public.hstore[]", "hstore": "public.hstore", "ltree": "public.ltree", "cube": "public.cube"}


def sqltype(s):
    typ = s.split()[-1]
    name = typ.removesuffix("[]")
    name = ALIASES.get(name, name)
    require(name in TYPES, (s, name))
    return ("_" if typ.endswith("[]") else "") + name


def header(sql):
    text = " ".join(sql.lower().split())
    m = re.match(r'^create (?:or replace )?function\s+(\w+)\s*\(([^()]*)\)\s*returns\s+'
                 r'(setof\s+)?(\w+(?:\[\])?)(?:\s|$)', text)
    require(m, text[:96])
    args = m[2].strip().split(",") if m[2].strip() else []
    inputs = []
    defaults = 0
    for arg in args:
        if re.search(r"=\s*''$", arg):
            arg = arg.split("=")[0]
            defaults += 1
        require(not re.search(r'\b(variadic|out|inout|in)\b', arg)
                and re.fullmatch(r'\s*(?:\w+\s+)?\w+(?:\[\])?\s*', arg), arg)
        inputs.append(sqltype(arg.strip()))
    return "declared", m[1], tuple(inputs), sqltype(m[4]), bool(m[3]), defaults


def installation(db, texts):
    from psycopg.sql import Identifier, SQL

    def pgtype(name):
        return Identifier("public" if name in {"hstore", "_hstore"} else "pg_catalog", name)

    for ext in EXTENSIONS:
        db.execute(SQL("CREATE EXTENSION {}").format(Identifier(ext)))
    versions = dict(db.execute("SELECT extname, extversion FROM pg_extension WHERE extname <> 'plpgsql'"))
    require(versions == EXTENSIONS, versions)
    headers = sorted(header(texts[i]) for i in HEADERS)
    require(len(headers) == len({h[1] for h in headers}) == 142, "changed source headers")
    for _, name, args, result, is_set, defaults in headers:
        formals = [pgtype(t) for t in args]
        if defaults:
            require(defaults == 1 and args[-1] == "text", (name, args))
            formals[-1] += SQL(" DEFAULT ''")
        kind = SQL("SETOF ") if is_set else SQL("")
        db.execute(SQL("CREATE FUNCTION {}({}) RETURNS {}{} LANGUAGE SQL VOLATILE AS 'SELECT NULL::{}'").format(
            Identifier("public", name), SQL(",").join(formals), kind, pgtype(result), pgtype(result)))
    wanted = [name for group in NAMES.values() for name in group.split()] + [h[1] for h in headers]
    functions = db.execute("""
        SELECT p.oid, coalesce(e.extname, CASE WHEN n.nspname='public' THEN 'declared' ELSE 'pg_catalog' END),
               p.proname, ARRAY(SELECT t.typname FROM unnest(p.proargtypes) WITH ORDINALITY a(oid,i)
                                  JOIN pg_type t ON a.oid=t.oid ORDER BY a.i),
               r.typname, p.proretset, p.pronargdefaults, p.prokind, p.provariadic
          FROM pg_proc p JOIN pg_namespace n ON p.pronamespace=n.oid
          LEFT JOIN pg_depend d ON d.classid='pg_proc'::regclass AND d.objid=p.oid
               AND d.refclassid='pg_extension'::regclass AND d.deptype='e'
          LEFT JOIN pg_extension e ON e.oid=d.refobjid JOIN pg_type r ON r.oid=p.prorettype
         WHERE p.proname=ANY(%s) AND n.nspname IN ('pg_catalog','public')""", (wanted,))
    lookup = {}
    for oid, owner, name, args, result, is_set, defaults, kind, var in functions:
        require(kind == "f" and not var, (owner, name, kind, var))
        lookup[oid] = (owner, name, tuple(args), result, is_set, defaults)
    rows = sorted(lookup.values())
    require([r for r in rows if r[0] == "declared"] == headers, "source declarations changed")
    for ext, names in NAMES.items():
        require({r[1] for r in rows if r[0] == ext} == set(names.split()), ext)
    entries = ",\n".join(f'  ⟨"{owner}","{n}",{json.dumps(a)},"{r}",{str(s).lower()},{d}⟩'
                          for owner, n, a, r, s, d in rows)
    require("def inventory : List Signature := [\n" + entries + "]" in SPEC.read_text(),
            ("signature inventory changed", len(entries), len(rows)))
    types = {oid: (typ, coll) for oid, typ, coll in db.execute("SELECT oid, typname, typcollation FROM pg_type")}
    return lookup, types


def describe(db, text):
    from psycopg import pq
    reply = db.pgconn.prepare(b"", text.encode())
    if reply.status == pq.ExecStatus.FATAL_ERROR:
        return (reply.error_field(pq.DiagnosticField.SQLSTATE).decode(),
                reply.error_field(pq.DiagnosticField.MESSAGE_PRIMARY).decode())
    require(reply.status == pq.ExecStatus.COMMAND_OK, reply.status)
    doc = db.pgconn.describe_prepared(b"")
    require(doc.status == pq.ExecStatus.COMMAND_OK, doc.status)
    return "00000", [[doc.fname(i).decode(), doc.ftype(i), doc.fmod(i)] for i in range(doc.nfields)]


def view(db, sql, fields, lookup, types):
    # Views cannot directly store void or anonymous record columns. In
    # those cases retain the entire inner target list in an unread subquery.
    sentinel = any(types[oid][0] in {"record", "void"} for _, oid, _ in fields)
    if sentinel:
        inner = sql.strip().removesuffix(";")
        db.execute(f"CREATE TEMP VIEW call_action AS SELECT 1 AS n FROM (\n{inner}\n) calls")
    else:
        names = ", ".join(f"v{i}" for i in range(len(fields)))
        db.execute(f"CREATE TEMP VIEW call_action({names}) AS " + sql)
        attrs = db.execute("""
            SELECT atttypid, atttypmod, attcollation FROM pg_attribute
             WHERE attrelid='pg_temp.call_action'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        require(attrs == [(oid, mod, types[oid][1]) for _, oid, mod in fields], (sql, attrs))
    columns = []
    for name, oid, mod in fields:
        typ, col = types[oid]
        require(mod == -1 and col in {0, 100}, (name, typ, col, mod))
        columns.append([name, LABEL.get(typ, typ), "default" if col else None])
    tree, = db.execute("""SELECT ev_action::text FROM pg_rewrite
        WHERE ev_class='pg_temp.call_action'::regclass AND rulename='_RETURN'""").fetchone()
    calls = [lookup[oid] for oid in map(int, re.findall(r":funcid (\d+)\b", tree)) if oid in lookup]
    return columns, sorted(calls)


def native(db, sql, catalog):
    from psycopg.sql import Identifier, SQL
    with db.transaction(force_rollback=True):
        with db.transaction(force_rollback=True):
            state, info = describe(db, sql)
        missing = None
        if state == "42P01":
            match = re.fullmatch(r'relation "([a-z_][a-z0-9_$]*)" does not exist', info)
            require(match, (sql, info))
            missing = match[1]
            # Demonstrate that this precise input prevents analysis. Once
            # present, the selected signatures and result can be inspected.
            db.execute(SQL("CREATE TEMP TABLE {} (n int)").format(Identifier(missing)))
            after, info = describe(db, sql)
            require(after == "00000", (sql, after, info))
        else:
            require(state == "00000", (sql, state, info))
        columns, calls = view(db, sql, info, *catalog)
        return dict(code=state, missing=missing, bindings=calls, columns=columns)


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", "postgresql.42P01") if i in INVALID else ("valid", None) for i in RESOLVED}


def previous(i, row):
    if i not in RESOLVED:
        return row
    diagnostic = dict(code="function_signature",
                      message="User-defined functions and other built-ins require a separate signature profile")
    return dict(assurance="declarative", diagnostic=diagnostic, evidence="none",
                profile="sqlean-basic-select-v0.37", staticContract=row["application"], status="unsupported")


def inspect(row, invalid):
    plan = row["staticContract"]
    require(row["status"] == ("invalid" if invalid else "valid") and row["profile"] == PROFILE
            and plan["status"] == row["status"] and plan["kind"] == "select-call-action"
            and plan["bindings"] and plan["conditions"] == row["externalConditions"]
            and len(plan["conditions"]) == 4, row)
    if invalid:
        require(code(row) == "postgresql.42P01" and len(plan["missingRelation"]) == 1
                and "outputColumns" not in row and "outputCollations" not in row and row["evidence"] == "none", row)
    else:
        require("missingRelation" not in plan and row["catalogUnchanged"] and "diagnostic" not in row
                and row["typePrecision"] == "exact" and row["evidence"] == "declarative-derivation", row)
    for b in plan["bindings"]:
        require(len(b["actual"]) + b["omitted"] == len(b["arguments"]) and 0 <= b["omitted"] <= b["defaults"]
                and b["provider"] in {*EXTENSIONS, "pg_catalog", "declared"}, b)
    return plan, row.get("outputColumns"), row.get("outputCollations")


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED, "changed call action cohort")
    require(digest([previous(i, row) for i, row in indexed]) == PRIOR, "previous application obligations changed")
    require(digest([(i, *inspect(row, i in INVALID)) for i, row in indexed]) == PLAN, "changed call contracts")


def compare(row, actual):
    plan, columns, collations = inspect(row, bool(actual["missing"]))
    require(plan.get("missingRelation", [None])[0] == actual["missing"], (plan, actual))
    bindings = sorted((b["provider"], b["name"], tuple(b["arguments"]), b["result"], b["returnsSet"], b["defaults"])
                      for b in plan["bindings"])
    require(bindings == actual["bindings"], (bindings, actual))
    if columns is not None:
        desc = [[c["name"], c["type"], coll] for c, coll in zip(columns, collations, strict=True)]
        require(desc == actual["columns"], (desc, actual))


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    triples = list(zip(REVIEWED, queries, forms, strict=True))
    legacy = args.baseline or args.before_call_bindings or args.before_call_resolution
    require(len(triples) == 836 and digest(triples) == (PAIRS if legacy else LIST_PAIRS),
            "changed call action inputs")
    trees = [doc["ast"] for doc in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == (TREES if legacy else LIST_TREES), "changed call action ASTs")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries) == (forms, rows),
            "empty raw variable list changed call action decisions")
    if not (args.baseline or args.before_call_resolution):
        import check_call_resolution_cli as resolution
        indexed = list(zip(REVIEWED, rows, strict=True))
        if not args.before_call_bindings:
            from check_call_bindings_cli import restore
            from check_expression_resolution_cli import restore_expressions
            indexed = restore_expressions(indexed, 45)
            indexed = restore(indexed)
        resolution.verify_changed([(i, r) for i, r in indexed if i in resolution.RESOLVED])
        rows = [resolution.previous(i, r) for i, r in indexed]
    prior = rows if args.baseline else [previous(i, r) for i, r in zip(REVIEWED, rows, strict=True)]
    require(digest(prior) == ALL_PRIOR, "changed earlier decisions, including held statements")
    selected = [(i, sql, form, row) for (i, sql, form), row in zip(triples, rows, strict=True) if i in RESOLVED]
    require(len(selected) == len(RESOLVED) == 493 and len(INVALID) == 110, "wrong decision counts")
    if not args.baseline:
        verify_changed([(i, r) for i, _, _, r in selected])
    fresh = {}
    for i, sql, form, row in selected:
        state = describe(db, sql)[0]
        require(state == describe(db, form)[0], (i, sql, state))
        fresh[i] = state
    catalog = installation(db, texts)
    records, seen, samples, decisions = [], set(), [], []
    for i, sql, form, row in selected:
        actual = native(db, sql, catalog)
        require(actual == native(db, form, catalog) and actual["code"] == ("42P01" if i in INVALID else "00000"),
                (i, sql, actual))
        if not args.baseline:
            compare(row, actual)
        records.append(dict(index=i, sql=sql, canonical=form, fresh=fresh[i], native=actual, static=row))
        bindings = set(actual["bindings"])
        if bindings - seen:
            samples.append((i, sql, form))
            decisions.append(row)
            seen |= bindings
    pin = digest([(x["index"], x["fresh"], x["native"]) for x in records])
    require(pin == NATIVE and len(seen) == 205, ("changed PostgreSQL call bindings", pin, len(seen)))
    if not args.baseline:
        direct(args.binary, path, samples, decisions)
    controls(args, path, db, catalog)
    return records


def controls(args, path, db, catalog):
    queries = ["SELECT plus_one(73) AS result", "SELECT pgstatindex('missing_call_index')",
               "SELECT bt_index_check('missing_call_index')", "SELECT roundtrip('null')",
               "SELECT plus_two(plus_one(5))", "SELECT return_int_input(1) IN (2,3)",
               "SELECT public.plus_one(1)", "SELECT mystery_call(1)", "SELECT plus_one(1,2)",
               "SELECT test_canonicalize_path(7)", "SELECT roundtrip('{')", "SELECT bt_index_check('Bad.Name')",
               "SELECT plus_one('not-an-int')", "SELECT plus_one(sillysrf(2))"]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    states = ["00000", "00000", "42P01", "00000", "00000", "00000", "00000",
              "42883", "42883", "42883", "22P02", "42P01", "22P02", "00000"]
    for i, (sql, form, row, state) in enumerate(zip(queries, forms, rows, states, strict=True)):
        require(describe(db, sql)[0] == describe(db, form)[0] == state, (i, sql, describe(db, sql)))
        if i < 6 and not args.baseline:
            actual = native(db, sql, catalog)
            require(actual == native(db, form, catalog), (sql, actual))
            compare(row, actual)
        else:
            require(row["profile"] != PROFILE, (sql, row))
    if not args.baseline:
        direct(args.binary, path, list(zip(range(6), queries[:6], forms[:6], strict=True)), rows[:6])
    for schema in [dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, textSearchState={}),
                   dict(tables=[dict(name="missing_call_index", columns=[])])]:
        for row in paired(args.binary, path, schema, queries[:6])[1]:
            require(row["profile"] != PROFILE, (schema, row))
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA shadow")
        db.execute("CREATE FUNCTION shadow.plus_one(int) RETURNS text LANGUAGE SQL AS 'SELECT NULL::text'")
        db.execute("SET LOCAL search_path = pg_catalog, shadow, public")
        for sql in (queries[0], forms[0]):
            require(describe(db, sql) == ("00000", [["result", 25, -1]]), sql)

def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    versions = p.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-call-bindings", action="store_true")
    versions.add_argument("--before-call-resolution", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        path = Path(root) / "schema.json"
        records = replay(args, path, db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "binary changed during replay")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  extensions=EXTENSIONS, pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("493 call actions, 545 function sites and 110 missing relation repairs in both spellings", dict(counts))


if __name__ == "__main__":
    main()
