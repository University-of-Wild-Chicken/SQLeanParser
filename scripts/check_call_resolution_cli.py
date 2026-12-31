#!/usr/bin/env python3
"""Polymorphic and variadic call resolution against an isolated PostgreSQL 16.15 catalog."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_call_actions_cli import describe, LABEL
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-call-resolution-v0.1"
SPEC = ROOT / "SQLean/SelectContract/CallResolution.lean"
REVIEWED = ids("""
    16612 17195 17248-17254 17784 18109 18115-18117 18147 18417-18418 18488 18776-18779 18814-18815 19101
    19465 19498-19499 19510 19619-19624 19872-19874 19901-19910 19940-19941 19967-19969 20069 20203 20205
    20303 20684 20863 20882-20883 20895-20898 20929-20931 20934-20939 20964-20968 20979 21284 21547 21651
    21713 21729 22043 22081 22118 22156-22166 22331-22333 22614 22704-22705 22707-22708 22716 22740 22756-22758
    22765-22786 23532 23638 32909-32911 32963-32964 33142 33331 34297-34298 34418 34470 34482 34485 34488
    34491-34502 34515-34516 34518-34519 34558-34561 34595 34604-34607 34617 34694-34695 34719-34720 34742
    34890-34895 34897 34967-34971 34976-34987 35006-35007 35026-35031 35037 35042-35043 35049 35070-35071
    35086 35105-35114 35173-35175 35178 35180 35202 35204-35206 35208-35209 35275 35353 35385 35388-35391
    35393 35441 35443-35444 35603 36014-36016 36085-36086 36130 36132-36135 36139-36144 36148-36151 36166
    36300-36301 36391-36392 36419 36480-36498 36529-36530 36535-36538 36570-36571 36582-36583 36623 36717
    36726 36741 36869 36926 36929-36933 36937-36940 36945-36948 37093-37095 37098 37131-37132 37212 37238
    37244 37248 37253 37267 37270-37271 37274 37281
""")
RESOLVED = ids("""
    19902-19910 20069 20882-20883 20979 22043 22156-22166 22331-22333 22704-22705 22707-22708 34491-34502
    34515-34516 34518-34519 34558-34561 34595 34604-34607 34694-34695 34719 34897 34967-34968 34970-34971
    34976-34987 35006-35007 35026-35031 35037 35042-35043 35049 35070-35071 35105-35114 35202 35204-35206
    35208-35209 35275 35353 35441 35443-35444 35603 36015-36016 36130 36134-36135 36148-36151 36419 36480-36498
    36529-36530 36535-36538 36570-36571 36582-36583 36623 36717 36929-36931 36933 36937-36940 36945-36946
    37094-37095 37098 37131-37132 37212
""")
NATIVE = "72f63ba0d87c607a4ffedb40cf5cf9c87e312f84d441b2bc82193e0d793a1377"
HEADERS = "fe79e786ef6d9343a216b12823c83745bd40c286bf5f0ffd2eed1e522d52033a"
ALL_PRIOR = "4baf2038416298003a95d88acced0a09d29e6977a178ce02670021c8832075ac"
PRIOR = "6da42f4ac342018955477584d6dda2b9715c2bee21816f6fc44416d779a1ca9b"
PAIRS = "562f957fb4e7d4bef6bf080d8da4e166bc3dbc789c3f37864e9d4521586baf97"
TREES = "31119634eb412ecf78777242ede9d167d3863d80faee469a15fa037922863f49"
# Current syntax distinguishes comma-separated FROM items from CROSS JOIN.
LIST_PAIRS = "bc0ddf92c5a8a796f4b5e39ec2d07ef433c1faeaabe3e2a0e67801b85bb02140"
LIST_TREES = "ac4154a5fa82da48bf28096073b12111de708fff4f7034cd693c42e0a0e34388"
PLAN = "211b3d065ad55c95e143692c53e9715cf11886a2dd8a1606dae4e1131890bc77"
INVALID = {i: "42883" for i in ids("34492 34494 34497 34500 34502 35112 35206 35209 36135 36149 36492 36495 36571")}
INVALID.update({19902: "42804", 36497: "42804"})
EXTENSIONS = {"pgcrypto": "1.3", "hstore": "1.8", "dblink": "1.2"}
# Signature slices from reviewed upstream declarations. The trusted
# fixture contains only constant DDL, never the original function body.
ROUTINES = {
    26283: "anyarray_anymultirange_func(anyarray,anymultirange) RETURNS anyelement",
    26284: "anyarray_anyrange_func(anyarray,anyrange) RETURNS anyelement",
    26285: "anycompatiblearray_anycompatiblemultirange_func(anycompatiblearray,anycompatiblemultirange) RETURNS anycompatible",
    26286: "anycompatiblearray_anycompatiblerange_func(anycompatiblearray,anycompatiblerange) RETURNS anycompatible",
    26287: "anycompatiblerange_anycompatiblemultirange_func(anycompatiblerange,anycompatiblemultirange) RETURNS anycompatible",
    26300: "array_to_set(anyarray) RETURNS SETOF record",
    26340: "dfunc(anyelement,anyelement DEFAULT NULL,bool DEFAULT true) RETURNS anyelement",
    26353: "dfunc(int DEFAULT 1,int DEFAULT 2,int DEFAULT 3,int DEFAULT 4) RETURNS int",
    26355: "dfunc(text) RETURNS text",
    26381: "f1() RETURNS int",
    26391: "f1(anycompatible,anycompatible) RETURNS anycompatiblearray",
    26392: "f1(anycompatiblerange,anycompatible,anycompatible) RETURNS anycompatiblearray",
    26393: "f1(anycompatiblerange,anycompatiblearray) RETURNS anycompatiblerange",
    26395: "f1(anyelement) RETURNS anyelement",
    26410: "foreach_test(anyarray) RETURNS void",
    26411: "formarray(anyelement,VARIADIC anyarray) RETURNS anyarray",
    26452: "mr_polymorphic(anyrange) RETURNS anymultirange",
    26456: "multirangetypes_sql(anymultirange,anyarray) RETURNS anyelement",
    26464: "myleast(VARIADIC anyarray) RETURNS anyelement",
    26509: "polyf(anycompatible,anycompatible) RETURNS anycompatiblearray",
    26510: "polyf(anycompatiblemultirange,anycompatible,anycompatible) RETURNS anycompatiblearray",
    26511: "polyf(anycompatiblemultirange,anycompatiblearray) RETURNS anycompatiblemultirange",
    26512: "polyf(anycompatiblerange,anycompatible,anycompatible) RETURNS anycompatiblearray",
    26513: "polyf(anycompatiblerange,anycompatiblearray) RETURNS anycompatiblerange",
    26515: "polyf(anyelement) RETURNS anyelement",
    26529: "range_add_bounds(anymultirange) RETURNS anyelement",
    26530: "range_add_bounds(anyrange) RETURNS anyelement",
    26531: "rangetypes_sql(anyrange,anyarray) RETURNS anyelement",
    26980: "pleast(VARIADIC numeric[]) RETURNS numeric",
    27061: "vari(VARIADIC int[]) RETURNS void",
    3378: "dup(anyelement) RETURNS anyelement",
    3379: "dup(anycompatible,anycompatiblearray,OUT x anycompatible,OUT y anycompatiblearray)",
    26357: "doubledecrement(pos_int) RETURNS pos_int",
    26356: "dom_check(int) RETURNS di",
    26582: "testoa(int,int,int) RETURNS orderedarray",
    26897: "array_elem_check(int) RETURNS int",
    26898: "array_elem_check(numeric) RETURNS numeric",
    3361: "connection_parameters() RETURNS text",
    3522: "merge_func(int,int) RETURNS int",
    3523: "merge_func() RETURNS int",
    3546: "nonsimple_expr_test() RETURNS int",
    3587: "rngfunc(int) RETURNS int",
    3639: "test2() RETURNS hstore",
    3640: "test2(int,text) RETURNS hstore",
    3643: "test2dom(text) RETURNS hstore_foo",
    26327: "constant_refcursor() RETURNS refcursor",
    26335: "current_function(text) RETURNS regprocedure",
    26362: "exc_using(int,text) RETURNS int",
    26371: "explain_filter_to_json(text) RETURNS jsonb",
    26523: "whoami() RETURNS text",
    26533: "refcursor_test1(refcursor) RETURNS refcursor",
    26540: "return_unnamed_refcursor() RETURNS refcursor",
    26589: "testrngfunc() RETURNS record",
    26632: "use_refcursor(refcursor) RETURNS int",
    26913: "compos() RETURNS int",
    26916: "composrec() RETURNS record",
    26935: "exc_using(int) RETURNS void",
    26936: "execute_into_test(varchar) RETURNS record",
    26939: "explain_analyze_inc_sort_nodes_without_memory(text) RETURNS jsonb",
    26940: "explain_analyze_without_memory(text) RETURNS SETOF text",
    26959: "insert_tt2(text,text) RETURNS SETOF int",
    27003: "rngfuncbar() RETURNS SETOF text",
    27017: "shadowtest(int) RETURNS bool",
}
RANGES = {"float8range": "float8", "textrange": "text", "textrange1": "text",
          "textrange2": "text", "arrayrange": "int4[]", "intr": "int4"}
DOMAINS = {"orderedarray": "int[]", "di": "int", "pos_int": "int", "hstore_foo": "hstore"}
SEPG = ["sepgsql_getcon() RETURNS text", "sepgsql_setcon(text) RETURNS bool"]
NAMES = ("int4range numrange int4multirange nummultirange multirange unnest repeat point pg_typeof "
         "jsonb_pretty gen_salt encrypt digest hmac dblink_exec substr hstore quote_literal to_date").split()


def installation(db, texts):
    require(digest([(i, texts[i], ddl) for i, ddl in sorted(ROUTINES.items())]) == HEADERS, "declarations drifted")
    for ext, version in EXTENSIONS.items():
        db.execute(f"CREATE EXTENSION {ext}")
        require(db.execute("SELECT extversion FROM pg_extension WHERE extname=%s", (ext,)).fetchone()[0] == version, ext)
    for name, typ in RANGES.items():
        coll = ', collation="C"' if typ == "text" else ""
        db.execute(f"CREATE TYPE {name} AS RANGE (subtype={typ}{coll})")
    for name, typ in DOMAINS.items():
        db.execute(f"CREATE DOMAIN {name} AS {typ}")
    for i, declaration in ROUTINES.items():
        name = declaration.split("(")[0]
        require(re.match(rf"create (?:or replace )?function (?:public\.)?{name}\s*\(",
                         " ".join(texts[i].lower().split())), (i, declaration))
        body = "LANGUAGE SQL AS 'SELECT NULL'" if "any" in declaration else "LANGUAGE plpgsql AS 'BEGIN NULL; END'"
        db.execute(f"CREATE FUNCTION public.{declaration} {body}")
    for declaration in SEPG:
        db.execute(f"CREATE FUNCTION pg_catalog.{declaration} LANGUAGE plpgsql AS 'BEGIN NULL; END'")
    funcs = db.execute("""
        SELECT p.oid,n.nspname,p.proname,
            ARRAY(SELECT t.typname FROM unnest(p.proargtypes) WITH ORDINALITY a(oid,i)
                  JOIN pg_type t USING(oid) ORDER BY i), r.typname, p.proretset,p.pronargdefaults,v.typname
        FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace JOIN pg_type r ON r.oid=p.prorettype
        LEFT JOIN pg_type v ON v.oid=p.provariadic
        WHERE n.nspname IN ('public','pg_catalog') AND p.proname=ANY(%s)""",
        (NAMES + [decl.split("(")[0] for decl in ROUTINES.values()] + list(RANGES) + [s.split("(")[0] for s in SEPG] +
         ["float8multirange","textmultirange","textmultirange1","arraymultirange","intr_multirange"],))
    lookup = {}
    for oid, ns, name, args, result, many, defaults, variadic in funcs:
        if name in ("point","substr","unnest","quote_literal","hstore","pg_typeof","multirange"):
            if (name,tuple(args)) not in SPECIAL:
                continue
        lookup[oid] = ns, name, tuple(args), result, many, defaults, variadic or ""
    rows = sorted(lookup.values())
    entries = ",\n".join(f'  ⟨"{ns}","{n}",{json.dumps(a)},"{r}",{str(m).lower()},{d},"{v}"⟩'
                          for ns, n, a, r, m, d, v in rows)
    require(len(rows) == 124 and "def inventory : List Signature := [\n" + entries + "]" in SPEC.read_text(),
            "native pg_proc declaration inventory changed")
    types = {oid: (name, ns, col, base) for oid, name, ns, col, base in db.execute("""
        SELECT t.oid, typname, nspname, typcollation, typbasetype
        FROM pg_type t JOIN pg_namespace s ON s.oid=t.typnamespace""")}
    return lookup, types


SPECIAL = {("point", ("float8","float8")), ("substr", ("text","int4","int4")), ("unnest", ("anymultirange",)),
           ("quote_literal", ("anyelement",)), ("hstore", ("_text","_text")), ("hstore", ("text","text")),
           ("pg_typeof", ("any",)), ("multirange", ("anyrange",))}


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", "postgresql." + INVALID[i]) if i in INVALID else ("valid", None)
            for i in RESOLVED}


def previous(i, row):
    if i not in RESOLVED:
        return row
    require(row["profile"] == PROFILE, (i, row))
    diagnostic = dict(code="function_signature",
                      message="User-defined functions and other built-ins require a separate signature profile")
    profile = "sqlean-pg16-set-returning-select-v0.1" if i in (37094, 37095) else "sqlean-basic-select-v0.37"
    return dict(assurance="declarative", diagnostic=diagnostic, evidence="none", profile=profile,
                staticContract=row["application"], status="unsupported")


def inspect(row, state=None):
    p = row["staticContract"]
    require(row["profile"] == PROFILE and p["kind"] == "select-call-resolution"
            and row["externalConditions"] == p["conditions"] and len(p["conditions"]) == 4
            and row["status"] == p["status"] == ("invalid" if state else "valid"), row)
    if state:
        unresolved = p["unresolved"]
        require(code(row) == "postgresql." + state and unresolved["sqlstate"] == state
                and unresolved["candidates"] and row["evidence"] == "none"
                and "outputColumns" not in row and "outputCollations" not in row, row)
    else:
        require("diagnostic" not in row and row["evidence"] == "declarative-derivation"
                and row["catalogUnchanged"] and p["bindings"] and "unresolved" not in p
                and row["typePrecision"] == "exact", row)
    for b in p["bindings"]:
        n = len(b["actual"])
        m = len(b["arguments"])
        require(n == len(b["instantiated"]) and (m <= n <= 100 if b["variadic"] else n <= m <= n + b["defaults"]), b)
    return p, row.get("outputColumns"), row.get("outputCollations")


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED, "changed resolution population")
    require(digest([(i, *inspect(row, INVALID.get(i))) for i, row in indexed]) == PLAN, "call resolutions drifted")
    require(digest([previous(i, row) for i, row in indexed]) == PRIOR, "earlier application reports changed")


def arguments(text):
    """Immediate argument nodes in a PostgreSQL 16 pg_rewrite argument list."""
    result, level = [], 0
    for pos, ch in enumerate(text):
        if ch == "{":
            if not level:
                start = pos
            level += 1
        elif ch == "}":
            level -= 1
            if not level:
                result.append(text[start:pos + 1])
        elif not level and ch in ")<":
            return result
    raise AssertionError(("incomplete argument list", text[:90]))


def result_type(node, types):
    # Ignore type fields belonging to nested coercions or functions.
    direct = []
    level = 0
    for ch in node:
        if ch == "{":
            level += 1
        if level == 1:
            direct.append(ch)
        if ch == "}":
            level -= 1
    field = re.search(r":(?:funcresulttype|consttype|resulttype|array_typeid) (\d+)\b", "".join(direct))
    require(field, node[:130])
    return types[int(field[1])][0]


def resolved(tree, lookup, types):
    uses = []
    for m in re.finditer(r"\{FUNCEXPR :funcid (\d+) :funcresulttype (\d+) :funcretset (true|false) "
                         r":funcvariadic (true|false) [^{}]*?:args (?:\(|(?=<>))", tree):
        oid, result = int(m[1]), int(m[2])
        if oid not in lookup:
            continue
        sig = lookup[oid]
        require((m[3] == "true") == sig[4] and (m[4] == "true") == bool(sig[6]), (m[0], sig))
        args = arguments(tree[m.end():])
        if sig[6]:
            # PostgreSQL packs the supplied variadic tail in one ArrayExpr.
            require(args[-1].startswith("{ARRAYEXPR "), args[-1][:80])
            args = args[:-1] + arguments(args[-1].split(":elements (", 1)[1])
        uses.append((*sig, tuple(result_type(arg, types) for arg in args), types[result][0]))
    return sorted(uses)


LABELS = {**LABEL, "_numeric": "numeric[]", "_int8": "bigint[]", "_int2": "smallint[]",
          "_point": "point[]", "_bool": "bool[]"}


def native(db, sql, catalog):
    lookup, types = catalog
    state, fields = describe(db, sql)
    if state != "00000":
        require(state in {"42804", "42883"}, (sql, state, fields))
        return dict(code=state)
    with db.transaction(force_rollback=True):
        if any(types[oid][0] in ("record", "void") for _, oid, _ in fields):
            # Anonymous records and void cannot be stored as view columns.
            inner = sql.strip().removesuffix(";")
            db.execute(f"CREATE TEMP VIEW call_resolution AS SELECT 1 AS n FROM (\n{inner}\n) calls")
            attrs = [(oid, types[oid][2]) for _, oid, _ in fields]
        else:
            names = ", ".join(f"v{i}" for i in range(len(fields)))
            db.execute(f"CREATE TEMP VIEW call_resolution({names}) AS " + sql)
            attrs = db.execute("""
                SELECT atttypid, attcollation FROM pg_attribute
                WHERE attrelid='pg_temp.call_resolution'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        columns = []
        for (oid, col), (name, wire, mod) in zip(attrs, fields, strict=True):
            t, ns, expected, base = types[oid]
            require((base or oid) == wire and col == expected and col in (0, 100) and mod == -1,
                    (sql, oid, wire, col, mod))
            label = "public." + t if ns == "public" else LABELS.get(t, t)
            columns.append([name, label, "default" if col else None])
        tree, = db.execute("""SELECT ev_action::text FROM pg_rewrite
            WHERE ev_class='pg_temp.call_resolution'::regclass AND rulename='_RETURN'""").fetchone()
        return dict(code=state, columns=columns, bindings=resolved(tree, lookup, types))


def signature(b):
    return (b["schema"], b["name"], tuple(b["arguments"]), b["declaredResult"], b["returnsSet"],
            b["defaults"], b["variadic"])


def compare(p, cols, colls, actual, catalog):
    if "unresolved" in p:
        problem = p["unresolved"]
        rows = sorted(s for s in catalog[0].values() if s[1] == problem["name"])
        require(sorted(map(signature, problem["candidates"])) == rows and problem["sqlstate"] == actual["code"],
                (problem, actual, rows))
    else:
        bindings = sorted((*signature(b), tuple(b["instantiated"]), b["result"]) for b in p["bindings"])
        desc = [[c["name"], c["type"], col] for c, col in zip(cols, colls, strict=True)]
        require(bindings == actual["bindings"] and desc == actual["columns"], (bindings, desc, actual))


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    triples = list(zip(REVIEWED, queries, forms, strict=True))
    legacy = args.baseline or args.before_call_bindings
    require(len(triples) == 343 and digest(triples) == (PAIRS if legacy else LIST_PAIRS),
            "call resolution inputs changed")
    trees = [doc["ast"] for doc in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == (TREES if legacy else LIST_TREES), "typed call resolution trees changed")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries) == (forms, rows),
            "empty raw variable list changed call resolutions")
    if not (args.baseline or args.before_call_bindings):
        from check_call_bindings_cli import restore
        from check_expression_resolution_cli import restore_expressions
        indexed = restore_expressions(zip(REVIEWED, rows, strict=True), 45)
        rows = [row for _, row in restore(indexed)]
    prior = rows if args.baseline else [previous(i, r) for i, r in zip(REVIEWED, rows, strict=True)]
    require(digest(prior) == ALL_PRIOR, "earlier decisions changed, including held statements")
    selected = [(i, sql, form, row) for (i, sql, form), row in zip(triples, rows, strict=True) if i in RESOLVED]
    require(len(selected) == len(RESOLVED) == 170 and len(INVALID) == 15, "wrong call resolution counts")
    if not args.baseline:
        verify_changed([(i, r) for i, _, _, r in selected])
    for i, sql, form, _ in selected:
        require(describe(db, sql)[0] == describe(db, form)[0] == "42883", (i, sql))
    catalog = installation(db, texts)
    records, cases, decisions = [], [], []
    for i, sql, form, row in selected:
        actual = native(db, sql, catalog)
        require(actual == native(db, form, catalog) and actual["code"] == INVALID.get(i, "00000"), (i, sql, actual))
        if not args.baseline:
            compare(*inspect(row, INVALID.get(i)), actual, catalog)
        records.append(dict(index=i, sql=sql, canonical=form, fresh="42883", native=actual, static=row))
        cases.append((i, sql, form))
        decisions.append(row)
    pin = digest([(x["index"], x["fresh"], x["native"]) for x in records])
    require(pin == NATIVE, ("changed PostgreSQL call resolution", pin))
    if not args.baseline:
        direct(args.binary, path, cases, decisions)
    controls(args, path, db, catalog)
    return records


def controls(args, path, db, catalog):
    queries = ["SELECT f1(1, 7.3) AS pair", "SELECT foreach_test(ARRAY[[1,2],[3,4]])",
               "SELECT polyf(int4range(5,8), 11, 10.1)", "SELECT dup(NULL)",
               "SELECT dfunc(6,7,8)", "SELECT myleast(3,5,1)", "SELECT mr_polymorphic(numrange(4,6))",
               "SELECT public.polyf(5)", "SELECT dfunc('1','2')", "SELECT no_visible_binding(42)",
               "SELECT dfunc('bad'::int)", "SELECT f1(1::bigint, 3::integer, 5)",
               "SELECT myleast(foreach_test(ARRAY[1]))", "SELECT array_elem_check(1,2)"]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    states = ["00000", "00000", "42883", "42804", "00000", "00000", "00000",
              "00000", "42725", "42883", "22P02", "42883", "42704", "42883"]
    for i, (sql, form, row, state) in enumerate(zip(queries, forms, rows, states, strict=True)):
        require(describe(db, sql)[0] == describe(db, form)[0] == state, (i, sql, describe(db, sql)))
        if i < 7 and not args.baseline:
            actual = native(db, sql, catalog)
            require(actual == native(db, form, catalog), (sql, actual))
            compare(*inspect(row, None if state == "00000" else state), actual, catalog)
        else:
            require(row["profile"] != PROFILE, (sql, row))
    if not args.baseline:
        direct(args.binary, path, list(zip(range(7), queries[:7], forms[:7], strict=True)), rows[:7])
    for schema in [dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, textSearchState={}),
                   dict(tables=[dict(name="extra", columns=[])])]:
        for row in paired(args.binary, path, schema, queries[:7])[1]:
            require(row["profile"] != PROFILE, (schema, row))
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA shadow")
        db.execute("CREATE FUNCTION shadow.f1(int,numeric) RETURNS text LANGUAGE SQL AS 'SELECT NULL::text'")
        db.execute("CREATE FUNCTION shadow.dup(text) RETURNS int LANGUAGE SQL AS 'SELECT NULL::int'")
        db.execute("SET LOCAL search_path = pg_catalog, shadow, public")
        for sql in (queries[0], forms[0]):
            require(describe(db, sql) == ("00000", [["pair", 25, -1]]), sql)
        for sql in (queries[3], forms[3]):
            require(describe(db, sql) == ("00000", [["dup", 23, -1]]), sql)

def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    versions = p.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-call-bindings", action="store_true")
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
    print("170 call resolutions, 249 successful function sites and 15 signature refusals in both spellings", dict(counts))


if __name__ == "__main__":
    main()
