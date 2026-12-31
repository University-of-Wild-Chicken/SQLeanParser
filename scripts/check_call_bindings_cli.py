#!/usr/bin/env python3
"""PG16 named/default argument binding and caller-visible descriptors in a private cluster."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_definition_prerequisites_cli import direct, paired
from check_call_actions_cli import describe, LABEL
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-call-bindings-v0.1"
SPEC = ROOT / "SQLean/SelectContract/CallBindings.lean"

# The regression SQL changes dfunc declarations over time. Isolate the
# table-returning examples from the later polymorphic scalar declaration.
SCALAR = "dfunc(a anyelement,b anyelement default null,flag bool default true) returns anyelement"
TABLES = [
    "dfunc(a int,b int,c int default 0,d int default 0) returns table(a int,b int,c int,d int)",
    "dfunc(a varchar,b numeric,c date default current_date) returns table(a varchar,b numeric,c date)",
    "dfunc(a varchar default 'def a',out _a varchar,c numeric default null,out _c numeric) returns record",
]
FUNCTIONS = [
    "test_slru_page_write(int,text) returns void", "test_slru_page_writeall() returns void",
    "test_slru_page_sync(int) returns void", "test_slru_page_read(int,bool default true) returns text",
    "test_slru_page_readonly(int) returns text", "test_slru_page_exists(int) returns bool",
    "test_slru_page_delete(int) returns void", "test_slru_page_truncate(int) returns void",
    "test_slru_delete_all() returns void", "test_lfind8() returns void", "test_lfind8_le() returns void",
    "test_lfind32() returns void", "test_rb_tree(size integer) returns void",
    "test_shm_mq(queue_size int8,message text,repeat_count int default 1,num_workers int default 1) returns void",
    "test_shm_mq_pipelined(queue_size int8,message text,repeat_count int default 1,num_workers int default 1,verify bool default true) returns void",
    "explain_filter_to_json(text) returns jsonb",
    "test_s_dep.dep_req1() returns text", "test_s_dep2.dep_req1() returns text",
    "test_s_dep.dep_req2() returns text", "dep_req2() returns text", "dep_req3() returns text",
    "dep_req3b() returns text", "hobby_construct(text,text) returns hobbies_r",
    "hobby_construct_named(name text,hobby text) returns hobbies_r", "hobbies_by_name(text) returns text",
    "equipment(hobbies_r) returns setof equipment_r", "equipment_named(hobby hobbies_r) returns setof equipment_r",
    "equipment_named_ambiguous_1a(hobby hobbies_r) returns setof equipment_r",
    "equipment_named_ambiguous_1b(hobby hobbies_r) returns setof equipment_r",
    "equipment_named_ambiguous_1c(hobby hobbies_r) returns setof equipment_r",
    "equipment_named_ambiguous_2a(hobby text) returns setof equipment_r",
    "equipment_named_ambiguous_2b(hobby text) returns setof equipment_r",
    "double_append(anyarray,anyelement) returns setof anyarray", "eatarray(x real[]) returns real[]",
    "worker_spi_launch(int4) returns int4", "alter2.plus1(int) returns int",
    "mylt2(x text,y text) returns bool", "testpolym(a int,out a int) returns int",
    "pg_temp.whoami() returns text", "makedcomp(r float8,i float8) returns dcomptype",
    "echo_me(anyenum) returns text", "echo_me(rainbow) returns text", "test_event_trigger() returns event_trigger",
    "get_first_user() returns users", "get_users() returns setof users", "sillysrf(int) returns setof int",
    "sp_test_func() returns setof text", "casttestfunc(casttesttype) returns int4",
    "fcompos1(v compos) returns void", "fcompos2(v compos) returns void", "fcompos3(v compos) returns void",
]
AGGREGATES = ["my_sum", "my_sum_init", "my_avg", "my_avg_init", "my_avg_init2", "my_half_sum", "priv_testagg1"]
MORE = """aggfns aggfstr first_el_agg_f8 first_el_agg_any ptest1 cube cube_subset cube_distance earth ll_to_earth
akeys avals hstore_to_json hstore_to_jsonb hstore_to_json_loose hstore_to_jsonb_loose hstore
pg_column_size get_raw_page gin_metapage_info gin_page_opaque_info gin_leafpage_items page_header heap_page_items
fsm_page_contents abs heap_tuple_infomask_flags array_larger_accum jsonb_pretty
textrange_c textrange_en_us rwagg array_append""".split()


def function(db, sig):
    # SQL permits matching IN and OUT parameter names. All bodies are inert
    # fixture definitions, and PostgreSQL keeps check_function_bodies enabled.
    if sig in TABLES or sig.startswith("testpolym("):
        width = (4, 3, 2)[TABLES.index(sig)] if sig in TABLES else 1
        args = ",".join(f"${i+1}" for i in range(width))
        db.execute(f"CREATE FUNCTION {sig} LANGUAGE sql AS 'SELECT {args}'")
    else:
        db.execute(f"CREATE FUNCTION {sig} LANGUAGE plpgsql AS 'BEGIN NULL; END'")


def inventory(db, names):
    rows = db.execute("""
        SELECT CASE WHEN n.oid=pg_my_temp_schema() THEN 'pg_temp' ELSE n.nspname END,p.proname,
               ARRAY(SELECT t.typname FROM unnest(p.proargtypes) WITH ORDINALITY a(oid,i)
                     JOIN pg_type t USING(oid) ORDER BY i),
               p.proargnames,p.proargmodes::text[],p.pronargdefaults,r.typname,p.proretset,p.prokind,
               ARRAY(SELECT t.typname FROM unnest(p.proallargtypes) WITH ORDINALITY a(oid,i)
                     JOIN pg_type t USING(oid) ORDER BY i)
        FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace JOIN pg_type r ON r.oid=p.prorettype
        WHERE p.proname=ANY(%s)""", (names,)).fetchall()
    result = []
    for ns, name, args, labels, modes, defaults, result_type, many, kind, full in rows:
        if name == "abs" and args != ["float8"]:
            continue
        pairs = list(zip(labels or [""]*len(args), modes or ["i"]*len(args), full or args, strict=True))
        inputs = [(n,t) for n,k,t in pairs if k in ("i","b")]
        outputs = [(n,t) for n,k,t in pairs if k in ("o","b","t")] if result_type == "record" else []
        require([t for _,t in inputs] == args, (name, inputs))
        def fields(xs):
            return "[" + ",".join(f'("{n}","{t}")' for n,t in xs) + "]"
        result.append(f'  ⟨"{ns}","{name}",{fields(inputs)},{defaults},"{result_type}",{str(many).lower()},'
                      f'"{kind}",{fields(outputs)}⟩')
    return sorted(result)


def install(db):
    db.execute('CREATE COLLATION IF NOT EXISTS public."en_US" FROM "C"')
    for ext in ["cube", "earthdistance", "hstore", "pageinspect"]:
        db.execute(f"CREATE EXTENSION {ext}")
    db.execute("""
        CREATE SCHEMA alter2;
        CREATE SCHEMA test_s_dep;
        CREATE SCHEMA test_s_dep2;
        CREATE TYPE hobbies_r AS (name text,person text);
        CREATE TYPE equipment_r AS (name text,hobby text);
        CREATE TYPE textrange_c AS RANGE (subtype=text,collation="C");
        CREATE TYPE textrange_en_us AS RANGE (subtype=text,collation="en-x-icu");
        CREATE TYPE dtype AS (r float8,i float8);
        CREATE DOMAIN dcomptype AS dtype;
        CREATE TYPE rainbow AS ENUM ('red','orange','yellow','green','blue','purple');
        CREATE TYPE users AS (id int,name text);
        CREATE TYPE compos AS (i int,f text);
        CREATE TYPE casttesttype AS ENUM ('foo');
        CREATE TYPE aggtype AS (a int,b int,c text);
        CREATE DOMAIN pg_temp.nonempty AS text CHECK (value <> '');
        CREATE PROCEDURE ptest1(x text) LANGUAGE plpgsql AS 'BEGIN NULL; END';
        CREATE FUNCTION stub(aggtype[],int,int,text) RETURNS aggtype[] LANGUAGE sql AS 'SELECT $1';
        CREATE AGGREGATE aggfns(int,int,text) (SFUNC=stub,STYPE=aggtype[]);
        CREATE AGGREGATE aggfstr(int,int,text) (SFUNC=stub,STYPE=aggtype[]);
        CREATE AGGREGATE first_el_agg_f8(float8) (SFUNC=float8pl,STYPE=float8);
        CREATE FUNCTION stub(anyarray,anyarray) RETURNS anyarray LANGUAGE sql AS 'SELECT $1';
        CREATE AGGREGATE rwagg(anyarray) (SFUNC=stub,STYPE=anyarray);
        CREATE AGGREGATE array_larger_accum(anyarray) (SFUNC=stub,STYPE=anyarray);
        CREATE FUNCTION stub(anyelement,anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1';
        CREATE AGGREGATE first_el_agg_any(anyelement) (SFUNC=stub,STYPE=anyelement);
    """)
    for agg in AGGREGATES:
        db.execute(f"CREATE AGGREGATE {agg}(int) (SFUNC=int4pl,STYPE=int)")
    for sig in FUNCTIONS + [SCALAR]:
        function(db, sig)
    return inventory(db, [s.split("(")[0].split(".")[-1] for s in FUNCTIONS + [SCALAR]] + MORE + AGGREGATES)


def switches(db):
    db.execute("DROP FUNCTION dfunc(anyelement,anyelement,bool)")
    for sig in TABLES:
        function(db, sig)
    return inventory(db, ["dfunc"])


RESOLVED = ids("""
    17195 17248-17254 18147 18776-18779 18814-18815 19101 19465 19498-19499 19510 19619-19624 19872-19874
    19901 19940-19941 20203 20205 20303 20895-20898 20929-20931 20934-20939 20964-20968 21284 21547 21713
    21729 22614 22740 22756-22758 22765-22768 22770-22771 22774-22786 23532 32909-32912 34470 34482 34485
    34488 34617 34890-34895 34969 34972-34975 34988-35005 35086 35173-35175 35178 35180 35385 35388-35391
    36014 36085-36086 36139-36144 36166 36300-36301 36391-36392 36726 36741 36869 36932 36947-36948
""")
INVALID = {i: "42P01" for i in ids("18147 20964-20968 21547")}
INVALID.update({19101: "42883", 21729: "42809", 34969: "42804", 36166: "42883"})
EXPANDED = ids("32909-32912")
NAMED = ids("32912 34972-34975 34988-35005")


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", "postgresql." + INVALID[i]) if i in INVALID else ("valid", None)
            for i in RESOLVED}


def previous(row):
    if row.get("profile") != PROFILE:
        return row
    p = row["staticContract"]
    why = p["priorDiagnostic"]
    message = ("Named arguments require an explicit parameter-name and default-value declaration"
               if why == "named_function_signature" else
               "User-defined functions and other built-ins require a separate signature profile")
    return dict(assurance="declarative", diagnostic=dict(code=why, message=message),
                evidence="none", profile=p["priorProfile"], staticContract=row["application"], status="unsupported")


PAIRS = '1400cb6130f316452528f588933c4cda5cf9e8b3451df067b60611a70174c88b'
TREES = 'd36b7983b597ff21ff595cb75587da68028f35e5287086287e6dc36e7c1d6eb9'
# Current syntax distinguishes comma-separated FROM items from CROSS JOIN.
LIST_PAIRS = "e36791edb86ff89e9864ac34b0ecf388596c828211ec064747e88cabfad88c0b"
LIST_TREES = "d27e1420a0b709a87cf8150165d0ba75b7ad5a038ebdab1de9844b29e29c9542"
PRIOR = 'ca2cce5ae658fde8ecddb62b4dee8126b5476d1f99c15979f1e2d97bc3134a77'
NATIVE = "fe8038a9153f42817a38b1f3389432abfc61b198fbe0a954ae6e1c1729e2b72f"
EXTENSIONS = {"cube": "1.5", "earthdistance": "1.2", "hstore": "1.8", "pageinspect": "1.12"}
LABELS = {**LABEL, "_tid": "tid[]", "_record": "record[]", "_aggtype": "public.aggtype[]",
          "users": "public.users", "nonempty": "pg_temp.nonempty", "dcomptype": "public.dcomptype"}


PLAN = "950ef37a128b7c8c8cb87bdc2d7041952b8acd01373e769282387ce89b8bdc7c"
POSITIONAL = "ad8d4e992d1e5b978363956e55ab247acd5b931d056d14e27bcd0b91f8b717b6"
REGISTRY = "953f09c0b99c220f170bd99f0db1245553e185b022c1792b23a275530e3b3fbb"


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED and digest(indexed) == PLAN, "call binding plans changed")
    require(digest([previous(row) for _, row in indexed]) == PRIOR, "prior application reports changed")


def restore(indexed, registry=False):
    """Pin the new reports before reconstructing each gate's earlier snapshot."""
    shared = [(i, row) for i, row in indexed if i in RESOLVED]
    require(digest(shared) == (REGISTRY if registry else POSITIONAL),
            ("shared call binding plans changed", len(shared), digest(shared)))
    return [(i, previous(row) if i in RESOLVED else row) for i, row in indexed]


def snapshot(db, expanded):
    header = "records" if expanded else "inventory"
    rows = switches(db) if expanded else install(db)
    decl = f"def {header} : List Signature := [\n" + ",\n".join(rows) + "]"
    require(decl in SPEC.read_text(), ("Lean declarations out of sync with pg_proc", rows))
    versions = dict(db.execute("SELECT extname,extversion FROM pg_extension WHERE extname<>'plpgsql'"))
    require(versions == EXTENSIONS, versions)
    types = {oid: (name, coll, base or oid) for oid, name, coll, base in db.execute(
        "SELECT oid,typname,typcollation,typbasetype FROM pg_type")}
    dfunc = {oid: (labels[:n], n, defaults) for oid, labels, n, defaults in db.execute(
        "SELECT oid,proargnames,pronargs,pronargdefaults FROM pg_proc WHERE proname='dfunc'")}
    return types, dfunc


def mapping(tree, dfunc):
    # Preserve the source order stored in NamedArgExpr, which is distinct from
    # physical catalog order. Expression-star may copy an invocation per field.
    from check_call_resolution_cli import arguments
    calls = []
    for m in re.finditer(r"\{FUNCEXPR :funcid (\d+) [^{}]*?:args (?:\(|(?=<>))", tree):
        if int(m[1]) not in dfunc:
            continue
        formal, arity, defaults = dfunc[int(m[1])]
        positions, names = [], []
        for i, arg in enumerate(arguments(tree[m.end():])):
            if arg.startswith("{NAMEDARGEXPR "):
                name, number = re.search(r":name (\w+) :argnumber (\d+) ", arg).groups()
                require(formal[int(number)] == name, (formal, arg))
                names.append(name)
                positions.append(int(number))
            else:
                names.append(None)
                positions.append(i)
        omitted = sorted(set(range(arity)) - set(positions))
        require(len(set(positions)) == len(positions) and all(i >= arity-defaults for i in omitted), positions)
        calls.append(dict(positions=positions, names=names, defaulted=omitted))
    if not calls:
        return None
    require(all(x == calls[0] for x in calls), calls)
    return calls[0]


def native(db, sql, catalog):
    types, dfunc = catalog
    state, fields = describe(db, sql)
    if state != "00000":
        return dict(code=state)
    with db.transaction(force_rollback=True):
        # Neither Parse/Describe nor an unread view executes the tested query.
        # Pseudotypes cannot be view columns, retain them in the inner query.
        if any(types[oid][0] in ("void", "event_trigger", "_record") for _, oid, _ in fields):
            body = sql.strip().removesuffix(";")
            db.execute(f"CREATE TEMP VIEW cb AS SELECT 1 FROM (\n{body}\n) t")
            attrs = [(oid, types[oid][1]) for _, oid, _ in fields]
        else:
            names = ", ".join(f"v{i}" for i in range(len(fields)))
            db.execute(f"CREATE TEMP VIEW cb({names}) AS " + sql)
            attrs = db.execute("""SELECT atttypid, attcollation FROM pg_attribute
                WHERE attrelid='pg_temp.cb'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        columns = []
        for (oid, coll), (n, wire, mod) in zip(attrs, fields, strict=True):
            typ, default, base = types[oid]
            require(base == wire and coll == default and coll in (0, 100) and mod == -1, (sql, typ, coll, mod))
            columns.append([n, LABELS.get(typ, typ), "default" if coll else None])
        tree, = db.execute("""SELECT ev_action::text FROM pg_rewrite
            WHERE ev_class='pg_temp.cb'::regclass AND rulename='_RETURN'""").fetchone()
        return dict(code=state, columns=columns, slots=mapping(tree, dfunc))


def compare(row, result):
    p = row["staticContract"]
    require(row["profile"] == PROFILE and p["kind"] == "select-call-bindings" and
            row["externalConditions"] == p["conditions"] and p["status"] == row["status"], row)
    if result["code"] != "00000":
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + result["code"]
                and row["evidence"] == "none" and p["sqlstate"] == result["code"] and p["detail"]
                and "outputColumns" not in row and "outputCollations" not in row, row)
        return
    require(row["status"] == "valid" and row["catalogUnchanged"] and row["typePrecision"] == "exact"
            and row["evidence"] == "declarative-derivation" and "diagnostic" not in row
            and (p["bindings"] or p["conversions"]), row)
    desc = [[c["name"], c["type"], col] for c, col in zip(row["outputColumns"], row["outputCollations"], strict=True)]
    require(desc == result["columns"], (desc, result))
    for b in p["bindings"]:
        s = b["signature"]
        n = len(s["inputs"])
        pos = b["positions"]
        require(len(pos) == len(set(pos)) == len(b["actual"]) == len(b["names"]) == len(b["targets"])
                and set(pos) <= set(range(n)) and b["defaulted"] == sorted(set(range(n)) - set(pos))
                and all(i >= n-s["defaults"] for i in b["defaulted"]), b)
        for k, i in enumerate(pos):
            name = b["names"][k]
            require((s["inputs"][i][0] == name) if name else (i == k and not any(b["names"][:k])), b)
    bound = [{k: b[k] for k in ("names", "positions", "defaulted")} for b in p["bindings"]
             if b["signature"]["name"] == "dfunc"]
    require(bound == ([result["slots"]] if result["slots"] else []), (bound, result))


HELD = [
    ("SELECT dfunc(a=>'bad',b=>3)", "22P02"),
    ("SELECT dfunc(a=>1,flag=>'bad')", "22P02"),
    ("SELECT unlisted(a=>1)", "42883"),
    ("SELECT cube('bad')", "22P02"),
    ("SELECT test_slru_page_read(true)", "42883"),
    ("SELECT dfunc(a=>1) WHERE false", "00000"),
]


def controls(args, path, db, catalog):
    # Extra syntax, coercion and namespace probes separate from the historical pairs.
    decisions = [
        ("SELECT dfunc(a=>1,a=>2)", "42601"),
        ("SELECT dfunc(1,a=>2)", "42883"),
        ("SELECT dfunc(unlisted=>1)", "42883"),
        ("SELECT dfunc(flag=>true)", "42883"),
        ("SELECT dfunc(a=>1,b=>true)", "42883"),
        ("SELECT dfunc(a=>null)", "42804"),
        ("SELECT dfunc(a=>1,flag=>1)", "42883"),
        ("SELECT dfunc(1,b=>2,3)", "42601"),
        ("SELECT dfunc(b=>2,a=>null)", "00000"),
        ("SELECT dfunc(1,flag=>false)", "00000"),
        ("SELECT dfunc(a=>1,flag=>true)", "00000"),
        ("SELECT test_shm_mq(message=>'abc',queue_size=>32)", "00000"),
        ("SELECT test_slru_page_read(1)", "00000"),
        ("SELECT test_slru_page_read(1,true)", "00000"),
    ]
    queries = [sql for sql, _ in decisions + HELD]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    for i, ((sql, state), form, row) in enumerate(zip(decisions + HELD, forms, rows, strict=True)):
        actual = native(db, sql, catalog)
        require(actual["code"] == state and actual == native(db, form, catalog), (i, sql, actual))
        if not args.baseline and i < len(decisions):
            compare(row, actual)
        elif not args.baseline:
            # These applications are outside the installed binding profile.
            # The conditional fallback assumes the original stock namespace.
            key = "describeLookup" if "=>" in sql else "expressionResolution"
            require(row["profile"] != PROFILE and row["status"] == "invalid" and
                    row["diagnostic"]["code"] == "postgresql.42883" and row["externalConditions"] and
                    row["staticContract"]["kind"] == "select-application" and key in row, (sql, row))
        else:
            require(row["profile"] != PROFILE and row["status"] == "unsupported", (i, sql, row))
    if not args.baseline:
        n = len(decisions)
        direct(args.binary, path, list(zip(range(n), queries[:n], forms[:n], strict=True)), rows[:n])
    for schema in (dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, textSearchState={}),
                   dict(tables=[dict(name="extra", columns=[])])):
        for row in paired(args.binary, path, schema, queries[:len(decisions)])[1]:
            require(row["profile"] != PROFILE, (schema, row))


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in RESOLVED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    triples = list(zip(RESOLVED, queries, forms, strict=True))
    legacy = args.baseline
    require(len(triples) == 151 and digest(triples) == (PAIRS if legacy else LIST_PAIRS),
            "call binding pairs changed")
    trees = [x["ast"] for x in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == (TREES if legacy else LIST_TREES), "typed call binding trees drifted")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries) == (forms, rows), "raw variable drift")
    prior = rows if args.baseline else [previous(row) for row in rows]
    require(digest(prior) == PRIOR, ("earlier application reports changed", digest(prior)))
    # Check the unextended database before installing the test functions.
    held = [q for q, _ in HELD]
    forms_held, _ = paired(args.binary, path, EMPTY, held)
    for sql, form in zip(held, forms_held, strict=True):
        require(describe(db, sql)[0] == describe(db, form)[0] == "42883", (sql, form))
    records = {}
    for expanded in (False, True):
        catalog = snapshot(db, expanded)
        if not expanded:
            controls(args, path, db, catalog)
        for (i, sql, form), row, old in zip(triples, rows, prior, strict=True):
            if expanded != (i in EXPANDED):
                continue
            require(old["status"] == "unsupported" and old["diagnostic"]["code"] ==
                    ("named_function_signature" if i in NAMED else "function_signature"), (i, old))
            actual = native(db, sql, catalog)
            require(actual == native(db, form, catalog) and actual["code"] == INVALID.get(i, "00000"), (i, actual))
            if not args.baseline:
                compare(row, actual)
            records[i] = dict(index=i, sql=sql, canonical=form, native=actual, static=row)
    native_hash = digest([(i, records[i]["native"]) for i in RESOLVED])
    require(native_hash == NATIVE, ("native binding results drifted", native_hash))
    if not args.baseline:
        verify_changed(list(zip(RESOLVED, rows, strict=True)))
        path.write_text(json.dumps(EMPTY))
        direct(args.binary, path, triples, rows)
    return [records[i] for i in RESOLVED]


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        records = replay(args, Path(root) / "schema.json", db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "binary changed during replay")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  extensions=EXTENSIONS, pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("151 call binding pairs, including 23 named or mixed calls", dict(counts))


if __name__ == "__main__":
    main()
