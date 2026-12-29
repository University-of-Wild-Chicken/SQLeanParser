#!/usr/bin/env python3
"""Compare conditional object removals with live PostgreSQL 16.15 deletion graphs."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import catalog_row, ROLES
from check_postgresql_grammar_cli import require
from check_routine_drop_catalog_cli import addr, covers, edge_key, key, observe_sql, surviving_sql
from check_select_dependencies_cli import corpus
from object_drop_fixture import CATALOGS


# Sorted positions in the pinned upstream population. All were object_drop.catalog.
IDS = (
    *range(8674, 8680), *range(8701, 8718), *range(8722, 8796), 8999, *range(9041, 9045), 9046,
    *range(9163, 9192), 9377, 9378, 9386, *range(9393, 9461), *range(9480, 9514), 9534, 9928,
    *range(10183, 10196), 10203, 10204, 10247, *range(10284, 10324), *range(29179, 29227),
    29489, *range(29511, 29522), *range(29527, 29532), *range(29897, 29929),
)
QUALIFIED_SKIP = {8795, 8999, 9046, 9377, 9378, 9460, 9534, 10203, 10204}
OPEN = {9386, 9507, 9928, 10247}
SOURCES = "9fe2a3e7ca6857b39964cf121cba17e51a8d2fb218c8ee0cdc63c23e894059c5"
SPELLINGS = "73b3f269137d1ef440f5ba48de5e8548c936f17b4e787500548fc9d9936f278f"
TREES = "bda674e481c4afa7aaa3f234c7feefa5a168357df7bfc26ce677d0e6d4597e63"
PRIOR = "54113fac5e2280a669ce4ea54a2bd5f15d7e96e6680f0a3043e43551e4d4ea9a"
RETAINED = "aa192320fad2441e6a0a5f9a4446310e531d3bb4c8e74d7be71b53f0f3efdf25"
PROFILE = "sqlean-pg16-object-drop-catalog-v0.1"
NAMED = dict(accessMethod="pg_am", collation="pg_collation", conversion="pg_conversion",
             eventTrigger="pg_event_trigger", fdw="pg_foreign_data_wrapper", language="pg_language",
             publication="pg_publication", schema="pg_namespace", server="pg_foreign_server",
             statistics="pg_statistic_ext", tsConfig="pg_ts_config", tsDictionary="pg_ts_dict",
             tsParser="pg_ts_parser", tsTemplate="pg_ts_template")
FIELDS = {c: (n, o, ns) for c, n, o, ns in CATALOGS}
FIELDS.update(pg_type=("typname", "typowner", "typnamespace"), pg_extension=("extname", "extowner", None),
              pg_namespace=("nspname", "nspowner", None))


def sources():
    texts = corpus()
    rows = {i: texts[i] for i in IDS}
    require(len(rows) == len(IDS) == 392 and digest(list(rows.values())) == SOURCES, "DROP population drift")
    return rows


def changed():
    return {text: ("valid", None) for i, text in sources().items() if i not in QUALIFIED_SKIP | OPEN}


def effect(ast):
    cmd = ast["objectRemoval"]["command"]
    (kind, args), = cmd["targets"].items()
    if kind == "types":
        cat = "pg_type"
        paths = []
        for name in args["names"]:
            t = name["named"]["type"]
            require(not (t["arrayKeyword"] or t["bounds"] or t["setOf"] or t["base"]["modifiers"]), t)
            ident = t["base"]["name"]["named"]
            paths.append([x for x in (ident["schema"], ident["identifier"]) if x is not None])
    elif kind == "extensions":
        cat = "pg_extension"
        paths = [[n] for n in args["names"]]
    else:
        require(kind == "named", cmd)
        cat, paths = NAMED[args["kind"]], args["paths"]
    return dict(kind="conditional-object-removal", catalog=cat, paths=paths,
                domain=kind == "types" and args["domain"], ifExists=cmd["ifExists"], cascade=cmd["cascade"],
                whenAbsent="skip" if cmd["ifExists"] else "excluded", whenPresent="resolve-authorize-delete",
                allSkipped="unchanged", dependencies="cascade" if cmd["cascade"] else "restrict",
                survivors="preserve-order-and-revalidate")


def prior(plan):
    return dict(assurance="declarative",
                diagnostic=dict(code="object_drop.catalog",
                                message="Supply closed object names, identities, ownership and pg_depend edges"),
                evidence="none", profile=PROFILE, staticContract=plan, status="unsupported")


def inspect(item, baseline=False):
    doc = item["static"]
    plan = doc["staticContract"]
    e = effect(item["ast"])
    require(plan["catalog"] == e["catalog"] and plan["targetCount"] == len(e["paths"]) and
            plan["ifExists"] == e["ifExists"] and plan["cascade"] == e["cascade"], (plan, e))
    if baseline:
        require(doc == prior(plan), item)
    else:
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation" and
                doc["profile"] == PROFILE and doc["externalConditions"] and doc["objectEffect"] == e and
                doc["typePrecision"] == "exact" and doc["outputColumns"] == doc["outputCollations"] == [] and
                not {"catalogUnchanged", "resolvedObjectAddresses", "removedAddresses", "outputObjectDropState",
                     "diagnostic", "skipped"} & doc.keys(), (item["canonical"], e, doc))
    return e


def reviewed(args, path):
    rows = sources()
    left = typed(args.binary, path, list(rows.values()), {"tables": []})
    forms = [item["canonical"] for item in left]
    pairs = list(zip(IDS, rows.values(), forms, strict=True))
    require(digest(pairs) == SPELLINGS and digest([r["ast"] for r in left]) == TREES,
            "unreviewed DROP spellings or trees")
    right = typed(args.binary, path, forms, {"tables": [], "rawModeVariables": []})
    previous, cases = [], []
    for (i, text, form), a, b in zip(pairs, left, right, strict=True):
        require(all(a[k] == b[k] for k in ("canonical", "ast", "static")), ("round trip", i, text))
        doc = a["static"]
        if i in QUALIFIED_SKIP | OPEN:
            if args.baseline or i in OPEN:
                if not args.baseline:
                    from check_object_visibility_cli import restore
                    doc = restore(doc, {9386: "42704", 9507: "3F000", 9928: "42P01", 10247: "42704"}[i])
                require(doc == prior(doc["staticContract"]), (i, text, doc))
                previous.append(doc)
            else:
                require(doc["status"] == "valid" and doc["objectEffect"]["kind"] == "conditional-relation-skip",
                        (i, text, doc))
            continue
        e = inspect(a, args.baseline)
        previous.append(prior(doc["staticContract"]))
        checked_report(args.binary, path, text, doc)
        cases.append((text, form, e))
    require(len(cases) == 379 and digest(previous) == (PRIOR if args.baseline else RETAINED),
            ("prior reports changed", digest(previous)))
    return cases


def create(db, e):
    # Only create objects from the fixed schemas and reviewed target names.
    # No upstream extension or procedural body is loaded.
    from psycopg import sql
    cat = e["catalog"]
    for ns in {p[0] for p in e["paths"] if len(p) == 2}:
        schema = sql.Identifier(ns).as_string(db)
        db.execute("CREATE SCHEMA " + schema)
        db.execute("GRANT USAGE ON SCHEMA " + schema + " TO PUBLIC")
    for p in e["paths"]:
        n = sql.Identifier(*p).as_string(db)
        statement = {
            "pg_type": "CREATE DOMAIN {} AS integer" if e["domain"] else "CREATE TYPE {} AS ENUM ('v')",
            "pg_namespace": "CREATE SCHEMA {}",
            "pg_publication": "CREATE PUBLICATION {}",
            "pg_event_trigger": "CREATE EVENT TRIGGER {} ON ddl_command_start EXECUTE FUNCTION public.ignored()",
            "pg_foreign_data_wrapper": "CREATE FOREIGN DATA WRAPPER {}",
            "pg_foreign_server": "CREATE SERVER {} FOREIGN DATA WRAPPER support_fdw",
            "pg_collation": "CREATE COLLATION {} FROM pg_catalog.\"C\"",
            "pg_am": "CREATE ACCESS METHOD {} TYPE INDEX HANDLER pg_catalog.bthandler",
            "pg_language": "CREATE LANGUAGE {} HANDLER pg_catalog.plpgsql_call_handler",
            "pg_conversion": "CREATE CONVERSION {} FOR 'UTF8' TO 'LATIN1' FROM pg_catalog.utf8_to_iso8859_1",
            "pg_statistic_ext": "CREATE STATISTICS {} ON a, b FROM public.support_table",
            "pg_ts_config": "CREATE TEXT SEARCH CONFIGURATION {} (PARSER = pg_catalog.default)",
            "pg_ts_dict": "CREATE TEXT SEARCH DICTIONARY {} (TEMPLATE = pg_catalog.simple)",
            "pg_ts_parser": "CREATE TEXT SEARCH PARSER {} (START=pg_catalog.prsd_start,"
                            " GETTOKEN=pg_catalog.prsd_nexttoken, END=pg_catalog.prsd_end, LEXTYPES=pg_catalog.prsd_lextype)",
            "pg_ts_template": "CREATE TEXT SEARCH TEMPLATE {} (LEXIZE=pg_catalog.dsimple_lexize)",
        }[cat]
        db.execute(statement.format(n))
        if cat == "pg_event_trigger":
            db.execute(f"ALTER EVENT TRIGGER {n} DISABLE")


def owner_data(db):
    return db.execute("""SELECT jsonb_build_object('database', current_database(), 'actor', current_user,
        'sessionUser', session_user, 'searchPath', current_schemas(true), 'roles', (""" +
        ROLES.replace("ACTOR", "current_user") + """ WHERE rolname IN
        ('drop_guest','sqlean_test','pg_database_owner')), 'usableSchemas',
        ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid, 'USAGE')))""").fetchone()[0]


def objects(db, cat, names):
    field, owner, ns = FIELDS[cat]
    kind = {"pg_type": "typtype", "pg_collation": "collprovider"}.get(cat, "''")
    query = catalog_row(cat, field, owner or "unused", f"{field}=ANY(%s)", ns=ns, kind=kind,
                        wrapper="(SELECT fdwname FROM pg_foreign_data_wrapper WHERE oid=srvfdw)"
                        if cat == "pg_foreign_server" else "NULL::name",
                        array_oid="nullif(typarray,0)" if cat == "pg_type" else "NULL::oid")
    query = query.replace("pg_get_userbyid(o.unused)", "session_user")
    return [r[0] for r in db.execute(query, (sorted(names),)).fetchall()]


def inventory(db, e):
    cat = e["catalog"]
    names = {p[-1] for p in e["paths"]}
    schemas = {"public"} | {p[0] for p in e["paths"] if len(p) == 2}
    objects_here = objects(db, cat, names) + objects(db, "pg_namespace", schemas)
    keys = sorted({(cat, name) for name in names} | {("pg_namespace", ns) for ns in schemas})
    targets = []
    for p in e["paths"]:
        ns = (p[0] if len(p) == 2 else "public") if FIELDS[cat][2] else None
        matched = [o["oid"] for o in objects_here if (o["catalog"], o["schema"], o["name"]) == (cat, ns, p[-1])]
        require(len(matched) <= 1, (p, matched))
        targets.append(addr(cat, matched[0]) if matched else None)
    roots = {key(t) for t in targets if t}
    encodings = []
    if cat == "pg_collation":
        encodings = db.execute("SELECT oid,collencoding FROM pg_collation WHERE collname=ANY(%s)",
                               (sorted(names),)).fetchall()
    # Follow dependents and redirected ownership edges to a fixed point, then
    # retain every incident edge. PostgreSQL itself supplies the post-state.
    edges = []
    if roots:
        require(all(t[1] >= 12000 for t in roots), ("unexpected pinned root", roots))
        edges = db.execute("""SELECT classid::regclass::text,objid,objsubid,refclassid::regclass::text,
            refobjid,refobjsubid,deptype FROM pg_depend ORDER BY 1,2,3,4,5,6,7""").fetchall()
    component = roots.copy()
    while True:
        more = {r[:3] for r in edges if covers(component, r[3:6])}
        more.update(r[3:6] for r in edges if covers(component, r[:3]) and r[6] in ("i", "e"))
        if more - component:
            component.update(more)
        else:
            break
    incident = [r for r in edges if covers(component, r[:3]) or covers(component, r[3:6])]
    nodes = component | {v for r in incident for v in (r[:3], r[3:6])}
    registered = {(o["catalog"], o["oid"], 0) for o in objects_here}
    graph = dict(names=dict(objects=objects_here, signatures=[], members=[], relations=[]),
                 temporarySchema=None, columns=[], dependencies=[
                     dict(dependent=addr(*r[:3]), referenced=addr(*r[3:6]), kind=r[6]) for r in incident],
                 closed=[addr(*v) for v in sorted(component)], pinned=[],
                 additional=[addr(*v) for v in sorted(nodes - registered)])
    return dict(graph=graph, closedNames=keys, databaseEncoding=6, collationEncodings=encodings,
                inTransactionBlock=True), targets, nodes | registered


def observations(db, query):
    result = db.execute(query).fetchone()[0]
    return {tuple(x) for x in result["nodes"]}, Counter(tuple(x) for x in result["edges"])


def execute(db, text, query):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text, prepare=True)
            return "00000", observations(db, query)
    except psycopg.Error as exc:
        return exc.sqlstate, None


def trial(db, case, data, expected, guest=False):
    text, form, _ = case
    state, targets, nodes = data
    graph = state["graph"]
    edges = graph["dependencies"]
    query = surviving_sql(sorted(nodes, key=lambda n: (n[2], n[:2])))
    query = observe_sql(query, edges) if edges else f"SELECT json_build_object('nodes',({query}),'edges','[]'::json)"
    before = nodes, Counter(map(edge_key, edges))
    with db.transaction(force_rollback=True):
        if guest:
            db.execute("SET LOCAL ROLE drop_guest")
        owners = owner_data(db)
        require((owners["actor"] == "drop_guest") == guest, owners)
        names = graph["names"].copy()
        names["owners"] = dict(owners, objects=names.pop("objects"), closedNames=state["closedNames"])
        context = dict(tables=[], objectDropState=dict(state, graph=dict(graph, names=names)))
        require(observations(db, query) == before, (text, "before", nodes))
        first = execute(db, text, query)
        second = execute(db, form, query)
        require(first[0] == expected and first == second and observations(db, query) == before,
                (text, form, owners["actor"], expected, first, second))
    return (text, form), context, targets, nodes, first


def compare(trials, args, path):
    for offset in range(0, len(trials), 20):
        batch = trials[offset:offset+20]
        env = dict(statementContexts=[t[1] for t in batch])
        left, right = [typed(args.binary, path, [t[0][i] for t in batch], env) for i in range(2)]
        for a, b, trial_data in zip(left, right, batch, strict=True):
            (text, form), ctx, targets, nodes, (state, after) = trial_data
            doc = a["static"]
            require(a["canonical"] == b["canonical"] == form and a["ast"] == b["ast"] and doc == b["static"] and
                    "objectEffect" not in doc and "staticContract" not in doc, ("concrete snapshot", text, doc))
            if state != "00000":
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state
                        and "outputObjectDropState" not in doc, (text, state, doc))
                continue
            require(doc["status"] == "valid" and doc["resolvedObjectAddresses"] == targets,
                    (text, "wrong target", targets, doc))
            survivors, edges = after
            gone = nodes - survivors
            removed = [key(x) for x in doc["removedAddresses"]]
            require(set(removed) == gone and len(removed) == len(gone) and
                    doc["catalogUnchanged"] == (not gone), (text, removed, gone))
            post = doc["outputObjectDropState"]
            graph = post["graph"]
            registered = {(o["catalog"], o["oid"], 0) for o in graph["names"]["owners"]["objects"]}
            require(registered | {key(a) for a in graph["additional"]} == survivors and
                    Counter(map(edge_key, graph["dependencies"])) == edges, ("survivors", text, post, after))
            before = ctx["objectDropState"]["graph"]
            for field in ("closed", "additional"):
                require(graph[field] == [a for a in before[field] if key(a) in survivors], (text, field))
            require(graph["names"]["owners"]["objects"] == [
                o for o in before["names"]["owners"]["objects"] if (o["catalog"], o["oid"], 0) in survivors
            ], (text, "object survivor order changed"))
            if not gone:
                require(json.loads(json.dumps(ctx["objectDropState"])) == post, ("skip changed state", text, post))


def absent_code(e):
    if e["ifExists"]:
        return "00000"
    if len(e["paths"][0]) == 2 or e["catalog"] == "pg_namespace":
        return "3F000"
    return "42704"


def extension_control(args, path, db, plan, owner_trial):
    """Compare the initial owner decision to the actual extension deletion."""
    from check_initial_standalone_objects_cli import restore
    from check_initial_stock_actions_cli import membership

    forms, _, targets, nodes, (state, after) = owner_trial
    members = membership(db)
    require(state == "00000" and targets == [addr("pg_extension", 13662)] and
            members == [addr("pg_language", 13666), *(addr("pg_proc", n) for n in (13663, 13664, 13665))] and
            nodes - after[0] == set(map(key, targets + members)), ("native extension removal", targets, members))
    change = dict(dropExtension=dict(name="plpgsql", oid=targets[0]["oid"], members=members))
    model = plan["static"]
    contract = model["staticContract"]
    require(not {"objectEffect", "resolvedObjectAddresses", "removedAddresses", "outputObjectDropState",
                 "skipped"} & model.keys() and
            contract["kind"] == "object-drop-prerequisites" and contract["stage"] == "catalog-check" and
            contract["catalog"] == "pg_extension" and contract["targetCount"] == 1 and
            contract["cascade"] and not contract["ifExists"] and contract["resolution"] == "lookup" and
            contract["status"] == "unsupported" and
            contract["obligations"] == [dict(field="objectDropState", type="ObjectDropContract.State")],
            contract)
    expected = prior(contract)
    for item in typed(args.binary, path, forms, None):
        fresh = item["static"]
        require(item["canonical"] == forms[1] and item["ast"] == plan["ast"] and
                fresh["status"] == "valid" and fresh["outputInitialChange"] == change and
                model["standaloneObjects"] == dict(rule="drop-extension", sqlstate=None, effect=change,
                                                   effectKey="outputInitialChange",
                                                   priorDiagnostic=expected["diagnostic"]) and
                restore(model, state, fresh=fresh) == expected, ("initial extension removal", model, fresh))
    # With user objects the extension may have additional dependents. Keep
    # the same registration obligation and do not infer the stock member set.
    supplied = dict(tables=[dict(name="t", columns=[dict(name="i", type="integer")])])
    for env, wanted in ((dict(tables=[]), model), (supplied, expected)):
        for text, item in zip(forms, typed(args.binary, path, forms, env), strict=True):
            require(item["canonical"] == forms[1] and item["ast"] == plan["ast"] and
                    item["static"] == wanted, (env, item))
            checked_report(args.binary, path, text, wanted)


def controls(args, path, db):
    # The extension is already installed by initdb. Its dependent
    # language and handler members must disappear on a successful DROP.
    enum = "CREATE TYPE x AS ENUM ('v')"
    schema = "CREATE SCHEMA effect_dep; CREATE TYPE effect_dep.y AS ENUM ('v')"
    typed_dep = enum + "; CREATE DOMAIN y AS x"
    fdw = "CREATE FOREIGN DATA WRAPPER x; CREATE SERVER y FOREIGN DATA WRAPPER x"
    control_rows = [
        ("DROP EXTENSION plpgsql CASCADE", 'DROP EXTENSION "plpgsql" CASCADE;', "", "00000", False),
        ("DROP EXTENSION plpgsql CASCADE", 'DROP EXTENSION "plpgsql" CASCADE;', "", "42501", True),
        ("DROP SCHEMA effect_dep RESTRICT", 'DROP SCHEMA "effect_dep";', schema, "2BP01", False),
        ("DROP SCHEMA effect_dep CASCADE", 'DROP SCHEMA "effect_dep" CASCADE;', schema, "00000", False),
        ("DROP TYPE x", 'DROP TYPE "x";', typed_dep, "2BP01", False),
        ("DROP TYPE x CASCADE", 'DROP TYPE "x" CASCADE;', typed_dep, "00000", False),
        ("DROP FOREIGN DATA WRAPPER x", 'DROP FOREIGN DATA WRAPPER "x";', fdw, "2BP01", False),
        ("DROP FOREIGN DATA WRAPPER x CASCADE", 'DROP FOREIGN DATA WRAPPER "x" CASCADE;', fdw, "00000", False),
        ("DROP DOMAIN IF EXISTS x", 'DROP DOMAIN IF EXISTS "x";', enum, "42809", False),
        ("DROP TYPE IF EXISTS absent,x,public.x", 'DROP TYPE IF EXISTS "absent", "x", "public"."x";',
         enum, "00000", False),
        ("DROP TYPE x,absent", 'DROP TYPE "x", "absent";', enum, "42704", False),
        ('DROP TYPE "MiX.ed"', 'DROP TYPE "MiX.ed";',
         """CREATE TYPE "MiX.ed" AS ENUM ('v'); ALTER TYPE "MiX.ed" OWNER TO drop_guest""", "00000", True),
    ]
    queries = [text for text, *_ in control_rows]
    plans = typed(args.binary, path, queries, {"tables": []})
    trials = []
    for plan, (text, form, setup, code, guest) in zip(plans, control_rows, strict=True):
        require(plan["canonical"] == form, (text, plan["canonical"]))
        if text.startswith("DROP EXTENSION"):
            if args.baseline:
                require(plan["static"] == prior(plan["static"]["staticContract"]), text)
            elif guest:
                require(plan["static"] == plans[0]["static"] and plan["ast"] == plans[0]["ast"], text)
            e = effect(plan["ast"])
        else:
            e = inspect(plan, args.baseline)
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            data = inventory(db, e)
            trials.append(trial(db, (text, form, e), data, code, guest))
    if not args.baseline:
        extension_control(args, path, db, plans[0], trials[0])
    compare(trials, args, path)
    # A partial dependency inventory takes precedence. Losing the target's
    # closed component must leave a live deletion open, even under CASCADE.
    trial_with_dependency = trials[3]
    require(trial_with_dependency[0][0] == "DROP SCHEMA effect_dep CASCADE", trial_with_dependency)
    snapshot = dict(trial_with_dependency[1]["objectDropState"])
    snapshot["graph"] = dict(snapshot["graph"], closed=[])
    for row in typed(args.binary, path, trial_with_dependency[0], dict(tables=[], objectDropState=snapshot)):
        doc = row["static"]
        require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "object_drop.catalog"
                and "objectEffect" not in doc and "outputObjectDropState" not in doc, doc)
    for env in (dict(tables=[], rawModeVariables=["declared"]), dict(tables=[], extra=True)):
        for item in typed(args.binary, path, queries, env):
            require(item["static"] == prior(item["static"]["staticContract"]), (env, item))
    return len(trials)


def native(args, path, db, cases):
    require(db.execute("SELECT pg_char_to_encoding(current_setting('server_encoding'))").fetchone() == (6,),
            "expected UTF8 database")
    db.execute("CREATE ROLE drop_guest NOLOGIN")
    db.execute("SET search_path TO public")
    require(controls(args, path, db) == 12, "control count")
    db.execute("CREATE FOREIGN DATA WRAPPER support_fdw")
    db.execute("CREATE TABLE public.support_table(a int,b int)")
    db.execute("CREATE FUNCTION public.ignored() RETURNS event_trigger LANGUAGE plpgsql AS $$BEGIN RETURN; END$$")
    trials = []
    for case in cases:
        text, _, e = case
        absent = inventory(db, e)
        require(not any(absent[1]), (text, absent[1]))
        trials.append(trial(db, case, absent, absent_code(e), guest=True))
        if e["catalog"] == "pg_extension":
            continue
        with db.transaction(force_rollback=True):
            create(db, e)
            present = inventory(db, e)
            require(all(present[1]), (text, present[1]))
            trials.append(trial(db, case, present, "00000"))
            trials.append(trial(db, case, present, "42501", guest=True))
    compare(trials, args, path)
    return Counter(t[-1][0] for t in trials)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        cases = reviewed(args, path)
        with local_cluster(args.local_bin) as db:
            results = native(args, path, db, cases)
    require(results == {"00000": 380, "42501": 347, "42704": 271, "3F000": 75}, results)
    print("PostgreSQL 16.15 object removal effects", "prior" if args.baseline else "current",
          len(cases), dict(results), "plus 12 controls, each in both spellings")


if __name__ == "__main__":
    main()
