#!/usr/bin/env python3
"""Compare deferred operator, aggregate, class and family drops with PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "scripts"))
from audit_supplied_statements import digest, population, require, sha
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster

PAIR_DIGEST = "7541dc804ce2a4025fda74da4374e444c6687ab2f59f9b251106b121fde94621"
RESULTS = "714f75908b4f936e66597d3ea7207228abdccf79a6bb5e24c816e680281c643b"
OBJECT, FAMILY = "operator_object.catalog", "opfamily.catalog"
# Same IndexAmRoutine descriptors as check_operator_family_definitions_cli.py.
# Check the live handler and access method identity before using each one.
METHODS = {
    "btree": (403, "bthandler", 5, 5, 5, False, False),
    "hash": (405, "hashhandler", 1, 3, 3, False, False),
    "gist": (783, "gisthandler", 0, 11, 10, True, True),
}


def fingerprint(x):
    return sha(json.dumps(x, sort_keys=True, separators=(",", ":")))


def cohort(args, path):
    rows = population(args.vendored_report)
    require(json.loads(args.vendored_report.read_bytes())["sha256"]["binary"] == digest(args.binary),
            "wrong replay binary")
    drops = sorted((r["sql"], r["canonical"]) for r in rows.values() if r["nativeNodeOrState"] == "DropStmt")
    items = typed(args.binary, path, [q for q, _ in drops], {"tables": []})
    cases, pending = [], Counter()
    for (q, form), item in zip(drops, items, strict=True):
        require(form == item["canonical"], q)
        if item["static"]["status"] == "unsupported":
            code = item["static"]["diagnostic"]["code"]
            pending[code] += 1
            if code in (OBJECT, FAMILY):
                cases.append((q, form, code, item["ast"]))
    require(pending[OBJECT] == 42 and pending[FAMILY] == 31 and sum(pending.values()) == 224 and
            fingerprint([(q, form) for q, form, _, _ in cases]) == PAIR_DIGEST, "unreviewed operator drops")
    return pending, cases


def targets(cases):
    types, aggregates, operators, families, methods = set(), set(), set(), set(), set()
    for _, _, code, ast in cases:
        if code == FAMILY:
            cmd = ast["opFamily"]["command"]
            require("drop" in cmd["action"], cmd)
            families.add(cmd["object"]["name"])
            methods.add(cmd["method"])
            continue
        (action, cmd), = ast["operatorObject"]["command"].items()
        for t in cmd["targets"]:
            if action == "dropOperators":
                operators.add(t["ref"]["name"])
                args = [a for a in (t["left"], t["right"]) if a]
            elif action == "dropAggregates":
                aggregates.add(t["ref"]["name"])
                args = t["direct"]
            else:
                require(action == "dropAggregateDefinitions", t)
                aggregates.add(t["path"][-1])
                args = [a["type"]["named"]["type"]["base"] for a in t["direct"]]
            for a in args:
                name = a["name"]
                types.add(name["named"]["identifier"] if isinstance(name, dict)
                          else {"int": "int4", "bigInt": "int8", "bool": "bool", "numeric": "numeric"}[name])
    require(methods == METHODS.keys() | {"no_such_am"}, methods)
    return tuple(map(sorted, [types, aggregates, operators, families, methods]))


def authority(db):
    auth, = db.execute("""SELECT json_build_object(
        'actor',current_user,'database',current_database(),'superuser',rolsuper,
        'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY 1),
        'ownedSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE pg_has_role(nspowner,'USAGE') ORDER BY 1),
        'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY 1),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY 1),
        'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE') ORDER BY 1),
        'creationSchema',current_schema,'searchPath',current_schemas(true))
        FROM pg_roles WHERE rolname=current_user AND pg_my_temp_schema()=0""").fetchone()
    require(auth["searchPath"] == ["pg_catalog", "public"] and auth["database"] == "postgres", auth)
    return auth


def family_ledger(db, auth, names, methods):
    facts = {k: auth[k] for k in ("actor", "database", "schemas", "ownedRoles", "ownedSchemas",
                                 "createSchemas", "creationSchema")}
    facts.update(closedNames=names, methods=[], families=[], classes=[], members=[],
                 protectedObjects=[], restrictedObjects=[])
    for name, oid, kind, handler in db.execute("""
            SELECT amname,oid,amtype,amhandler::text FROM pg_am WHERE amname=ANY(%s) ORDER BY amname""", (methods,)):
        known, expected, strategies, support, options, order, storage = METHODS[name]
        require((oid, kind, handler) == (known, "i", expected), (name, oid, kind, handler))
        facts["methods"].append(dict(name=name, oid=oid, kind=kind, strategies=strategies, support=support,
                                     optionsProc=options, orderByOperator=order, storage=storage, adjust=name))
    require({m["name"] for m in facts["methods"]} == METHODS.keys(), "access method drift")
    facts["defaults"] = [list(row) for row in db.execute("""
        SELECT amname,opcintype FROM pg_opclass JOIN pg_am ON opcmethod=pg_am.oid
        WHERE opcdefault AND amname=ANY(%s) ORDER BY 1,2""", (methods,))]
    # The absent qualified float_ops name still has stock matches in pg_catalog.
    # Close every class of every matching family, including support and strategy slots.
    keys = {}
    for oid, ns, name, method, owner in db.execute("""
            SELECT f.oid,nspname,opfname,amname,pg_get_userbyid(opfowner)
            FROM pg_opfamily f JOIN pg_namespace n ON n.oid=opfnamespace JOIN pg_am a ON a.oid=opfmethod
            WHERE opfname=ANY(%s) ORDER BY f.oid""", (names,)):
        keys[oid] = dict(schema=ns, name=name, method=method)
        facts["families"].append(dict(key=keys[oid], owner=owner))
        facts["protectedObjects"].append([False, keys[oid]])
    require(set(keys) == {1970, 1971}, keys)
    opids, procids = [], []
    for oid, ns, name, method, owner, family, arg, storage, default in db.execute("""
            SELECT c.oid,nspname,opcname,amname,pg_get_userbyid(opcowner),opcfamily,
                   opcintype,opckeytype,opcdefault
            FROM pg_opclass c JOIN pg_namespace n ON n.oid=opcnamespace JOIN pg_am a ON a.oid=opcmethod
            WHERE opcname=ANY(%s) OR opcfamily=ANY(%s::oid[]) ORDER BY c.oid""", (names, sorted(keys))):
        key = dict(schema=ns, name=name, method=method)
        require(oid < 12000 and family in keys, (oid, family))
        facts["classes"].append(dict(key=key, family=keys[family], owner=owner, input=arg,
                                     storage=storage, isDefault=default))
        facts["protectedObjects"].append([True, key])
    for fn, tab, stem, num, obj in [(False, "pg_amop", "amop", "amopstrategy", "amopopr"),
                                   (True, "pg_amproc", "amproc", "amprocnum", "amproc")]:
        sort = "0" if fn else "amopsortfamily"
        for oid, family, slot, left, right, callee, ordered in db.execute(f"""
                SELECT oid,{stem}family,{num},{stem}lefttype,{stem}righttype,{obj}::oid,{sort}
                FROM {tab} WHERE {stem}family=ANY(%s::oid[]) ORDER BY oid""", (sorted(keys),)):
            require(oid < 12000 and not ordered, (tab, oid))
            (procids if fn else opids).append(callee)
            facts["members"].append(dict(family=keys[family], object=callee, sortFamily=None, boundClass=None,
                                         slot=dict(isFunction=fn, number=slot, left=left, right=right),
                                         hardFamily=False, protectedMember=True, dependents=False))
    # All involved stock objects are pinned. Verify the empty dependency projection.
    require(not db.execute("""SELECT FROM pg_depend WHERE
        (classid IN ('pg_opfamily'::regclass,'pg_opclass'::regclass,'pg_amop'::regclass,'pg_amproc'::regclass)
            AND objid<12000 AND deptype IN ('e','i')) OR
        (refclassid IN ('pg_opfamily'::regclass,'pg_opclass'::regclass,'pg_amop'::regclass,'pg_amproc'::regclass)
            AND refobjid<12000 AND deptype='n') LIMIT 1""").fetchone(), "unexpected stock dependencies")
    return facts, opids, procids


def ledgers(db, cases):
    types, aggregates, symbols, names, methods = targets(cases)
    auth = authority(db)
    families, opids, procids = family_ledger(db, auth, names, methods)
    # Include full overload sets and both sides of every commutator or negator link.
    ops = [row for row, in db.execute("""WITH RECURSIVE requested(oid) AS (
          SELECT oid FROM pg_operator WHERE oprname=ANY(%s) OR oid=ANY(%s::oid[])
          UNION SELECT link FROM requested r JOIN pg_operator o USING (oid)
               CROSS JOIN LATERAL unnest(ARRAY[o.oprcom,o.oprnegate]) link WHERE link<>0)
        SELECT json_build_object('oid',o.oid::bigint,'schema',nspname,'name',oprname,
          'left',oprleft::bigint,'right',oprright::bigint,'result',oprresult::bigint,
          'implementation',oprcode::oid::bigint,'commutator',oprcom::bigint,'negator',oprnegate::bigint,
          'restriction',oprrest::oid::bigint,'joinEstimator',oprjoin::oid::bigint,'canHash',oprcanhash,
          'canMerge',oprcanmerge,'owned',pg_has_role(oprowner,'USAGE'),
          'protectedObject',o.oid<12000 OR EXISTS(SELECT FROM pg_depend WHERE classid='pg_operator'::regclass
               AND objid=o.oid AND deptype='e'),
          'dependents',EXISTS(SELECT FROM pg_depend WHERE refclassid='pg_operator'::regclass AND refobjid=o.oid))
        FROM requested JOIN pg_operator o USING(oid) JOIN pg_namespace n ON n.oid=oprnamespace ORDER BY o.oid""",
                                      (symbols, opids))]
    families["operators"] = [{k: o[k] for k in ("oid", "schema", "name", "left", "right", "result")} for o in ops]
    families["closedOperators"] = symbols
    functions = set(procids) | {o[k] for o in ops for k in ("implementation", "restriction", "joinEstimator")}
    functions.discard(0)
    procs = [r for r, in db.execute("""SELECT json_build_object('oid',p.oid::bigint,'schema',nspname,
            'name',proname,'args',ARRAY(SELECT a::bigint FROM unnest(proargtypes) a),'result',prorettype::bigint,
            'kind',prokind,'setResult',proretset,'volatility',provolatile,'owned',pg_has_role(proowner,'USAGE'),
            'executable',has_function_privilege(p.oid,'EXECUTE'),'pinned',p.oid<12000)
        FROM pg_proc p JOIN pg_namespace n ON n.oid=pronamespace
        WHERE proname=ANY(%s) OR p.oid=ANY(%s::oid[]) ORDER BY p.oid""", (aggregates, sorted(functions)))]
    require(functions <= {p["oid"] for p in procs} and set(opids) <= {o["oid"] for o in ops}, "missing callable")
    aggs = [r for r, in db.execute("""SELECT json_build_object('oid',aggfnoid::oid::bigint,
            'kind',aggkind,'directCount',aggnumdirectargs,
            'protectedObject',aggfnoid<12000 OR EXISTS(SELECT FROM pg_depend WHERE classid='pg_proc'::regclass
                AND objid=aggfnoid AND deptype='e'),
            'dependents',EXISTS(SELECT FROM pg_depend WHERE refclassid='pg_proc'::regclass AND refobjid=aggfnoid))
        FROM pg_aggregate WHERE aggfnoid=ANY(%s::oid[]) ORDER BY aggfnoid""", ([p["oid"] for p in procs],))]
    referenced = {o[k] for o in ops for k in ("left", "right", "result")} - {0}
    referenced.update(oid for p in procs for oid in p["args"] + [p["result"]])
    entries = [r for r, in db.execute("""SELECT json_build_object('oid',t.oid::bigint,'schema',nspname,
            'name',typname,'kind',typtype,'owned',pg_has_role(typowner,'USAGE'),
            'usage',has_type_privilege(t.oid,'USAGE'),
            'defined',typisdefined,'pinned',t.oid<12000,'arrayOid',nullif(typarray,0)::bigint,
            'isArray',typsubscript='array_subscript_handler'::regproc AND typelem<>0,
            'length',typlen,'byValue',typbyval,'alignment',typalign)
        FROM pg_type t JOIN pg_namespace n ON n.oid=typnamespace
        WHERE typname=ANY(%s) OR t.oid=ANY(%s::oid[]) ORDER BY t.oid""", (types, sorted(referenced)))]
    require(referenced <= {t["oid"] for t in entries}, "missing signature type")
    # These statements only look up operand types and function signatures.
    # No statement uses a cast, transform, procedural language or column anchor.
    catalog = dict(superuser=auth["superuser"], searchPath=auth["searchPath"], usableSchemas=auth["usableSchemas"],
                   identityScope=dict(database=auth["database"], anchors=[]), types=entries, functions=procs,
                   closedTypes=types, closedFunctions=aggregates, casts=[], transforms=[], languages=[])
    objects = dict(catalog=catalog, closedOperators=symbols, operators=ops, aggregates=aggs,
                   ownedSchemas=auth["ownedSchemas"])
    return {OBJECT: dict(tables=[], operatorObjectState=objects),
            FAMILY: dict(tables=[], operatorFamilyDefinitionState=families, conversionState=catalog)}


def native(db, q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q, prepare=True)
        return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def audit(args, path, db, cases):
    facts = ledgers(db, cases)
    actor, superuser = db.execute("SELECT current_user,rolsuper FROM pg_roles WHERE rolname=current_user").fetchone()
    results = []
    for kind, env in facts.items():
        subset = [x for x in cases if x[2] == kind]
        left, right = [typed(args.binary, path, [x[i] for x in subset], env) for i in (0, 1)]
        for (q, form, previous, ast), a, b in zip(subset, left, right, strict=True):
            require(a["canonical"] == form == b["canonical"] and a["ast"] == ast == b["ast"] and
                    a["static"] == b["static"], ("rendering", q))
            state = native(db, q)
            require(state == native(db, form), ("native rendering", q))
            doc = a["static"]
            status = doc["status"]
            code = doc.get("diagnostic", {}).get("code")
            if status == "valid":
                key = "OperatorObjectState" if kind == OBJECT else "OperatorFamilyDefinitionState"
                require(state == "00000" and doc["catalogUnchanged"] and
                        doc["output" + key] == env[key[:1].lower() + key[1:]], (q, state, status))
            elif status == "invalid":
                require(state != "00000" and code == "postgresql." + state, (q, state, code))
            else:
                require(status == "unsupported", (q, doc))
            results.append(dict(sql=q, canonical=form, original=previous, status=status,
                                diagnostic=code, sqlstate=state))
    require(ledgers(db, cases) == facts, "unexpected catalog change")
    counts = Counter(r["status"] for r in results)
    states = Counter(r["sqlstate"] for r in results)
    print(actor, counts, states, flush=True)
    objects = facts[OBJECT]["operatorObjectState"]
    families = facts[FAMILY]["operatorFamilyDefinitionState"]
    inventory = {field: len(families[field]) for field in ("classes", "families", "members", "methods", "defaults")}
    inventory.update({field: len(objects[field]) for field in ("operators", "aggregates")})
    inventory.update({field: len(objects["catalog"][field]) for field in ("types", "functions")})
    require(fingerprint(results) == RESULTS, ("changed SQLSTATE or decision", actor, counts, states))
    return dict(actor=actor, superuser=superuser, counts=counts, native=states, records=results,
                inventorySha256=fingerprint(facts), inventoryCounts=inventory)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--vendored-report", type=Path, required=True)
    p.add_argument("--report-json", type=Path, required=True)
    p.add_argument("--local-bin", type=Path, required=True)
    args = p.parse_args()
    before = digest(args.binary)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.json"
        pending, cases = cohort(args, path)
        with local_cluster(args.local_bin) as db:
            db.execute("CREATE ROLE operator_user NOLOGIN")
            db.execute("GRANT USAGE ON SCHEMA public TO operator_user")
            admin = audit(args, path, db, cases)
            db.execute("SET ROLE operator_user")
            ordinary = audit(args, path, db, cases)
    require(digest(args.binary) == before, "binary changed")
    require(admin["superuser"] and not ordinary["superuser"], "wrong actors")
    require(admin["records"] == ordinary["records"] and admin["inventorySha256"] != ordinary["inventorySha256"],
            "unexpected actor replay")
    require(admin["counts"] == dict(valid=8, invalid=56, unsupported=9), admin["counts"])
    report = dict(parserSha256=before, postgres=160015, pairSha256=PAIR_DIGEST, deferredDropStatements=pending,
                  recordsSha256=RESULTS, bootstrap=admin, ordinary=ordinary)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
