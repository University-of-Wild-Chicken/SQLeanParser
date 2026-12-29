#!/usr/bin/env python3
"""Address and ownership obligations, native alternatives and public supplied-catalog transitions."""
import argparse
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_production_pairs_cli as base
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_extensions_cli import private_binaries
from check_postgresql_grammar_cli import require


@contextmanager
def local(bins):
    # PostgreSQL reads the witness extension from this private SHAREDIR.
    # Never install it into the caller's distribution or an existing server.
    with TemporaryDirectory() as root:
        work = Path(root)
        binaries, _ = private_binaries(bins, work)
        ext = work / "usr/share/postgresql/16/extension"
        with (ext / "witness_1.control").open("x") as f:
            f.write("default_version='1'\nrelocatable=true\n")
        with (ext / "witness_1--1.sql").open("x") as f:
            f.write("\n")
        with base.local_cluster(binaries) as db:
            yield db


# The subscription is disconnected. No replication slot or connection is
# created. The event trigger is limited to a tag outside the replay.
EXT = "CREATE EXTENSION witness_1;"
ROLE = "CREATE ROLE witness_1 NOLOGIN SUPERUSER;"
CASTS = """CREATE FUNCTION castarg(int,int) RETURNS integer LANGUAGE SQL IMMUTABLE RETURN 1;
  CREATE CAST (int AS int) WITH FUNCTION public.castarg(int,int);
  CREATE CAST (int AS int[]) WITH INOUT; CREATE CAST (int[] AS int) WITH INOUT;
  CREATE LANGUAGE witness_1 HANDLER plpgsql_call_handler;
  CREATE TRANSFORM FOR int LANGUAGE witness_1 (FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal));
  CREATE TRANSFORM FOR int[] LANGUAGE witness_1 (FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal));"""
CORE = """CREATE SCHEMA witness_1;
 CREATE TABLE public.witness_1(n int, v int,CONSTRAINT witness_1 CHECK(n>0));
 CREATE POLICY witness_1 ON public.witness_1 USING(true);
 CREATE RULE witness_1 AS ON DELETE TO public.witness_1 DO INSTEAD NOTHING;
 CREATE FUNCTION tr_fn() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RETURN NULL; END; $$;
 CREATE TRIGGER witness_1 BEFORE INSERT ON public.witness_1 FOR EACH ROW EXECUTE FUNCTION tr_fn();
 CREATE FUNCTION evt_fn() RETURNS event_trigger LANGUAGE plpgsql AS $$ BEGIN RETURN; END; $$;
 CREATE EVENT TRIGGER witness_1 ON ddl_command_start WHEN TAG IN ('CREATE VIEW') EXECUTE FUNCTION evt_fn();
 CREATE FUNCTION witness_1() RETURNS integer LANGUAGE SQL RETURN 1;
 CREATE FUNCTION "authorization"() RETURNS integer LANGUAGE SQL RETURN 1;
 CREATE FOREIGN DATA WRAPPER witness_1 NO HANDLER NO VALIDATOR;
 CREATE SERVER witness_1 FOREIGN DATA WRAPPER witness_1; SELECT lo_create(1);
 CREATE STATISTICS witness_1 ON n,v FROM public.witness_1;
 CREATE PUBLICATION witness_1;
 CREATE SUBSCRIPTION witness_1 CONNECTION 'dbname=not_used' PUBLICATION witness_1 WITH (connect=false);"""
NAMESPACED = """CREATE COLLATION SCHEME.witness_1 FROM "C";
 CREATE CONVERSION SCHEME.witness_1 FOR 'UTF8' TO 'LATIN1' FROM pg_catalog.utf8_to_iso8859_1;
 CREATE TEXT SEARCH DICTIONARY SCHEME.witness_1 (TEMPLATE=pg_catalog.simple);
 CREATE TEXT SEARCH CONFIGURATION SCHEME.witness_1 (COPY=pg_catalog.simple);
 CREATE TEXT SEARCH TEMPLATE SCHEME.witness_1 (LEXIZE=pg_catalog.dsimple_lexize);
 CREATE TEXT SEARCH PARSER SCHEME.witness_1 (START=pg_catalog.prsd_start,GETTOKEN=pg_catalog.prsd_nexttoken,
    END=pg_catalog.prsd_end,LEXTYPES=pg_catalog.prsd_lextype,HEADLINE=pg_catalog.prsd_headline);
 CREATE OPERATOR FAMILY SCHEME.witness_1 USING witness_1;
 CREATE OPERATOR CLASS SCHEME.witness_1 FOR TYPE int USING witness_1 FAMILY SCHEME.witness_1 AS OPERATOR 1 < (int,int);"""
OP = """CREATE ACCESS METHOD witness_1 TYPE INDEX HANDLER pg_catalog.bthandler;"""
PROC = """CREATE PROCEDURE public.witness_1() LANGUAGE SQL AS $$SELECT 1$$;
 CREATE PROCEDURE public."authorization"() LANGUAGE SQL AS $$SELECT 1$$;"""
QUALIFIED = """CREATE SCHEMA witness_1;
 CREATE TABLE witness_1.witness_1(n int, v int,CONSTRAINT witness_1 CHECK(n>0));
 CREATE POLICY witness_1 ON witness_1.witness_1 USING(true);
 CREATE STATISTICS witness_1.witness_1 ON n,v FROM witness_1.witness_1;"""
DOMAIN = """CREATE SCHEMA witness_1;
 CREATE DOMAIN public.witness_1 AS integer CONSTRAINT witness_1 CHECK(VALUE>0);
 CREATE DOMAIN witness_1.witness_1 AS integer CONSTRAINT witness_1 CHECK(VALUE>0);
 CREATE AGGREGATE public.witness_1(*) (SFUNC=pg_catalog.int8inc, STYPE=bigint, INITCOND='0');"""
# INT denotes the object currently named pg_catalog.int4. In one private
# rollback scope that object is a domain with its own implicit array.
ALIAS = """ALTER TYPE pg_catalog.int4 RENAME TO int_orig;
         CREATE DOMAIN pg_catalog.int4 AS pg_catalog.int_orig;"""
OCCUPIED = """ALTER EXTENSION witness_1 ADD CAST (int AS int);
       ALTER EXTENSION witness_1 ADD TYPE int;
       ALTER EXTENSION witness_1 ADD TRANSFORM FOR int LANGUAGE witness_1;
       ALTER EXTENSION witness_1 ADD FUNCTION "authorization";
       ALTER EXTENSION witness_1 ADD OPERATOR CLASS witness_1 USING witness_1;
       ALTER EXTENSION witness_1 ADD OPERATOR FAMILY witness_1 USING witness_1;"""
SETUP = {
    "absent": "",
    "core": ROLE + EXT + CORE + CASTS + OP + NAMESPACED.replace("SCHEME", "public"),
    "qualified": ROLE + EXT + QUALIFIED + OP + NAMESPACED.replace("SCHEME", "witness_1"),
    "procedures": ROLE + EXT + PROC,
    "domain": ROLE + EXT + DOMAIN,
    "empty_ext": EXT,
    "reader": "CREATE ROLE reader; SET LOCAL ROLE reader;",
    "builtin_alias": EXT + ALIAS,
    "alias_member": EXT + ALIAS + "ALTER EXTENSION witness_1 ADD DOMAIN int;",
    "member": ROLE + EXT + CORE + CASTS + OP + NAMESPACED.replace("SCHEME", "public") + OCCUPIED,
    "procedure_member": ROLE + EXT + PROC + 'ALTER EXTENSION witness_1 ADD PROCEDURE "authorization";',
    "aggregate_member": ROLE + EXT + DOMAIN + "ALTER EXTENSION witness_1 ADD AGGREGATE witness_1(*);",
}
ARRAY_DOMAINS = {2194, 2195, 2196, 2197, 3012, 3013, 3014, 3015}
INVALID = ARRAY_DOMAINS | {4476}
# These comments can succeed in a registered catalog that supplies the
# parent relation. Only the compact empty inventory rules that relation out.
MISSING_PARENTS = {279, 281, 3023, 3024, 3027, 3028, 3029, 3030}
# Include every pair in the empty inventory. Choose a second inventory
# by object kind. The same invalid array reference is also tested against
# an element domain replacing the stock base type.
SPECIAL = {
    "domain": [
        153,
        276,
        280,
        3017,
        3025,
        3026,
        200,
        203,
        213,
        4445,
        4446,
        4447,
        4459,
        4460,
        4461,
        4462,
        4505,
        4506,
        4507,
        4508,
    ],
    "builtin_alias": [155, 275, 2193, 3011, 3016],
    "procedures": [160, 282, 2208, 2209, 3031, 3032, 3034, 210, 4490, 4491, 4493, 4494, 4495],
    "empty_ext": [163, 2222, 2223, 2224, 2225, 2226, 3000],
    "reader": [274, 3005, 3006, 3007, 3008, 3009, 3010],
    "aggregate_member": [2180],
    "member": [2181, 2198, 2203, 2205, 2211, 2215],
    "alias_member": [2192, 2221],
    "qualified": [2204, 2206, 3023, 3029, 3045, 3047, 4448, 4452, 4482, 4486, 4512, 4516, 4520],
    "procedure_member": [2207],
}
REVIEWED = {
    "catalogObjects": (138, "ef30809ed6956cbdcf8565355b428f593a66b467fee31089552ab8d8f30776a5"),
    "objectOwners": (98, "efe80da5006be5bc8d1da8cc4f5025dc13fe45f0fe09307540535568e2dc8145"),
}
FIXTURES = "782e44b5d823ab7cf5fb58bf53cc25e6af40c96e1ed5a23d1963e1ef781bd842"
OBSERVED = "9f5bcdc804aed8882800d51e7789d2fc8bc8f685c684834c8d4589dd5b97c824"


def catalog(db):
    dbname, actor, session, path, schemas, lo = db.execute(
        """SELECT current_database(),current_user,session_user,current_schemas(true),
     ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
     current_setting('lo_compat_privileges')::boolean"""
    ).fetchone()
    require(
        path == ["pg_catalog", "public"] and session == "sqlean_test" and not lo, (path, actor, session, lo)
    )
    objs = base.read(db, base.OBJECTS)
    roles = base.read(db, base.ACTORS.replace("IN (current_user,", "IN (current_user,session_user,"))
    owner = dict(
        database=dbname,
        actor=actor,
        sessionUser=session,
        roles=roles,
        searchPath=path,
        usableSchemas=schemas,
        objects=objs,
        closedNames=base.CLOSED,
    )
    member_sql = base.MEMBERS
    for token, cat in [("CLASSES", "pg_class"), ("TYPES", "pg_type")]:
        member_sql = member_sql.replace(
            token, ",".join(str(o["oid"]) for o in objs if o["catalog"] == cat) or "NULL"
        )
    members = base.read(db, member_sql)
    inv = dict(
        owners=owner,
        relations=base.read(db, base.RELATIONS),
        members=members,
        signatures=base.read(db, base.SIGNATURES),
    )
    typeoids = [
        u["oid"]
        for u in objs
        if u["catalog"] == "pg_type" and u["schema"] == "pg_catalog" and u["name"] in ("int4", "_int4")
    ]
    langoids = [u["oid"] for u in objs if u["catalog"] == "pg_language" and u["name"] in ("sql", "witness_1")]
    require(len(typeoids) == 2 and langoids, (typeoids, langoids))

    def pairs(cat, col1, col2, seconds):
        query = f"""SELECT coalesce(json_agg(json_build_object('oid',oid::bigint,'first',{col1}::bigint,
          'second',{col2}::bigint) ORDER BY oid),'[]') FROM {cat} WHERE {col1}=ANY(%s) AND {col2}=ANY(%s)"""
        return db.execute(query, (typeoids, seconds)).fetchone()[0]

    casts = pairs("pg_cast", "castsource", "casttarget", typeoids)
    transforms = pairs("pg_transform", "trftype", "trflang", langoids)
    endpoints = [
        {**p, "catalog": cat} for cat, ps in [("pg_cast", casts), ("pg_transform", transforms)] for p in ps
    ]
    descriptions, membership = base.registered(objs + endpoints, members)
    # Supply extension ownership for all the member classes used here.
    classes = [
        "pg_am",
        "pg_conversion",
        "pg_cast",
        "pg_transform",
        "pg_opclass",
        "pg_opfamily",
        "pg_language",
        "pg_ts_parser",
        "pg_ts_template",
        "pg_event_trigger",
        "pg_foreign_data_wrapper",
        "pg_foreign_server",
    ]
    require(membership.rstrip().endswith("'pg_ts_config'::regclass)"), "unexpected membership projection")
    membership = membership.rstrip()[:-1] + "".join(f",'{n}'::regclass" for n in classes) + ")"
    state = dict(
        inventory=inv,
        closedNames=base.CLOSED,
        casts=casts,
        transforms=transforms,
        closedCasts=[[a, b] for a in typeoids for b in typeoids],
        closedTransforms=[[a, b] for a in typeoids for b in langoids],
        loCompatPrivileges=lo,
        descriptions=base.read(db, descriptions),
        membership=base.read(db, membership),
    )
    return {"objectOwners": owner, "catalogObjects": state}, (member_sql, descriptions, membership, None)


def compact(binary, path, kind, forms):
    sql = [q for i, q in forms]
    bare = {"tables": [], "rawModeVariables": []}
    left = base.typed(binary, path, sql, bare)
    pairs = [(i, q, x["canonical"]) for (i, q), x in zip(forms, left, strict=True)]
    require((len(pairs), base.digest(pairs)) == REVIEWED[kind], ("unreviewed command pairs", kind))
    right = base.typed(binary, path, [c for _, _, c in pairs], bare)
    controls, expected = [], []
    for pair, a, b in zip(pairs, left, right, strict=True):
        i, q, c = pair
        require(
            a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == c and a["static"] == b["static"],
            ("rendering", i),
        )
        row = base.prerequisite(i, a["static"])
        owner = kind == "objectOwners"
        prefix = "object-owner" if owner else "object-address"
        state = "ObjectOwnerContract.State" if owner else "CatalogObjectContract.State"
        missing = i in MISSING_PARENTS
        status = "invalid" if missing or i in INVALID else "unsupported"
        diagnostic = (
            "object_address.missing_relation"
            if missing
            else "object_owner.identifier"
            if i == 4476
            else "object_address.array_domain"
            if i in ARRAY_DOMAINS
            else base.DIAGNOSTICS[kind]
        )
        report = row["staticContract"]
        profile = "extension" if q.startswith("ALTER EXTENSION") else base.PROFILES[kind]
        require(
            row["profile"] == "sqlean-pg16-" + profile + "-v0.1"
            and row["assurance"] == "declarative"
            and row["status"] == report["status"] == status
            and row["diagnostic"]["code"] == diagnostic
            and report["kind"] == prefix + "-prerequisites"
            and report["stage"] == "catalog-check"
            and report["obligations"] == ([] if missing else [{"field": kind, "type": state}])
            and report["conditions"]
            and row["evidence"] == "none"
            and not any(k.startswith("output") for k in row),
            (i, q, row),
        )
        target = report["target"]
        require(target["catalog"].startswith("pg_") and isinstance(target["path"], list), (i, target))
        if missing:
            parent = ["witness_1"] * (2 if i in {3023, 3029} else 1)
            require(
                row["refutation"] == "closed-object-parent"
                and row["externalConditions"] == report["conditions"]
                and report["resolution"] == "closed-relations"
                and report["obstruction"] == diagnostic
                and report["missingRelation"] == target["parent"] == parent,
                (i, row),
            )
        elif i in INVALID:
            require(
                row["refutation"] == prefix
                and row["externalConditions"] == report["conditions"]
                and report["resolution"] == "object-refutation",
                (i, row),
            )
        else:
            require(report["resolution"] == "registration", (i, report))
        if i in ARRAY_DOMAINS:
            require(target["domain"] and target["type"]["array"], (i, target))
        if owner:
            recipient = q.split(" OWNER TO ")[-1]
            require(
                report["recipient"] == ({"name": recipient} if recipient == "witness_1" else recipient),
                (i, report),
            )
        elif q.startswith("ALTER EXTENSION"):
            require(
                report["extension"] == "witness_1" and report["operation"] == q.split()[3].lower(), (i, report)
            )
        else:
            require(report["operation"] == "comment", (i, report))
        if missing or "addressTransition" in a["static"] or i in {
                153, 155, 2194, 2221, 3002, 3012, 3016, 3053, 30, 4475, 4476, 4508}:
            controls.append(pair)
            expected.append(a["static"])
    direct(binary, path, controls, expected)
    # A malformed registration or foreign descriptor must retain its
    # original failure instead of falling through to a compact claim.
    _, source, canonical = next(p for p in pairs if p[0] in ({4476} if kind == "objectOwners" else {2194}))
    for key, field, status in [(kind, {}, "invalid"), ("unregistered", True, "unsupported")]:
        samples = base.typed(binary, path, [source, canonical], {"tables": [], key: field})
        for item in samples:
            row = item["static"]
            require(
                row["status"] == status
                and row["diagnostic"]["code"] == base.DIAGNOSTICS[kind]
                and "staticContract" not in row,
                ("descriptor guard", key, row),
            )
    return pairs


def reviewed(binary, path):
    probes = base.probes() + base.probes(True)
    forms = {}
    for kind in REVIEWED:
        ids = sorted(
            i
            for lo, hi in base.RANGES + base.ADJACENT
            for i in range(lo, hi + 1)
            if base.family(probes[i]["sql"]) == kind and i not in base.EARLY
        )
        rows = [(i, probes[i]["sql"]) for i in ids]
        require(all(probes[i]["mode"] == "default" for i in ids), kind)
        pairs = compact(binary, path, kind, rows)
        forms.update({pair[0]: pair for pair in pairs})
    return forms


def compare(row, native, case, checked=False):
    base.compare(row, native, case, checked)
    if case[0] == 3002 and native[0] == "00000":
        # Subscription comments use pg_description, as checked by base.compare.
        require(row["commentAddress"]["catalog"] == "pg_subscription", row)


def replay(binary, path, forms, schemas, observed):
    for kind, state in schemas.items():
        selected = [row for row in forms if base.family(row[1]) == kind]
        if not selected:
            continue
        schema = {"tables": [], kind: state}
        left = base.typed(binary, path, [q for _, q, _ in selected], schema)
        right = base.typed(binary, path, [q for _, _, q in selected], schema)
        for (i, q, c), x, y in zip(selected, left, right, strict=True):
            require(
                x["ast"] == y["ast"] and x["canonical"] == y["canonical"] == c and x["static"] == y["static"],
                ("rendering", i),
            )
            compare(x["static"], observed[i], (i, q))
            if i in {153, 155, 2192, 2194, 3002, 3012, 3016, 3053, 30, 4476, 4508}:
                for text in (q, c):
                    checked = base.checked_report(binary, path, text, x["static"])
                    compare(checked, observed[i], (i, text), True)


def selections(forms):
    special = [i for ids in SPECIAL.values() for i in ids]
    require(len(set(special)) == len(special) and set(special) <= forms.keys(), "special fixture selection")
    return {
        **SPECIAL,
        "core": sorted(forms.keys() - set(special)),
        "absent": sorted(forms),
        "builtin_alias": SPECIAL["builtin_alias"] + sorted(ARRAY_DOMAINS),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    require(base.digest(SETUP) == FIXTURES, "unreviewed private object catalogs")
    outcomes = []
    successes, failures = set(), set()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "catalog.json"
        forms = reviewed(args.binary, path)
        plans = selections(forms)
        with local(args.local_bin) as db:
            for label, setup in SETUP.items():
                rows = [forms[i] for i in plans[label]]
                with db.transaction(force_rollback=True):
                    if setup:
                        db.execute(setup)
                    schemas, queries = catalog(db)
                    actual = {}
                    for i, q, c in rows:
                        value = base.observe(db, queries, q)
                        require(value == base.observe(db, queries, c), (label, i, "canonical outcome"))
                        actual[i] = value
                        outcomes.append((label, i, value[0]))
                        (successes if value[0] == "00000" else failures).add(i)
                    replay(args.binary, path, rows, schemas, actual)
    require(
        len(outcomes) == 480 and base.digest(outcomes) == OBSERVED,
        ("native error order", base.digest(outcomes)),
    )
    require(successes == forms.keys() - INVALID and failures == forms.keys(), "address/owner boundary")
    print(
        f"Passed {len(forms)} generated pairs, {len(INVALID | MISSING_PARENTS)} compact refusals, "
        f"{len(successes)} commands with a successful catalog, "
        f"{len(outcomes)} supplied-catalog comparisons across {len(SETUP)} PostgreSQL 16.15 inventories."
    )


if __name__ == "__main__":
    main()
