#!/usr/bin/env python3
"""Check SECURITY LABEL prerequisites, provider precedence and shadowed domains."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_closed_object_targets_cli as targets
from check_address_production_pairs_cli import address_prerequisite, checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_relation_production_pairs_cli import digest
from check_security_label_cli import LABELS, PROFILE, build_provider
from check_stock_addresses_cli import restore
from check_sql_polymorphic_families_cli import assurance


PAIRS = "5dab6cd37c8ee566611a27c10a675ddbd136d04883811eac484057097ef41678"
FIRST = {
    "none": "8eb63ca1a78794c352b13da068829dd15aa60369f2857e26303c5af16e306e5b",
    "dummy": "e7657daa00365a5ed6b7fa024083090760dee0b5c2d09e47da3a6f5f922f7522",
    "present": "e838fafd1277fc4d5c48090cff40eeef43518e74b81e57d4e6225e6a92aa025c",
}
EXCLUSIONS = {
    "column-path": {438, 3079, 3081},
    "array-domain": {*range(3097, 3101)},
    "oid-input": {444, 3109, 3110, 3111, 3113},
    "object-kind": {3068, *range(3070, 3077), 3083},
}
REASONS = {i: tag for tag, ids in EXCLUSIONS.items() for i in ids}
# This projection does not close absent object names.
OBJECTS = """WITH obj(catalog,id,ns,n,k,arr,cols) AS (
 SELECT 'pg_type',oid,typnamespace::regnamespace::text,typname,typtype::text,nullif(typarray,0),'[]'::json
 FROM pg_type WHERE oid IN (20,21,23,1007)
 OR typnamespace='pg_catalog'::regnamespace AND (typname='int4' OR typelem='pg_catalog.int4'::regtype)
 OR typnamespace='public'::regnamespace AND typname='int4'
 UNION ALL SELECT 'pg_class',oid,'public',relname,relkind::text,NULL,
 (SELECT json_agg(json_build_array(attname,attnum) ORDER BY attnum)
 FROM pg_attribute WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped)
 FROM pg_class c WHERE relnamespace='public'::regnamespace AND relname='witness_1'
 UNION ALL SELECT 'pg_proc',oid,'public',proname,prokind::text,NULL,'[]'::json
 FROM pg_proc WHERE pronamespace='public'::regnamespace AND proname='witness_1' AND pronargs=0)
 SELECT json_agg(json_build_object('catalog',catalog,'oid',id::bigint,'schema',ns,'name',n,'kind',k,
 'owned',true,'args','[]'::json,'arrayOid',arr::bigint,'columns',cols) ORDER BY catalog,id) FROM obj"""


def pairs(binary, path):
    rows = probes() + probes(True)
    ids = [128, *range(438, 447), *range(3064, 3107), *range(3108, 3117), *range(3118, 3122), 3123, 3124]
    texts = [rows[i]["sql"] for i in ids]
    source = typed(binary, path, texts, {"tables": []})
    data = [(i, s, a["canonical"]) for i, s, a in zip(ids, texts, source, strict=True)]
    require(len(data) == 68 and digest(data) == PAIRS and len(REASONS) == 21, "unreviewed SECURITY LABEL pair")
    rendered = typed(binary, path, [c for _, _, c in data], {"tables": []})
    for (i, s, c), a, b in zip(data, source, rendered, strict=True):
        require(a["ast"] == b["ast"] and a["static"] == b["static"] and b["canonical"] == c, (i, a, b))
        result = address_prerequisite(i, a["static"])
        if i in (3084, 3085, 3105):
            for sql in (s, c):
                checked_report(binary, path, sql, a["static"])
        plan = result["staticContract"]
        blocked = i in REASONS
        missing = i in targets.PAIRS[targets.LABEL]
        cmd = a["ast"]["securityLabel"]["cmd"]
        require(result["profile"] == PROFILE and plan["kind"] == "security-label-prerequisites"
                and plan["label"] == cmd["label"]
                and plan["provider"] == cmd["provider"] and plan["catalog"].startswith("pg_")
                and plan["selection"] == ("named" if cmd["provider"] is not None else "sole-provider"), (i, result))
        if missing:
            targets.inspect(result, targets.LABEL)
        else:
            require(plan["obstruction"] == REASONS.get(i)
                    and result["status"] == plan["status"] == ("invalid" if blocked else "unsupported")
                    and result["diagnostic"]["code"] == ("security_label.target" if blocked else "security_label.catalog")
                    and result.get("refutation") == ("security-label-target" if blocked else None)
                    and plan["resolution"] == ("catalog-independent-refutation" if blocked else "provider-lookup")
                    and plan["conditions"] and plan["obligations"] ==
                    [{"field": "securityLabelState", "type": "SecurityLabelContract.State"}]
                    and "outputSecurityLabels" not in result and result["evidence"] == "none", (i, result))
        if i in (128, 438, 441, 444, 3068, 3079, 3088, 3100, 3110, 3124):
            for sql in (s, c):
                checked = assurance(binary, sql, "checked", path)
                if i in (441, 3088):
                    checked = restore(checked, "22023")
                require(checked["staticContract"] == plan and checked["diagnostic"] == result["diagnostic"]
                        and checked["status"] == ("rejected" if blocked or missing else "unsupported"), (i, checked))
    present = {"tables": [{"name": "witness_1", "columns": []}]}
    for row in typed(binary, path, [s for i, s, c in data if i in targets.PAIRS[targets.LABEL]], present):
        require(row["static"]["status"] == "unsupported" and
                row["static"]["diagnostic"]["code"] == "security_label.catalog", row)
    for row in typed(binary, path, [q for _, s, c in data for q in (s, c)], None):
        initial = row["static"]
        require(initial["profile"] == "sqlean-pg16-initial-catalog-v0.1" and initial["status"] == "invalid"
                and initial["diagnostic"]["code"] == "postgresql.22023" and "staticContract" not in initial,
                initial)
    return data


def native(db, text):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            return "00000", db.execute(LABELS).fetchone()[0]
    except psycopg.Error as exc:
        return exc.sqlstate, None


def snapshot(db, loaded):
    names, admin, objects = (db.execute("SELECT current_schemas(true), rolsuper FROM pg_roles WHERE rolname=current_user")
                             .fetchone() + db.execute(OBJECTS).fetchone())
    require(admin and not db.execute(LABELS).fetchone()[0], "expected pristine superuser fixture")
    return {"tables": [], "securityLabelState": dict(database=db.info.dbname, superuser=admin,
            searchPath=names, usableSchemas=names, providers=["dummy"] if loaded else [],
            stockDummy=loaded, objects=objects, labels=[])}


def replay(db, binary, path, data, name):
    schema = snapshot(db, name != "none")
    source = typed(binary, path, [s for _, s, _ in data], schema)
    rendered = typed(binary, path, [c for _, _, c in data], schema)
    states = []
    counts = Counter()
    for (i, s, c), a, b in zip(data, source, rendered, strict=True):
        result = a["static"]
        state, labels = native(db, s)
        require((state, labels) == native(db, c) and result == b["static"], (name, i, s))
        states.append((i, state))
        require(result["profile"] == PROFILE and "staticContract" not in result, result)
        if i in REASONS:
            require(state != "00000" and result["status"] == "invalid", (name, i, state, result))
        if result["status"] == "unsupported":
            require(name != "none" and state != "00000" and result["diagnostic"]["code"] == "security_label.scope"
                    and "outputSecurityLabels" not in result, (name, i, state, result))
        elif state == "00000":
            require(result["status"] == "valid" and result["outputSecurityLabels"] == labels, (name, i, result))
        else:
            require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + state
                    and "outputSecurityLabels" not in result, (name, i, state, result))
        counts[result["status"]] += 1
    require(digest(states) == FIRST[name], ("first errors", name, states))
    return counts


def shadows(db, binary, path):
    db.execute("CREATE DOMAIN public.int4 AS text")
    db.execute("SET search_path=public,pg_catalog")
    schema = snapshot(db, True)
    for raw in ("int4", '"int4"', "public.int4", "INT", "INTEGER", "BIGINT", "SMALLINT"):
        sql = "SECURITY LABEL ON DOMAIN " + raw + " IS 'classified'"
        compact = typed(binary, path, [sql], {"tables": []})[0]
        canonical = compact["canonical"]
        fixed = raw.isupper()
        restore(compact["static"], "22023")
        for text in (sql, canonical):
            code, labels = native(db, text)
            require(code == ("42809" if fixed else "00000"), (text, code))
            result = typed(binary, path, [text], schema)[0]["static"]
            if fixed:
                require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql.42809", result)
            else:
                require(result["status"] == "valid" and result["outputSecurityLabels"] == labels, result)


def rebound(db, binary, path):
    # Rebind a system type name only inside this disposable transaction.
    # The OID of the original integer type never changes.
    with db.transaction(force_rollback=True):
        db.execute("ALTER TYPE pg_catalog.int4 RENAME TO int_orig")
        db.execute("CREATE DOMAIN pg_catalog.int4 AS pg_catalog.int_orig")
        schema = snapshot(db, True)
        for spelling in ("INT", "SETOF INT", "INT ARRAY", "SETOF INT ARRAY [1]"):
            sql = "SECURITY LABEL ON DOMAIN " + spelling + " IS 'classified'"
            compact = typed(binary, path, [sql], {"tables": []})[0]
            array = "ARRAY" in spelling
            if array:
                require(compact["static"]["status"] == "invalid" and
                        compact["static"]["diagnostic"]["code"] == "security_label.target", compact)
            else:
                restore(compact["static"], "22023")
            for text in (sql, compact["canonical"]):
                code, labels = native(db, text)
                result = typed(binary, path, [text], schema)[0]["static"]
                if array:
                    require(code == "42809" and result["diagnostic"]["code"] == "postgresql.42809", result)
                else:
                    require(code == "00000" and result["status"] == "valid" and
                            result["outputSecurityLabels"] == labels and len(labels) == 1, result)
    require(db.execute("SELECT typname FROM pg_type WHERE oid=23").fetchone() == ("int4",), "rollback failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "labels.json"
        lib = build_provider(args.local_bin, Path(tmp))
        data = pairs(args.binary, path)
        totals = {}
        for name in FIRST:
            if name == "dummy":
                db.execute("LOAD '" + str(lib).replace("'", "''") + "'")
            if name == "present":
                db.execute("CREATE TABLE witness_1(witness_1 integer)")
                db.execute("CREATE FUNCTION witness_1() RETURNS int LANGUAGE SQL RETURN 1")
            totals[name] = replay(db, args.binary, path, data, name)
        require(totals == {
            "none": Counter(invalid=68),
            "dummy": Counter(invalid=34, unsupported=28, valid=6),
            "present": Counter(invalid=39, unsupported=17, valid=12),
        }, totals)
        rebound(db, args.binary, path)
        shadows(db, args.binary, path)
    print("SECURITY LABEL passed 68 pairs, 21 shape exclusions, 10 absent relations, 37 provider lookups and 11 type controls", totals)


if __name__ == "__main__":
    main()
