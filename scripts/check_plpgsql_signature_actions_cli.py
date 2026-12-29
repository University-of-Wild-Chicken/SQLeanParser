#!/usr/bin/env python3
"""Compare PL/pgSQL registration under explicit nominal layouts with PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from psycopg import sql

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
import check_plpgsql_creation_actions_cli as compact
from check_plpgsql_fresh_registration_cli import ENV, ROWS, native
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus

INDICES = sorted(compact.HELD)
PAIRS = "297a6968142397a1546401dcb01fc16477535141d0e47cefaa3942ce8f2181d2"
TREES = "bd1e991aa19aebcff26db787ee604ae01212ca1e1a64c1992b4509c979294b6d"
PRIOR = "2f7b7cb6344f127bf2d27fd46b88223287dd2cc9a9e62cb775167017508dc607"
# The fixture specifies the catalog independently of the parser. Verify
# the source and canonical digests before every native upstream replay.
TYPES = {
    3321: "arrdomain", 3384: "rainbow", 3472: "wslot", 3484: "rngfunc", 3517: "arrdomain",
    3588: "rngfunc_rescan_t", 3725: "foodomain", 4210: "int_custom", 26303: "avg_state",
    26320: "check_con_tbl", 26326: "int8_tbl", 26356: "di", 26357: "pos_int",
    26459: "myint", 26462: "myint", 26568: "avg_state", 26580: "found_test_tbl",
    26581: "found_test_tbl", 26582: "orderedarray", 26626: "tt14t", 26897: "orderedpair",
    26898: "mynums2", 26899: "mynums", 26902: "avg_state",
    **dict.fromkeys([*range(26906, 26913), 26914, 26915], "compostype"),
    26918: "int8_tbl", 26919: "int8_tbl", 26925: "di", 26927: "pos_int", 26928: "pos_int",
    26936: "eitype", 26952: "xy_tuple", 26969: "myint", 26970: "myint", 26995: "record_type",
    26997: "tabwithcols",
}
ARRAYS = {3517, 26582, 26897, 26898, 26899}
SCHEMAS = {3322: "addr_nsp", 3407: "fkpart11", 3579: "regress_seg_schema", 4194: "S 1", 4231: "schema_two"}
REFUSED = {
    "42501": {4215},
    "42601": {26304, 26305, 26440, 26467, 26468, 26469, 26470, 26526, 26527, 26601, 26946},
    "42804": {26384, 26634},
    "42P13": {26390, 26396, 26573},
    "42P01": {3484, 4213, 4216, 26581, 26635, 26936},
}
ERROR = {i: "postgresql." + state for state, keys in REFUSED.items() for i in keys}


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", ERROR[i]) if i in ERROR else ("valid", None) for i in INDICES}


def descriptors(i):
    if i not in TYPES:
        return []
    if i == 26902:
        layout = dict(kind="composite", fields=[dict(name=n, oid=23) for n in ("total", "count")])
    else:
        layout = dict(kind="domain", baseOid=1007 if i in ARRAYS else 23, constraints=[])
    return [dict(schema="public", name=TYPES[i], layout=layout)]


def previous(i, row):
    if i not in compact.HELD:
        return row
    return compact.previous(row)


def install_types(db, types):
    oids = {}
    for entry in types:
        key = {k: entry[k] for k in ("schema", "name")}
        name = sql.Identifier(key["schema"], key["name"])
        layout = entry["layout"]
        if layout["kind"] == "domain":
            base = {23: "integer", 1007: "integer[]"}[layout["baseOid"]]
            db.execute(sql.SQL("CREATE DOMAIN {} AS {}").format(name, sql.SQL(base)))
        else:
            columns = sql.SQL(",").join(sql.SQL("{} int").format(sql.Identifier(f["name"]))
                                        for f in layout["fields"])
            db.execute(sql.SQL("CREATE TYPE {} AS ({})").format(name, columns))
        [(oid, array, array_name)] = db.execute("""
            SELECT t.oid, t.typarray, a.typname FROM pg_type t
            JOIN pg_namespace n ON n.oid=t.typnamespace JOIN pg_type a ON a.oid=t.typarray
            WHERE n.nspname=%s AND t.typname=%s AND a.typelem=t.oid""",
            (key["schema"], key["name"])).fetchall()
        oids[oid] = key
        oids[array] = dict(key, name=array_name)
    return oids


def observe(db, text, schema, types):
    with db.transaction(force_rollback=True):
        if schema != "public":
            db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(schema)))
        oids = install_types(db, types)
        entry = native(db, text)
        if isinstance(entry, dict):
            entry["args"] = [oids.get(n, n) for n in entry["args"]]
            entry["result"] = oids.get(entry["result"], entry["result"])
        return entry


NATIVE = "91e30e526fb278816d2b40586b9a104848e0d3e3d9613601c7f8981c40551297"


def stock_code(i):
    if i in SCHEMAS:
        return "postgresql.3F000"
    if i in TYPES and i != 26936:
        return "postgresql.42704"
    return ERROR[i]


def inspect_action(row, i=None):
    entry = row["plpgsqlSignatureAction"]
    good, bad = {"declarative": ("valid", "invalid"), "executable": ("checked", "rejected")}[row["assurance"]]
    require(row["stage"] == "plpgsql-creation" and row["profile"] == compact.PROFILE and
            len(row["externalConditions"]) == 3 and row["status"] in (good, bad) and
            not {"outputRoutine", "outputRoutineRegistry", "staticContract", "routineCompilation"} & row.keys() and
            entry["kind"] == "plpgsql-signature-validator" and entry["owner"] == "current-user" and
            entry["searchPath"] == ["pg_catalog", "public"] and type(entry["replaceRequested"]) is bool and
            entry["checkFunctionBodies"] is True and entry["stockDiagnostic"].startswith("postgresql."), row)
    value = entry["registration"]
    if row["status"] == good:
        require(value and entry["routine"] == value["name"] and entry["schema"] == value["schema"] and
                row["outputColumns"] == row["outputCollations"] == [] and code(row) is None and
                row["evidence"] == ("declarative-derivation" if good == "valid" else "checker-acceptance"), row)
    else:
        require(value is None and code(row).startswith("postgresql.") and row["evidence"] == "none", row)
    if i is not None:
        require(i in INDICES and code(row) == ERROR.get(i) and entry["stockDiagnostic"] == stock_code(i) and
                entry["schema"] == SCHEMAS.get(i, "public") and entry["types"] == descriptors(i), (i, row))
    return value or code(row)


def native_digest(indexed):
    return sha256(json.dumps(indexed, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def verify_changed(indexed):
    require([i for i, _ in indexed] == INDICES, "changed PL/pgSQL signature inventory")
    require(native_digest([(i, inspect_action(row, i)) for i, row in indexed]) == NATIVE,
            "nominal registrations differ from PostgreSQL")
    from plpgsql_body_context import symbolic_body
    prior = [previous(i, dict(row, bodyAssurance=symbolic_body(row["bodyAssurance"]))) for i, row in indexed]
    require(digest(prior) == PRIOR, "changed independent body reports")


def verify_spelling(args, path, text, row):
    for tier in ("contract", "checked"):
        p = subprocess.run([args.binary, "--assurance", tier, "--schema", path], input=text, text=True,
                           capture_output=True, timeout=60)
        body = json.loads(p.stdout)
        creation = body.pop("creationAssurance")
        require(not p.stderr and p.returncode == dict(valid=0, checked=0, invalid=1, rejected=1,
                unsupported=3)[body["status"]], (text, body))
        if tier == "contract":
            require(dict(creation, bodyAssurance=body) == row, (text, body, creation))
        else:
            expected = {k: v for k, v in row.items() if k != "bodyAssurance"}
            expected.update(assurance="executable", status=dict(valid="checked", invalid="rejected").get(
                row["status"], row["status"]))
            if row["status"] == "valid":
                expected.update(evidence="checker-acceptance", typePrecision="family")
            require(expected == creation and body["stage"] == "plpgsql-body", (text, creation, expected))


def replay(args, path, db):
    texts = corpus()
    source = [texts[i] for i in INDICES]
    docs = typed(args.binary, path, source, compact.EMPTY)
    forms = [d["canonical"] for d in docs]
    pairs = list(zip(INDICES, source, forms, strict=True))
    require(len(pairs) == len(set(source)) == 69 and digest(pairs) == PAIRS and
            digest([d["ast"] for d in docs]) == TREES, "unreviewed PL/pgSQL definitions")
    rendered = typed(args.binary, path, forms, compact.EMPTY)
    closed = typed(args.binary, path, source, ENV)
    path.write_text(json.dumps(compact.EMPTY))
    if args.baseline:
        require(digest([d["static"] for d in docs]) == PRIOR, "earlier PL/pgSQL signature reports changed")
    else:
        verify_changed([(i, d["static"]) for i, d in zip(INDICES, docs, strict=True)])
    records = []
    for (i, text, form), doc, right, fixed in zip(pairs, docs, rendered, closed, strict=True):
        row = doc["static"]
        body = row["bodyAssurance"]
        require(row == right["static"] and right["canonical"] == form and doc["ast"] == right["ast"]
                and body["stage"] == "plpgsql-body" and row["stage"] == "plpgsql-creation", (i, "round trip"))
        fixed_row = fixed["static"]
        require(fixed_row["status"] == "invalid" and code(fixed_row) == stock_code(i), (i, fixed_row))
        for q in (text, form):
            verify_spelling(args, path, q, row)
            require(native(db, q) == stock_code(i), (i, "stock registration"))
        outcome = observe(db, text, SCHEMAS.get(i, "public"), descriptors(i))
        require(outcome == observe(db, form, SCHEMAS.get(i, "public"), descriptors(i)), (i, outcome))
        if args.baseline:
            require(row == previous(i, row), (i, row))
        else:
            decl = doc["ast"]["routine"]["definition"]
            projection = row["plpgsqlSignatureAction"]
            require(inspect_action(row, i) == outcome and projection["routine"] == decl["name"] and
                    projection["replaceRequested"] == decl["replace"], (i, outcome, row))
        records.append(dict(index=i, sql=text, canonical=form, native=outcome, stock=stock_code(i),
                            bodySha256=digest(body), static={k: v for k, v in row.items() if k != "bodyAssurance"}))
    require(native_digest([(r["index"], r["native"]) for r in records]) == NATIVE and
            not db.execute(ROWS).fetchall(), "native registrations or rollback changed")
    return records


def controls(args, path, db):
    # A domain is a scalar assignment target. A record cannot receive a
    # diagnostic count. Neither case requires a call to the upstream code.
    example = "CREATE FUNCTION target_count(v metric) RETURNS void LANGUAGE plpgsql AS " \
              "'BEGIN GET DIAGNOSTICS v = ROW_COUNT; RETURN; END'"
    broken = "CREATE FUNCTION fail_return() RETURNS void LANGUAGE plpgsql AS 'BEGIN RETURN 2; END'"
    a, b = [d["static"] for d in typed(args.binary, path, [example, broken], compact.EMPTY)]
    if args.baseline:
        require(a == compact.previous(a) and b == compact.previous(b), (a, b))
    else:
        require(a["status"] == "valid" and inspect_action(a)["args"] == [dict(name="metric", schema="public")]
                and a["plpgsqlSignatureAction"]["types"] == [dict(schema="public", name="metric",
                    layout=dict(kind="domain", baseOid=23, constraints=[]))], a)
        require(inspect_action(b) == "postgresql.42804", b)
        body = a["bodyAssurance"]
        ctx = body["bodyContext"]
        require(ctx["site"] == "composite-target" and ctx["independentOfCreation"]
                and ctx["facts"]["stage"] == "compilation" and body["status"] == "invalid"
                and body["diagnostic"]["code"] == "postgresql.42601", body)
        explicit, = typed(args.binary, path, [example], ctx["facts"]["environment"])
        replay = explicit["static"]["bodyAssurance"]
        require("bodyContext" not in replay and replay["compileBinding"]["type"] == "metric"
                and replay["diagnostic"] == body["diagnostic"], replay)
        # An unqualified stock scalar cannot acquire a hypothetical
        # composite binding by adding a same-named type in public.
        for name in ("oid", "regclass", "refcursor", "tsvector"):
            stock = example.replace("v metric", "v " + name)
            item, = typed(args.binary, path, [stock], compact.EMPTY)
            report = item["static"]["bodyAssurance"]
            require("bodyContext" not in report and report["status"] == "unsupported"
                    and report["staticContract"]["kind"] == "compile-binding", report)
            with db.transaction(force_rollback=True):
                db.execute(f"CREATE TYPE public.{name} AS (i integer)")
                db.execute(stock)
                oid, = db.execute("SELECT proargtypes[0] FROM pg_proc WHERE proname='target_count'").fetchone()
                require(oid == db.execute("SELECT %s::regtype::oid", ("pg_catalog." + name,)).fetchone()[0], name)
    with db.transaction(force_rollback=True):
        db.execute("CREATE DOMAIN metric AS integer")
        db.execute(example)
        require(db.execute("SELECT target_count(11)").fetchone() is not None, example)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE metric AS (i integer)")
        require(native(db, example) == "postgresql.42601", example)
    require(native(db, broken) == "postgresql.42804", broken)
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL check_function_bodies=off")
        require(isinstance(native(db, broken), dict), broken)
    for env in (dict(tables=[], rawModeVariables=["x"]), dict(tables=[dict(name="item", columns=[])]),
                dict(tables=[], routineRegistry=compact.REGISTRY), ENV):
        for doc in typed(args.binary, path, [example, broken], env):
            require("plpgsqlSignatureAction" not in doc["static"], doc)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        db.execute("CREATE ROLE sqlean_author")
        db.execute("GRANT CREATE ON SCHEMA public TO sqlean_author")
        db.execute(sql.SQL("GRANT CREATE ON DATABASE {} TO sqlean_author").format(sql.Identifier(db.info.dbname)))
        db.execute("SET ROLE sqlean_author")
        require(db.execute("SELECT current_user,current_setting('is_superuser'),"
                           "current_setting('check_function_bodies')").fetchone() ==
                ("sqlean_author", "off", "on"), "ordinary role with validator required")
        path = Path(tmp) / "schema.json"
        records = replay(args, path, db)
        controls(args, path, db)
    require(binary == sha256(args.binary.read_bytes()).hexdigest(), "changed executable")
    counts = Counter(r["static"]["status"] for r in records)
    if args.report_json:
        report = dict(parserSha256=binary, baseline=args.baseline, postgres=160015, counts=counts,
                      pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, records=records)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("69 PL/pgSQL signatures with ordinary-role validator and native replay", dict(counts))


if __name__ == "__main__":
    main()
