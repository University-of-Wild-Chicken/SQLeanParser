#!/usr/bin/env python3
"""Compare conditional sequence creation with PostgreSQL 16.15 and physical counter reads."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus


IDS = (*range(4913, 4943), 4953, 4954, 4956, *range(4958, 4968), 7267, 7268,
       *range(7456, 7460), 7878, *range(27183, 27189), 28351, 28352, 28353)
PAIRS = "4a9641a3904b13dbc4118e430add807ebe0afdeddc2401190297512cc673c82e"
TREES = "f2234572f0ee1b4c037ef5def766f6d84563a81f39540d8e3e34648bb27463ac"
CONTROL_PAIRS = "8bcc724831d85e2383ce8de6e685d3b7e0c490c5dd0b38e55cf9fdfb4eabbd76"
CONTROL_TREES = "c9188a0fac83f081677468127d140f93aeb50c0df62e5ef627a45ca2e4aaf1a6"
CONTROLS = [
    "CREATE SEQUENCE tick AS smallint INCREMENT -2 START -3 RESTART WITH -7 CACHE 4 CYCLE",
    "CREATE TEMP SEQUENCE tick START 7 RESTART",
    'CREATE UNLOGGED SEQUENCE "Mixed.Name" AS bigint START 17 NO CYCLE OWNED BY NONE',
    "CREATE SEQUENCE IF NOT EXISTS public.tick CACHE 4",
    "CREATE SEQUENCE IF NOT EXISTS tick AS absent_type",
    "CREATE SEQUENCE tick AS int4",
    "CREATE SEQUENCE tick AS pg_catalog.int8",
    "CREATE SEQUENCE tick AS text",
    "CREATE SEQUENCE tick AS interval",
    "CREATE SEQUENCE tick INCREMENT 0",
    "CREATE SEQUENCE IF NOT EXISTS tick CACHE 0",
    "CREATE SEQUENCE tick OWNED BY missing.col",
    "CREATE TEMP SEQUENCE public.tick",
    "CREATE UNLOGGED SEQUENCE pg_temp.tick",
    "ALTER SEQUENCE tick RESTART",
    "CREATE SEQUENCE tick AS integer MINVALUE 4 MAXVALUE 3",
]
CONTROL_CODES = ("00000", "00000", "00000", "00000", "42704", "00000", "00000",
                 "22023", "22023", "22023", "22023", "42P01", "42P16", "42P16", "42P01", "22023")
OPEN = {4953: "55000", 4954: "42809"}
GENERATED_CREATIONS = {
    75, 309, *range(2036, 2043), *range(2044, 2052), 2053, 30016, 30031, 30041,
    30042, 30046, 30062, 30063, 30085, 30089, 30097,
}
FIELDS = (("schemaState", "SchemaContract.Context"), ("roleCatalog", "RoleContract.Catalog"),
          ("typeCatalog", "NominalContract.Snapshot"), ("sequenceState", "SequenceContract.Inventory"))


def sources():
    rows = corpus()
    return [rows[i] for i in IDS]


def changed():
    return {q: ("invalid", "sequence.integer_type") if i == 4942 else ("valid", None)
            for i, q in zip(IDS, sources(), strict=True) if i not in OPEN}


def check_plan(row, cmd):
    plan = row["staticContract"]
    target = cmd["target"]
    ns = target["schema"]
    temp = cmd["persistence"] == "temporary" or ns == "pg_temp"
    guarded = cmd["conditional"]
    require(cmd["create"] and row["status"] == plan["status"] == "valid" and
            row["evidence"] == "declarative-derivation" and row["typePrecision"] == "exact" and
            row["outputColumns"] == row["outputCollations"] == [] and row["externalConditions"] == plan["conditions"]
            and not {"catalogUnchanged", "skipped", "outputSequenceState", "outputCatalog", "diagnostic"} & row.keys(),
            ("conditional sequence", cmd, row))
    require(plan["kind"] == "sequence-prerequisites" and plan["resolution"] == "conditional-creation"
            and plan["lookup"] == ("temporary-namespace" if temp else "creation-namespace")
            and plan["target"] == ([ns] if ns else []) + [target["name"]]
            and plan["operation"] == "create" and plan["guarded"] == guarded
            and plan["skipWhen"] == ("occupied" if guarded else None) and plan["ownedColumn"] is None
            and not plan["typeNames"] and plan["obligations"] == [dict(field=f, type=t) for f, t in FIELDS],
            ("creation prerequisites", cmd, plan))
    action = plan["action"]
    require(action == dict(kind="createSequence", owner="current-user", ownedBy=None, identity=False,
                           params=action["params"], persistence="t" if temp else
                           ("u" if cmd["persistence"] == "unlogged" else "p"),
                           permission="database-temp" if temp else "schema-create",
                           denied="42501", occupied="skip" if guarded else "42P07"),
            ("conditional action", cmd, action))
    return action


def pairs(args, path, queries, pair_pin, tree_pin):
    original = typed(args.binary, path, queries, {"tables": []})
    forms = [r["canonical"] for r in original]
    require(digest(list(zip(queries, forms, strict=True))) == pair_pin and
            digest([r["ast"] for r in original]) == tree_pin, "unreviewed sequence spelling or AST")
    rendered = typed(args.binary, path, forms, dict(tables=[], rawModeVariables=[]))
    for left, right in zip(original, rendered, strict=True):
        require(all(left[k] == right[k] for k in ("canonical", "ast", "static")), ("round trip", left, right))
    direct(args.binary, path, list(zip(range(len(queries)), queries, forms, strict=True)),
           [r["static"] for r in original])
    return original


def counter(db, name):
    from psycopg.sql import Identifier, SQL
    ns, persistence, owner, params, owned = db.execute("""
        SELECT n.nspname, c.relpersistence, pg_get_userbyid(c.relowner),
               json_build_object('type',s.seqtypid::regtype::text,'start',s.seqstart,
                   'min',s.seqmin,'max',s.seqmax,'increment',s.seqincrement,
                   'cycle',s.seqcycle,'cache',s.seqcache),
               EXISTS (SELECT FROM pg_depend d WHERE d.classid='pg_class'::regclass
                       AND d.objid=c.oid AND d.refclassid='pg_class'::regclass
                       AND d.deptype IN ('a','i'))
        FROM pg_class c JOIN pg_sequence s ON s.seqrelid=c.oid JOIN pg_namespace n ON n.oid=c.relnamespace
        WHERE c.relname=%s AND (n.nspname IN ('public','tststats') OR n.oid=pg_my_temp_schema())
    """, (name,)).fetchone()
    seq = Identifier(ns, name)
    params["last"], params["called"] = db.execute(SQL("SELECT last_value,is_called FROM {}").format(seq)).fetchone()
    require(not owned and owner == "creator", (name, owner, owned))
    return seq, dict(namespace="pg_temp" if ns.startswith("pg_temp_") else ns,
                     params=params, persistence=persistence, owner=owner)


def execute(db, text):
    from psycopg import Error
    try:
        with db.transaction():
            db.execute(text, prepare=True)
        return "00000"
    except Error as exc:
        return exc.sqlstate


def observe(db, text, cmd, expected):
    from psycopg.sql import SQL, Literal
    with db.transaction(force_rollback=True):
        result = execute(db, text)
        require(result == expected, (text, result, expected))
        if result != "00000":
            return dict(sqlstate=result)
        name = cmd["target"]["name"]
        seq, before = counter(db, name)
        require(not before["params"]["called"], (text, before))
        first, = db.execute(SQL("SELECT nextval({}::regclass)").format(Literal(seq.as_string(db)))).fetchone()
        require(first == before["params"]["last"], (text, before, first))
        _, used = counter(db, name)
        repeat = execute(db, text)
        require(repeat == ("00000" if cmd["conditional"] else "42P07") and counter(db, name)[1] == used,
                ("occupied sequence", text, repeat))
        return dict(sqlstate=result, first=first, repeat=repeat, **before)


def compare(db, args, i, text, item, control):
    row = item["static"]
    cmd = item["ast"]["sequenceDDL"]["command"]
    expected = CONTROL_CODES[i] if control else OPEN.get(i, "42704" if i == 4942 else "00000")
    native = observe(db, text, cmd, expected)
    require(native == observe(db, item["canonical"], cmd, expected), ("native round trip", text))
    eligible = i in {0, 1, 2, 3, 6} if control else i not in OPEN and i != 4942
    if not args.baseline and eligible:
        action = check_plan(row, cmd)
        ns = "pg_temp" if action["persistence"] == "t" else cmd["target"]["schema"] or "public"
        require(native["namespace"] == ns and native["params"] == action["params"] and
                native["persistence"] == action["persistence"], ("physical mismatch", text, native, action))
    elif not args.baseline and not control and i == 4942:
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "sequence.integer_type"
                and row["refutation"] == "sequence-options", text)
    elif not args.baseline and not control and i in OPEN:
        from check_system_protection_cli import confirm
        confirm(row, expected)
    elif not args.baseline and control and i in (4, 10):
        plan = row["staticContract"]
        require(row["status"] == "invalid" and row["externalConditions"] and
                row["diagnostic"]["code"] == "postgresql." + native["sqlstate"] and
                row["standaloneDDL"] == dict(rule="sequence", sqlstate=expected) and
                row["priorDiagnostic"]["code"] == "sequence.catalog" and
                plan["kind"] == "sequence-prerequisites" and plan["status"] == "unsupported" and
                plan["guarded"] and plan["skipWhen"] == "occupied" and plan["target"] == ["tick"],
                ("unoccupied sequence target", text, row))
    elif not args.baseline and control and i in (5, 12, 13):
        from check_initial_control_sequences_cli import restore
        prior = restore(row, expected, "create" if i == 5 else "persistence")
        require(prior["staticContract"]["target"][-1] == cmd["target"]["name"], (text, prior))
        if i == 5:
            # This gate uses an ordinary creator. The counter is independent
            # of the role, while its reported stock owner is sqlean_test.
            seq = row["outputSequence"]
            require(seq["owner"] == "sqlean_test" and seq["id"]["schema"] == native["namespace"] and
                    seq["persistence"] == native["persistence"] and seq["params"] == native["params"],
                    (text, seq, native))
    elif control and i in {7, 8, 9, 11, 14, 15}:
        require(row["status"] == "invalid", (text, row))
    else:
        require(row["status"] == "unsupported" and row["diagnostic"]["code"] == "sequence.catalog",
                ("expected unresolved catalog", text, row))
    return dict(index=i, sql=text, canonical=item["canonical"], native=native, status=row["status"],
                diagnostic=row.get("diagnostic", {}).get("code"), action=row.get("staticContract", {}).get("action"))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    before = sha256(args.binary.read_bytes()).hexdigest()
    texts = sources()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        rows = pairs(args, path, texts, PAIRS, TREES)
        controls = pairs(args, path, CONTROLS, CONTROL_PAIRS, CONTROL_TREES)
        for schema in ({"tables": [], "extra": True}, {"tables": [], "rawModeVariables": ["v"]},
                       {"tables": [{"name": "t", "columns": [{"name": "a", "type": "int"}]}]}):
            item, = typed(args.binary, path, [CONTROLS[0]], schema)
            require(item["static"]["status"] == "unsupported", ("partial context", schema, item["static"]))
        db.execute("CREATE ROLE creator NOLOGIN")
        db.execute("GRANT USAGE, CREATE ON SCHEMA public TO creator")
        db.execute("SET ROLE creator")
        require(db.info.server_version == 160015 and db.execute("SHOW is_superuser").fetchone() == ("off",),
                "expected PostgreSQL 16.15, ordinary owner")
        qualified = texts[IDS.index(4965)]
        require(execute(db, qualified) == "3F000", "missing schema")
        db.execute("RESET ROLE")
        db.execute("CREATE SCHEMA tststats")
        db.execute("CREATE TABLE tststats.s(x int)")
        db.execute("GRANT USAGE ON SCHEMA tststats TO creator")
        db.execute("SET ROLE creator")
        require(execute(db, qualified) == execute(db, "CREATE SEQUENCE IF NOT EXISTS tststats.s") == "42501",
                "CREATE permission before collision")
        db.execute("RESET ROLE")
        db.execute("DROP TABLE tststats.s")
        db.execute("GRANT CREATE ON SCHEMA tststats TO creator")
        db.execute("SET ROLE creator")
        records = [compare(db, args, i, q, r, False) for i, q, r in zip(IDS, texts, rows, strict=True)]
        more = [compare(db, args, i, q, r, True) for i, (q, r) in enumerate(zip(CONTROLS, controls, strict=True))]
        db.execute("CREATE TABLE tick(x int)")
        occupied = {"tables": [dict(name="tick", schema="public", columns=[dict(name="x", type="int")])]}
        for i in (4, 10):
            if not args.baseline:
                # The stock failure requires a free name. Keep the original
                # obligation when another relation can short-circuit the options.
                item, = typed(args.binary, path, [CONTROLS[i]], occupied)
                before_lookup = item["static"]
                compact = controls[i]["static"]
                require(before_lookup["status"] == "unsupported" and
                        before_lookup["diagnostic"] == compact["priorDiagnostic"] and
                        before_lookup["staticContract"] == compact["staticContract"] and
                        "standaloneDDL" not in before_lookup, (CONTROLS[i], before_lookup))
            for text in (CONTROLS[i], controls[i]["canonical"]):
                require(execute(db, text) == "00000", ("guard checks collision before options", text))
        db.execute("CREATE TYPE nosuchtype AS ENUM ('x')")
        require(execute(db, texts[IDS.index(4942)]) == "22023", "existing non-integer type")
    counts = dict(Counter(r["status"] for r in records))
    require(counts == ({"unsupported": 59} if args.baseline else {"valid": 56, "invalid": 3}),
            counts)
    require(before == sha256(args.binary.read_bytes()).hexdigest(), "parser changed")
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(parserSha256=before, postgres=160015, baseline=args.baseline,
            counts=counts, records=records, controls=more), indent=2, sort_keys=True) + "\n")
    print("Sequence creation", counts, "16 controls and occupied, missing, denied and wrong-type cases")


if __name__ == "__main__":
    main()
