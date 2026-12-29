#!/usr/bin/env python3
"""Check guarded heap declarations, text search targets and collation sources on PostgreSQL 16.15."""
from collections import Counter

from check_definition_prerequisites_cli import code, paired
from check_domain_production_pairs_cli import digest, typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY
from transition_replay import execute, replay, verdict

TABLES = {314, *range(1269, 1276), 1277, 1278, 1280, 1281, 1282, 1286, 1317,
          *range(1341, 1348), 1350, 1352, 1353, *range(1355, 1362)}
COLLATIONS = {2683, 2685}
SEARCH = {45, *range(262, 266), *range(4793, 4808), 4809, *range(18225, 18229)}
GENERATED = sorted(TABLES | COLLATIONS | SEARCH)
CONFIG_SCHEMA = {4794, 4797, 4800, 4803, 4807, 4809}
PINS = (
    "084d741c96f534c72f154330592fa1f60d8ebec2a7eafa5eb13039940eadb175",
    "2768af4dbb682845e78336b20a7ec0482c1724128ba709c21616541fc924363b",
    "1280a963b909ba7373529ee3bf69f88409e6455983888fd568ae9e4629828f9d",
    "33418ca4e75d9b33aaeddf56d2199d837d614ca8fae43e3a43acd59ab1e21f07",
)


def previous(row):
    entry = row["definitionLookup"]
    return dict(assurance=row["assurance"], diagnostic=entry["priorDiagnostic"], evidence="none",
                profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def observe(db, ast, query):
    kind = next(iter(ast))
    if kind == "textSearch":
        kind = next(iter(ast[kind]["cmd"]))
    else:
        kind = {"createTable": "table", "createCollation": "collation"}[kind]
    with db.transaction(force_rollback=True):
        state = execute(db, query)
        registered = None
        if state == "00000":
            require(kind == "table", (query, kind))
            name = ast["createTable"]["create"]["name"]
            records = db.execute("""
                SELECT CASE WHEN n.oid=pg_my_temp_schema() THEN 'pg_temp' ELSE n.nspname END,
                       c.relname, c.relpersistence, c.relnatts, c.relkind, c.relispartition,
                       a.amname, c.relowner=current_user::regrole
                  FROM pg_class c JOIN pg_namespace n ON c.relnamespace=n.oid
                  JOIN pg_am a ON c.relam=a.oid
                 WHERE c.relname=%s AND (n.oid=pg_my_temp_schema() OR n.nspname='public')
            """, (name,)).fetchall()
            (schema, stored, persistence, *facts), = records
            require(facts == [0, "r", False, "heap", True], records)
            registered = dict(schema=schema, name=stored, persistence=persistence, columns=[], onCommit=None)
    if registered and ast["createTable"]["create"]["options"]["onCommit"] == "drop":
        # Commit in a separate backend so allocation of its temporary
        # schema cannot change subsequent missing-schema tests.
        import psycopg
        require(persistence == "t" and schema == "pg_temp", registered)
        tables = "SELECT relname FROM pg_class WHERE relnamespace=pg_my_temp_schema() AND relname=%s"
        with psycopg.connect(db.info.dsn, autocommit=True) as backend:
            with backend.transaction():
                backend.execute(query)
                require(backend.execute(tables, (name,)).fetchall() == [(name,)], query)
            require(backend.execute(tables, (name,)).fetchall() == [], query)
        registered["onCommit"] = "drop"
    return dict(kind=kind, state=state, registered=registered)


def inspect(row, native):
    entry = row["definitionLookup"]
    require(entry["kind"] == native["kind"] and (entry["sqlstate"] or "00000") == native["state"]
            and entry["registered"] == native["registered"] and row["externalConditions"], (row, native))
    if entry["registered"]:
        require(row["status"] == "valid" and row["evidence"] == "declarative-derivation" and
                not row["catalogUnchanged"] and row["outputColumns"] == row["outputCollations"] == [], row)
    else:
        require(row["status"] == "invalid" and code(row) == "postgresql." + native["state"]
                and row["evidence"] == "none" and "catalogUnchanged" not in row, row)


def refusal(row, kind, state):
    inspect(row, dict(kind=kind, state=state, registered=None))
    return previous(row)


def reviewed(index, row):
    """Replay the earlier conditional check only after checking its new terminal judgment."""
    kind = ("table" if index in TABLES else "collation" if index in COLLATIONS else
            "dictionary" if index in {45, 4793} else "configuration")
    require(index in GENERATED, index)
    registration = None
    if index in {1282, *range(1269, 1276)}:
        persistence = "p" if index == 1282 else "u" if index == 1275 else "t"
        state = "00000"
        registration = dict(schema="pg_temp" if persistence == "t" else "public",
                            name="witness_1", persistence=persistence, columns=[], onCommit=None)
    elif index in COLLATIONS or index == 4793:
        state = "3F000"
    elif index in SEARCH or index in {1280, 1286, 1317}:
        state = "42704"
    elif index == 1281:
        state = "22023"
    elif index in {1358, 1359, 1360}:
        state = "42P16"
    else:
        state = "42P01"
    inspect(row, dict(kind=kind, state=state, registered=registration))
    return previous(row)


def variants():
    for modifier in ("", "TEMP ", "UNLOGGED "):
        for shape in ("()", "(LIKE no_src)", "() INHERITS (no_parent)", "OF no_type",
                      "PARTITION OF no_root DEFAULT", "PARTITION OF pg_class DEFAULT",
                      "PARTITION OF absent.src DEFAULT", "(LIKE pg_class)", "() INHERITS (pg_class)",
                      "OF pg_class"):
            for placement in ("", " ON COMMIT DROP", " TABLESPACE no_space", " USING no_am", " WITH (no_opt)"):
                yield f"CREATE {modifier}TABLE IF NOT EXISTS any_table {shape}{placement}"
    for schema in ("pg_temp", "missing", "pg_catalog", "public", "information_schema"):
        for name in ("none", "english", "simple"):
            yield f"ALTER TEXT SEARCH CONFIGURATION {schema}.{name} ADD MAPPING FOR word WITH none"
            yield f"ALTER TEXT SEARCH DICTIONARY {schema}.{name} (Accept=false)"
            yield f"CREATE COLLATION IF NOT EXISTS original FROM {schema}.{name}"


def ordering(db, binary, path):
    # Require every decision reached by this rule to match the server.
    texts = list(variants())
    docs = typed(binary, path, texts, EMPTY)
    forms = [doc["canonical"] for doc in docs]
    require(len(texts) == 195 and digest(list(zip(texts, forms, strict=True))) ==
            "6a17f39ecfeb58a27d1e848d5d2df655372615c38aba5b48692ff9127c9027f4", "changed declaration controls")
    outcomes = Counter()
    for q, form, doc in zip(texts, forms, docs, strict=True):
        if "definitionLookup" in doc["static"]:
            native = observe(db, doc["ast"], q)
            require(native == observe(db, doc["ast"], form), (q, native))
            inspect(doc["static"], native)
            outcomes[native["state"]] += 1
    require(outcomes == {"00000": 3, "42P01": 41, "42704": 24, "42P16": 13,
                         "3F000": 12, "22023": 3}, outcomes)


def controls(args, db, path):
    from check_postgresql_production_pairs_cli import probes
    cases = probes() + probes(True)
    texts = [cases[i]["sql"] for i in GENERATED]
    # Check the initial catalog independently. PostgreSQL lookup for a missing
    # qualified configuration differs from that of a qualified dictionary.
    _, fresh = paired(args.binary, path, None, texts)
    docs = typed(args.binary, path, texts, EMPTY)
    for i, q, row, doc in zip(GENERATED, texts, fresh, docs, strict=True):
        state = observe(db, doc["ast"], q)["state"]
        if args.baseline and i in CONFIG_SCHEMA:
            require(state == "42704", (i, state))
            state = "3F000"
        require((row["status"], code(row)) == verdict(state), (i, row, state))
        if not args.baseline:
            reviewed(i, doc["static"])
    if args.baseline:
        return
    ordering(db, args.binary, path)
    controls = [
        ("CREATE TEMP TABLE IF NOT EXISTS audit_temp ()", "00000"),
        ("CREATE UNLOGGED TABLE IF NOT EXISTS audit_u ()", "00000"),
        ("CREATE TABLE IF NOT EXISTS blank () WITHOUT OIDS", "00000"),
        ("CREATE TABLE IF NOT EXISTS child PARTITION OF no_parent DEFAULT ON COMMIT DROP", "42P16"),
        ("CREATE TABLE IF NOT EXISTS child PARTITION OF no_parent DEFAULT USING no_method", "42P01"),
        ("CREATE TABLE IF NOT EXISTS child PARTITION OF no_parent DEFAULT TABLESPACE no_space", "42P01"),
        ("CREATE TABLE IF NOT EXISTS child (LIKE no_source)", "42P01"),
        ("CREATE TABLE IF NOT EXISTS child (LIKE xyz.src) ON COMMIT DROP", "3F000"),
        ("CREATE TABLE IF NOT EXISTS child (LIKE public.src) ON COMMIT DELETE ROWS", "42P01"),
        ("CREATE TABLE IF NOT EXISTS child (LIKE no_source INCLUDING ALL) ON COMMIT PRESERVE ROWS", "42P01"),
        ("CREATE TABLE IF NOT EXISTS child () INHERITS (no_source) ON COMMIT DELETE ROWS", "42P16"),
        ("CREATE TABLE IF NOT EXISTS child OF no_shape WITH (unknownopt)", "42704"),
        ("CREATE COLLATION IF NOT EXISTS echo FROM nowhere.original", "3F000"),
        ("ALTER TEXT SEARCH DICTIONARY absent_schema.absent_dict (stopwords)", "3F000"),
        ("ALTER TEXT SEARCH CONFIGURATION absent_schema.english DROP MAPPING IF EXISTS FOR word", "42704"),
        ("ALTER TEXT SEARCH CONFIGURATION pg_temp.english DROP MAPPING IF EXISTS FOR word", "42704"),
    ]
    sample = [q for q, _ in controls]
    _, stock = paired(args.binary, path, None, sample)
    for (q, state), doc, initial in zip(controls, typed(args.binary, path, sample, EMPTY), stock, strict=True):
        require((initial["status"], code(initial)) == verdict(state), (q, initial))
        for query in (q, doc["canonical"]):
            native = observe(db, doc["ast"], query)
            require(native["state"] == state, (q, native))
            inspect(doc["static"], native)
    for extra in [dict(tables=[dict(name="occupied", columns=[])]), dict(EMPTY, rawModeVariables=["v"])]:
        for doc in typed(args.binary, path, sample, extra):
            require("definitionLookup" not in doc["static"], doc)
    q = "ALTER TEXT SEARCH CONFIGURATION pg_catalog.english ADD MAPPING FOR bad_token WITH simple"
    row, = paired(args.binary, path, EMPTY, [q])[1]
    require("definitionLookup" not in row and execute(db, q) == "22023", row)
    # A target view invalidates the vacancy premise. The guard can then skip a missing parent.
    with db.transaction(force_rollback=True):
        db.execute("CREATE VIEW child AS SELECT 1 AS marker")
        require(execute(db, "CREATE TABLE IF NOT EXISTS child PARTITION OF no_parent DEFAULT") == "00000",
                "view did not suppress the missing-parent check")


if __name__ == "__main__":
    replay(__doc__, [], GENERATED, PINS, previous, {}, observe, inspect, controls)
