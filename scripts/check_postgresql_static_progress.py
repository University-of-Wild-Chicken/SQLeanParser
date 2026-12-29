#!/usr/bin/env python3
"""Check each newly decided source input and rendering on a clean PG 16 cluster.

SELECT and ordinary EXPLAIN use Parse and Describe without Bind/Execute.
Reviewed EXPLAIN materializations run in a rollback-only transaction. For VIEW
and PREPARE, parse analysis of the utility alone does not check the enclosed
query. Run the utility in a rolled-back transaction. For DO, re-use the
compiler-only observations and test first use separately for six reviewed
blocks. Compare registration-only decisions with the two native definition
replays. Selected calls run independently in a fresh superuser session.
Only reviewed source/rendering pairs run through the utility executor.
Use forced rollback for catalog edits and autocommit for standalone session
commands and transaction-prohibited operations on absent objects.
"""
import argparse
from sql_family_context import invocation, unbound
from collections import Counter, defaultdict
from contextlib import nullcontext
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, ROOT
from check_create_population_cli import NAMESPACE_SQL, PHYSICAL, RELATIONS, compare, normalized
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
import check_vendored_guc_contracts as guc
import check_initial_roles_cli as roles
import check_initial_replication_cli as replication
import initial_local_inputs as standalone
import check_initial_foreign_cli as foreign
import check_initial_definitions_cli as definitions
import check_initial_access_cli as access
import check_initial_objects_cli as objects
import check_initial_transfer_cli as transfer
import check_initial_administration_cli as administration
import check_initial_relation_audit_cli as bindings
import check_initial_session_cli as sessions
import check_initial_sql_bodies_cli as sql_bodies
import check_initial_language_creation_cli as language_creation
import check_initial_pl_bodies_cli as pl_bodies
import check_initial_pl_inline_cli as pl_inline
import check_initial_pl_stock_relations_cli as pl_stock


BASELINE = ROOT / "fixtures/statement_families/postgresql-2026-12-11-routines-baseline.json"
REFERENCE = "0ab08f5dd8f78517682bbff23e664936b5b784704f3c73e40ab7c906e5125073"
SOURCE_KEYS = "ff43a5e83590127e31107be47dd1d30814398d2274112ca00af2ef27579acf7a"
BINDING_DECISIONS = "61003c89c124dcaae8bce1b8510fc0bfc9064bed83c9a4180a2393b522f0ca5a"
# 14 statistics queries, 4 JSON aggregates and 21 additional aggregate
# queries now use the aggregate checker.
# The last_value query reaches the initial catalog and reports 42P01
# explicitly. Pin all 40 keys with their old and new judgments.
RELATION_ROUTES = "06e7d2d1c4d934c3e4acc9d0c9852c66d6cbccd482b58f6df4024051d50e519d"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def previous_bindings():
    path = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-15-functions/initial-relation-audit.json"
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == "9299e247fc54ccb6405bdf8b7e5fbcad842eee39eaea7697f384b52a248f6922",
            "changed initial relation audit")
    return {r["sqlSha256"]: r["contract"] for r in json.loads(raw)["rows"]}


def reviewed_bindings(rows):
    """Only the archived generic relation rejections may be reclassified.

    Pin the entire cohort, including unchanged answers and withdrawals. The
    separate relation audit checks both spellings against the live server.
    """
    selected = bindings.registry(rows)
    decisions = previous_bindings()
    require(selected.keys() == decisions.keys() and bindings.snapshot(decisions) == BINDING_DECISIONS,
            "changed binding cohort")
    rerouted = {}
    for key, (row, _, native) in selected.items():
        contract = row["emptyCatalogContract"]
        bindings.check_decision(contract, native, key)
        old = decisions[key]
        if old != contract and old.get("code") == "relation_binding" and old["status"] == "invalid":
            require(contract["status"] == "invalid" and contract.get("code") in ("relation_binding", "postgresql.42P01")
                    and bindings.state(native) == "42P01", ("changed missing relation error", key))
            rerouted[key] = [old, contract]
            continue
        # Previously withdrawn judgments can be resolved, and then require
        # their own paired Describe receipts in the cumulative progress report.
        require(contract == decisions[key] or
                (decisions[key]["status"] == "unsupported" and contract["status"] != "unsupported"),
                ("changed binding corrections", key))

    require(bindings.snapshot(rerouted) == RELATION_ROUTES, "changed missing relation routes")
    return decisions


def population(rows, baseline):
    """Keep prior decisions except for independently audited stock relation corrections."""
    records = sorted(((sha(r["sql"]), r) for r in rows if r["native"] == "accepted"), key=lambda p: p[0])
    keys = [k for k, _ in records]
    require(len(set(keys)) == len(keys), "duplicated whole-source input")
    require(sha("".join(keys)) == baseline["sortedInputHashesSha256"], "whole-source comparison population changed")
    reviewed = reviewed_bindings(rows) if baseline["sortedInputHashesSha256"] == SOURCE_KEYS else {}
    corrections = {}
    if reviewed:
        _, inventory = bindings.earlier_selects(rows)
        corrections = {k: entry["prior"]["status"] for k, entry in inventory["review"].items()}
        # Three prior DO relation errors have separate Parse/Describe
        # controls on their embedded queries, never execution receipts.
        corrections.update(pl_stock.grammar_corrections(records))
    changes, additions = Counter(), {}
    for (key, row), symbol in zip(records, "".join(baseline["statuses"]), strict=True):
        status = row["emptyCatalogContract"]["status"]
        previous = baseline["legend"][symbol]
        require(status in ("valid", "invalid", "unsupported"), f"inconclusive static decision for {key}")
        require(previous == "unsupported" or previous == status or (previous == "invalid" and key in reviewed)
                or corrections.get(key) == previous,
                f"{key} changed from {previous} to {status}")
        changes[previous + "/" + status] += 1
        if status != "unsupported" and (previous == "unsupported" or
                                        reviewed.get(key, {}).get("status") == "unsupported"):
            additions[key] = row
    return changes, additions


def progress(rows):
    raw = BASELINE.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == REFERENCE, "December 11 routine checkpoint changed")
    baseline = json.loads(raw)
    changes, additions = population(rows, baseline)
    return {"registrySha256": REFERENCE, "parserSha256": baseline["parserSha256"],
            "sourceReportSha256": baseline["sourceReportSha256"], "transitions": changes}, additions


def state(contract):
    if contract["status"] == "valid":
        return "00000"
    require(contract["status"] == "invalid", contract)
    code = contract["code"]
    if code == "relation_binding":
        return "42P01"
    require(re.fullmatch(r"postgresql\.[0-9A-Z]{5}", code), f"unmapped static diagnostic {code}")
    return code.split(".")[1]


def typed(binary, text, row):
    proc = subprocess.run([binary, "--postgres-typed"], input=text, text=True, capture_output=True, timeout=60)
    require(proc.returncode == 0 and not proc.stderr, (text, proc.stderr))
    doc = json.loads(proc.stdout)
    item, = doc["statements"]
    require(doc["status"] == "typed" and item["canonical"] == row["canonical"], (text, item["canonical"]))
    answer, expected = item["static"], row["emptyCatalogContract"]
    require(answer["profile"] == expected["profile"] and answer["status"] == expected["status"] and
            answer.get("diagnostic", {}).get("code") == expected.get("code"), (text, expected, answer))
    if answer["status"] == "valid":
        require(answer["evidence"] == "declarative-derivation", (text, answer))
    return answer


def describe(conn, cache, text, result, expected):
    observation = observe(conn, text, cache)
    if expected != "00000":
        require(observation == {"status": "prepare_error", "sqlstate": expected}, (text, expected, observation))
        return []
    require(observation["status"] == "described" and observation["parameters"] == [], (text, observation))
    cols = result["outputColumns"]
    server = observation["columns"]
    require(len(cols) == len(server) and all(
        c["name"] == name and same_type(c["type"], ty) for c, (name, ty) in zip(cols, server)
    ), (text, cols, server))
    return server


# PostgreSQL permits SELECT WHERE ... with no target list. These are the
# pairs with a zero-field Describe response in the frozen SELECT audit.
# Pin both spellings so dropping a descriptor cannot turn another successful
# query into an apparent zero-column match.
EMPTY_SELECT_DESCRIPTORS = {
    "e7b6aeeba4e1747c7deb11abc63ebf01a6287777523e9f9acb45a219cf463f6f":
        "043b1dd0b1304a504f33aa0cf55ae3a2dc500200ae294bd0196cc4229d360103",
    "4c777cb7055ee097b10e2535035b9a2b6b888224409bab12567afadc808d9ff9":
        "4aae34c630d61fd4484d914818aad86297390c3d1c7f8d40d919a1e5d49b70e0",
    "bf1887149dfa0e20197c740370cc3025c6b396dacee3bedf4b50e41fff921c57":
        "0925b4bdf7af67a034a5fab7e11a0288dcffa0ca64b9c0dbd215a979656fea83",
}


# Tag and both SQL hashes are covered. The earlier source registry covers
# raw input text only, so it cannot authorize execution of a new rendering.
UTILITY_PREFIX = {
    "CreateStmt": r"CREATE\s+(?:(?:TEMP(?:ORARY)?|UNLOGGED)\s+)?TABLE\b",
    "CreateForeignTableStmt": r"CREATE\s+FOREIGN\s+TABLE\b",
    "AlterTableStmt": r"ALTER\s+(?:TABLE|FOREIGN\s+TABLE|VIEW|MATERIALIZED\s+VIEW|INDEX|SEQUENCE|TYPE)\b",
    "AlterSeqStmt": r"ALTER\s+SEQUENCE\b",
    "IndexStmt": r"CREATE\s+(?:UNIQUE\s+)?INDEX\b",
    "CreateTrigStmt": r"CREATE\s+(?:OR\s+REPLACE\s+)?(?:CONSTRAINT\s+)?TRIGGER\b",
    "RuleStmt": r"CREATE\s+(?:OR\s+REPLACE\s+)?RULE\b",
    "DropStmt": (r"DROP\s+(?:TABLE|FOREIGN\s+TABLE|VIEW|MATERIALIZED\s+VIEW|INDEX|SEQUENCE|TRIGGER|RULE|"
                 r"POLICY|TYPE|SCHEMA|DOMAIN|EXTENSION|PUBLICATION|SERVER|FOREIGN\s+DATA\s+WRAPPER|"
                 r"EVENT\s+TRIGGER|STATISTICS|FUNCTION|PROCEDURE|ROUTINE)\b"),
    "RenameStmt": r"ALTER\s+(?:TABLE|FOREIGN\s+TABLE|VIEW|MATERIALIZED\s+VIEW|INDEX|SEQUENCE|TRIGGER|RULE|POLICY)\b",
    "AlterObjectSchemaStmt": r"ALTER\s+(?:TABLE|FOREIGN\s+TABLE|VIEW|MATERIALIZED\s+VIEW|SEQUENCE|TYPE)\b",
    "CommentStmt": r"COMMENT\s+ON\b",
    "CreatePolicyStmt": r"CREATE\s+POLICY\b",
    "AlterPolicyStmt": r"ALTER\s+POLICY\b",
    "CreateStatsStmt": r"CREATE\s+STATISTICS\b",
    "AlterStatsStmt": r"ALTER\s+STATISTICS\b",
    "ClusterStmt": r'CLUSTER\s+(?!pg_|"pg_|;|\(|information_schema\b)',
    "RefreshMatViewStmt": r"REFRESH\s+MATERIALIZED\s+VIEW\b",
    "LockStmt": r"LOCK\s+",
    "GrantStmt": r"(?:GRANT|REVOKE)\s+",
    "SecLabelStmt": r"SECURITY\s+LABEL\b",
    "CopyStmt": r'COPY\s+[\w."]+\s*(?:\([\w.,"\s]+\))?\s*(?:FROM\s+STDIN|TO\s+STDOUT)\b',
}
UTILITY_DIGEST = "6baa064f4bf7561f012d0cbd6d56fba19af98b66b495238139cc995bd2f778a1"
CONCURRENT_DIGEST = "ddc3ecda2127ce39e5290531db6b09f0e7dbd1c16e5e35c5d32ff1dc13183733"
SETTINGS_DIGEST = "f72c79dad70d82c7d0bbe5725b8e1fb19670f67209850a482c6f70012733da5e"
MAINTENANCE = {"ReindexStmt", "VacuumStmt"}
# Only these negative cases can run, including VACUUM and REINDEX CONCURRENTLY.
# Excludes all actual maintenance of the bootstrap tables and indexes.
MAINTENANCE_DIGEST = "c30c4141992e086fb8ff6c07f4dfeb08256377690279804a0b3bf8d3fd37ae14"
ROUTINE_LOOKUPS_DIGEST = "2838b9d8b8d34320bbb3faf0de0f759561983f31c2677adde429f82a22f4415e"
EXECUTE_INTO_DIGEST = "1cb0f9ad408dfea896a3d741d7e40bd6d061ca9161b04f7cc83bc38b7c06dffc"
EXECUTE_KINDS = {"CreateTableAsStmt", "ExplainStmt"}


def execute_into(row):
    return row["nativeNodeOrState"] in EXECUTE_KINDS and bool(re.search(r"\bAS\s+EXECUTE\b", row["sql"], re.I))


def prepared_absence(conn, text, expected):
    """A single CREATE TABLE AS EXECUTE, optionally inside EXPLAIN, never invokes a prepared plan."""
    import psycopg
    require(expected in ("26000", "3F000") and re.search(r"\bAS\s+EXECUTE\b", text, re.I), (text, expected))
    with conn.transaction(force_rollback=True):
        require(not conn.execute("SELECT EXISTS (SELECT FROM pg_prepared_statements WHERE from_sql)",
                                 prepare=False).fetchone()[0], "unexpected prepared SQL statement")
        try:
            conn.execute(text, prepare=False)
        except psycopg.Error as exc:
            require(exc.sqlstate == expected, (text, expected, exc.sqlstate))
            return {"executeIntoSqlstate": exc.sqlstate}
        raise AssertionError(("unexpected prepared materialization success", text))


def routine_lookups(rows):
    pairs = [r for r in rows if r["nativeNodeOrState"] == "CallStmt" or
             (r["nativeNodeOrState"] == "DropStmt" and
              re.match(r"DROP\s+(?:FUNCTION|PROCEDURE|ROUTINE)\b", r["sql"].strip(), re.I))]
    return statement_hash(pairs, {"CallStmt", "DropStmt"})


def maintenance_error(conn, text, expected):
    import psycopg
    require(conn.autocommit and expected in ("42P01", "42704", "3F000", "0A000"), (text, expected))
    try:
        conn.execute(text, prepare=False)
    except psycopg.Error as exc:
        require(exc.sqlstate == expected, (text, expected, exc.sqlstate))
        return {"maintenanceSqlstate": exc.sqlstate}
    raise AssertionError(("unexpected maintenance success", text))


def concurrent(kind, text):
    # DETACH PARTITION, CREATE INDEX and DROP INDEX prohibit transaction
    # blocks in concurrent mode. REFRESH MATERIALIZED VIEW does not.
    return kind in {"AlterTableStmt", "IndexStmt", "DropStmt"} and bool(
        re.search(r"\bCONCURRENTLY\b", text, re.I))


def statement_hash(rows, kinds):
    pairs = sorted((r["nativeNodeOrState"], sha(r["sql"]), sha(r["canonical"]))
                   for r in rows if r["native"] == "accepted" and r["nativeNodeOrState"] in kinds)
    return sha(json.dumps(pairs))


def utility_hashes(rows):
    top = sorted((sha(r["sql"]), sha(r["canonical"])) for r in rows if r["native"] == "accepted"
                 and concurrent(r["nativeNodeOrState"], r["sql"]))
    return statement_hash(rows, UTILITY_PREFIX), sha(json.dumps(top))


def check_utility(kind, sql, canonical):
    for text in (sql, canonical):
        require(re.match(UTILITY_PREFIX[kind], text.strip(), re.I), ("unexpected utility", kind, text))
        if kind == "DropStmt":
            require(not re.search(r"\bplpgsql\b", text, re.I), "unexpected installed extension")
        if kind == "CopyStmt":
            require(not re.search(r"\bPROGRAM\b", text, re.I), ("unsupported COPY endpoint", text))
    require(concurrent(kind, sql) == concurrent(kind, canonical), "changed transaction requirements")


PUBLIC_RELATIONS = RELATIONS.replace("n.nspname='ddl'", "n.nspname='public'")


def logical_namespace(namespace, temp):
    """Replace only a physical schema identity, preserving every object name."""
    if not temp:
        return namespace
    def alias(name):
        return "pg_temp" if name == temp else name
    return {"creationSchema": alias(namespace["creationSchema"]),
            **{k: [alias(name) for name in namespace[k]] for k in ("searchPath", "createSchemas", "namespaces")},
            **{k: [[alias(ns), name] for ns, name in namespace[k]] for k in ("relations", "types")}}


def column_spelling(t):
    # SQL pretty printing inserts spaces between modifiers. format_type()
    # writes char(n) as character(n). Keep lengths and scales exact.
    t = re.sub(r"(?i)^char\(", "character(", re.sub(r",\s+(?=-?[0-9])", ",", t))
    # PostgreSQL stores one array type OID, plus the declared rank in
    # pg_attribute.attndims. A declared bound is not a runtime limit.
    suffix = re.search(r"(?i)(?:\s+ARRAY(?:\[[0-9]*\])?|(?:\[[0-9]*\])+)$", t)
    if not suffix:
        return t, 0
    return t[:suffix.start()] + "[]", max(1, suffix.group().count("["))


def table_receipt(conn, text, contract):
    catalog = contract["outputCatalog"]
    table, = catalog["tables"]
    if "tableStorage" in catalog:
        namespace, temp = conn.execute(
            "SELECT ns.*, (SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()) FROM ("
            + NAMESPACE_SQL + ") ns").fetchone()
        relations, = conn.execute(PUBLIC_RELATIONS).fetchone()
        rel, = relations
        dimensions = [n for n, in conn.execute("""
            SELECT attndims FROM pg_attribute a JOIN pg_class c ON c.oid = a.attrelid
            JOIN pg_namespace n ON n.oid = c.relnamespace
            WHERE n.nspname = %s AND c.relname = %s AND attnum > 0 AND NOT attisdropped ORDER BY attnum
            """, rel["id"]).fetchall()]
        if temp:
            if rel["id"][0] == temp:
                rel["id"][0] = "pg_temp"
            for constraint in rel["constraints"]:
                ref = constraint["referencedTable"]
                if ref and ref[0] == temp:
                    ref[0] = "pg_temp"
        columns = []
        for col, rank in zip(table["columns"], dimensions, strict=True):
            spelling, declared = column_spelling(col["type"])
            require(rank == declared, ("wrong declared array dimensions", text, col, rank))
            columns.append({**col, "type": spelling})
        # Namespace membership and CREATE privileges are sets. Keep the
        # search path in its declared order for visibility comparisons.
        formal = catalog["tableNamespace"]
        catalog = {**catalog, "tables": [{**table, "columns": columns}], "tableNamespace": {
            **formal, "createSchemas": sorted(formal["createSchemas"]), "namespaces": sorted(formal["namespaces"])}}
        try:
            compare(catalog, relations, logical_namespace(namespace, temp))
        except AssertionError as e:
            raise AssertionError(("stored table differs from PostgreSQL", text, str(e)[:600])) from e
        stored, = catalog["tableStorage"]["stored"]
        return {"columns": rel["columns"], "storage": {
            "id": rel["id"], "kind": rel["kind"], "persistence": rel["persistence"], "dimensions": dimensions,
            "storedSha256": sha(json.dumps(stored, sort_keys=True))}}
    server = conn.execute("""
        SELECT a.attname, format_type(a.atttypid, a.atttypmod), NOT a.attnotnull
        FROM pg_attribute a JOIN pg_class c ON c.oid = a.attrelid
        JOIN pg_namespace n ON n.oid = c.relnamespace
        WHERE n.nspname = %s AND c.relname = %s AND c.relkind = 'r'
        AND a.attnum > 0 AND NOT a.attisdropped ORDER BY a.attnum
        """, (table["schema"] or "public", table["name"])).fetchall()
    expected = [(c["name"], normalized(c["type"]), c["nullable"]) for c in table["columns"]]
    require(server and expected == server, (text, expected, server))
    return {"columns": server}


def check_skip(text, contract):
    require(re.search(r"\bIF\s+EXISTS\b", text, re.I) and contract.get("skipped") is True
            and contract.get("catalogUnchanged") is True and contract.get("outputCatalog") == {"tables": []},
            ("expected a missing-object no-op", text, contract))


def storage_contract(binary, conn, text):
    """Independently derive storage when the ordinary DDL rule already gives the columns."""
    namespace, = conn.execute(NAMESPACE_SQL).fetchone()
    storage, = conn.execute(PHYSICAL).fetchone()
    require(not conn.execute(PUBLIC_RELATIONS).fetchone()[0], "expected empty user table inventory")
    snapshot = {"tables": [], "tableNamespace": namespace, "tableStorage": storage}
    with TemporaryDirectory() as directory:
        path = Path(directory) / "schema.json"
        path.write_text(json.dumps(snapshot))
        proc = subprocess.run([binary, "--assurance", "contract", "--schema", path], text=True,
                              input=text, capture_output=True, timeout=60)
    result = json.loads(proc.stdout)
    require(proc.returncode == 0 and not proc.stderr and result["status"] == "valid" and
            result["profile"] == "sqlean-pg16-table-storage-v0.1" and
            result["evidence"] == "declarative-derivation", (text, result.get("diagnostic")))
    return result


def utility(conn, kind, text, contract, expected, binary=EXE):
    """Run a single, pinned utility against the clean local catalog."""
    import psycopg
    if kind == "AlterStatsStmt":
        require(conn.execute("SELECT count(*) FROM pg_statistic_ext").fetchone() == (0,),
                "expected empty extended statistics inventory")
    top = concurrent(kind, text)
    skip = expected == "00000" and kind != "CreateStmt"
    if skip:
        check_skip(text, contract)
    if top:
        # Every pinned CONCURRENTLY command has an unqualified absent target.
        require(conn.autocommit and not conn.execute("""
            SELECT EXISTS (SELECT FROM pg_class WHERE relnamespace='public'::regnamespace
                           OR relnamespace=pg_my_temp_schema())""").fetchone()[0],
                "top-level probe requires a clean database")
    notices = []
    def notice(d):
        notices.append(d.message_primary)
    conn.add_notice_handler(notice)
    try:
        with nullcontext() if top else conn.transaction(force_rollback=True):
            full = None
            if (kind == "CreateStmt" and expected == "00000"
                    and contract.get("profile") == "sqlean-pg16-table-ddl-v0.1"):
                full = storage_contract(binary, conn, text)
            before = conn.execute(NAMESPACE_SQL).fetchone() if skip else None
            try:
                if kind == "CopyStmt":
                    with conn.cursor().copy(text):
                        pass
                else:
                    conn.execute(text, prepare=True)
            except psycopg.Error as e:
                require(e.sqlstate == expected, (text, expected, e.sqlstate, e.diag.message_primary))
                return {}
            require(expected == "00000", ("unexpected success", text, expected))
            if skip:
                require(notices and all(m.endswith("does not exist, skipping") for m in notices)
                        and before == conn.execute(NAMESPACE_SQL).fetchone(), (text, notices))
                return {"skipped": notices}
            primary = table_receipt(conn, text, contract)
            if full is None:
                return primary
            physical = table_receipt(conn, text, full)
            require([list(c) for c in primary["columns"]] == physical["columns"],
                    ("inconsistent DDL and storage descriptors", text))
            return {**physical, "storageProfile": full["profile"]}
    finally:
        conn.remove_notice_handler(notice)


def registrations(sql, pl=None):
    result = defaultdict(list)
    if sql:
        for row in sql["definitions"]:
            if "initialCreationContract" in row or row.get("diagnostic") == "routine_polymorphic_invocation":
                require(row.get("definitionBody") == "polymorphic-raw-body"
                        and unbound(row).get("contract") == "unsupported"
                        and row.get("contractProfile") == "sqlean-pg16-routine-body-v0.1"
                        and unbound(row).get("diagnostic") == "routine_polymorphic_invocation"
                        and set(row.get("initialCreationContract") or {}) == {"source", "canonical"},
                        ("incomplete SQL creation or deferred body", row["sqlSha256"]))
            result[row["sqlSha256"]].append(row)
    if pl:
        temporary = (pl.get("nativeDefinitionReplay", {}).get("registrationCatalog", {})
                     .get("languageRoutineState", {}).get("temporarySchema"))
        for row in pl["definitions"]:
            if row["nativeDefinition"]["stage"] == "create":
                namespaces = [(r.get("matchedProcRow") or {}).get("schema", "")
                              for r in row["creationContracts"].values()]
                if any(ns.startswith("pg_temp_") for ns in namespaces):
                    require(re.fullmatch(r"pg_temp_\d+", temporary or ""), "missing PL session namespace")
                    row = dict(row, observedTemporarySchema=temporary)
                result[row["sqlSha256"]].append(row)
    return result


def creation_only(records, key):
    return any("nativeDefinition" in r or "initialCreationContract" in r
               or r.get("contractProfile") == "sqlean-pg16-language-routines-v0.1"
               for r in records.get(key, ()))


def initial_creation(records, row, forms=None):
    """Match each occurrence and spelling to its native CREATE, independently of the body verdict."""
    key = sha(row["sql"])
    expected = state(row["emptyCatalogContract"])
    occurrences = []
    for record in records[key]:
        pl = "nativeDefinition" in record
        if pl:
            native = record["nativeDefinition"]
            require(native["stage"] == "create" and native["sourceSqlstate"] == native["canonicalSqlstate"]
                    == expected and native["canonicalSha256"] == sha(row["canonical"].removesuffix(";")),
                    ("changed PL registration", key))
        else:
            require(record["nativeCreateSqlstate"] == record["nativeCanonicalCreateSqlstate"] == expected
                    and record["canonicalSha256"] == sha(row["canonical"]), ("changed SQL registration", key))
        stage = "plpgsql-creation" if pl else "sql-creation"
        item = {"source": record["source"], "line": record["line"], "stage": stage}
        deferred = not pl and "initialCreationContract" in record
        if deferred:
            require(expected == "00000" and row["emptyCatalogContract"].get("profile")
                    == "sqlean-pg16-language-routines-v0.1", ("wrong SQL creation profile", key))
            caller = unbound(record)
            item["deferredBody"] = {"stage": "sql-body", "profile": record["contractProfile"],
                                    "status": caller["contract"], "code": caller["diagnostic"], "evidence": "none"}
            if "familyContext" in record:
                item["familyContext"] = record["familyContext"]
        for i, form in enumerate(("source", "canonical")):
            observed = record["creationContracts"][form]
            require(observed["status"] == row["emptyCatalogContract"]["status"], ("changed verdict", key))
            if deferred:
                initial = record["initialCreationContract"][form]
                require(initial == {"stage": stage, "profile": row["emptyCatalogContract"]["profile"],
                                    "status": "valid", "evidence": "declarative-derivation", "diagnostic": None},
                        ("changed SQL creation judgment", key, form))
            if expected == "00000":
                proc = observed.get("matchedProcRow")
                require(proc, ("missing stored routine", key))
                item[form + "ProcSha256"] = sha(json.dumps(proc, sort_keys=True))
                if pl and "observedTemporarySchema" in record:
                    require(proc["schema"] == record["observedTemporarySchema"], "changed PL session namespace")
                    item["temporaryNamespace"] = "backend-assigned"
                    proc = {**proc, "schema": "pg_temp"}
            else:
                require(observed["diagnostic"]["code"] == "postgresql." + expected, ("wrong error", key))
            if forms is not None:
                answer = forms[i]
                require(answer.get("stage") == stage, ("wrong stage", key))
                if expected == "00000":
                    require(answer["outputRoutine"] == proc, ("different pg_proc projection", key, form))
                    require(answer.get("temporaryNamespace") == item.get("temporaryNamespace"),
                            ("changed temporary namespace contract", key, form))
                if deferred:
                    require(all(answer.get(k) == v for k, v in initial.items()),
                            ("SQL registration differs from replay", key, form))
                    body = answer.get("bodyAssurance", {})
                    require(body.get("familyContext") == record.get("familyContext"),
                            ("SQL body partition differs from replay", key, form))
                    body = invocation(body)
                    pending = {k: body.get(k) for k in ("stage", "profile", "status", "evidence")}
                    pending["code"] = (body.get("diagnostic") or {}).get("code")
                    require(pending == item["deferredBody"], ("changed SQL invocation requirement", key, form))
                if pl:
                    earlier = (record["initialBodyContract"][form] if "initialBodyContract" in record
                               else record["emptyCatalogContract"])
                    body = answer["bodyAssurance"]
                    require(all(body.get(k) == earlier.get(k) for k in ("stage", "status", "profile", "evidence",
                                                                        "diagnostic")), ("changed PL body", key))
        occurrences.append(item)
    require(occurrences, ("missing CREATE", key))
    return occurrences


def setting_probe(pg, inventory, text, result, expected):
    names = guc.targets(text)
    before = guc.fresh_projection(inventory, names, result)
    observation = guc.compare(pg, text, names, result, before)
    require(observation["sqlstate"] == expected, (text, observation, expected))
    if expected == "00000":
        descriptor = []
        if result["commandTag"] == "SHOW":
            name, = names
            descriptor.append({"name": before[name]["name"], "type": "text", "nullable": False})
        require(result["outputColumns"] == descriptor, (text, descriptor, result["outputColumns"]))
    return {"session": observation}


# Successful bodies only raise notices. In the other four blocks a missing
# first relation stops execution before any dynamic SQL or INSERT. Require
# the target to be absent and enforce read-only execution independently.
INLINE_EXECUTION = {
    "5969a05b2a404714a13a1dca839b863ba6348da4c23aa96d2244ed1373229ba0":
        ("35ee64aab7a05aeedc4be18032411ef01990d5a9c2f91f86cb9aad073a74cc87", None, ["2", "4", "7"]),
    "6dda53ff53574712d1ff38136732c5657d0ee827d658b2fbfba4b53053257420":
        ("19e9defc2dd9e6a124241e7c447eabba16dc3db3c9548bb94d5c8c94d61c454c", None,
         ["schemax.tabley", '"SchemaX"."TableY"']),
    "9b36ae67445f0f6c167a4034259a647f2f5387c2b74a33912823cf1d4c370caf":
        ("cb4a0b90dcd200639c1717777836b0ee47fd7abf0ceb55c679c3327b131bc149", "brinopers", []),
    "dea80a881e0fc6a6e9e596b655a724bb0d796bb756ee15297644948558e27104":
        ("e7f3f448af9d3090f3696e0b4bacb5bb8c84c18202cbc013a271f8ca99e84931", "brinopers_bloom", []),
    "c74efa6e7aab92d12723c0f44d1cee5acba72425ed518d37de9665466c104e61":
        ("c4712983dd807f07936fcefb93d68e663a738a81b819579dee160512a4a85254", "brinopers_multi", []),
    "d4e77c67b8f181a324b74ccf97b049498f8a697dfc538fb5be456daed2c8176a":
        ("f9ee6d7d8eb4512857f68b7637901f84893fdfefbfd2a4bf5fcab966c1cadab8", "clean_aborted_self", []),
}


def inline_refusal(block, row, forms=None):
    """A compiler rejection prevents execution. Match the decoded DO operand
    independently for each spelling against its compiler-only observation."""
    key = sha(row["sql"])
    native_entry = block["nativeDefinition"]
    require(block["sqlSha256"] == key and row["nativeNodeOrState"] == "DoStmt" and
            row["canonical"].endswith(";") and sha(row["canonical"][:-1]) ==
            pl_inline.REVIEWED[key] == native_entry["canonicalSha256"], ("changed DO text", key))
    code = state(row["emptyCatalogContract"])
    require(native_entry["stage"] == "compileInline" and code == "42704" and
            native_entry["sourceSqlstate"] == native_entry["canonicalSqlstate"] == code,
            ("wrong DO compiler outcome", key))
    # This receipt describes only the fresh database. Validate any
    # installation separately and compare the full body on each spelling.
    result = {"stage": pl_inline.STAGE, "compileSqlstate": code, "bodyStatus": "unsupported"}
    for i, form in enumerate(("source", "canonical")):
        entry = block["initialInlineRejection"][form]
        body = block["initialBodyContract"][form]
        digest_ = native_entry[form + "BodySha256"]
        require(entry["bodySha256"] == digest_ and re.fullmatch("[0-9a-f]{64}", digest_) and
                pl_bodies.stock_caller(body, compact=True)["status"] == result["bodyStatus"] and
                entry["diagnostic"]["code"] == "postgresql." + code,
                ("wrong DO body or stage", key, form))
        if forms is not None:
            answer = forms[i]
            compiled = answer["inlineCompilation"]
            require(answer.get("stage") == compiled["stage"] == entry["stage"] == pl_inline.STAGE and
                    answer["status"] == compiled["status"] == entry["status"] == "invalid" and
                    answer["diagnostic"] == compiled["diagnostic"] == entry["diagnostic"] and
                    sha(compiled["source"]) == digest_ and
                    pl_inline.direct_body(key, answer.get("bodyAssurance", {})) ==
                    {**body, "assurance": "declarative"},
                    ("changed DO command or body assurance", key, form))
        result[form + "BodySha256"] = digest_
    return result


def inline_probe(key, canonical_hash, expected):
    digest_, relation, notices = INLINE_EXECUTION[key]
    require(digest_ == canonical_hash and expected == ("42P01" if relation else "00000"),
            "unexpected inline body or first-use state")
    return {"compileSqlstate": "00000", "executionSqlstate": expected,
            "missingRelation": relation, "notices": notices}


def execute_inline(conn, key, text, canonical_hash, expected):
    import psycopg
    probe = inline_probe(key, canonical_hash, expected)
    require(sha(text) in (key, canonical_hash), "unreviewed inline block")
    notices = []
    def notice(d):
        notices.append(d.message_primary)
    conn.add_notice_handler(notice)
    try:
        with conn.transaction(force_rollback=True):
            conn.execute("SET TRANSACTION READ ONLY")
            conn.execute("SET LOCAL statement_timeout = '3s'")
            relation = probe["missingRelation"]
            if relation:
                require(conn.execute("SELECT to_regclass(%s)", (relation,)).fetchone() == (None,),
                        ("expected absent relation", relation))
            try:
                conn.execute(text, prepare=True)
            except psycopg.Error as e:
                require(e.sqlstate == expected and e.diag.message_primary == f'relation "{relation}" does not exist',
                        (key, expected, e.sqlstate, e.diag.message_primary))
            else:
                require(expected == "00000", ("unexpected inline success", key))
        require(notices == probe["notices"], (key, notices))
        return {"inline": probe}
    finally:
        conn.remove_notice_handler(notice)


def sql_refusal(records, key, canonical_hash, expected):
    rows = records.get(key)
    require(rows and expected != "00000", ("missing SQL declaration", key))
    for entry in rows:
        require(entry["sqlSha256"] == key and entry["canonicalSha256"] == canonical_hash and
                entry["nativeCreateSqlstate"] == entry["nativeCanonicalCreateSqlstate"] == expected,
                ("mismatched SQL declaration", key, expected))
        for spelling in ("source", "canonical"):
            answer = entry["creationContracts"][spelling]
            require(answer["status"] == "invalid" and answer["diagnostic"]["code"] == "postgresql." + expected,
                    ("mismatched registration judgment", key, spelling))
    return [{"source": r["source"], "line": r["line"]} for r in rows]


# Only these reviewed SQL bodies run in the private cluster. Pin both
# spellings before CREATE, and invoke with known inputs inside the rollback.
HASH_ABC = hashlib.sha256(b"abc").hexdigest()[:32]
SQL_FUNCTIONS = {
    "35720fa87d787f98a6d030623eba723a672a3905746514eb4a930ff953811c3b":
        ("ab91fc260e00ef4df5c10b6b77f05861ae7a0d422e2a8d6ba7c2501c484063dc",
         "functest_e_2(integer)", "SELECT functest_e_2(100), functest_e_2(101)", [False, True]),
    "5d955ee58814a02cbdb0661d01f4eb60e34fe41d7f3ccc43c4af3c933e05e3f8":
        ("1e3d0bf532bcf64270e284f75e05b4b9d0f773eef8fe9b8d1a3772bb2bd8c57c",
         "functest_e_3(integer)", "SELECT functest_e_3(199), functest_e_3(200)", [True, False]),
    "39e20683da52003ff4ffd56f7f5d95ec1d5e8a0db81cfe763de913b63eb43d5a":
        ("12ed7a2653db77b616d10bd55c9a9d398ccb4bbd1c64aefa309e4d8aaf885990",
         "fipshash(bytea)", "SELECT fipshash('abc'::bytea), fipshash(NULL::bytea)", [HASH_ABC, None]),
    "0f1f07cddde25f888a6d3676b324f9559c12acbb89cd6e468df1a856a11b0b7f":
        ("4e5dc528162375a841fe825ead722c26b453496f7832491d119528bceb3077f2",
         "fipshash(text)", "SELECT fipshash('abc'::text), fipshash(NULL::text)", [HASH_ABC, None]),
}

CONFIG_FUNCTIONS = {
    "f3f73617e6f785d3cb9a57ee67968e66719c42651314ad501b0c8d779eeb835d":
        ("2a361e880dda3d10fbac2e86b34ecd14d02e55e6e4c4a959bb1dd67f4ade57b5",
         "report_guc(text)", "SELECT report_guc('work_mem')", ["1MB"]),
    "e30fd60d417df2a302ae067fde63c1ddd374c8171f4dfafe7ad0d129e293e7f6":
        ("8442f8cc71d0a5809f2d697faa93e448c4e3835bb0b0d24deb6ab753c3617769",
         "func_with_set_params()", "SELECT func_with_set_params()", [1]),
}


# rangefuncs.sql:745,750,755 all register. Only the first ROW has the
# declared arity and per-slot types when expanded on the first invocation.
RECORD_FUNCTIONS = {
    "61b766e079976cb7075a1c44b7f71cb5ebce297a469dc7873c7762804d75bebf":
        ("b3e564096c600bc8d6b01b5ae7ec1ea567c21014d606f8439b4e6568f6b01618", "00000"),
    "ca3ab476fc8d29d18f3b356223b73ade3af953425b871c5c3ae3c1629f9ab16b":
        ("c3cb84cdd6f160a11a5133deb4b083cf155add0ed9bfc3942fcab07ce85b2e5c", "42804"),
    "4693f7f39cc7ef31adc09bd2aa48ead100b43ea3f55f9e0e677bf37b847db441":
        ("5a1ee2b90921216f85818e62b110dcd3f1ae91b488d05eecd6017db334f63578", "42804"),
}


def registered(records, key, canonical_hash):
    require(records and len(records.get(key, [])) == 1, ("missing or ambiguous SQL declaration", key))
    row, = records[key]
    require(row["sqlSha256"] == key and row["canonicalSha256"] == canonical_hash and
            row["nativeCreateSqlstate"] == row["nativeCanonicalCreateSqlstate"] == "00000" and
            all(row["creationContracts"][form]["status"] == "valid" for form in ("source", "canonical")),
            ("SQL function did not register", key))
    return row["creationContracts"]


def record_probe(records, key, canonical_hash, expected):
    require(RECORD_FUNCTIONS.get(key) == (canonical_hash, expected), "unexpected record-returning SQL function")
    registered(records, key, canonical_hash)
    return {"creationSqlstate": "00000", "query": "SELECT * FROM rngfuncbar()", "invocationSqlstate": expected,
            **({"columns": [["column1", 23], ["column2", 1700]], "rows": [["1", "2.1"]]} if expected == "00000" else {})}


def invoke_record(conn, records, key, text, canonical_hash, expected):
    import psycopg
    probe = record_probe(records, key, canonical_hash, expected)
    require(sha(text) in (key, canonical_hash), "unreviewed record routine")
    with conn.transaction(force_rollback=True):
        conn.execute(text, prepare=True)
        try:
            result = conn.execute(probe["query"])
        except psycopg.Error as e:
            require(e.sqlstate == expected, (text, expected, e.sqlstate))
        else:
            require(expected == "00000" and [[c.name, c.type_code] for c in result.description] == probe["columns"] and
                    [[str(v) for v in row] for row in result.fetchall()] == probe["rows"], (text, probe))
    return probe


def function_probe(key, canonical_hash, records=None):
    probes = CONFIG_FUNCTIONS if key in CONFIG_FUNCTIONS else SQL_FUNCTIONS
    require(key in probes and probes[key][0] == canonical_hash, "unexpected SQL function text")
    _, signature, query, values = probes[key]
    probe = {"signature": signature, "query": query, "values": values, "leakproof": key in SQL_FUNCTIONS}
    if key in CONFIG_FUNCTIONS:
        contracts = registered(records, key, canonical_hash)
        config = contracts["source"]["matchedProcRow"]["configuration"]
        require(config and config == contracts["canonical"]["matchedProcRow"]["configuration"],
                ("different function settings", key))
        probe["configurationSha256"] = sha(json.dumps(config))
    return probe


def create_function(conn, key, text, canonical_hash, contract, records=None):
    expected = function_probe(key, canonical_hash, records)
    require(sha(text) in (key, canonical_hash), "unreviewed routine")
    with conn.transaction(force_rollback=True):
        conn.execute(text, prepare=True)
        leakproof, strict, volatility, parallel, lang, config = conn.execute("""
            SELECT proleakproof, proisstrict, provolatile, proparallel, lanname, proconfig
            FROM pg_catalog.pg_proc JOIN pg_catalog.pg_language ON prolang = pg_language.oid
            WHERE pg_proc.oid = %s::regprocedure""", (expected["signature"],)).fetchone()
        declared_parallel = contract.get("parallelSafety", "unsafe") if key in CONFIG_FUNCTIONS else contract["parallelSafety"]
        require(lang == "sql" and leakproof == expected["leakproof"] and strict == contract["strictOnNullInput"] and
                volatility == contract["functionVolatility"][0] and parallel == declared_parallel[0] and
                (sha(json.dumps(config)) if config else None) == expected.get("configurationSha256"),
                (text, contract, leakproof, strict, volatility, parallel, lang))
        values = list(conn.execute(expected["query"]).fetchone())
        require(values == expected["values"], (text, values, expected))
        return {**expected, "values": values, "leakproof": leakproof}


# Only the reviewed record-view definitions may reach CREATE VIEW. Both
# spellings must leave the same stored column layout under forced rollback.
RECORD_VIEWS = {
    "df175503649a21988e8cad90b8f2fec1b27deee62a155f2d50d28a0349bd67b4":
        ("fc07b0e1350a3c43fb431d038b83eef7216bb7b528d44b981baa33889ca10e3b", "tt24v", ["col_a", "col_b"]),
    "afeb459e637352c4ebc9ca1593b32d7be0746bfaf7e3ed98556d5d02055b6e5a":
        ("a147de41b1e473952589a63296a5ec01f2ec1b0a17d06adff036244db848e9bc", "composite_v", ["one"]),
}


def record_view_descriptor(key, canonical_hash, contract):
    approved, name, fields = RECORD_VIEWS[key]
    require(canonical_hash == approved and contract["status"] == "valid" and
            contract["profile"] == "sqlean-pg16-record-v0.1", "unreviewed record view")
    return {"name": name, "schema": "public", "columns": [[field, "integer", None] for field in fields]}


def register_record_view(conn, key, canonical_hash, text, contract):
    view = record_view_descriptor(key, canonical_hash, contract)
    require(sha(text) in (key, canonical_hash), "unreviewed view spelling")
    require(contract["outputViews"] == [{"name": view["name"], "schema": view["schema"]}] and
            [[c["name"], c["type"], c["collation"]] for c in contract["viewColumns"]] == view["columns"],
            ("predicted record view", contract))
    with conn.transaction(force_rollback=True):
        conn.execute(text, prepare=True)
        columns = [list(r) for r in conn.execute("""
            SELECT a.attname, format_type(a.atttypid, a.atttypmod), c.collname
              FROM pg_class v JOIN pg_attribute a ON v.oid=a.attrelid
              LEFT JOIN pg_collation c ON a.attcollation=c.oid
             WHERE v.relname=%s AND v.relnamespace='public'::regnamespace
               AND v.relkind='v' AND v.relpersistence='p' AND a.attnum>0 AND NOT a.attisdropped
             ORDER BY a.attnum
        """, (view["name"],))]
        require(columns == view["columns"], (text, columns))
    return {"recordView": view}


def check_forms(binary, row):
    return [typed(binary, text, row) for text in (row["sql"], row["canonical"])]


def replay(pg, conn, cache, blocks, records, key, row, forms, inventory=None, foreign_pairs=None,
           definition_pairs=None, access_pairs=None, object_pairs=None, transfer_pairs=None, administration_pairs=None,
           binary=EXE):
    sql, canonical, kind = row["sql"], row["canonical"], row["nativeNodeOrState"]
    expected = state(row["emptyCatalogContract"])
    columns, routines, utilities = [], [], []
    extra = {}
    if kind in UTILITY_PREFIX and not (roles.is_role(row) or sessions.is_session(row) or definitions.applies(row)
                                       or access.applies(row) or objects.applies(row) or transfer.applies(row)
                                       or administration.applies(row)):
        check_utility(kind, sql, canonical)
    if kind == "CreateFunctionStmt" and creation_only(records, key):
        extra["initialCreation"] = initial_creation(records, row, forms)
    if kind == "DoStmt" and key in pl_inline.REVIEWED:
        extra["initialInlineRejection"] = inline_refusal(blocks[key], row, forms)
    for text, contract in zip((sql, canonical), forms, strict=True):
        if administration.applies(row):
            utilities.append(administration.probe(conn, administration_pairs, text, contract, expected))
        elif objects.applies(row):
            utilities.append(objects.probe(conn, object_pairs, text, contract, expected))
        elif transfer.applies(row):
            utilities.append(transfer.probe(conn, transfer_pairs, text, contract, expected))
        elif access.applies(row):
            utilities.append(access.probe(conn, access_pairs, text, contract, expected))
        elif definitions.applies(row):
            utilities.append(definitions.probe(conn, definition_pairs, text, contract, expected))
        elif foreign.is_foreign(row):
            utilities.append(foreign.probe(conn, foreign_pairs, text, contract, expected))
        elif contract.get("profile") == standalone.PROFILE:
            if "standalone" not in extra:
                extra["standalone"] = standalone.replay(pg, row)
        elif kind == "DeleteStmt" and contract["profile"] == "sqlean-pg16-recursive-projection-v0.1" and expected == "42P01":
            columns.append(describe(conn, cache, text, contract, expected))
        elif replication.is_replication(row):
            utilities.append(replication.probe(conn, text, contract, expected))
        elif execute_into(row):
            utilities.append(prepared_absence(conn, text, expected))
        elif kind == "InsertStmt" and contract["profile"] == "sqlean-pg16-initial-lookup-inputs-v0.1":
            require(expected == "42883", "unexpected INSERT child outcome")
            columns.append(describe(conn, cache, text, contract, expected))
        elif kind in ("SelectStmt", "ExplainStmt", "CallStmt", "CreateTableAsStmt"):
            if kind == "CreateTableAsStmt":
                require(expected != "00000", "query analysis cannot certify creation")
            if kind == "CallStmt":
                require(expected in ("42809", "42883", "3F000"), "unreviewed CALL analysis result")
            columns.append(describe(conn, cache, text, contract, expected))
        elif kind == "CreateFunctionStmt":
            if "initialCreation" in extra:
                continue
            if language_creation.receipt(key, sha(canonical), expected) is not None:
                utilities.append({"languageCreation": language_creation.probe(
                    pg, text, key, sha(canonical), expected, contract)})
            elif sql_bodies.invocation_receipt(key, sha(canonical), expected) is not None:
                registered(records, key, sha(canonical))
                require(contract.get("stage") == "sql-body", "missing invocation stage")
                routines.append(sql_bodies.invoke(pg, text, key, sha(canonical), expected))
            elif key in RECORD_FUNCTIONS:
                routines.append(invoke_record(conn, records, key, text, sha(canonical), expected))
            elif expected == "00000":
                routines.append(create_function(conn, key, text, sha(canonical), contract, records))
            else:
                extra["registration"] = sql_refusal(records, key, sha(canonical), expected)
        elif kind in guc.FAMILIES.values():
            utilities.append(setting_probe(pg, inventory, text, contract, expected))
        elif roles.is_role(row):
            utilities.append(roles.probe(conn, text, contract, expected))
        elif sessions.is_session(row):
            utilities.append(sessions.probe(conn, text, contract, expected))
        elif kind in MAINTENANCE:
            utilities.append(maintenance_error(conn, text, expected))
        elif kind in UTILITY_PREFIX:
            utilities.append(utility(conn, kind, text, contract, expected, binary))
        elif kind == "ViewStmt" and key in RECORD_VIEWS:
            utilities.append(register_record_view(conn, key, sha(canonical), text, contract))
        elif kind in ("ViewStmt", "PrepareStmt"):
            # Their children are analyzed when each utility runs.
            prefix = r"CREATE\s+(?:OR\s+REPLACE\s+)?(?:TEMP(?:ORARY)?\s+)?VIEW\b" if kind == "ViewStmt" else r"PREPARE\b"
            require(re.match(prefix, text.strip(), re.I) and expected == "42P01", (text, expected))
            native(pg, "BEGIN; " + text.strip().rstrip(";") + "; ROLLBACK;", expected)
        elif kind == "DoStmt":
            if "initialInlineRejection" in extra:
                continue
            evidence = blocks[key]["nativeDefinition"]
            require(evidence["stage"] == "compileInline" and evidence["canonicalSha256"] == sha(canonical.strip().rstrip(";"))
                    and evidence["sourceSqlstate"] == evidence["canonicalSqlstate"]
                    == ("00000" if key in INLINE_EXECUTION or pl_bodies.is_inline(row) else expected), (sql, evidence))
            if key in INLINE_EXECUTION:
                utilities.append(execute_inline(conn, key, text, sha(canonical), expected))
            elif pl_bodies.is_inline(row):
                utilities.append(pl_bodies.probe(conn, text, contract, expected))
        else:
            raise AssertionError(("missing native comparator", kind, sql))
    require(not columns or columns[0] == columns[1], (sql, columns))
    require(not routines or routines[0] == routines[1], (sql, routines))
    if utilities:
        require(utilities[0] == utilities[1], (sql, utilities))
        extra.update(utilities[0])
    return {"sqlSha256": key, "canonicalSha256": sha(canonical), "node": kind, **extra,
            **({"sourceFunction": routines[0], "canonicalFunction": routines[1]} if routines else {}),
            "status": row["emptyCatalogContract"]["status"], "sourceSqlstate": expected,
            "canonicalSqlstate": expected,
            **({"columns": columns[0]} if columns and expected == "00000" else {})}


def validate(source, report, sql=None, pl=None):
    comparison, additions = progress(source["rows"])
    rows = report["rows"]
    records = registrations(sql, pl)
    inline_failures = {}
    if pl_inline.REVIEWED.keys() & additions.keys() or (pl and "initialBodyCounts" in pl):
        require(pl and pl_inline.REVIEWED.keys() <= additions.keys(), "missing initial DO decisions")
        pl_inline.check_replay(pl["definitions"])
        inline_failures = {b["sqlSha256"]: b for b in pl["definitions"] if b["sqlSha256"] in pl_inline.REVIEWED}
    require(report["comparison"] == comparison, "changed prior empty-catalog transition counts")
    require(len(rows) == len(additions) and {r["sqlSha256"] for r in rows} == set(additions),
            "native evidence must account for every new decision exactly once")
    for receipt in rows:
        row = additions[receipt["sqlSha256"]]
        contract = row["emptyCatalogContract"]
        require(receipt["node"] == row["nativeNodeOrState"] and receipt["status"] == contract["status"] and
                receipt["canonicalSha256"] == sha(row["canonical"]) and
                receipt["sourceSqlstate"] == receipt["canonicalSqlstate"] == state(contract), receipt)
        kind = receipt["node"]
        key = receipt["sqlSha256"]
        if key in inline_failures:
            require(receipt.get("initialInlineRejection") == inline_refusal(inline_failures[key], row) and
                    "inline" not in receipt and "initialInline" not in receipt,
                    "changed DO compiler rejection or unexpected execution")
        else:
            require("initialInlineRejection" not in receipt, "unexpected DO compiler rejection")
        if kind == "DoStmt" and receipt["sqlSha256"] in INLINE_EXECUTION:
            expected = inline_probe(receipt["sqlSha256"], receipt["canonicalSha256"], state(contract))
            require(receipt.get("inline") == expected, "changed inline compilation or first-use comparison")
        if kind == "DoStmt" and pl_bodies.is_inline(row):
            pl_bodies.validate(receipt, row)
        if kind == "CreateFunctionStmt":
            language = language_creation.receipt(receipt["sqlSha256"], receipt["canonicalSha256"], state(contract))
            if language is not None:
                require(receipt.get("languageCreation") == language and
                        not {"sourceFunction", "canonicalFunction", "initialCreation"}.intersection(receipt),
                        "changed language registration or unexpected invocation")
            elif creation_only(records, receipt["sqlSha256"]):
                require(receipt.get("initialCreation") == initial_creation(records, row),
                        "changed initial routine registration")
            elif (invocation := sql_bodies.invocation_receipt(
                    receipt["sqlSha256"], receipt["canonicalSha256"], state(contract))) is not None:
                registered(records, receipt["sqlSha256"], receipt["canonicalSha256"])
                require(receipt.get("sourceFunction") == receipt.get("canonicalFunction") == invocation,
                        "changed SQL utility or window invocation")
            elif receipt["sqlSha256"] in RECORD_FUNCTIONS:
                expected = record_probe(records, receipt["sqlSha256"], receipt["canonicalSha256"], state(contract))
                require(receipt.get("sourceFunction") == receipt.get("canonicalFunction") == expected,
                        "changed record-function registration or invocation")
            elif receipt["status"] == "valid":
                expected = function_probe(receipt["sqlSha256"], receipt["canonicalSha256"], records)
                require(receipt.get("sourceFunction") == receipt.get("canonicalFunction") == expected,
                        "changed SQL routine registration or invocation")
            else:
                locations = sql_refusal(records, receipt["sqlSha256"], receipt["canonicalSha256"], state(contract))
                require(receipt.get("registration") == locations, "changed SQL registration evidence")
        if kind in guc.FAMILIES.values():
            session = receipt.get("session")
            require(contract["profile"] == guc.PROFILE and session and session["sqlstate"] == state(contract)
                    and set(session["values"]) == guc.targets(row["sql"]) == guc.targets(row["canonical"])
                    and isinstance(session["warnings"], list) and isinstance(session["rows"], list),
                    "missing session comparison")
        if administration.applies(row):
            administration.validate(receipt, row)
        elif objects.applies(row):
            objects.validate(receipt, row)
        elif transfer.applies(row):
            transfer.validate(receipt, row)
        elif access.applies(row):
            access.validate(receipt, row)
        elif definitions.applies(row):
            definitions.validate(receipt, row)
        elif foreign.is_foreign(row):
            foreign.validate(receipt, row)
        elif contract.get("profile") == standalone.PROFILE:
            standalone.validate(row, receipt)
        elif replication.is_replication(row):
            replication.validate(receipt, row)
        elif execute_into(row):
            require(receipt.get("executeIntoSqlstate") == state(contract) in ("26000", "3F000"),
                    "changed prepared statement or namespace lookup")
        elif roles.is_role(row):
            roles.validate(receipt, row)
        elif sessions.is_session(row):
            sessions.validate(receipt, row)
        elif kind in MAINTENANCE:
            require(receipt.get("maintenanceSqlstate") == state(contract) != "00000",
                    "missing maintenance error")
        elif kind in UTILITY_PREFIX:
            check_utility(kind, row["sql"], row["canonical"])
            if kind != "CreateStmt" and receipt["status"] == "valid":
                notices = receipt.get("skipped")
                require(notices and all(m.endswith("does not exist, skipping") for m in notices)
                        and re.search(r"\bIF\s+EXISTS\b", row["sql"], re.I),
                        "missing PostgreSQL skip notices")
        if kind == "ViewStmt" and key in RECORD_VIEWS:
            require(receipt.get("recordView") == record_view_descriptor(key, sha(row["canonical"]), contract),
                    "missing or changed record view registration")
        if kind in ("SelectStmt", "CreateStmt") and receipt["status"] == "valid":
            if kind == "CreateStmt" and contract.get("profile") in (
                    "sqlean-pg16-table-storage-v0.1", "sqlean-pg16-table-ddl-v0.1"):
                if contract["profile"] == "sqlean-pg16-table-ddl-v0.1":
                    require(receipt.get("storageProfile") == "sqlean-pg16-table-storage-v0.1",
                            "missing supplemental storage derivation")
                require("storage" in receipt, "missing stored table comparison")
                table = receipt["storage"]
                require(table["kind"] in ("r", "p") and table["persistence"] in ("p", "u", "t")
                        and table["id"][0] == ("pg_temp" if table["persistence"] == "t" else "public")
                        and re.fullmatch(r"[0-9a-f]{64}", table["storedSha256"])
                        and isinstance(receipt.get("columns"), list)
                        and len(table["dimensions"]) == len(receipt["columns"]), "malformed table receipt")
            elif kind == "SelectStmt" and key in EMPTY_SELECT_DESCRIPTORS:
                require(receipt["canonicalSha256"] == EMPTY_SELECT_DESCRIPTORS[key] and receipt.get("columns") == [],
                        "missing or changed native zero-field descriptor")
            else:
                require(isinstance(receipt.get("columns"), list) and receipt["columns"], "missing native column descriptor")
    for gate in (access, objects, transfer, administration):
        if any(gate.applies(row) for row in additions.values()):
            gate.validate_observations(rows)
    return {**comparison, "inputs": len(rows),
            "observed": Counter(r["node"] + "/" + r["sourceSqlstate"] for r in rows)}


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--plpgsql-report", type=Path, required=True)
    parser.add_argument("--sql-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    def fingerprints():
        return {"parserSha256": digest(args.binary), "postgresSha256": digest(args.local_bin / "postgres"),
                "vendoredReportSha256": digest(args.vendored_report), "plpgsqlReportSha256": digest(args.plpgsql_report),
                "sqlReportSha256": digest(args.sql_report)}
    identities = fingerprints()
    source = json.loads(args.vendored_report.read_text())
    pl = json.loads(args.plpgsql_report.read_text())
    sql = json.loads(args.sql_report.read_text())
    require(source["sourceCommit"] == pl["postgresCommit"] == sql["postgresCommit"] == COMMIT and
            source["sha256"]["binary"] == pl["binarySha256"] == sql["binarySha256"] == identities["parserSha256"] and
            source["sha256"]["postgres"] == pl["nativeDefinitionReplay"]["postgresSha256"]
            == sql["definitionReplay"]["postgresSha256"] == identities["postgresSha256"],
            "mixed parser, server or source inputs")
    comparison, additions = progress(source["rows"])
    require(utility_hashes(source["rows"]) == (UTILITY_DIGEST, CONCURRENT_DIGEST),
            "unreviewed utility SQL, rendering or node tag")
    require(statement_hash(source["rows"], guc.FAMILIES.values()) == SETTINGS_DIGEST, "unreviewed setting SQL")
    require(roles.approved(source["rows"]), "unreviewed role SQL")
    sessions.authorize(source["rows"])
    replication.authorize(source["rows"])
    foreign_pairs = foreign.authorize(source["rows"])
    definition_pairs = definitions.authorize(source["rows"])
    access_pairs = access.authorize(source["rows"])
    object_pairs = objects.authorize(source["rows"])
    transfer_pairs = transfer.authorize(source["rows"])
    administration_pairs = administration.authorize(source["rows"])
    legacy = (r for r in additions.values() if not administration.applies(r))
    require(statement_hash(legacy, MAINTENANCE) == MAINTENANCE_DIGEST,
            "changed target, option or rendering for maintenance replay")
    require(routine_lookups(additions.values()) == ROUTINE_LOOKUPS_DIGEST,
            "changed routine calls or removal targets")
    require(statement_hash(filter(execute_into, additions.values()), EXECUTE_KINDS) == EXECUTE_INTO_DIGEST,
            "unreviewed prepared materialization command")
    blocks = {b["sqlSha256"]: b for b in pl["definitions"]}
    records = registrations(sql, pl)
    cache = {}
    with connection(args, utc=True) as pg:
        inventory = guc.fresh_inventory(pg, [r for r in additions.values()
                                             if r["nativeNodeOrState"] in guc.FAMILIES.values()])
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            require(conn.info.server_version == 160015, "wrong native server")
            roles.check_initial(conn)
            objects.check_initial(conn)
            administration.check_initial(conn)
            # Parse the pairs in parallel. The one native session remains sequential.
            rows = []
            tasks = list(additions.items())
            with ThreadPoolExecutor(max_workers=4) as pool:
                # Bound pending JSON inventories and stop promptly on a failed comparison.
                for i in range(0, len(tasks), 128):
                    batch = tasks[i:i + 128]
                    pairs = pool.map(lambda job: check_forms(args.binary, job[1]), batch)
                    rows.extend(replay(pg, conn, cache, blocks, records, key, row, forms, inventory, foreign_pairs,
                                       definition_pairs, access_pairs, object_pairs, transfer_pairs, administration_pairs,
                                       binary=args.binary)
                                for (key, row), forms in zip(batch, pairs, strict=True))
    require(fingerprints() == identities, "replay inputs changed")
    report = {"postgresCommit": COMMIT, "serverVersion": 160015, **identities, "comparison": comparison, "rows": rows}
    print(json.dumps(validate(source, report, sql, pl), sort_keys=True))
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
