#!/usr/bin/env python3
"""Match typed contract witnesses to their exact upstream PostgreSQL 16 statement families."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE as TYPED, invoke
from check_postgresql_grammar_cli import EXE as GRAMMAR, ROOT, inventory, require, strict_json, validate_report


SELECT = "sqlean-basic-select-v0.37"
MUTATION = "sqlean-pg16-mutation-v0.1"
DDL = "sqlean-pg16-table-ddl-v0.1"
UTILITY = "sqlean-pg16-utility-v0.1"
TRANSACTION = "sqlean-pg16-transaction-v0.1"

# Every claimed entry has a concrete source, an actual upstream family reduction
# and an independent derivation issued through the public typed interface.
WITNESSES = {
    "AlterTSDictionaryStmt": ("sqlean-pg16-text-search-ddl-v0.1", "ALTER TEXT SEARCH DICTIONARY d (Accept=false)"),
    "AlterTSConfigurationStmt": ("sqlean-pg16-text-search-ddl-v0.1", "ALTER TEXT SEARCH CONFIGURATION cfg ADD MAPPING FOR word WITH d"),
    "SecLabelStmt": ("sqlean-pg16-security-label-v0.1", "SECURITY LABEL ON TABLE app.archive IS 'classified'"),
    "RuleStmt": ("sqlean-pg16-rule-v0.1", "CREATE RULE no_negative AS ON INSERT TO controls WHERE new.id < 0 DO INSTEAD NOTHING"),
    "CreateTrigStmt": ("sqlean-pg16-create-trigger-v0.1", "CREATE TRIGGER tally AFTER UPDATE OF id ON controls FOR EACH ROW WHEN (new.id <> old.id) EXECUTE FUNCTION register_change()"),
    "CreateAmStmt": ("sqlean-pg16-handler-ddl-v0.1", "CREATE ACCESS METHOD custom_tree TYPE INDEX HANDLER bthandler"),
    "CreatePLangStmt": ("sqlean-pg16-handler-ddl-v0.1", "CREATE LANGUAGE custom_language HANDLER plpgsql_call_handler"),
    "CreateConversionStmt": ("sqlean-pg16-handler-ddl-v0.1", "CREATE CONVERSION app.conv FOR 'LATIN1' TO 'UTF8' FROM iso8859_1_to_utf8"),
    "CopyStmt": ("sqlean-pg16-copy-v0.1", "COPY (SELECT 1 AS id) TO STDOUT WITH (FORMAT csv, HEADER)"),
    "LockStmt": ("sqlean-pg16-transaction-control-v0.1", "LOCK TABLE ONLY controls IN ROW EXCLUSIVE MODE NOWAIT"),
    "ConstraintsSetStmt": ("sqlean-pg16-transaction-control-v0.1", "SET CONSTRAINTS public.check_later DEFERRED"),
    "DeclareCursorStmt": ("sqlean-pg16-cursor-v0.1", "DECLARE inspection SCROLL CURSOR FOR SELECT 1 AS id"),
    "FetchStmt": ("sqlean-pg16-cursor-v0.1", "FETCH NEXT FROM inspection"),
    "ClosePortalStmt": ("sqlean-pg16-cursor-v0.1", "CLOSE inspection"),
    "IndexStmt": ("sqlean-pg16-column-index-v0.1", "CREATE INDEX lookup ON records (id DESC)"),
    "RemoveFuncStmt": ("sqlean-pg16-drop-routine-v0.1", "DROP PROCEDURE public.typed_witness(integer)"),
    "DefineStmt": ("sqlean-pg16-enum-ddl-v0.1", "CREATE TYPE app.fresh AS ENUM ('yes','no')"),
    "AlterOperatorStmt": ("sqlean-pg16-operator-aggregate-ddl-v0.1", "ALTER OPERATOR app.=== (integer,integer) SET (RESTRICT = pg_catalog.eqsel)"),
    "RemoveOperStmt": ("sqlean-pg16-operator-aggregate-ddl-v0.1", "DROP OPERATOR app.=== (integer,integer)"),
    "RemoveAggrStmt": ("sqlean-pg16-operator-aggregate-ddl-v0.1", "DROP AGGREGATE app.total(integer)"),
    "CreateOpFamilyStmt": ("sqlean-pg16-operator-classes-v0.1", "CREATE OPERATOR FAMILY app.ints USING hash"),
    "CreateOpClassStmt": ("sqlean-pg16-operator-classes-v0.1", "CREATE OPERATOR CLASS hints FOR TYPE int USING hash FAMILY ints AS OPERATOR 1 =, FUNCTION 1 pg_catalog.hashint4(integer)"),
    "AlterOpFamilyStmt": ("sqlean-pg16-operator-classes-v0.1", "ALTER OPERATOR FAMILY ints USING hash ADD FUNCTION 2 pg_catalog.hashint4extended(integer,bigint)"),
    "DropOpClassStmt": ("sqlean-pg16-operator-classes-v0.1", "DROP OPERATOR CLASS hints USING hash"),
    "DropOpFamilyStmt": ("sqlean-pg16-operator-classes-v0.1", "DROP OPERATOR FAMILY ints USING hash"),
    "CreateForeignTableStmt": ("sqlean-pg16-foreign-tables-v0.1", "CREATE FOREIGN TABLE app.link (n integer) SERVER loopback"),
    "ImportForeignSchemaStmt": ("sqlean-pg16-foreign-tables-v0.1", "IMPORT FOREIGN SCHEMA remote LIMIT TO (items) FROM SERVER loopback INTO app"),
    "CreateDomainStmt": ("sqlean-pg16-type-definitions-v0.1", "CREATE DOMAIN app.positive AS integer CONSTRAINT above_zero CHECK (VALUE > 0)"),
    "AlterDomainStmt": ("sqlean-pg16-type-definitions-v0.1", "ALTER DOMAIN app.positive SET DEFAULT 5"),
    "AlterCompositeTypeStmt": ("sqlean-pg16-type-definitions-v0.1", "ALTER TYPE app.pair ADD ATTRIBUTE x varchar(4)"),
    "AlterTypeStmt": ("sqlean-pg16-type-definitions-v0.1", "ALTER TYPE app.payload SET (STORAGE = main)"),
    "CreateAsStmt": ("sqlean-pg16-materialization-v0.1", "CREATE TABLE app.ct_copy AS SELECT 1 AS i"),
    "CreateMatViewStmt": ("sqlean-pg16-materialization-v0.1", "CREATE MATERIALIZED VIEW app.ct_view AS SELECT i FROM app.ct_copy WITH NO DATA"),
    "RefreshMatViewStmt": ("sqlean-pg16-materialization-v0.1", "REFRESH MATERIALIZED VIEW app.ct_view"),
    "CreateCastStmt": ("sqlean-pg16-conversion-ddl-v0.1", "CREATE CAST (app.shade AS text) WITH INOUT AS ASSIGNMENT"),
    "DropCastStmt": ("sqlean-pg16-conversion-ddl-v0.1", "DROP CAST (app.shade AS text)"),
    "CreateTransformStmt": ("sqlean-pg16-conversion-ddl-v0.1", "CREATE TRANSFORM FOR app.hstore LANGUAGE plpython3u (FROM SQL WITH FUNCTION app.hstore_to_plpython3(internal))"),
    "DropTransformStmt": ("sqlean-pg16-conversion-ddl-v0.1", "DROP TRANSFORM FOR app.hstore LANGUAGE plpython3u"),
    "CreateExtensionStmt": ("sqlean-pg16-extension-v0.1", "CREATE EXTENSION audit VERSION '1'"),
    "AlterExtensionStmt": ("sqlean-pg16-extension-v0.1", "ALTER EXTENSION audit UPDATE"),
    "AlterExtensionContentsStmt": ("sqlean-pg16-extension-v0.1", "ALTER EXTENSION audit ADD TABLE app.events"),
    "CreateTableSpaceStmt": ("sqlean-pg16-tablespace-ddl-v0.1", "CREATE TABLESPACE fast LOCATION '/srv/sample'"),
    "AlterTblSpcStmt": ("sqlean-pg16-tablespace-ddl-v0.1", "ALTER TABLESPACE fast SET (random_page_cost=1.5)"),
    "DropTableSpaceStmt": ("sqlean-pg16-tablespace-ddl-v0.1", "DROP TABLESPACE fast"),
    "CommentStmt": ("sqlean-pg16-object-comment-v0.1", "COMMENT ON COLUMN app.t.c IS 'field'"),
    "AlterDefaultPrivilegesStmt": ("sqlean-pg16-default-privileges-v0.1", "ALTER DEFAULT PRIVILEGES GRANT USAGE ON SEQUENCES TO reader"),
    "CreateSeqStmt": ("sqlean-pg16-sequence-ddl-v0.1", "CREATE SEQUENCE fresh_counter AS SMALLINT"),
    "AlterSeqStmt": ("sqlean-pg16-sequence-ddl-v0.1", "ALTER SEQUENCE fresh_counter RESTART WITH 13"),
    "CreatedbStmt": ("sqlean-pg16-database-ddl-v0.1", "CREATE DATABASE fresh"),
    "AlterDatabaseStmt": ("sqlean-pg16-database-ddl-v0.1", "ALTER DATABASE postgres CONNECTION LIMIT 20"),
    "AlterDatabaseSetStmt": ("sqlean-pg16-database-ddl-v0.1", "ALTER DATABASE postgres SET enable_seqscan TO OFF"),
    "DropdbStmt": ("sqlean-pg16-database-ddl-v0.1", "DROP DATABASE IF EXISTS absent"),
    "AlterOwnerStmt": ("sqlean-pg16-database-ddl-v0.1", "ALTER DATABASE postgres OWNER TO root"),
    "AlterRoleSetStmt": ("sqlean-pg16-role-ddl-v0.1", "ALTER ROLE reader SET enable_seqscan TO OFF"),
    "ClusterStmt": ("sqlean-pg16-index-maintenance-v0.1", "CLUSTER app.data USING data_idx"),
    "AlterSystemStmt": ("sqlean-pg16-alter-system-v0.1", "ALTER SYSTEM SET enable_seqscan TO off"),
    "CreateStatsStmt": ("sqlean-pg16-extended-statistics-v0.1", "CREATE STATISTICS ON (id+1) FROM app.data"),
    "AlterStatsStmt": ("sqlean-pg16-extended-statistics-v0.1", "ALTER STATISTICS app.hist SET STATISTICS 42"),
    "AlterGroupStmt": ("sqlean-pg16-role-ddl-v0.1", "ALTER GROUP team ADD USER reader"),
    "CreatePolicyStmt": ("sqlean-pg16-row-policy-v0.1", "CREATE POLICY visible ON app.data FOR SELECT TO reader USING (id > 0)"),
    "AlterPolicyStmt": ("sqlean-pg16-row-policy-v0.1", "ALTER POLICY existing ON app.data USING (id < 10)"),
    "CreateEventTrigStmt": ("sqlean-pg16-event-trigger-v0.1", "CREATE EVENT TRIGGER fresh ON ddl_command_end WHEN tag IN ('CREATE TABLE') EXECUTE FUNCTION public.observe()"),
    "AlterEventTrigStmt": ("sqlean-pg16-event-trigger-v0.1", "ALTER EVENT TRIGGER log DISABLE"),
    "CreatePublicationStmt": ("sqlean-pg16-logical-replication-v0.1", "CREATE PUBLICATION fresh FOR TABLE data (id)"),
    "AlterPublicationStmt": ("sqlean-pg16-logical-replication-v0.1", "ALTER PUBLICATION pub SET (publish = 'insert')"),
    "CreateSubscriptionStmt": ("sqlean-pg16-logical-replication-v0.1", "CREATE SUBSCRIPTION fresh CONNECTION '' PUBLICATION remote WITH (connect=false,slot_name=NONE)"),
    "AlterSubscriptionStmt": ("sqlean-pg16-logical-replication-v0.1", "ALTER SUBSCRIPTION sub ADD PUBLICATION another WITH (refresh=false)"),
    "DropSubscriptionStmt": ("sqlean-pg16-logical-replication-v0.1", "DROP SUBSCRIPTION sub"),
    "CreateFdwStmt": ("sqlean-pg16-foreign-catalog-v0.1", "CREATE FOREIGN DATA WRAPPER added"),
    "AlterFdwStmt": ("sqlean-pg16-foreign-catalog-v0.1", "ALTER FOREIGN DATA WRAPPER demo NO VALIDATOR"),
    "CreateForeignServerStmt": ("sqlean-pg16-foreign-catalog-v0.1", "CREATE SERVER fresh FOREIGN DATA WRAPPER demo"),
    "AlterForeignServerStmt": ("sqlean-pg16-foreign-catalog-v0.1", "ALTER SERVER remote VERSION '2'"),
    "CreateUserMappingStmt": ("sqlean-pg16-foreign-catalog-v0.1", "CREATE USER MAPPING FOR reader SERVER remote"),
    "AlterUserMappingStmt": ("sqlean-pg16-foreign-catalog-v0.1", "ALTER USER MAPPING FOR PUBLIC SERVER remote OPTIONS (ADD opt 'yes')"),
    "DropUserMappingStmt": ("sqlean-pg16-foreign-catalog-v0.1", "DROP USER MAPPING FOR PUBLIC SERVER remote"),
    "ReindexStmt": ("sqlean-pg16-index-maintenance-v0.1", "REINDEX TABLE app.data"),
    "VacuumStmt": ("sqlean-pg16-vacuum-analyze-v0.1", "VACUUM (ONLY_DATABASE_STATS)"),
    "AnalyzeStmt": ("sqlean-pg16-vacuum-analyze-v0.1", "ANALYZE (SKIP_LOCKED, BUFFER_USAGE_LIMIT 128)"),
    "AlterCollationStmt": ("sqlean-pg16-collation-version-v0.1", "ALTER COLLATION a.english REFRESH VERSION"),
    "LoadStmt": ("sqlean-pg16-load-v0.1", "LOAD 'plpgsql'"),
    "AlterFunctionStmt": ("sqlean-pg16-routine-properties-v0.1", "ALTER FUNCTION a.f(integer) STABLE STRICT"),
    "AlterObjectSchemaStmt": ("sqlean-pg16-object-schema-dependencies-v0.1", "ALTER FUNCTION a.f(int) SET SCHEMA b"),
    "AlterObjectDependsStmt": ("sqlean-pg16-object-schema-dependencies-v0.1", "ALTER ROUTINE a.f(integer) DEPENDS ON EXTENSION plpgsql"),
    "DropOwnedStmt": ("sqlean-pg16-bulk-ownership-v0.1", "DROP OWNED BY worker CASCADE"),
    "ReassignOwnedStmt": ("sqlean-pg16-bulk-ownership-v0.1", "REASSIGN OWNED BY worker TO CURRENT_USER"),
    "GrantStmt": ("sqlean-pg16-object-privileges-v0.1", "GRANT SELECT (id) ON app.data TO reader"),
    "RevokeStmt": ("sqlean-pg16-object-privileges-v0.1", "REVOKE ALL PRIVILEGES ON ALL TABLES IN SCHEMA app FROM reader CASCADE"),
    "GrantRoleStmt": ("sqlean-pg16-role-ddl-v0.1", "GRANT team TO reader WITH ADMIN OPTION"),
    "RevokeRoleStmt": ("sqlean-pg16-role-ddl-v0.1", "REVOKE team FROM reader"),
    "CreateRoleStmt": ("sqlean-pg16-role-ddl-v0.1", "CREATE ROLE worker NOLOGIN"),
    "CreateUserStmt": ("sqlean-pg16-role-ddl-v0.1", "CREATE USER worker INHERIT"),
    "CreateGroupStmt": ("sqlean-pg16-role-ddl-v0.1", "CREATE GROUP worker"),
    "AlterRoleStmt": ("sqlean-pg16-role-ddl-v0.1", "ALTER USER worker LOGIN"),
    "DropRoleStmt": ("sqlean-pg16-role-ddl-v0.1", "DROP GROUP IF EXISTS absent"),
    "AlterEnumStmt": ("sqlean-pg16-enum-ddl-v0.1", "ALTER TYPE app.state ADD VALUE 'done'"),
    "CallStmt": ("sqlean-pg16-procedure-call-v0.1", "CALL typed_witness(1)"),
    "VariableSetStmt": ("sqlean-pg16-guc-v0.1", "SET enable_seqscan TO off"),
    "VariableResetStmt": ("sqlean-pg16-guc-v0.1", "RESET enable_indexscan"),
    "VariableShowStmt": ("sqlean-pg16-guc-v0.1", "SHOW enable_hashjoin"),
    "CreateSchemaStmt": ("sqlean-pg16-create-schema-v0.1", "CREATE SCHEMA sample AUTHORIZATION owner"),
    "ViewStmt": ("sqlean-pg16-view-v0.1", "CREATE VIEW sample_view AS SELECT id FROM users"),
    "PrepareStmt": ("sqlean-pg16-prepared-v0.1", "PREPARE witness(int) AS SELECT $1 AS result"),
    "ExecuteStmt": ("sqlean-pg16-prepared-v0.1", "EXECUTE witness(1)"),
    "DeallocateStmt": ("sqlean-pg16-prepared-v0.1", "DEALLOCATE witness"),
    "TruncateStmt": ("sqlean-pg16-truncate-v0.1", "TRUNCATE TABLE users"),
    "CreateFunctionStmt": ("sqlean-pg16-routine-body-v0.1", "CREATE FUNCTION f() RETURNS int LANGUAGE sql RETURN 1"),
    "SelectStmt": (SELECT, "SELECT DISTINCT ON (id) id FROM users ORDER BY id"),
    "InsertStmt": (MUTATION, "INSERT INTO users (id) VALUES (7)"),
    "UpdateStmt": (MUTATION, "UPDATE users SET age = 18 RETURNING id"),
    "DeleteStmt": (MUTATION, "DELETE FROM users RETURNING *"),
    "MergeStmt": (MUTATION, "MERGE INTO users u USING inventory i ON u.id = i.sku WHEN MATCHED THEN DELETE"),
    "CreateStmt": (DDL, "CREATE TABLE example (value int)"),
    "AlterTableStmt": (DDL, "ALTER TABLE users ADD COLUMN nickname text"),
    "RenameStmt": (DDL, "ALTER TABLE users RENAME COLUMN age TO years"),
    "DropStmt": (DDL, "DROP TABLE users"),
    "ListenStmt": (UTILITY, "LISTEN jobs"),
    "NotifyStmt": (UTILITY, "NOTIFY jobs, 'new'"),
    "UnlistenStmt": (UTILITY, "UNLISTEN *"),
    "CheckPointStmt": (UTILITY, "CHECKPOINT"),
    "DiscardStmt": (UTILITY, "DISCARD PLANS"),
    "TransactionStmtLegacy": (TRANSACTION, "BEGIN"),
    "TransactionStmt": (TRANSACTION, "COMMIT"),
    "ExplainStmt": ("sqlean-pg16-explain-v0.1", "EXPLAIN (FORMAT JSON) SELECT 1"),
    "DoStmt": ("sqlean-pg16-plpgsql-block-v0.1", "DO 'BEGIN PERFORM 1; ASSERT found; END'"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    domain = inventory()
    require(len(domain["families"]) == 125, "upstream family denominator changed")
    files = [TYPED, GRAMMAR, Path(__file__)]
    fingerprints = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    observed = {}
    with TemporaryDirectory() as directory:
        control = Path(directory) / "control.json"
        target = {"schema": "public", "name": "controls"}
        control.write_text(json.dumps({"tables": [{**target, "columns":[{"name":"id","type":"int"}]}],
          "transactionControl": {"database":"postgres","transaction":"active","schemas":["public"],"searchPath":["public"],
           "relations":[{"id":target, "privileges":["insert"], "held":[], "others":[]}],
           "constraints":[{"table":target,"name":"check_later","kind":"foreignKey","deferrable":True,
             "initiallyDeferred":False,"deferred":False,"pending":False}]}}))
        ts_path = Path(directory) / "textsearch.json"
        ts_path.write_text(json.dumps({"tables":[],"textSearchState":{"database":"postgres","namespaces":["public"],
          "searchPath":["public"],"stopLists":[],"synonymFiles":[],
          "dictionaries":[{"id":["public","d"],"owned":True,"template":"simple","options":[]}],
          "configurations":[{"id":["public","cfg"],"owned":True,"tokens":["word"],"mappings":[]}]}}))
        label_path = Path(directory) / "labels.json"
        label_path.write_text(json.dumps({"tables":[],"securityLabelState":{"database":"postgres","searchPath":["app"],
            "usableSchemas":["app"],"superuser":False,"providers":["dummy"],"stockDummy":True,"labels":[],
            "objects":[{"catalog":"pg_class","schema":"app","name":"archive","oid":16400,"kind":"r",
                "owned":True,"args":[],"arrayOid":None,"columns":[]}]}}))
        rule_path = Path(directory) / "rules.json"
        rule_path.write_text(json.dumps({"tables":[{**target,"columns":[{"name":"id","type":"int"}]}],
            "ruleState":{"database":"postgres","searchPath":["public"],"usableSchemas":["public"],"rules":[],
            "targets":[{**target,"kind":"r","owned":True,"systemProtected":False,"droppedAttributes":False}]}}))
        trigger_path = Path(directory) / "trigger.json"
        trigger_path.write_text(json.dumps({"tables":[{**target,"columns":[{"name":"id","type":"int"}]}],
            "triggerState":{"database":"postgres","searchPath":["public"],"usableSchemas":["public"],
            "targets":[{**target,"kind":"r","privilege":True,"systemProtected":False,"child":False,
                "hasPartitions":False,"attributes":["id"],"generated":[],"constraints":[]}],
            "closedFunctions":["register_change"],"functions":[{"schema":"public","name":"register_change",
                "oid":16424,"args":[],"result":2279,"kind":"f","setResult":False,"volatility":"v",
                "owned":True,"executable":True,"pinned":False}],"triggers":[]}}))
        handler_path = Path(directory) / "handlers.json"
        hs=[("bthandler",330,[2281],325),("plpgsql_call_handler",13560,[],2280),
            ("iso8859_1_to_utf8",4374,[23,23,2275,2281,23,16],23)]
        handler_path.write_text(json.dumps({"tables":[],"handlerState":{"actor":"root","superuser":True,
            "database":"postgres","searchPath":["app","pg_catalog"],"creationSchema":"app","createSchemas":["app"],
            "closedFunctions":[f[0] for f in hs],"functions":[{"oid":i,"schema":"pg_catalog","name":n,"args":a,
              "result":r,"kind":"f","setResult":False,"volatility":"v","owned":True,"executable":True,"pinned":i<12000}
              for n,i,a,r in hs],"languages":[],"methods":[],"conversions":[{"schema":"pg_catalog",
              "name":"iso_8859_1_to_utf8","owner":"root","source":8,"target":6,"handler":4374,"preferred":True}]}}))
        copy_path = Path(directory) / "copy.json"
        copy_path.write_text(json.dumps({"tables": [], "copyState": {"database":"postgres",
            "readFiles":False, "writeFiles":False, "runPrograms":False, "relations":[]}}))
        cursors = Path(directory) / "cursors.json"
        cursors.write_text(json.dumps({"tables": [], "cursorState":{"transaction":"active","readOnly":False,"cursors":[]}}))
        namespaces = Path(directory) / "schema.json"
        namespaces.write_text(json.dumps({"tables": [], "schemaState": {
            "roles": ["creator", "owner"], "sessionUser": "creator", "currentUser": "creator",
            "databaseCreate": True, "settableRoles": ["owner"], "namespaces": []}}))
        index_state = Path(directory) / "indexes.json"
        index_state.write_text(json.dumps({"tables": [{"name": "records", "columns": [{"name":"id", "type":"int"}]}],
                                          "indexState": {"indexes": [], "otherRelations": []}}))
        routines = Path(directory) / "routines.json"
        routines.write_text(json.dumps({"tables": [], "routineRegistry": {
            "searchPath": ["public"], "dropConditions": {"mayDropAll": True, "noDependents": True}, "definitions": [
                "CREATE PROCEDURE public.typed_witness(integer) LANGUAGE SQL BEGIN ATOMIC END"]}}))
        role_files = {}
        for exists in (True, False):
            path = Path(directory) / f"roles-{exists}.json"
            names = ["root","worker"] if exists else ["root"]
            path.write_text(json.dumps({"tables":[], "schemaState":{"roles":names, "sessionUser":"root", "currentUser":"root",
                "databaseCreate":True,"settableRoles":names,"namespaces":[]}, "roleCatalog":{"bootstrap":"root",
                "entries":[{"name":n,"flags":["SUPERUSER"] if n=="root" else ["INHERIT"],
                    "admin":True,"dropClear":n!="root","passwordFree":True} for n in names]}}))
            role_files[exists] = path
        alter_object_path = Path(directory) / "alter-objects.json"
        alter_object_path.write_text(json.dumps({"tables": [], "alterObjectState": {
            "database":"postgres","actor":"owner","superuser":False,"ownedRoles":["owner"],"schemas":["a","b"],
            "usable":["a","b"],"writable":["b"],"searchPath":["a","b"],"extensions":["plpgsql"],
            "objects":[{"oid":20000,"kind":"function","schema":"a","name":"f","owner":"owner",
                        "parent":None,"arguments":["integer"]}],"dependencies":[]}}))
        routine_property_path = Path(directory) / "routine-properties.json"
        routine_property_path.write_text(json.dumps({**json.loads(alter_object_path.read_text()),"routinePropertyState":{
            "attributes":[{"oid":20000,"returnsSet":False,"volatility":"volatile","strict":False,
                        "securityDefiner":False,"leakproof":False,"parallelSafety":"unsafe","cost":100,"rows":0,
                        "support":None,"supportDependency":None,"config":[]}],"supports":[],"current":[]}}))
        provider_path = Path(directory) / "providers.json"
        provider_path.write_text(json.dumps({"tables": [], "collationVersionState": {
            "database":"postgres","encoding":"UTF8","superuser":False,"ownedRoles":["owner"],"schemas":["a"],
            "usable":["a"],"searchPath":["a"],"collations":[{"oid":20000,"schema":"a","name":"english",
            "owner":"owner","encoding":None,"provider":"i","stored":"v1","actual":"v2","observed":True}]},
            "libraryLoadState":{"superuser":True,"libraries":[{"identity":"plpgsql.so","spellings":["plpgsql"],
            "loadable":True}],"absent":[],"loaded":[]}}))
        ownership_path = Path(directory) / "ownership.json"
        ownership_path.write_text(json.dumps({"tables":[],"ownershipState":{
            "database":"postgres","sessionUser":"root","currentUser":"root","superuser":True,
            "roles":["root","worker"],"inherited":["root"],"pinned":["root"],"clearRoles":["worker"],
            "objects":[{"id":{"kind":"schema","name":"app","schema":None},"owner":"worker","columns":[]}],"acl":[]}}))
        privilege_path = Path(directory) / "privileges.json"
        privilege_path.write_text(json.dumps({"tables":[],"privilegeState":{
            "database":"postgres","currentUser":"root","sessionUser":"root","roles":["root","reader"],
            "namespaces":["app"],"searchPath":["app"],"usableSchemas":["app"],"acl":[],
            "objects":[{"id":{"kind":"table","schema":"app","name":"data"},"columns":["id"],"owner":"root"}]}}))
        policy_path = Path(directory)/"policies.json"
        policy = json.loads(privilege_path.read_text())
        policy["tables"]=[{"schema":"app","name":"data","columns":[{"name":"id","type":"int"}]}]
        policy["policyState"]=[{"name":"existing","table":{"kind":"table","schema":"app","name":"data"},
            "permissive":True,"command":"all","roles":[None],"using":None,"check":None}]
        policy_path.write_text(json.dumps(policy))
        config_path = Path(directory) / "system-config.json"
        config_path.write_text(json.dumps({"tables":[],"systemConfigState":{"superuser":False,
            "parameters":[{"name":"enable_seqscan","fileAllowed":True,"mayAlter":True,"domain":"boolean"}],"entries":[]}}))
        stats_path = Path(directory) / "statistics.json"
        stats_entry = {"schema":"app","name":"hist","owner":"root","table":policy["policyState"][0]["table"],
                       "keys":[],"kinds":["e"],"expressions":["id+1"],"target":-1}
        stats_path.write_text(json.dumps({**policy,"statisticsState":{"creationSchema":"app",
                              "createSchemas":["app"],"entries":[stats_entry]}}))
        events = Path(directory)/"events.json"
        handler = {"name":"observe","schema":"public","eventResult":True}
        events.write_text(json.dumps({"tables":[],"eventTriggerState":{"actor":"root","superuser":True,
            "searchPath":["public"],"usableSchemas":["public"],"functions":[handler],
            "triggers":[{"name":"log","owner":"root","event":"sql_drop","filters":[],"function":handler,"mode":"origin"}]}}))
        replication = Path(directory) / "replication.json"
        replication.write_text(json.dumps({"tables": [], "replicationState": {
            "actor": "root", "superuser": True, "databaseCreate": True, "mayCreateSubscription": True,
            "ownedRoles": ["root"], "database": "postgres", "schemas": ["public"], "usableSchemas": ["public"],
            "searchPath": ["public"], "currentSchema": "public", "relations": [{"id": {"schema": "public", "name": "data"},
            "owned": True, "simplePermanent": True, "columns": [{"name": "id", "boolean": False, "filterSafe": True, "generated": False}]}],
            "publications": [{"name": "pub", "owner": "root", "allTables": False, "insert": True, "update": True,
            "delete": True, "truncate": True, "viaRoot": False, "schemas": [], "members": []}],
            "subscriptions": [{"name": "sub", "owner": "root", "connection": "", "publications": ["remote"],
            "slotName": None, "enabled": False, "binary": False, "syncing": False, "passwordRequired": True}]}}))
        foreign = Path(directory) / "foreign.json"
        foreign.write_text(json.dumps({"tables":[],"foreignState":{"actor":"root","sessionUser":"root","superuser":True,
            "roles":["root","reader"],"wrappers":[{"name":"demo","owner":"root","handler":None,"validator":None,"options":[],"usage":True}],
            "servers":[{"name":"remote","owner":"root","wrapper":"demo","kind":None,"version":None,"options":[],"usage":True}],
            "mappings":[{"role":None,"server":"remote","options":[]}]}}))
        index_maintenance = Path(directory) / "rebuild.json"
        rebuild = json.loads(privilege_path.read_text())
        rebuild["indexMaintenance"] = {"superuser":False,"indexes":[{"schema":"app","table":"data","name":"data_idx",
            "clustered":False,"valid":True,"clusterableMethod":True,"hasPredicate":False}]}
        index_maintenance.write_text(json.dumps(rebuild))
        memberships = Path(directory) / "memberships.json"
        members = ["root","pg_database_owner","team","reader"]
        memberships.write_text(json.dumps({"tables":[],"schemaState":{"roles":members,"sessionUser":"root","currentUser":"root",
            "databaseCreate":True,"settableRoles":members,"namespaces":[]}, "roleCatalog":{"bootstrap":"root",
            "memberships":{"edges":[],"objectClear":["team","reader"],"databaseOwner":"root",
                "databaseCreateGrantees":["root"],"publicDatabaseCreate":False},
            "settings":{"databases":["db"],"rows":[]},
            "entries":[{"name":n,"flags":["SUPERUSER"] if n=="root" else [],"admin":True,
                "dropClear":n!="root","passwordFree":True} for n in ["root","team","reader"]]}}))
        database_file = Path(directory) / "databases.json"
        data = json.loads(memberships.read_text())
        layout = {"encoding":"UTF8","tablespace":"pg_default","provider":"c","collate":"C","ctype":"C",
            "icuLocale":None,"icuRules":None,"collationVersion":None,"actualVersion":None}
        dbs = ["postgres","template1"]
        data["roleCatalog"]["settings"] = {"databases":dbs, "rows":[], "databaseInfo":{
            "current":"postgres","entries":[{"name":n,"owner":"root","isTemplate":n=="template1","allowConnections":True,
                "connectionLimit":-1,"defaultAcl":True,"layout":layout,"quiet":True,"dropReady":True,"cloneReady":True} for n in dbs]}}
        database_file.write_text(json.dumps(data))
        op_objects = Path(directory) / "operator-objects.json"
        op_objects.write_text((ROOT / "fixtures/statement_families/operator-object-state.json").read_text())
        op_family = Path(directory) / "operator-family.json"
        op_family.write_text((ROOT / "fixtures/statement_families/operator-family-state.json").read_text())
        foreign_tables = Path(directory) / "foreign-tables.json"
        foreign_tables.write_text((ROOT / "fixtures/statement_families/foreign-table-state.json").read_text())
        definitions = Path(directory) / "types.json"
        definitions.write_text((ROOT / "fixtures/statement_families/type-definition-state.json").read_text())
        mat_path = Path(directory) / "materializations.json"
        mat_path.write_text((ROOT / "fixtures/statement_families/materialization-state.json").read_text())
        conversion_path = Path(directory) / "conversions.json"
        conversion_path.write_text((ROOT / "fixtures/statement_families/conversion-state.json").read_text())
        ext_path = Path(directory) / "extensions.json"
        controls = [{"version":v,"namespaceName":None,"relocatable":True,"superuser":False,"trusted":False,
                     "requires":[],"comment":None} for v in ["1","2"]]
        ext_path.write_text(json.dumps({"tables":[], "extensionState":{"database":"db","actor":"root","superuser":True,
            "databaseCreate":True,"ownedRoles":["root"],"schemas":["app"],"creationSchema":"app","usableSchemas":["app"],
            "searchPath":["app"],"closedPackages":["audit"],"packages":[{"name":"audit","defaultVersion":"2","versions":controls,
            "scripts":[{"fromVersion":None,"toVersion":"1","source":""},{"fromVersion":"1","toVersion":"2","source":""}]}],
            "installed":[],"closedObjects":["events"],"objects":[{"object":{"catalog":"pg_class","oid":17000,"name":"events",
            "schema":"app","owner":"root","relkind":"r","columns":[]},"extension":None,"acl":[],"initialAcl":[]}]}}))
        space_schema = Path(directory) / "tablespace-roles.json"
        space_schema.write_text(memberships.read_text())
        space_state = Path(directory) / "tablespaces.json"
        space_state.write_text(json.dumps({"entries":[], "locations":["/srv/sample"],
            "maxIoConcurrency":1000,"externalObjectClear":["team","reader"]}))
        comment_schema = Path(directory) / "comment-schema.json"
        comment_state = Path(directory) / "comments.json"
        cdata = json.loads(role_files[False].read_text())
        cdata["schemaState"]["namespaces"] = [{"name":"app","owner":"root"}]
        comment_schema.write_text(json.dumps(cdata))
        comment_state.write_text(json.dumps({"database":"db","actor":"root","searchPath":["app"],"usableSchemas":["app"],
            "closedNames":["t"],"objects":[{"catalog":"pg_class","oid":20000,"name":"t","schema":"app","owner":"root","relkind":"r",
                "columns":[{"name":"c","number":3}]}],"comments":[]}))
        default_acl = Path(directory) / "default-acls.json"
        defaults = json.loads(memberships.read_text())
        defaults["defaultPrivilegeState"] = {"database":"db","rows":[],"externalObjectClear":["team","reader"]}
        default_acl.write_text(json.dumps(defaults))
        sequence_schema = Path(directory) / "sequence-schema.json"
        sequence_state = Path(directory) / "sequences.json"
        seq_data = json.loads(role_files[False].read_text())
        seq_data["schemaState"]["namespaces"] = [{"name":"app","owner":"root"}]
        seq_data["typeCatalog"] = {"searchPath":["pg_catalog","app"],"closedNamespaces":["app"],
            "creationSchema":"app","enums":[],"relations":[]}
        sequence_schema.write_text(json.dumps(seq_data))
        sequence_state.write_text(json.dumps({"actor":"root","createSchemas":["app"],"usageSchemas":["app"],
            "defaultAclSchemas":["app"],"closedNames":["fresh_counter"],"tables":[],"entries":[]}))
        enums = Path(directory) / "enums.json"
        enums.write_text(json.dumps({"tables": [], "typeCatalog": {"searchPath": ["pg_catalog","app"], "creationSchema": "app",
            "closedNamespaces": ["app"], "enums": [{"schema":"app","name":"state","labels":["ready"]}],
            "relations": [], "otherTypes": [{"schema":"app","name":"_state"}]}}))
        state = Path(directory) / "prepared.json"
        for family, (profile, sql) in WITNESSES.items():
            proc = subprocess.run([str(GRAMMAR), sql], text=True, capture_output=True, timeout=30, check=True)
            validate_report(strict_json(proc.stdout), sql, family=family, domain=domain)
            schema = {"IndexStmt": index_state, "CreateSchemaStmt": namespaces, "CallStmt": routines, "RemoveFuncStmt": routines}.get(family, ROOT / "fixtures/crud/schema.json")
            if profile == "sqlean-pg16-text-search-ddl-v0.1":
                schema = ts_path
            if family in {"AlterCollationStmt", "LoadStmt"}:
                schema = provider_path
            if family == "AlterFunctionStmt":
                schema = routine_property_path
            if family in {"AlterObjectSchemaStmt", "AlterObjectDependsStmt"}:
                schema = alter_object_path
            if family in {"DropOwnedStmt", "ReassignOwnedStmt"}:
                schema = ownership_path
            if profile == "sqlean-pg16-handler-ddl-v0.1":
                schema = handler_path
            if family == "SecLabelStmt":
                schema = label_path
            if family == "RuleStmt":
                schema = rule_path
            if family == "CreateTrigStmt":
                schema = trigger_path
            if family == "CopyStmt":
                schema = copy_path
            if family in {"DefineStmt", "AlterEnumStmt"}:
                schema = enums
            if profile == "sqlean-pg16-alter-system-v0.1":
                schema = config_path
            if profile == "sqlean-pg16-extended-statistics-v0.1":
                schema = stats_path
            if profile == "sqlean-pg16-row-policy-v0.1":
                schema = policy_path
            if profile == "sqlean-pg16-event-trigger-v0.1":
                schema = events
            if profile == "sqlean-pg16-logical-replication-v0.1":
                schema = replication
            if profile == "sqlean-pg16-operator-aggregate-ddl-v0.1":
                schema = op_objects
            if profile == "sqlean-pg16-operator-classes-v0.1":
                schema = op_family
            if profile == "sqlean-pg16-foreign-tables-v0.1":
                schema = foreign_tables
            if profile == "sqlean-pg16-type-definitions-v0.1":
                schema = definitions
            if profile == "sqlean-pg16-materialization-v0.1":
                schema = mat_path
            if profile == "sqlean-pg16-conversion-ddl-v0.1":
                schema = conversion_path
            if profile == "sqlean-pg16-extension-v0.1":
                schema = ext_path
            if profile == "sqlean-pg16-foreign-catalog-v0.1":
                schema = foreign
            if profile == "sqlean-pg16-index-maintenance-v0.1":
                schema = index_maintenance
            if profile == "sqlean-pg16-object-privileges-v0.1":
                schema = privilege_path
            if profile == "sqlean-pg16-transaction-control-v0.1":
                schema = control
            if profile == "sqlean-pg16-cursor-v0.1":
                schema = cursors
            if family == "AlterDefaultPrivilegesStmt":
                schema = default_acl
            if profile == "sqlean-pg16-database-ddl-v0.1":
                schema = database_file
            if profile == "sqlean-pg16-role-ddl-v0.1":
                schema = memberships if family in {"GrantRoleStmt","RevokeRoleStmt","AlterRoleSetStmt","AlterGroupStmt"} else role_files[family == "AlterRoleStmt"]
            options = ["--assurance", "contract", "--schema", str(schema)]
            if profile == "sqlean-pg16-tablespace-ddl-v0.1":
                options = ["--assurance","contract","--schema",str(space_schema),"--tablespace-state",str(space_state)]
            if family == "CommentStmt":
                options = ["--assurance","contract","--schema",str(comment_schema),"--comment-state",str(comment_state)]
            if profile == "sqlean-pg16-sequence-ddl-v0.1":
                options = ["--assurance","contract","--schema",str(sequence_schema),"--sequence-state",str(sequence_state)]
            if family in {"ExecuteStmt", "DeallocateStmt"}:
                options += ["--prepared-state", str(state)]
            checked = invoke(options, stdin=sql)
            require(checked.returncode == 0, (family, sql, checked.stdout, checked.stderr))
            result = strict_json(checked.stdout)
            require((result["profile"], result["status"], result["evidence"]) ==
                    (profile, "valid", "declarative-derivation"), (sql, result))
            if profile == "sqlean-pg16-sequence-ddl-v0.1":
                sequence_schema.write_text(json.dumps(result["outputCatalog"]))
                sequence_state.write_text(json.dumps(result["outputSequenceState"]))
            if profile == "sqlean-pg16-tablespace-ddl-v0.1":
                space_schema.write_text(json.dumps(result["outputCatalog"]))
                space_state.write_text(json.dumps(result["outputTablespaceState"]))
            if profile == "sqlean-pg16-extension-v0.1":
                ext_path.write_text(json.dumps({"tables": [], "extensionState": result["outputExtensionState"]}))
            if profile == "sqlean-pg16-operator-aggregate-ddl-v0.1":
                op_objects.write_text(json.dumps({"tables":[],"operatorObjectState":result["outputOperatorObjectState"]}))
            if profile == "sqlean-pg16-operator-classes-v0.1":
                op_family.write_text(json.dumps({"tables":[],"operatorFamilyState":result["outputOperatorFamilyState"]}))
            if profile == "sqlean-pg16-foreign-tables-v0.1":
                before = json.loads(foreign_tables.read_text())
                before["foreignTableState"] = result["outputForeignTableState"]
                foreign_tables.write_text(json.dumps(before))
            if profile == "sqlean-pg16-type-definitions-v0.1":
                definitions.write_text(json.dumps({"tables": [], "typeDefinitionState": result["outputTypeDefinitionState"]}))
            if profile == "sqlean-pg16-materialization-v0.1":
                mat_path.write_text(json.dumps({"tables": [], "materializationState": result["outputMaterializationState"]}))
            if profile == "sqlean-pg16-conversion-ddl-v0.1":
                conversion_path.write_text(json.dumps({"tables": [], "conversionState": result["outputConversionState"]}))
            if family == "PrepareStmt":
                state.write_text(json.dumps(result["outputPreparedState"]))
            if profile == "sqlean-pg16-cursor-v0.1":
                cursors.write_text(json.dumps({"tables": [], "cursorState": result["outputCursorState"]}))
            observed[family] = {"sql": sql, "profile": profile}
    assertion_sql = "CREATE ASSERTION always_fails CHECK (TRUE)"
    grammar = subprocess.run([str(GRAMMAR), assertion_sql], text=True, capture_output=True, timeout=30, check=True)
    validate_report(strict_json(grammar.stdout), assertion_sql, family="CreateAssertionStmt", domain=domain)
    rejected = invoke(["--assurance", "contract"], stdin=assertion_sql)
    require(rejected.returncode == 1 and strict_json(rejected.stdout)["diagnostic"]["code"] == "postgresql.0A000",
            "CREATE ASSERTION must have its pinned action rejection")
    unavailable = {"CreateAssertionStmt": {"sql": assertion_sql, "rule": "SQLean.AssertionContract.rejected"}}
    missing = sorted(domain["families"] - observed.keys() - unavailable.keys())
    require(fingerprints == {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
            "a checker or executable changed during the family audit")
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps({
            "postgresql_version": "16.15", "total_statement_families": len(domain["families"]),
            "sha256": fingerprints,
            "scope": "At least one typed independent certificate for each listed family.",
            "with_witness": observed, "rejected_by_postgresql_action": unavailable, "unaccounted": missing,
        }, indent=2) + "\n")
    print(f"{len(observed)}/125 upstream families have a registered typed contract witness; "
          f"one has an unconditional action rejection and {len(missing)} have neither.")


if __name__ == "__main__":
    main()
