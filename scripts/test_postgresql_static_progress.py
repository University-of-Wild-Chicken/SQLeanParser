"""Mutation tests for the matched source population and native receipts."""
import copy
import hashlib
import unittest
from unittest.mock import patch

import check_postgresql_static_progress as gate


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


class StaticProgressTests(unittest.TestCase):
    def setUp(self):
        self.rows = [
            {"sql": "select 1", "native": "accepted", "nativeNodeOrState": "SelectStmt",
             "canonical": "SELECT 1;", "emptyCatalogContract": {"status": "valid"}},
            {"sql": "select * from x", "native": "accepted", "nativeNodeOrState": "SelectStmt",
             "canonical": 'SELECT * FROM "x";', "emptyCatalogContract": {"status": "invalid", "code": "relation_binding"}},
            {"sql": "set x='on'", "native": "accepted", "emptyCatalogContract": {"status": "unsupported"}},
        ]
        keys = sorted(digest(r["sql"]) for r in self.rows)
        self.baseline = {"sortedInputHashesSha256": digest("".join(keys)), "statuses": ["UUU"],
                         "legend": {"U": "unsupported", "V": "valid", "I": "invalid"}}
        self.report = {"comparison": {}, "rows": [
            {"sqlSha256": digest(r["sql"]), "canonicalSha256": digest(r["canonical"]),
             "node": "SelectStmt", "status": r["emptyCatalogContract"]["status"],
             "sourceSqlstate": state, "canonicalSqlstate": state,
             **({"columns": [["?column?", "integer"]]} if state == "00000" else {})}
            for r, state in zip(self.rows[:2], ["00000", "42P01"], strict=True)]}

    def test_audited_correction_does_not_count_as_an_addition(self):
        row = self.rows[0]
        key = digest(row["sql"])
        registry = {key: (row, {"status": "invalid", "code": "relation_binding"},
                          {"status": "described", "parameters": []})}
        baseline = dict(self.baseline, statuses=["".join(
            "I" if k == key else "U" for k in sorted(digest(r["sql"]) for r in self.rows))])
        with patch.object(gate, "SOURCE_KEYS", baseline["sortedInputHashesSha256"]), \
                patch.object(gate.bindings, "earlier_selects", return_value=({}, {"review": {}})), \
                patch.object(gate.bindings, "registry", return_value=registry), \
                patch.object(gate, "RELATION_ROUTES", gate.bindings.snapshot({})), \
                patch.object(gate, "previous_bindings", return_value={key: row["emptyCatalogContract"]}), \
                patch.object(gate, "BINDING_DECISIONS", gate.bindings.snapshot({key: row["emptyCatalogContract"]})):
            changes, additions = gate.population(self.rows, baseline)
            self.assertEqual(changes["invalid/valid"], 1)
            self.assertNotIn(key, additions)
            old = {key: {"status": "unsupported", "code": "system_catalog_snapshot"}}
            with patch.object(gate, "previous_bindings", return_value=old), \
                    patch.object(gate, "BINDING_DECISIONS", gate.bindings.snapshot(old)):
                self.assertIn(key, gate.population(self.rows, baseline)[1])
            row["emptyCatalogContract"] = old[key]
            with self.assertRaisesRegex(AssertionError, "changed binding corrections"):
                gate.population(self.rows, baseline)
        with self.assertRaisesRegex(AssertionError, "changed from"):
            gate.population(self.rows, baseline)

    def test_aggregate_routes_require_the_same_missing_relation_and_all_keys(self):
        old = {"status": "invalid", "profile": "sqlean-basic-select-v0.37", "code": "relation_binding"}
        current = {**old, "profile": "sqlean-pg16-aggregate-v0.1"}
        native = {"status": "prepare_error", "sqlstate": "42P01"}
        row = {"emptyCatalogContract": current}
        prior = {"k": old}
        with patch.object(gate.bindings, "registry", return_value={"k": (row, old, native)}), \
                patch.object(gate, "previous_bindings", return_value=prior), \
                patch.object(gate, "BINDING_DECISIONS", gate.bindings.snapshot(prior)), \
                patch.object(gate, "RELATION_ROUTES", gate.bindings.snapshot({"k": [old, current]})):
            self.assertEqual(gate.reviewed_bindings([]), prior)
            for changed in (old, {**current, "code": "postgresql.42P01"},
                            {**current, "profile": "different"}, {**current, "status": "valid"}):
                row["emptyCatalogContract"] = changed
                with self.subTest(changed=changed), self.assertRaises(AssertionError):
                    gate.reviewed_bindings([])

    def test_signed_population(self):
        changes, additions = gate.population(self.rows[::-1], self.baseline)
        self.assertEqual(changes, {"unsupported/valid": 1, "unsupported/invalid": 1, "unsupported/unsupported": 1})
        self.assertEqual(set(additions), {digest(r["sql"]) for r in self.rows[:2]})
        for bad in (self.rows + self.rows[:1], self.rows[1:], [*self.rows[:2], dict(self.rows[2], native="rejected")]):
            with self.assertRaises(AssertionError):
                gate.population(bad, self.baseline)

    def test_identical_totals_cannot_replace_receipts(self):
        _, additions = gate.population(self.rows, self.baseline)
        with patch.object(gate, "progress", return_value=({}, additions)):
            source = {"rows": self.rows}
            self.assertEqual(gate.validate(source, self.report)["inputs"], 2)
            for i, delta in [(0, {"canonicalSha256": "fake"}), (0, {"columns": []}),
                             (1, {"sourceSqlstate": "00000"}), (1, {"canonicalSqlstate": "42883"}),
                             (1, {"status": "valid"}), (1, self.report["rows"][0])]:
                bad = copy.deepcopy(self.report)
                bad["rows"][i].update(delta)
                with self.subTest(delta=delta), self.assertRaises(AssertionError):
                    gate.validate(source, bad)

    def test_describe_checks_labels_types_and_error_stage(self):
        result = {"outputColumns": [{"name": "x", "type": "int32"}]}
        for status, state in [
            ({"status": "described", "parameters": [], "columns": [["x", "text"]]}, "00000"),
            ({"status": "described", "parameters": [], "columns": [["y", "integer"]]}, "00000"),
            ({"status": "describe_error", "sqlstate": "42P01"}, "42P01"),
            ({"status": "prepare_error", "sqlstate": "22P02"}, "42P01"),
        ]:
            with patch.object(gate, "observe", return_value=status), self.assertRaises(AssertionError):
                gate.describe(None, {}, "SELECT 1 AS x", result, state)

    def test_function_probes_bind_both_spellings_and_observations(self):
        key, (canonical_hash, *_) = next(iter(gate.SQL_FUNCTIONS.items()))
        for bad in ((digest("new source"), canonical_hash), (key, digest("different rendering"))):
            with self.assertRaises(AssertionError):
                gate.function_probe(*bad)
        with self.assertRaises(AssertionError):
            gate.create_function(None, key, "SELECT 1", canonical_hash, {})
        sql, rendered = "CREATE FUNCTION f() RETURNS int RETURN 1", "CREATE FUNCTION f() RETURNS INTEGER RETURN 1;"
        key = digest(sql)
        stmt = {"sql": sql, "canonical": rendered, "nativeNodeOrState": "CreateFunctionStmt",
                "emptyCatalogContract": {"status": "valid"}}
        with patch.object(gate, "progress", return_value=({}, {key: stmt})), patch.dict(
                gate.SQL_FUNCTIONS, {key: (digest(rendered), "f()", "SELECT f()", [1])}):
            answer = gate.function_probe(key, digest(rendered))
            receipt = {"sqlSha256": key, "canonicalSha256": digest(rendered), "node": "CreateFunctionStmt",
                       "sourceSqlstate": "00000", "canonicalSqlstate": "00000", "status": "valid",
                       "sourceFunction": answer, "canonicalFunction": answer}
            source = {"rows": [stmt]}
            report = {"comparison": {}, "rows": [receipt]}
            self.assertEqual(gate.validate(source, report)["inputs"], 1)
            for side in ("sourceFunction", "canonicalFunction"):
                for changed in (None, {**answer, "values": [2]}, {**answer, "leakproof": False}):
                    with self.assertRaises(AssertionError):
                        gate.validate(source, {**report, "rows": [{**receipt, side: changed}]})

    def test_utility_authority_covers_source_rendering_and_tag(self):
        row = {"sql": "drop table missing", "canonical": 'DROP TABLE "missing";',
               "native": "accepted", "nativeNodeOrState": "DropStmt"}
        expected = gate.utility_hashes([row])
        for change in ({"sql": "drop table other"}, {"nativeNodeOrState": "AlterTableStmt"},
                       {"canonical": "DROP TABLE present;"}, {"native": "rejected"}):
            self.assertNotEqual(gate.utility_hashes([{**row, **change}]), expected)
        self.assertTrue(gate.concurrent("IndexStmt", "CREATE INDEX CONCURRENTLY i ON x (id)"))
        self.assertFalse(gate.concurrent("RefreshMatViewStmt", "REFRESH MATERIALIZED VIEW CONCURRENTLY x"))
        with self.assertRaises(AssertionError):
            gate.check_utility("DropStmt", "DROP INDEX i", "DROP INDEX CONCURRENTLY i")

    def test_utility_endpoints_are_limited(self):
        gate.check_utility("CopyStmt", "copy t(a,b) to stdout", 'COPY "t" ("a", "b") TO STDOUT')
        gate.check_utility("CopyStmt", "copy t from stdin", 'COPY "t" FROM STDIN')
        for kind, text in [
            ("CopyStmt", "COPY t FROM PROGRAM 'example'"),
            ("CopyStmt", "COPY t TO 'example'"),
            ("CopyStmt", "COPY (SELECT 1) TO STDOUT"),
            ("ClusterStmt", "CLUSTER pg_class USING pg_class_oid_index"),
            ("ClusterStmt", "CLUSTER;"),
            ("DropStmt", "DROP EXTENSION plpgsql"),
            ("DropStmt", "DROP DATABASE postgres"),
            ("CreateStmt", "CREATE FUNCTION f() RETURNS int RETURN 1"),
        ]:
            with self.subTest(kind=kind, text=text), self.assertRaises(AssertionError):
                gate.check_utility(kind, text, text)

    def test_catalog_identity_preserves_names_rank_and_modifiers(self):
        namespace = {"creationSchema": "public", "searchPath": ["pg_temp_7", "pg_catalog", "public"],
                     "createSchemas": ["public", "pg_temp_7"], "namespaces": ["pg_temp_7", "pg_catalog", "public"],
                     "relations": [["pg_temp_7", "pg_temp_7"]], "types": [["public", "pg_temp_7"]]}
        logical = gate.logical_namespace(namespace, "pg_temp_7")
        self.assertEqual(logical["searchPath"], ["pg_temp", "pg_catalog", "public"])
        self.assertEqual(logical["relations"], [["pg_temp", "pg_temp_7"]])
        self.assertEqual(logical["types"], [["public", "pg_temp_7"]])
        self.assertEqual(gate.column_spelling("char(32)[][]"), ("character(32)[]", 2))
        self.assertEqual(gate.column_spelling("numeric(10, -4)"), ("numeric(10,-4)", 0))
        self.assertEqual(gate.column_spelling("integer ARRAY[4]"), ("integer[]", 1))

    def test_empty_target_list_requires_both_spelling_hashes_and_empty_descriptor(self):
        row = {"sql": "SELECT WHERE (1, 2) IN ((1, 2), (2, 3));", "canonical": "SELECT WHERE true;",
               "nativeNodeOrState": "SelectStmt", "emptyCatalogContract": {"status": "valid"}}
        key = digest(row["sql"])
        receipt = {"node": "SelectStmt", "sqlSha256": key, "canonicalSha256": digest(row["canonical"]),
                   "status": "valid", "sourceSqlstate": "00000", "canonicalSqlstate": "00000"}
        with patch.object(gate, "progress", return_value=({}, {key: row})):
            def check(r):
                gate.validate({"rows": [row]}, {"rows": [r], "comparison": {}})
            with self.assertRaises(AssertionError):
                check({**receipt, "columns": []})
            with patch.dict(gate.EMPTY_SELECT_DESCRIPTORS, {key: receipt["canonicalSha256"]}):
                check({**receipt, "columns": []})
                for bad in (receipt, {**receipt, "columns": [["x", "integer"]]}):
                    with self.assertRaises(AssertionError):
                        check(bad)

    def test_empty_temp_table_still_requires_storage_evidence(self):
        row = {"sql": "create temp table t ()", "canonical": 'CREATE TEMPORARY TABLE "t" ();',
               "nativeNodeOrState": "CreateStmt",
               "emptyCatalogContract": {"status": "valid", "profile": "sqlean-pg16-table-storage-v0.1"}}
        key = digest(row["sql"])
        storage = {"kind": "r", "persistence": "t", "id": ["pg_temp", "t"], "dimensions": [],
                   "storedSha256": digest("stored")}
        receipt = {"node": "CreateStmt", "sqlSha256": key, "canonicalSha256": digest(row["canonical"]),
                   "status": "valid", "sourceSqlstate": "00000", "canonicalSqlstate": "00000", "columns": []}
        with patch.object(gate, "progress", return_value=({}, {key: row})):
            def check(r):
                gate.validate({"rows": [row]}, {"rows": [r], "comparison": {}})
            check({**receipt, "storage": storage})
            with self.assertRaises(AssertionError):
                check(receipt)
            for delta in ({"kind": "v"}, {"persistence": "p"}, {"id": ["pg_temp_7", "t"]},
                          {"dimensions": [0]}, {"storedSha256": "invalid"}):
                with self.subTest(delta=delta), self.assertRaises(AssertionError):
                    check({**receipt, "storage": {**storage, **delta}})

    def test_ordinary_table_also_requires_independent_storage(self):
        row = {"sql": "create table t (a inet)", "canonical": 'CREATE TABLE "t" ("a" "inet");',
               "nativeNodeOrState": "CreateStmt",
               "emptyCatalogContract": {"status": "valid", "profile": "sqlean-pg16-table-ddl-v0.1"}}
        key = digest(row["sql"])
        receipt = {"node": "CreateStmt", "sqlSha256": key, "canonicalSha256": digest(row["canonical"]),
                   "status": "valid", "sourceSqlstate": "00000", "canonicalSqlstate": "00000",
                   "columns": [["a", "inet", True]], "storageProfile": "sqlean-pg16-table-storage-v0.1",
                   "storage": {"kind": "r", "persistence": "p", "id": ["public", "t"], "dimensions": [0],
                               "storedSha256": digest("stored")}}
        with patch.object(gate, "progress", return_value=({}, {key: row})):
            def check(r):
                gate.validate({"rows": [row]}, {"rows": [r], "comparison": {}})
            check(receipt)
            for field in ("storageProfile", "storage", "columns"):
                with self.subTest(missing=field), self.assertRaises(AssertionError):
                    check({k: v for k, v in receipt.items() if k != field})

    def test_skipped_ddl_must_preserve_catalog(self):
        sql = "ALTER TABLE IF EXISTS t ADD c int"
        contract = {"skipped": True, "catalogUnchanged": True, "outputCatalog": {"tables": []}}
        gate.check_skip(sql, contract)
        for change in ({"skipped": False}, {"catalogUnchanged": False}, {"outputCatalog": {"tables": [{}]}}):
            with self.assertRaises(AssertionError):
                gate.check_skip(sql, {**contract, **change})

    def test_skipped_ddl_needs_native_notices(self):
        row = {"sql": "drop table if exists x", "canonical": 'DROP TABLE IF EXISTS "x";',
               "nativeNodeOrState": "DropStmt", "emptyCatalogContract": {"status": "valid"}}
        key = digest(row["sql"])
        receipt = {"node": "DropStmt", "sqlSha256": key, "canonicalSha256": digest(row["canonical"]),
                   "status": "valid", "sourceSqlstate": "00000", "canonicalSqlstate": "00000",
                   "skipped": ['table "x" does not exist, skipping']}
        with patch.object(gate, "progress", return_value=({}, {key: row})):
            def check(r):
                gate.validate({"rows": [row]}, {"rows": [r], "comparison": {}})
            check(receipt)
            for delta in ({"skipped": []}, {"skipped": ["something happened"]},
                          {"sourceSqlstate": "42P01"}, {"canonicalSqlstate": "42P01"}):
                with self.subTest(delta=delta), self.assertRaises(AssertionError):
                    check({**receipt, **delta})

    def test_refusals_bind_registration_to_both_native_forms(self):
        sql, canonical = "create function f(a bogus) returns int return 1", "CREATE FUNCTION f(a bogus) RETURNS INT RETURN 1;"
        key = digest(sql)
        row = {"sql": sql, "canonical": canonical, "nativeNodeOrState": "CreateFunctionStmt",
               "emptyCatalogContract": {"status": "invalid", "code": "postgresql.42704"}}
        definition = {"source": "test.sql", "line": 1, "sqlSha256": key, "canonicalSha256": digest(canonical),
                      "nativeCreateSqlstate": "42704", "nativeCanonicalCreateSqlstate": "42704",
                      "creationContracts": {side: {"status": "invalid", "diagnostic": {"code": "postgresql.42704"}}
                                            for side in ("source", "canonical")}}
        receipt = {"sqlSha256": key, "canonicalSha256": digest(canonical), "node": "CreateFunctionStmt",
                   "sourceSqlstate": "42704", "canonicalSqlstate": "42704", "status": "invalid",
                   "registration": [{"source": "test.sql", "line": 1}]}
        with patch.object(gate, "progress", return_value=({}, {key: row})):
            def check(entry):
                gate.validate({"rows": [row]}, {"rows": [receipt], "comparison": {}}, {"definitions": [entry]})
            check(definition)
            for delta in ({"line": 2}, {"sqlSha256": digest("other")}, {"canonicalSha256": digest("other")},
                          {"nativeCreateSqlstate": "00000"}, {"nativeCanonicalCreateSqlstate": "3F000"}):
                with self.subTest(delta=delta), self.assertRaises(AssertionError):
                    check({**definition, **delta})
            for side in ("source", "canonical"):
                changed = copy.deepcopy(definition)
                changed["creationContracts"][side]["diagnostic"]["code"] = "postgresql.42P01"
                with self.assertRaises(AssertionError):
                    check(changed)

    def test_unknown_error_fails_closed(self):
        with self.assertRaises(AssertionError):
            gate.state({"status": "invalid", "code": "function_signature"})
        self.assertEqual(gate.state({"status": "invalid", "code": "postgresql.22015"}), "22015")

    def test_record_first_call_failure_requires_successful_registration(self):
        key, (canonical, state) = next((k, v) for k, v in gate.RECORD_FUNCTIONS.items() if v[1] == "42804")
        registration = {"sqlSha256": key, "canonicalSha256": canonical,
                        "nativeCreateSqlstate": "00000", "nativeCanonicalCreateSqlstate": "00000",
                        "creationContracts": {side: {"status": "valid"} for side in ("source", "canonical")}}
        result = gate.record_probe({key: [registration]}, key, canonical, state)
        self.assertEqual((result["creationSqlstate"], result["invocationSqlstate"]), ("00000", "42804"))
        for delta in ({"nativeCreateSqlstate": state}, {"nativeCanonicalCreateSqlstate": state},
                      {"canonicalSha256": digest("other")}, {"sqlSha256": digest("other")}):
            with self.subTest(delta=delta), self.assertRaises(AssertionError):
                gate.record_probe({key: [{**registration, **delta}]}, key, canonical, state)
        with self.assertRaises(AssertionError):
            gate.record_probe({key: [registration]}, key, canonical, "00000")

    def test_inline_body_has_separate_compilation_and_execution_states(self):
        for key, (canonical, missing, notices) in gate.INLINE_EXECUTION.items():
            state = "42P01" if missing else "00000"
            result = gate.inline_probe(key, canonical, state)
            self.assertEqual((result["compileSqlstate"], result["executionSqlstate"]), ("00000", state))
            self.assertEqual(result["notices"], notices)
            for rendering, changed in [(digest("changed DO"), state), (canonical, "22023")]:
                with self.assertRaises(AssertionError):
                    gate.inline_probe(key, rendering, changed)

    def test_function_configuration_requires_both_forms(self):
        key, (canonical, *_) = next(iter(gate.CONFIG_FUNCTIONS.items()))
        def probe(config):
            row = {"sqlSha256": key, "canonicalSha256": canonical, "nativeCreateSqlstate": "00000",
                   "nativeCanonicalCreateSqlstate": "00000", "creationContracts": {
                       side: {"status": "valid", "matchedProcRow": {"configuration": value}}
                       for side, value in (("source", ["work_mem=1MB"]), ("canonical", config))}}
            return gate.function_probe(key, canonical, {key: [row]})
        self.assertFalse(probe(["work_mem=1MB"])["leakproof"])
        with self.assertRaises(AssertionError):
            probe(["work_mem=2MB"])


    def test_language_registration_binds_rendering_and_primary_error_or_stored_row(self):
        for key, (canonical, language, state, observed) in gate.language_creation.REVIEWED.items():
            with self.subTest(key=key):
                receipt = gate.language_creation.receipt(key, canonical, state)
                self.assertEqual(receipt["language"], language)
                self.assertEqual(receipt["procSha256" if state == "00000" else "message"], observed)
                for rendering, code in ((digest("other"), state), (canonical, "XXXXX")):
                    with self.assertRaises(AssertionError):
                        gate.language_creation.receipt(key, rendering, code)

    def test_temporary_registration_binds_the_same_backend_namespace(self):
        row = {"sql": "create function pg_temp.f()", "canonical": "CREATE FUNCTION pg_temp.f();",
               "emptyCatalogContract": {"status": "valid"}}
        key = digest(row["sql"])
        body = {"status": "valid", "stage": "plpgsql-body"}
        record = {"source": "f.sql", "line": 1, "sqlSha256": key, "emptyCatalogContract": body,
                  "nativeDefinition": {"stage": "create", "sourceSqlstate": "00000", "canonicalSqlstate": "00000",
                                       "canonicalSha256": digest(row["canonical"].removesuffix(";"))},
                  "creationContracts": {side: {"status": "valid", "matchedProcRow": {"schema": "pg_temp_7"}}
                                        for side in ("source", "canonical")}}
        state = {"temporarySchema": "pg_temp_7"}
        pl = {"definitions": [record],
              "nativeDefinitionReplay": {"registrationCatalog": {"languageRoutineState": state}}}
        forms = [{"stage": "plpgsql-creation", "bodyAssurance": body, "temporaryNamespace": "backend-assigned",
                  "outputRoutine": {"schema": "pg_temp"}} for _ in range(2)]
        records = gate.registrations(None, pl)
        proof, = gate.initial_creation(records, row, forms)
        self.assertEqual(proof["temporaryNamespace"], "backend-assigned")
        with patch.dict(state, temporarySchema="pg_temp_8"), self.assertRaises(AssertionError):
            gate.initial_creation(gate.registrations(None, pl), row)
        with patch.dict(forms[1], outputRoutine={"schema": "pg_temp_7"}), self.assertRaises(AssertionError):
            gate.initial_creation(records, row, forms)

    def test_sql_creation_does_not_discharge_polymorphic_invocation(self):
        initial = {"stage": "sql-creation", "status": "valid", "profile": "sqlean-pg16-language-routines-v0.1",
                   "diagnostic": None, "evidence": "declarative-derivation"}
        body = {"stage": "sql-body", "status": "unsupported", "profile": "sqlean-pg16-routine-body-v0.1",
                "diagnostic": {"code": "routine_polymorphic_invocation"}, "evidence": "none"}
        row = {"sql": "create function f(anyelement)", "canonical": "CREATE FUNCTION f(anyelement);",
               "emptyCatalogContract": {"status": "valid", "profile": initial["profile"]}}
        key = digest(row["sql"])
        forms = [{**initial, "bodyAssurance": body, "outputRoutine": {"source": text}}
                 for text in ("select $1", "SELECT $1")]
        record = {"source": "f.sql", "line": 4, "sqlSha256": key, "canonicalSha256": digest(row["canonical"]),
                  "nativeCreateSqlstate": "00000", "nativeCanonicalCreateSqlstate": "00000",
                  "definitionBody": "polymorphic-raw-body", "contract": body["status"],
                  "contractProfile": body["profile"], "diagnostic": body["diagnostic"]["code"],
                  "initialCreationContract": {side: initial.copy() for side in ("source", "canonical")},
                  "creationContracts": {side: {"status": "valid", "matchedProcRow": form["outputRoutine"]}
                                        for side, form in zip(("source", "canonical"), forms, strict=True)}}
        records = gate.registrations({"definitions": [record]})
        self.assertTrue(gate.creation_only(records, key))
        proof, = gate.initial_creation(records, row, forms)
        self.assertEqual(proof["deferredBody"]["code"], body["diagnostic"]["code"])
        self.assertEqual([proof], gate.initial_creation(records, row))
        for i, side in enumerate(("source", "canonical")):
            for change in ({"bodyAssurance": {"status": "valid"}}, {"bodyAssurance": {**body, "diagnostic": None}},
                           {"outputRoutine": forms[1 - i]["outputRoutine"]}, {"evidence": "none"}):
                with self.subTest(side=side, change=change), self.assertRaises(AssertionError):
                    changed = copy.deepcopy(forms)
                    changed[i].update(change)
                    gate.initial_creation(records, row, changed)
            with patch.dict(record["initialCreationContract"][side], status="unsupported"), self.assertRaises(AssertionError):
                gate.initial_creation(records, row)
        for change in ({"contract": "valid"}, {"initialCreationContract": {}}, {"definitionBody": "definition-analysis"}):
            with patch.dict(record, change), self.assertRaises(AssertionError):
                gate.registrations({"definitions": [record]})

    def test_inline_entry_requires_a_conditional_obligation_and_preserves_the_body(self):
        body = {"independentBody": {"stage": "inline-entry"}, "status": "unsupported"}
        contract = {"kind": "local-entry", "stage": "inline-entry", "obligations": ["lookup"],
                    "invocation": "unresolved"}
        reported = {**body, "staticContract": contract}
        self.assertEqual(gate.pl_inline.direct_body("block", reported), body)
        self.assertEqual(reported["staticContract"], contract)
        for bad in ({}, {"kind": "other"}, {"stage": "compilation"}, {"obligations": []},
                    {"invocation": "valid"}):
            altered = {**body, "staticContract": {**contract, **bad}} if bad else body
            with self.assertRaises(AssertionError):
                gate.pl_inline.direct_body("block", altered)

    def test_do_rejection_binds_each_compiler_input_without_execution(self):
        row = {"sql": "do $$declare x absent; begin end$$", "canonical": "DO 'DECLARE x absent; BEGIN END';",
               "nativeNodeOrState": "DoStmt", "emptyCatalogContract": {"status": "invalid", "code": "postgresql.42704"}}
        key, printed = digest(row["sql"]), digest(row["canonical"][:-1])
        diagnostic = {"code": "postgresql.42704"}
        rejection = {"status": "invalid", "diagnostic": diagnostic}
        body = {"status": "unsupported", "diagnostic": {"code": "plpgsql_local_type"}}
        native = {"stage": "compileInline", "canonicalSha256": printed}
        record = {"sqlSha256": key, "nativeDefinition": native, "inlineCompilation": {},
                  "initialInlineRejection": {}, "initialBodyContract": {}}
        forms = []
        for side, text in [("source", "declare x absent; begin end"), ("canonical", "DECLARE x absent; BEGIN END")]:
            native[side + "BodySha256"] = digest(text)
            native[side + "Sqlstate"] = "42704"
            compiled = {**rejection, "stage": gate.pl_inline.STAGE}
            record["inlineCompilation"][side] = rejection
            record["initialInlineRejection"][side] = {**compiled, "bodySha256": digest(text)}
            record["initialBodyContract"][side] = body
            forms.append({**compiled, "inlineCompilation": {**compiled, "source": text},
                          "bodyAssurance": {**body, "assurance": "declarative"}})
        with patch.dict(gate.pl_inline.REVIEWED, {key: printed}, clear=True), patch.object(
                gate, "progress", return_value=({}, {key: row})):
            receipt = gate.replay(None, None, {}, {key: record}, {}, key, row, forms)

            def check(r):
                gate.validate({"rows": [row]}, {"rows": [r], "comparison": {}}, pl={"definitions": [record]})
            check(receipt)
            for side in (0, 1):
                for bad in ({"bodyAssurance": {"status": "valid"}}, {"stage": "plpgsql-body"},
                            {"inlineCompilation": forms[1 - side]["inlineCompilation"]}):
                    with patch.dict(forms[side], bad), self.assertRaises(AssertionError):
                        gate.inline_refusal(record, row, forms)
            for bad in ({"sourceSqlstate": "00000"}, {"canonicalBodySha256": digest("wrong")}):
                with patch.dict(native, bad), self.assertRaises(AssertionError):
                    check(receipt)
            for bad in ({"initialInlineRejection": {}}, {"inline": {}}, {"initialInline": {}}):
                with self.assertRaises(AssertionError):
                    check({**receipt, **bad})

    def test_initial_registration_keeps_invocation_separate_and_checks_each_spelling(self):
        row = {"sql": "create function f()", "canonical": "CREATE FUNCTION f();",
               "nativeNodeOrState": "CreateFunctionStmt", "emptyCatalogContract": {"status": "valid"}}
        key = digest(row["sql"])
        body = {"stage": "plpgsql-body", "status": "invalid", "diagnostic": {"code": "relation_binding"}}
        observed = {"stage": "create", "sourceSqlstate": "00000", "canonicalSqlstate": "00000",
                    "canonicalSha256": digest("CREATE FUNCTION f()")}
        forms = [{"stage": "plpgsql-creation", "bodyAssurance": body, "outputRoutine": {"source": sql}}
                 for sql in (row["sql"], row["canonical"])]
        record = {"nativeDefinition": observed, "line": 42, "source": "f.sql", "sqlSha256": key,
                  "emptyCatalogContract": body, "creationContracts": {
                      side: {"status": "valid", "matchedProcRow": form["outputRoutine"]}
                      for side, form in zip(("source", "canonical"), forms)}}
        records = gate.registrations(None, {"definitions": [record]})
        proof, = gate.initial_creation(records, row, forms)
        self.assertNotEqual(proof["sourceProcSha256"], proof["canonicalProcSha256"])
        for side in (0, 1):
            for change in ({"stage": "plpgsql-body"}, {"bodyAssurance": {"status": "valid"}},
                           {"outputRoutine": forms[1 - side]["outputRoutine"]}):
                with self.subTest(side=side, change=change), self.assertRaises(AssertionError):
                    changed = copy.deepcopy(forms)
                    changed[side].update(change)
                    gate.initial_creation(records, row, changed)
        for change in ({"canonicalSqlstate": "42P01"}, {"stage": "compileInline"},
                       {"canonicalSha256": digest("another rendering")}):
            with patch.dict(observed, change), self.assertRaises(AssertionError):
                gate.initial_creation(records, row, forms)

    def test_session_role_and_maintenance_receipts_have_distinct_requirements(self):
        initial = gate.roles.INITIAL
        for node, sql, profile, state, extra in [
            ("DropRoleStmt", "DROP ROLE absent;", gate.roles.PROFILE, "42704",
             {"role": {"beforeSha256": initial, "afterSha256": initial, "unchanged": True}}),
            ("VacuumStmt", "ANALYZE absent;", "sqlean-pg16-initial-catalog-v0.1", "42P01",
             {"maintenanceSqlstate": "42P01"}),
            ("FetchStmt", "FETCH NEXT FROM absent;", gate.sessions.CURSOR, "34000",
             {"initialSession": {"sqlstate": "34000", "tag": None, "portal": None, "warnings": []}}),
        ]:
            row = {"sql": sql, "canonical": sql, "nativeNodeOrState": node,
                   "emptyCatalogContract": {"profile": profile, "status": "invalid", "code": "postgresql." + state}}
            receipt = {"sqlSha256": digest(sql), "canonicalSha256": digest(sql), "node": node,
                       "sourceSqlstate": state, "canonicalSqlstate": state, "status": "invalid"}
            with self.subTest(node=node), patch.object(gate, "progress", return_value=({}, {digest(sql): row})):
                gate.validate({"rows": [row]}, {"comparison": {}, "rows": [{**receipt, **extra}]})
                with self.assertRaises(AssertionError):
                    gate.validate({"rows": [row]}, {"comparison": {}, "rows": [receipt]})

    def test_invocations_bind_rendering_and_call_outcome(self):
        for key, (canonical, query, state, _) in gate.sql_bodies.PROBES.items():
            with self.subTest(key=key):
                receipt = gate.sql_bodies.invocation_receipt(key, canonical, state)
                self.assertEqual(receipt["creationSqlstate"], "00000")
                self.assertEqual(receipt["query"], query)
                self.assertEqual(receipt["invocationSqlstate"], state)
                for rendering, code in ((digest("changed"), state), (canonical, "XXXXX")):
                    with self.assertRaises(AssertionError):
                        gate.sql_bodies.invocation_receipt(key, rendering, code)

    def test_routine_lookup_review_binds_both_texts_and_statement_kind(self):
        for kind, text in (("DropStmt", "DROP ROUTINE f()"), ("CallStmt", "CALL f()")):
            row = {"sql": text, "canonical": text + ";", "nativeNodeOrState": kind, "native": "accepted"}
            original = gate.routine_lookups([row])
            self.assertNotEqual(original, gate.routine_lookups([]))
            for field, value in (("canonical", text), ("sql", text.lower()), ("nativeNodeOrState", "SelectStmt")):
                with self.subTest(kind=kind, field=field):
                    self.assertNotEqual(original, gate.routine_lookups([{**row, field: value}]))
        unrelated = dict(row, nativeNodeOrState="DropStmt", sql="DROP TABLE t")
        self.assertEqual(gate.routine_lookups([unrelated]), gate.routine_lookups([]))

    def test_definition_receipts_bind_state_and_stored_catalog(self):
        gate_module = gate.definitions
        row = {"nativeNodeOrState": "CreateSeqStmt",
               "emptyCatalogContract": {"profile": "sqlean-pg16-sequence-ddl-v0.1"}}
        info = {"sqlstate": "00000", "catalogSha256": digest("catalog")}
        success = {"sourceSqlstate": "00000", "status": "valid", "initialDefinition": info}
        failure = {"sourceSqlstate": "42P01", "status": "invalid",
                   "initialDefinition": {"sqlstate": "42P01", "catalogSha256": None}}
        for receipt in (success, failure):
            gate_module.validate(receipt, row)
            for change in ({"sqlstate": "42883"}, {"catalogSha256": "x" * 64},
                           {"catalogSha256": None if receipt is success else digest("stored")}):
                with self.subTest(change=change), self.assertRaises(AssertionError):
                    gate_module.validate({**receipt, "initialDefinition": {
                        **receipt["initialDefinition"], **change}}, row)
            with self.assertRaises(AssertionError):
                gate_module.validate(receipt, {**row, "emptyCatalogContract": {}})

    def test_reviewed_definitions_bind_node_and_both_spellings(self):
        pairs = [("CreateSchemaStmt", "CREATE SCHEMA foo", "CREATE SCHEMA foo;")]
        original = gate.definitions.fingerprint(pairs)
        for i in range(3):
            changed = tuple(v + "x" if k == i else v for k, v in enumerate(pairs[0]))
            self.assertNotEqual(original, gate.definitions.fingerprint([changed]))

    def test_access_projections_bind_node_grantor_and_both_sql_hashes(self):
        import json
        access = gate.access
        row = {"nativeNodeOrState": "GrantStmt",
               "emptyCatalogContract": {"profile": "sqlean-pg16-object-privileges-v0.1"}}
        item = {"sqlstate": "00000", "catalogSha256": digest("catalog"), "skipped": False}
        result = {"sourceSqlstate": "00000", "status": "valid", "initialObject": item}
        access.validate(result, row)
        for change in ({"catalogSha256": None}, {"sqlstate": "42704"}, {"skipped": True}):
            with self.assertRaises(AssertionError):
                access.validate({**result, "initialObject": {**item, **change}}, row)
        with self.assertRaises(AssertionError):
            access.validate(result, dict(row, nativeNodeOrState="DropStmt"))
        # A different, well-formed digest must also fail the population check.
        receipts = [dict(result, node="GrantStmt", sqlSha256=digest(str(i)), canonicalSha256=digest("c" + str(i)))
                    for i in range(903)]
        pairs = sorted((r["sqlSha256"], r["canonicalSha256"], "GrantStmt", item) for r in receipts)
        with patch.object(access, "OBSERVATIONS", digest(json.dumps(pairs, sort_keys=True))):
            self.assertEqual(access.validate_observations(receipts[::-1]), 903)
            for change in ({"initialObject": dict(item, catalogSha256=digest("other"))},
                           {"canonicalSha256": digest("other")}, {"node": "AlterOwnerStmt"}):
                with self.assertRaises(AssertionError):
                    access.validate_observations([dict(receipts[0], **change), *receipts[1:]])
        with self.assertRaises(AssertionError):
            access.rights([], "owner", "someone_else", None, "usage", False)

    def test_implicit_acl_observer_preserves_column_and_public_identity(self):
        grant = {"grantee": None, "privilege": "select", "grantable": False}
        row = {"name": "pg_proc", "kind": "table", "column": None, "grantor": "sqlean_test", "rights": [grant]}
        changes = {"rows": [row, {**row, "column": "prosrc"}], "templates": []}
        objects, templates = gate.access.project({}, changes)
        self.assertEqual(len(objects), 2)
        self.assertFalse(templates)
        self.assertEqual({key[2] for key, _ in objects}, {None, "prosrc"})
        self.assertTrue(all(rights == [(None, "select", False)] for _, rights in objects))
        with self.assertRaises(AssertionError):
            gate.access.project({}, {"rows": [row, row], "templates": []})

    def test_foreign_wrapper_success_needs_a_stored_row(self):
        row = {"nativeNodeOrState": "CreateFdwStmt"}
        wrapper = {"name": "w", "owner": "sqlean_test", "handler": None, "validator": None,
                   "usage": True, "options": [["unit", "value"]]}
        info = {"changed": True, "skipped": False, "wrappers": [wrapper]}
        receipt = {"status": "valid", "foreign": info}
        gate.foreign.validate(receipt, row)
        for change in ({"changed": False}, {"skipped": True}, {"wrappers": []},
                       {"wrappers": [dict(wrapper, owner="other")]},
                       {"wrappers": [dict(wrapper, handler=["handler"])]}):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                gate.foreign.validate({**receipt, "foreign": {**info, **change}}, row)

    def test_disconnected_replication_needs_both_forms_and_inventory_change(self):
        module = gate.replication
        sql = "CREATE SUBSCRIPTION s CONNECTION '' PUBLICATION p WITH (connect=false)"
        row = {"sql": sql, "canonical": sql + ";", "nativeNodeOrState": "CreateSubscriptionStmt",
               "emptyCatalogContract": {"profile": module.PROFILE}}
        info = {"sqlstate": "00000", "changed": True, "notices": ["disconnected"],
                "beforeSha256": module.INITIAL, "afterSha256": digest("stored")}
        receipt = {"sourceSqlstate": "00000", "replication": info}
        module.validate(receipt, row)
        for side in ("sql", "canonical"):
            with self.subTest(side=side), self.assertRaises(AssertionError):
                module.validate(receipt, {**row, side: sql.replace("false", "true")})
        for change in ({"notices": []}, {"beforeSha256": digest("other")}, {"afterSha256": module.INITIAL}):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                module.validate({**receipt, "replication": {**info, **change}}, row)


if __name__ == "__main__":
    unittest.main()
