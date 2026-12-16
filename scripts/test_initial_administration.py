"""Ensure that a changed command, SQLSTATE or stored effect cannot inherit a receipt."""
import json
import unittest
from unittest.mock import patch

import check_initial_administration_cli as gate


class AdministrationTests(unittest.TestCase):
    def setUp(self):
        stock = patch.multiple(gate.stock, COUNTS={}, REVIEWED=gate.fingerprint([]), OBSERVATIONS=gate.sha("[]"))
        stock.start()
        self.addCleanup(stock.stop)
        self.node = "ReindexStmt"
        self.sql = "REINDEX INDEX pg_class_oid_index"
        self.canonical = 'REINDEX INDEX "pg_class_oid_index";'
        self.row = {"native": "accepted", "nativeNodeOrState": self.node, "sql": self.sql,
                    "canonical": self.canonical, "emptyCatalogContract": {"profile": gate.PROFILE, "status": "valid"}}
        self.protected = dict(self.row, nativeNodeOrState="DropStmt", sql="DROP TABLE pg_description;",
                              canonical='DROP TABLE "pg_description";', emptyCatalogContract={
                                  "profile": gate.PROFILE, "status": "invalid", "code": "postgresql.42501"})
        self.effect = {"maintenance": {"action": "reindex index", "target": "pg_class_oid_index"}}
        self.receipt = {"node": self.node, "status": "valid", "sqlSha256": gate.sha(self.sql),
                        "canonicalSha256": gate.sha(self.canonical), "sourceSqlstate": "00000",
                        "canonicalSqlstate": "00000", "initialAdministration": {
                            "sqlstate": "00000", "effect": self.effect, "tag": "REINDEX"}}

    def test_exact_target_and_operation(self):
        for q in (self.sql, self.canonical):
            self.assertEqual(gate.reviewed_effect(self.node, q), self.effect)
            with self.assertRaisesRegex(AssertionError, "wrong target or action"):
                gate.observe(None, self.node, q, {"maintenance": {
                    "action": "reindex table", "target": "pg_class"}}, "REINDEX")
        self.assertEqual(gate.reviewed_effect("VacuumStmt", 'VACUUM ("full") "pg_class";'),
                         {"maintenance": {"action": "vacuum full", "target": "pg_class"}})
        self.assertEqual(gate.reviewed_effect("DropdbStmt", 'DROP DATABASE IF EXISTS "d_other" WITH (FORCE);'),
                         {"absentDatabase": {"name": "d_other"}})

    def test_authorization_binds_command_and_both_spellings(self):
        identity = gate.fingerprint([(self.node, self.sql, self.canonical)])
        with patch.multiple(gate, COUNTS={self.node: 1}, REVIEWED=identity,
                            SPACE_COUNTS={}, SPACE_REVIEWED=gate.fingerprint([])):
            self.assertEqual(gate.authorize([self.protected, self.row]), {self.sql: self.node, self.canonical: self.node})
            for edit in (dict(sql=self.sql + " "), dict(canonical=self.sql), dict(nativeNodeOrState="VacuumStmt"),
                         dict(emptyCatalogContract={"profile": "elsewhere"})):
                with self.assertRaises(AssertionError):
                    gate.authorize([self.protected, {**self.row, **edit}])

    def test_protected_pair_is_checked_separately_and_excluded_from_execution(self):
        empty = gate.fingerprint([])
        with patch.multiple(gate, COUNTS={}, REVIEWED=empty, SPACE_COUNTS={}, SPACE_REVIEWED=empty):
            self.assertEqual(gate.authorize([self.protected]), {})
            for rows in ([], [self.protected] * 2, [dict(self.protected, canonical="DROP TABLE pg_type;")]):
                with self.assertRaisesRegex(AssertionError, "protected table pair changed"):
                    gate.authorize(rows)

    def test_exact_receipt(self):
        gate.validate(self.receipt, self.row)
        for edit in (dict(status="invalid"), dict(canonicalSqlstate="42P01"), dict(initialAdministration={}),
                     dict(node="VacuumStmt")):
            with self.assertRaises(AssertionError):
                gate.validate({**self.receipt, **edit}, self.row)
        item = self.receipt["initialAdministration"]
        key = (self.receipt["sqlSha256"], self.receipt["canonicalSha256"], self.node, item)
        with patch.multiple(gate, COUNTS={self.node: 1}, OBSERVATIONS=gate.sha(json.dumps([key], sort_keys=True)),
                            SPACE_COUNTS={}, SPACE_OBSERVATIONS=gate.sha("[]")):
            self.assertEqual(gate.validate_observations([self.receipt]), 1)
            self.effect["maintenance"]["target"] = "pg_class"
            with self.assertRaises(AssertionError):
                gate.validate_observations([self.receipt])

    def test_tablespace_cohort(self):
        node = "RenameStmt"
        q = "ALTER TABLESPACE t RENAME TO u"
        c = 'ALTER TABLESPACE "t" RENAME TO "u";'
        row = dict(self.row, nativeNodeOrState=node, sql=q, canonical=c,
                   emptyCatalogContract={"profile": gate.PROFILE, "status": "invalid", "code": "postgresql.42704"})
        item = {"sqlstate": "42704", "tablespaces": ["pg_default", "pg_global"]}
        receipt = dict(node=node, status="invalid", sqlSha256=gate.sha(q), canonicalSha256=gate.sha(c),
                       sourceSqlstate="42704", canonicalSqlstate="42704", initialAdministration=item)
        gate.validate(receipt, row)
        self.assertFalse(gate.is_space(node, "ALTER DATABASE t RENAME TO u"))
        with patch.multiple(gate, COUNTS={}, REVIEWED=gate.fingerprint([]), OBSERVATIONS=gate.sha("[]"),
                            SPACE_COUNTS={node: 1}, SPACE_REVIEWED=gate.fingerprint([(node, q, c)]),
                            SPACE_OBSERVATIONS=gate.sha(json.dumps([(gate.sha(q), gate.sha(c), node, item)],
                                                                   sort_keys=True))):
            self.assertEqual(gate.authorize([self.protected, row]), {q: node, c: node})
            for edit in (dict(canonical=q), dict(sql=c), dict(nativeNodeOrState="AlterOwnerStmt")):
                with self.assertRaises(AssertionError):
                    gate.authorize([self.protected, {**row, **edit}])
            self.assertEqual(gate.validate_observations([receipt]), 1)
            item["tablespaces"].append("t")
            with self.assertRaises(AssertionError):
                gate.validate_observations([receipt])
            with self.assertRaises(AssertionError):
                gate.validate(receipt, row)

    def test_tablespace_guard(self):
        for sql in ("CREATE TABLESPACE x LOCATION '/unverified'", "CREATE TABLESPACE x OWNER y LOCATION ''"):
            for code in ("42P17", "42939", "00000"):
                with self.assertRaises(AssertionError):
                    gate.early_space_error("CreateTableSpaceStmt", sql, code)
        for sql in ("DROP TABLESPACE pg_default", 'DROP TABLESPACE "pg_global";', "DROP TABLESPACE IF EXISTS x"):
            with self.assertRaises(AssertionError):
                gate.early_space_error("DropTableSpaceStmt", sql, "42704")

    def test_stock_package_cohort(self):
        node = "CreateExtensionStmt"
        q, c = "CREATE EXTENSION hstore;", 'CREATE EXTENSION "hstore";'
        row = dict(self.row, nativeNodeOrState=node, sql=q, canonical=c)
        item = {"sqlstate": "00000", "installation": gate.stock.INPUTS, "tag": "CREATE EXTENSION",
                "effect": {"extension": {"installed": [{"name": "hstore", "version": "1.8"}]}},
                "evidence": {"hstore": [10, "member_digest"]}}
        receipt = dict(self.receipt, node=node, sqlSha256=gate.sha(q), canonicalSha256=gate.sha(c),
                       initialAdministration=item)
        empty = gate.fingerprint([])
        digest = gate.sha(json.dumps([(gate.sha(q), gate.sha(c), node, item)], sort_keys=True))
        with patch.multiple(gate, COUNTS={}, REVIEWED=empty, OBSERVATIONS=gate.sha("[]"),
                            SPACE_COUNTS={}, SPACE_REVIEWED=empty, SPACE_OBSERVATIONS=gate.sha("[]")), \
                patch.multiple(gate.stock, COUNTS={node: 1}, REVIEWED=gate.fingerprint([(node, q, c)]),
                               OBSERVATIONS=digest):
            self.assertEqual(gate.authorize([self.protected, row]), {q: node, c: node})
            for edit in (dict(sql=c), dict(canonical=q), dict(nativeNodeOrState="LoadStmt")):
                with self.assertRaises(AssertionError):
                    gate.authorize([self.protected, {**row, **edit}])
            gate.validate(receipt, row)
            self.assertEqual(gate.validate_observations([receipt]), 1)
            for changed in ({"installation": "drift"}, {"evidence": {}}, {"tag": "LOAD"},
                            {"effect": {"extension": {"installed": []}}}):
                with self.assertRaises(AssertionError):
                    gate.validate_observations([dict(receipt, initialAdministration={**item, **changed})])

    def test_stock_package_guard(self):
        for q in ("LOAD 'test_oat_hooks'", "LOAD '$libdir/auto_explain.so'"):
            self.assertTrue(gate.stock.applies("LoadStmt", q))
        for q in ("LOAD '/unverified/plpgsql.so'", "LOAD '$libdir/unreviewed'", "LOAD 'plpgsql'; SELECT 1",
                  "LOAD 'other'", "LOAD '$libdir/../plpgsql'"):
            self.assertFalse(gate.stock.applies("LoadStmt", q))
            with self.assertRaisesRegex(AssertionError, "unreviewed"):
                gate.stock.probe(None, "LoadStmt", q, {}, "00000")
        for q in ("CREATE EXTENSION unknown", "CREATE EXTENSION plpgsql; SELECT 1",
                  "CREATE EXTENSION cube SCHEMA custom"):
            self.assertFalse(gate.stock.applies("CreateExtensionStmt", q))
