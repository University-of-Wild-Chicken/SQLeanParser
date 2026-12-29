"""Mutation checks for dynamic body reports in declaration and literal replay."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from plpgsql_dynamic_context import command_caller


class DynamicEntryTests(unittest.TestCase):
    def setUp(self):
        self.queries = [dict(tables=[], plpgsqlCommandText=sql, plpgsqlInitialCatalog=True)
                        for sql in ("SELECT 3 AS a", "SELECT 7 AS a")]
        common = dict(profile="sqlean-pg16-routine-body-v0.1", stage="plpgsql-body", assurance="declarative")
        self.entry = dict(kind="dynamic", policy="supplied-bindings", installation="temporary",
                          schema="pg_temp", rule="prepare", bindings=deepcopy(self.queries))
        self.plan = dict(kind="dynamic", rule="prepare", stage="conditional-plpgsql-body",
                         inputs=[{"name": "q", "type": "text"}], conditions=["input"], obligations=["fresh-session"],
                         specialization=dict(schema="pg_temp", initialCatalog=True, callerSupplied=False))
        self.caller = dict(**common, status="unsupported", diagnostic={"code": "plpgsql_dynamic_sql"},
                           evidence="none", staticContract=self.plan)
        self.body = dict(**common, status="valid", evidence="declarative-derivation",
                         externalConditions=["stock"], commandContext=self.entry, invocationAssurance=self.caller)

    def test_scope_is_exact(self):
        self.assertEqual(command_caller(self.body, self.queries), self.caller)
        for requested in (None, [], self.queries[:1], self.queries[::-1], self.queries * 2):
            with self.subTest(requested=requested), self.assertRaises(AssertionError):
                command_caller(self.body, requested)
        with patch.dict(self.entry, bindings=[]), self.assertRaises(AssertionError):
            command_caller(self.body, [])

    def test_nothing_claimed_about_actual_text(self):
        with patch.dict(self.caller, status="valid"), self.assertRaises(AssertionError):
            command_caller(self.body, self.queries)
        with patch.dict(self.plan["specialization"], callerSupplied=True), self.assertRaises(AssertionError):
            command_caller(self.body, self.queries)
        with patch.dict(self.body, dynamicCommandBinding="argument"), self.assertRaises(AssertionError):
            command_caller(self.body, self.queries)

    def test_installed_schema_and_assurance(self):
        for change in (dict(schema="public"), dict(installation="supplied-schema"), dict(rule="discard")):
            with patch.dict(self.entry, change), self.assertRaises(AssertionError):
                command_caller(self.body, self.queries)
        with patch.dict(self.body, status="checked"), self.assertRaises(AssertionError):
            command_caller(self.body, self.queries)

    def test_full_environment_required(self):
        bindings = self.entry["bindings"]
        for change in (dict(plpgsqlInitialCatalog=False), dict(tables=[{}]), dict(plpgsqlCommandText=None),
                       dict(plpgsqlCommandSecondArgument=False), dict(extra=True)):
            with patch.dict(bindings[1], change), self.assertRaises(AssertionError):
                command_caller(self.body, bindings)

    def test_types_in_actual_and_requested_inputs(self):
        bindings = self.entry["bindings"]
        self.plan["specialization"]["initialCatalog"] = False
        with patch.dict(bindings[0], plpgsqlInitialCatalog=1), self.assertRaises(AssertionError):
            command_caller(self.body, bindings)
        self.plan["inputs"].append({"name": "run", "type": "boolean"})
        for env in bindings:
            env["plpgsqlCommandSecondArgument"] = True
        self.assertEqual(command_caller(self.body, deepcopy(bindings)), self.caller)
        requested = deepcopy(bindings)
        requested[0]["plpgsqlCommandSecondArgument"] = 1
        with self.assertRaises(AssertionError):
            command_caller(self.body, requested)
        for bad in (1, "true", None):
            with patch.dict(bindings[0], plpgsqlCommandSecondArgument=bad), self.assertRaises(AssertionError):
                command_caller(self.body, bindings)
        self.plan["inputs"][1]["type"] = "text"
        with self.assertRaises(AssertionError):
            command_caller(self.body, bindings)
        for env in bindings:
            env["plpgsqlCommandSecondArgument"] = "(integer)"
        self.assertEqual(command_caller(self.body, bindings), self.caller)
