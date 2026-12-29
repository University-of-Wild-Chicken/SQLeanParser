"""Check that a conditional SQL result cannot hide a caller or a failed type."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from sql_family_context import context, invocation, unbound


class FamilyContextTests(unittest.TestCase):
    def setUp(self):
        integer, date, text = [dict(types=[t], expectedRecord=None) for t in ("integer", "date", "text")]
        self.partition = dict(count=3, validCount=2, accepted=[integer, date],
                              refutations=[dict(call=text, cause="operator+", sqlstate="42883")])
        self.family = dict(broadVectors=[integer, date, text], vectors=[integer], broadDecisions=self.partition,
                           symbolicBody={"tokens": [["offset", 1, 1]]})
        self.scope = dict(schema="public", domain="broad", policy="partitioned", count=3, admitted=2, refused=1)

    def test_every_vector_has_exactly_one_result(self):
        self.assertEqual(context(self.family), self.scope)
        for key, values in (("refutations", []),
                            ("accepted", self.partition["accepted"] * 2),
                            ("accepted", list(reversed(self.partition["accepted"])))):
            with patch.dict(self.partition, {key: values}), self.assertRaises(AssertionError):
                context(self.family)
        refusal, = self.partition["refutations"]
        for change in (dict(call=self.partition["accepted"][1]), dict(sqlstate="00000"), dict(cause="")):
            with patch.dict(refusal, change), self.assertRaises(AssertionError):
                context(self.family)

    def test_unique_types_even_when_descriptors_differ(self):
        # Both lists reference the same call. Changing its types in both
        # places cannot make the duplicate an independent obligation.
        with patch.dict(self.partition["accepted"][0], types=["date"], expectedRecord=[]), self.assertRaises(AssertionError):
            context(self.family)

    def test_summary_retains_only_unbound_caller(self):
        caller = dict(contract="unsupported", diagnostic="routine_polymorphic_invocation")
        self.assertIs(unbound(caller), caller)
        forms = dict(source=self.family, canonical=deepcopy(self.family))
        row = dict(contract="valid", familyContext=self.scope,
                   invocationContract=caller, initialPolymorphicFamily=forms)
        self.assertEqual(unbound(row), caller)
        for field, value in (("policy", "uniform"), ("admitted", 3), ("schema", "pg_catalog")):
            with patch.dict(self.scope, {field: value}), self.assertRaises(AssertionError):
                unbound(row)
        forms["canonical"]["broadDecisions"]["accepted"].pop()
        with self.assertRaises(AssertionError):
            unbound(row)

    def test_caller_is_still_required(self):
        common = dict(assurance="declarative", profile="routine", stage="sql-body")
        pending = dict(**common, status="unsupported", evidence="none", polymorphicFamily=self.family,
                       diagnostic={"code": "routine_polymorphic_invocation"},
                       staticContract=dict(kind="polymorphic", specialization={"callerSupplied": False}))
        body = dict(**common, status="valid", evidence="declarative-derivation", familyContext=self.scope,
                    invocationAssurance=pending, externalConditions=["broadDecisions.accepted"],
                    polymorphicOperators={"operation": ["offset", 1, 1]})
        self.assertEqual(invocation(body), pending)
        with patch.dict(pending, status="valid"), self.assertRaises(AssertionError):
            invocation(body)
        with patch.dict(body, externalConditions=[]), self.assertRaises(AssertionError):
            invocation(body)
        with patch.dict(body["polymorphicOperators"], operation=["offset", 1, 2]), self.assertRaises(AssertionError):
            invocation(body)

    def test_summary_checks_all_rows_and_totals(self):
        from summarize_postgresql_typed_coverage import check_initial_sql_families

        legacy = dict(contract="unsupported", diagnostic="routine_polymorphic_invocation",
                      initialCreationContract={form: dict(status="valid") for form in ("source", "canonical")})
        row = dict(contract="valid", familyContext=self.scope,
                   invocationContract=dict(contract=legacy["contract"], diagnostic=legacy["diagnostic"]),
                   initialCreationContract=legacy["initialCreationContract"],
                   initialPolymorphicFamily=dict(source=self.family, canonical=self.family))
        self.assertEqual(check_initial_sql_families(dict(definitions=[legacy] * 90)), 90)
        totals = dict(partitioned=90, count=270, admitted=180, refused=90)
        report = dict(definitions=[row] * 90, initialFamilyContexts=totals)
        self.assertEqual(check_initial_sql_families(report), 90)
        with patch.dict(totals, refused=89), self.assertRaises(AssertionError):
            check_initial_sql_families(report)
        with patch.dict(report, definitions=[row] * 89 + [legacy]), self.assertRaises(AssertionError):
            check_initial_sql_families(report)


class EntryTests(unittest.TestCase):
    def setUp(self):
        common = dict(profile="sqlean-pg16-routine-body-v0.1", stage="sql-body", assurance="declarative")
        proof = dict(kind="polymorphic", rule="missing-range", specialization=dict(schema="app", callerSupplied=False),
                     conditions=["unchanged"], obligations=["initial"], derivation=dict(relation="not_here"))
        self.pending = dict(**common, status="unsupported", evidence="none", staticContract=proof,
                            diagnostic=dict(code="routine_polymorphic_invocation"))
        self.site = dict(rule="missing-range", schema="app", installation="supplied-schema",
                         relation="not_here", sqlstate="42P01")
        self.doc = dict(**common, status="invalid", evidence="none", diagnostic=dict(code="postgresql.42P01"),
                        externalConditions=["initial"], polymorphicEntry=self.site, invocationAssurance=self.pending)

    def test_binding_independent_failure(self):
        self.assertEqual(invocation(self.doc), self.pending)
        for change in (dict(relation="other"), dict(sqlstate="42703"), dict(schema="public"),
                       dict(rule="projection"), dict(installation="initial")):
            with patch.dict(self.site, change), self.assertRaises(AssertionError):
                invocation(self.doc)
        with patch.dict(self.doc, familyContext={}), self.assertRaises(AssertionError):
            invocation(self.doc)
        with patch.dict(self.pending, status="invalid"), self.assertRaises(AssertionError):
            invocation(self.doc)

    def test_creation_and_first_use_have_different_states(self):
        creation = dict(stage="sql-creation", status="invalid", diagnostic=dict(code="postgresql.3F000"))
        self.doc["creationAssurance"] = creation
        original = invocation(self.doc)
        self.assertEqual(original["creationAssurance"], creation)
        self.assertNotIn("staticContract", original)
        for code in ("postgresql.42P01", "postgresql.42704"):
            with patch.dict(creation["diagnostic"], code=code), self.assertRaises(AssertionError):
                invocation(self.doc)

    def test_assumed_registration_requires_separate_scope(self):
        self.site["installation"] = "assumed"
        with self.assertRaises(AssertionError):
            invocation(self.doc)
        self.doc["externalConditions"] = ["no registration inventory"]
        self.assertEqual(invocation(self.doc), self.pending)
        with patch.dict(self.doc, creationAssurance={}), self.assertRaises(AssertionError):
            invocation(self.doc)
