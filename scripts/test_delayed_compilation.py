"""Mutation checks for the separation of validator and compilation judgments."""
from copy import deepcopy
import unittest

from check_plpgsql_delayed_compilation_cli import PL, prior_entry, verify_row


class DelayedCompilationTests(unittest.TestCase):
    key = (PL, 3025)

    def setUp(self):
        code = "postgresql.42601"
        prior = dict(status="unsupported", stage="plpgsql-body", diagnostic={"code": "plpgsql_cursor_binding"})
        self.body = dict(status="invalid", evidence="none", stage="plpgsql-body",
                         externalConditions=["stock compiler"], diagnostic={"code": code},
                         compileFailure=dict(stage="compilation", deferredRegistration="valid",
                                             validator=code, firstCompilation=code),
                         conditionalEntry=prior, independentBody={"stage": "compilation"},
                         creationAssurance={"status": "invalid"})
        self.row = {"initialBodyContract": {form: deepcopy(self.body) for form in ("source", "canonical")},
                    "nativeDefinition": {"sourceSqlstate": "42601", "canonicalSqlstate": "42601"},
                    "emptyCatalogContract": prior}

    def test_distinct_entry(self):
        verify_row(self.key, self.row)
        self.assertEqual(prior_entry(self.key, self.body)["status"], "unsupported")
        self.row["initialBodyReplay"] = {}
        with self.assertRaises(AssertionError):
            verify_row(self.key, self.row)

    def test_mismatched_evidence(self):
        for field in ("deferredRegistration", "validator", "firstCompilation", "stage"):
            row = deepcopy(self.row)
            row["initialBodyContract"]["canonical"]["compileFailure"][field] = "changed"
            with self.subTest(field=field), self.assertRaises(AssertionError):
                verify_row(self.key, row)

    def test_unsupported_when_unbound(self):
        with self.assertRaises(AssertionError):
            prior_entry((PL, 4752), self.body)
        self.body["conditionalEntry"]["status"] = "valid"
        with self.assertRaises(AssertionError):
            prior_entry(self.key, self.body)
