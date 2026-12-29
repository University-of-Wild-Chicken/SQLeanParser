"""Tests for comparisons across typed, registration, body and invocation stages."""

import csv
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import audit_cli_literal_contexts as audit


class LiteralReplay(unittest.TestCase):
    identity = ("statement", "ast", "canonical")
    done = audit.project({"static": {"status": "valid"}})
    open_body = audit.project({"static": {"status": "valid", "bodyAssurance": {
        "status": "unsupported", "diagnostic": {"code": "plpgsql_dynamic_sql"}}}})
    conditional = audit.project({"static": {"status": "valid", "bodyAssurance": {
        "status": "valid", "invocationAssurance": {
            "status": "unsupported", "diagnostic": {"code": "plpgsql_dynamic_sql"}}}}})

    def run_pair(self, previous, current, reviewed=None):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            opts = SimpleNamespace(prior_binary=Path(__file__), changes=directory / "changes.tsv",
                                   reviewed_bindings=None, jobs=1)
            if reviewed is not None:
                opts.reviewed_bindings = directory / "reviewed.tsv"
                fields = audit.DETAIL[:5] + ["profile", "stage", "before", "priorReason", "after", "reason",
                                             "priorReportSha256", "reportSha256"]
                audit.write_table(opts.reviewed_bindings, fields, reviewed)
            with patch.object(audit, "readings", return_value=[("script", *previous)]):
                result = audit.transitions(opts, None, [], {"script": current})
            with opts.changes.open() as f:
                return result, list(csv.DictReader(f, delimiter="\t"))

    def typed(self, record):
        return "typed", [(self.identity, self.done, record)]

    def test_conditional_body_does_not_resolve_the_caller(self):
        summary, rows = self.run_pair(self.typed(self.open_body), self.typed(self.conditional))
        self.assertEqual(summary["changedStatements"], 1)
        self.assertEqual(summary["profiles"]["fresh"], {"unchanged": 1})
        self.assertEqual([(r["profile"], r["stage"], r["before"], r["after"]) for r in rows],
                         [("explicit", "body", "unsupported", "valid"),
                          ("explicit", "bodyInvocation", "", "unsupported")])

    def test_ordinal_disambiguates_repeated_statements(self):
        old = self.typed(self.open_body)[1][0]
        new = self.typed(self.conditional)[1][0]
        summary, rows = self.run_pair(("typed", [old, old]), ("typed", [old, new]))
        self.assertEqual(summary["typedStatements"], 2)
        self.assertEqual({r["ordinal"] for r in rows}, {"2"})

    def test_first_typed_tree_is_counted_once(self):
        summary, rows = self.run_pair(("typed-unavailable", []), self.typed(self.done))
        self.assertEqual(summary["newlyTyped"], 1)
        self.assertEqual([r["before"] for r in rows], ["typed-unavailable"] * 2)

    def test_removed_stage_or_changed_decision_is_rejected(self):
        for old, new, error in [
            (self.conditional, self.done, "lost stage"),
            (self.done, audit.project({"static": {"status": "invalid"}}), "changed prior decision"),
            (self.done, audit.project({"static": {"status": "valid", "columns": []}}), "report drift"),
        ]:
            with self.subTest(error=error), self.assertRaisesRegex(AssertionError, error):
                self.run_pair(self.typed(old), self.typed(new))

    def test_lost_syntax_or_ast_drift_is_rejected(self):
        for new in [("typed-unavailable", []), ("typed", [(("statement", "other", "canonical"),
                                                          self.done, self.done)])]:
            with self.subTest(new=new), self.assertRaises(AssertionError):
                self.run_pair(self.typed(self.done), new)

    def test_inferred_binding_review_must_match_both_reports_exactly(self):
        old = audit.project({"static": {"status": "invalid", "diagnostic": {"code": "parameter_binding"}}})
        row = ["script", 1, *self.identity, "explicit", "outer", "invalid", "parameter_binding",
               "valid", "", old[4], self.done[4]]
        pair = self.typed(old), self.typed(self.done)
        summary, _ = self.run_pair(*pair, reviewed=[row])
        self.assertEqual(summary["profiles"]["explicit"], {"outer/invalid/valid": 1})
        for review in [None, [], [row, row], [row[:-1] + ["other"]], [row[:-2] + ["other", row[-1]]]]:
            with self.subTest(review=review), self.assertRaises(AssertionError):
                self.run_pair(*pair, reviewed=review)
        with self.assertRaisesRegex(AssertionError, "unused binding review"):
            self.run_pair(pair[1], pair[1], reviewed=[row])
        other = audit.project({"static": {"status": "invalid", "diagnostic": {"code": "postgresql.42883"}}})
        with self.assertRaisesRegex(AssertionError, "changed prior decision"):
            self.run_pair(self.typed(other), pair[1], reviewed=[row[:8] + [other[1], *row[9:11], other[4], row[-1]]])


if __name__ == "__main__":
    unittest.main()
