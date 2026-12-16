"""Keep entry assumptions separate from registration and initial body decisions."""
from copy import deepcopy
import unittest

from summarize_postgresql_typed_coverage import conditional_bodies


class ConditionalBodyTests(unittest.TestCase):
    def setUp(self):
        self.pending = (b"population\tsource\tline\tsqlSha256\tcanonicalSha256\n"
                        b"sql-body\ta\t2\ts\tc\nplpgsql-body\ta\t2\ts\tc\n")
        family = {"outputShape": {"resultTypes": ["anyelement"]}, "symbolicBody": {
            "scope": "On entry", "discarded": False, "tokens": ["input:1"]}}
        self.sql = {"definitions": [{"contract": "unsupported", "source": "a", "line": 2,
                 "sqlSha256": "original", "serverSqlSha256": "s", "canonicalSha256": "c",
                 "initialPolymorphicFamily": {"source": family, "canonical": deepcopy(family)}}]}
        body = {"status": "unsupported", "independentBody": {"stage": "on-entry", "sqlstate": "42804"}}
        self.pl = {"definitions": [{"source": "a", "line": 2, "sqlSha256": "s",
                   "nativeDefinition": {"canonicalSha256": "c"},
                   "initialBodyContract": {"source": body, "canonical": deepcopy(body)}}]}

    def test_language_and_server_sql_identify_distinct_obligations(self):
        result = conditional_bodies(self.pending, self.sql, self.pl)
        self.assertEqual(result["stages"], {"after-binding": 1, "on-entry": 1})
        self.assertEqual(result["occurrences"][1]["judgment"]["sqlstate"], "42804")

    def test_output_shape_alone_cannot_discharge_symbolic_values(self):
        for value in [None, {}, {"tokens": [], "discarded": False, "scope": "entry"},
                      {"tokens": ["input:1"], "discarded": False, "scope": " "},
                      {"tokens": ["input:1"], "discarded": 0, "scope": "entry"}]:
            pair = self.sql["definitions"][0]["initialPolymorphicFamily"]
            for family in pair.values():
                family["symbolicBody"] = value
            with self.subTest(value=value), self.assertRaises(AssertionError):
                conditional_bodies(self.pending, self.sql, self.pl)

    def test_changed_or_unmatched_evidence_is_rejected(self):
        for pending in [self.pending.replace(b"\t2", b"\t3"), self.pending.replace(b"\tc", b"\td"),
                        self.pending.split(b"plpgsql-body")[0], self.pending + b"sql-body\ta\t2\ts\tc\n"]:
            with self.assertRaises((AssertionError, KeyError)):
                conditional_bodies(pending, self.sql, self.pl)
        self.pl["definitions"][0]["initialBodyContract"]["canonical"]["independentBody"]["sqlstate"] = "00000"
        with self.assertRaises(AssertionError):
            conditional_bodies(self.pending, self.sql, self.pl)
