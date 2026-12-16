"""Offline controls for the unchanged SELECT input regression population."""
from collections import Counter
import hashlib
import unittest

from check_select_literal_inputs_cli import agrees, candidate, registry


class SelectInputReplay(unittest.TestCase):
    def test_selection_is_lexical(self):
        for sql in ("SELECT '1'::integer", "select CAST('abc' AS TEXT)", "SELECT DATE '2000-01-01'",
                    "SELECT '1'::numeric UNION SELECT 'foo'", "SELECT JSONB '{}'"):
            self.assertTrue(candidate(sql), sql)
        for sql in ("SELECT 'abc'", "SELECT 1::int", "WITH t AS (SELECT '1'::int) SELECT * FROM t",
                    "SELECT CAST ('abc' AS TEXT)", " SELECT '1'::integer"):
            self.assertFalse(candidate(sql), sql)

    def test_fixed_cohort_and_native_states(self):
        rows = registry()
        self.assertEqual(Counter(rows.values()), {
            ("00000", "valid"): 719, ("00000", "unsupported"): 31,
            ("22P02", "invalid"): 39, ("22P02", "unsupported"): 1,
            ("42P21", "invalid"): 1, ("22003", "invalid"): 4, ("22023", "invalid"): 2,
            ("22007", "invalid"): 11, ("22007", "unsupported"): 33,
            ("22008", "invalid"): 10, ("22008", "unsupported"): 2,
            ("22015", "invalid"): 24, ("22015", "unsupported"): 94,
        })
        for sql, state in (
                ("SELECT '3.4'::numeric UNION SELECT 'foo';", "22P02"),
                ("""select rank('adam'::text collate "C") within group (order by x collate "POSIX")
  from (values ('fred'),('jim')) v(x);""", "42P21")):
            self.assertEqual(rows[hashlib.sha256(sql.encode()).hexdigest()], (state, "invalid"))

    def test_only_matching_decisions_can_expand_a_deferred_input(self):
        ok = {"status": "valid", "code": None}
        bad = {"status": "invalid", "code": "postgresql.22P02"}
        gap = {"status": "unsupported", "code": "literal_input"}
        self.assertTrue(agrees("00000", "unsupported", ok))
        self.assertTrue(agrees("22P02", "unsupported", bad))
        self.assertTrue(agrees("22007", "unsupported", gap))
        self.assertFalse(agrees("22007", "unsupported", bad))
        self.assertFalse(agrees("22P02", "unsupported", ok))
        self.assertFalse(agrees("00000", "valid", gap))
        self.assertFalse(agrees("22P02", "invalid", gap))
        self.assertFalse(agrees("00000", "unsupported", bad))
        self.assertFalse(agrees("00000", "unsupported", {"status": "inconclusive", "code": "resource.fuel"}))
