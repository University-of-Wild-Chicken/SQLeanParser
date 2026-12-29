"""Checks for the isolation spec scanner, source slices and decision gate."""
import unittest

import audit_postgresql_isolation_statements as audit


class IsolationTests(unittest.TestCase):
    def test_global_session_permutation_and_empty(self):
        source = '''# setup { ignored; }
setup { SELECT 'É;'; SELECT $$#;$$; }
teardown { DROP TABLE t }
session "name""{#}" setup { BEGIN; }
step "setup" { -- text; #
    SELECT 1 /*;*/ }
step empty {    }
teardown { ROLLBACK; }
session b step s { SELECT 2 }
permutation "setup" empty s ("setup" notices 1, *)
permutation s empty "setup"
'''
        count, rows, empty = audit.extract("a.spec", source)
        self.assertEqual(count, 7)
        self.assertEqual([(e["block"], e["step"]) for e in empty], [(5, "empty")])
        self.assertEqual([r["ordinal"] for r in rows], list(range(1, 8)))
        self.assertEqual([r["line"] for r in rows], [2, 2, 3, 4, 6, 8, 9])
        self.assertEqual([r["statementInBlock"] for r in rows], [1, 2, 1, 1, 1, 1, 1])
        self.assertEqual([r["session"] for r in rows], [None] * 3 + ['name"{#}'] * 3 + ["b"])
        self.assertEqual([r["step"] for r in rows], [None] * 4 + ["setup", None, "s"])
        self.assertEqual([r["sql"] for r in rows],
                         ["SELECT 'É;';", "SELECT $$#;$$;", "DROP TABLE t", "BEGIN;",
                          "SELECT 1 /*;*/", "ROLLBACK;", "SELECT 2"])
        for r in rows:
            self.assertEqual(r["sql"], source[r["startChar"]:r["endChar"]])

    def test_reject_unaccounted_sql(self):
        for tail in ('{ SELECT 2 }', 'step x { SELECT 1', 'step x { SELECT \'}\'; }',
                     'permutation s step x { SELECT 1 }', 'step "x\n" { }', 'step x { \\i copied }'):
            with self.subTest(tail=tail), self.assertRaises(AssertionError):
                audit.extract("bad.spec", "session a step s { SELECT 1 } " + tail)

    def test_pinned_population(self):
        files, rows, empty = audit.inventory()
        self.assertEqual((len(files), len(rows), len(empty)), (124, 2339, 4))
        self.assertEqual(sum(not r["sql"].endswith(";") for r in rows), 17)
        self.assertEqual({r["source"] for r in rows}, set(files))
        self.assertEqual({r["kind"] for r in rows}, {"setup", "teardown", "step"})

    def test_decisions(self):
        row = dict(source="a", line=1, ordinal=1, syntax="typed", canonicalSyntax="typed",
                   native="accepted", nativeCanonical="accepted", sameAst=True, fixedPoint=True,
                   nodeOrState="SelectStmt", canonicalNodeOrState="SelectStmt")
        for mode in audit.MODES:
            for suffix in ("", "Rendered"):
                row[mode+suffix] = "valid"
                row[mode+suffix+"Body"] = "valid"
                row[mode+suffix+"Reason"] = ""
        audit.require_decisions([row])
        for key, value in dict(native="rejected", syntax="typed-unavailable", sameAst=False,
                               canonicalNodeOrState="InsertStmt", canonicalSyntax="rejected",
                               default="unsupported", explicit="inconclusive", defaultBody="unsupported",
                               explicitRenderedBody="invalid", defaultRenderedReason="bad").items():
            with self.subTest(key=key), self.assertRaises(AssertionError):
                audit.require_decisions([dict(row, **{key: value})])


if __name__ == "__main__":
    unittest.main()
