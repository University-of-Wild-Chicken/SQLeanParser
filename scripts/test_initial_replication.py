"""Only independently reviewed local subscription failures and disconnected creation can run."""
import unittest

import check_initial_replication_cli as gate
import initial_local_inputs as standalone


class LocalReplicationTests(unittest.TestCase):
    def test_standalone_prerequisites_pin_both_forms_and_diagnostics(self):
        for kind, (source, canonical, code, reason) in standalone.PAIRS.items():
            contract = dict(profile=standalone.PROFILE, status="invalid", code="postgresql." + code)
            row = dict(nativeNodeOrState=kind, sql=source, canonical=canonical, emptyCatalogContract=contract)
            answer = dict(sqlstate=code, reason=reason)
            standalone.validate(row, {"standalone": [answer, answer]})
            for edit in (dict(sql=canonical), dict(canonical=source), dict(sql=source+" SELECT 1"),
                         dict(emptyCatalogContract={**contract, "code": "postgresql.42501"})):
                with self.assertRaises(AssertionError):
                    standalone.approved({**row, **edit})
            for bad in ([answer], [answer, {**answer, "reason": "wrong failure"}]):
                with self.assertRaises(AssertionError):
                    standalone.validate(row, {"standalone": bad})

    def test_modes_and_exclusions(self):
        for _, expected, source, canonical in gate.CASES:
            mode = gate.local_mode(source)
            self.assertEqual(mode, gate.local_mode(canonical))
            if mode:
                self.assertEqual(expected, "00000" if mode == "synthetic" else "42601")
                for text in (source, canonical):
                    self.assertIsNone(gate.local_mode(text + "; SELECT 1"))
                    self.assertIsNone(gate.local_mode(text + " WITH (connect=true)"))
        prefix = "CREATE SUBSCRIPTION demo CONNECTION "
        for rest in ("'port=-1' PUBLICATION remote",
                     "'host=localhost' PUBLICATION remote",
                     "'testconn' PUBLICATION remote WITH (enabled=true)",
                     "'dbname=missing' PUBLICATION remote WITH (slot_name=none,enabled=false,create_slot=false)",
                     "'dbname=missing' PUBLICATION remote WITH (slot_name=other)",
                     "'dbname=missing password=synthetic_only' PUBLICATION remote WITH (connect=true)",
                     "'dbname=missing password=another_fixture' PUBLICATION remote WITH (connect=false)"):
            self.assertIsNone(gate.local_mode(prefix + rest))
            self.assertFalse(gate.disconnected(prefix + rest))

    def test_rejection_receipts(self):
        for node, code, source, canonical in gate.CASES:
            if gate.local_mode(source) not in ("malformed", "slot-conflict"):
                continue
            row = {"sql": source, "canonical": canonical, "nativeNodeOrState": node,
                   "emptyCatalogContract": {"profile": gate.PROFILE}}
            info = dict(gate.expected_receipt(node, code), beforeSha256=gate.INITIAL, afterSha256=gate.INITIAL)
            receipt = {"sourceSqlstate": code, "replication": info}
            gate.validate(receipt, row)
            with self.assertRaises(AssertionError):
                gate.validate(receipt, {**row, "canonical": canonical + " SELECT 1"})
            with self.assertRaises(AssertionError):
                gate.validate({**receipt, "sourceSqlstate": "25001",
                               "replication": {**info, "sqlstate": "25001"}}, row)
