"""Mutation tests for the frozen relation audit and the source/renderer comparisons."""
import copy
import hashlib
import json
import unittest
from unittest.mock import patch

import check_initial_relation_audit_cli as gate


class RelationAuditTests(unittest.TestCase):
    def setUp(self):
        # The last accepted query is unrelated. Its hash belongs to the input
        # population but it must never reach the Parse/Describe replay.
        catalog = "sqlean-pg16-system-catalog-v0.1"
        self.prior = {"profile": "sqlean-basic-select-v0.37", "status": "invalid", "code": "relation_binding"}
        described = {"status": "described", "parameters": [], "columns": [["n", "integer"]]}
        self.native = [described, {"status": "prepare_error", "sqlstate": "42703"},
                       {"status": "prepare_error", "sqlstate": "42P01"}, described]
        commands = [
            ("SELECT 1 AS n FROM pg_type", {"profile": catalog, "status": "valid"}),
            ("SELECT bad FROM pg_proc", {"profile": catalog, "status": "invalid", "code": "postgresql.42703"}),
            ("SELECT * FROM missing", self.prior),
            ("SELECT 1 AS n FROM pg_depend", {"profile": catalog, "status": "unsupported",
                                              "code": "system_catalog_snapshot"}),
            ("SELECT 2", {"profile": "other", "status": "valid"}),
        ]
        rows = [{"sql": q, "canonical": q + ";", "nativeNodeOrState": "SelectStmt", "native": "accepted",
                 "status": "typed", "emptyCatalogContract": c} for q, c in commands]
        self.source = {"sourceCommit": gate.COMMIT, "nativeVersion": "160015|16.15 (test)",
                       "sha256": {"binary": gate.sha("parser"), "postgres": gate.sha("server")}, "rows": rows}
        keys = [gate.sha(q) for q, _ in commands]
        order = sorted(range(len(keys)), key=keys.__getitem__)
        selected = [i for i in order if i < len(self.native)]
        self.baseline = {
            "profiles": {"A": self.prior["profile"]}, "priorStatus": "invalid", "priorCode": "relation_binding",
            "observations": self.native, "observationIds": [selected],
            "sortedInputHashesSha256": gate.sha("".join(sorted(keys))),
            "pairHashesSha256": gate.sha("".join(keys[i] + gate.sha(rows[i]["canonical"]) for i in selected)),
            "acceptedBySourceHash": ["".join("A" if i in selected else "." for i in order)],
        }
        self.raw = json.dumps(self.baseline).encode()
        for mock in (patch.object(gate, "REFERENCE", hashlib.sha256(self.raw).hexdigest()),
                     patch.object(gate, "NATIVE", {"00000": 2, "42P01": 1, "42703": 1}),
                     patch.object(gate, "REGISTRY")):
            mock.start()
            self.addCleanup(mock.stop)
        gate.REGISTRY.read_bytes.return_value = self.raw
        self.vendored = gate.sha(json.dumps(self.source))
        self.report = {
            "parserSha256": gate.sha("parser"), "postgresSha256": gate.sha("server"), "serverVersion": 160015,
            "postgresCommit": gate.COMMIT, "registrySha256": gate.REFERENCE, "vendoredReportSha256": self.vendored,
            "sourceJsonSha256": gate.snapshot(self.source), "rows": [],
        }
        self.entries = {}
        self.receipts = {}
        for i in selected:
            row, obs = rows[i], self.native[i]
            self.entries[i] = (row, self.prior, obs)
            contract = row["emptyCatalogContract"]
            status = contract["status"]
            typed = dict(status=status, assurance="declarative", profile=contract["profile"], code=contract.get("code"),
                         evidence="declarative-derivation" if status == "valid" else "none",
                         columns=[["n", "int32"]] if status == "valid" else [])
            tiers = {"typed": typed}
            if contract != self.prior:
                tiers["contract"] = copy.deepcopy(typed)
                checked = {"valid": "checked", "invalid": "rejected", "unsupported": "unsupported"}[status]
                tiers["checked"] = dict(copy.deepcopy(typed), assurance="executable", status=checked,
                                        evidence="checker-acceptance" if status == "valid" else "none")
            with patch.object(gate, "observe", return_value=obs):
                receipt = gate.replay(None, {}, keys[i], self.entries[i], [tiers, copy.deepcopy(tiers)])
            self.receipts[i] = receipt
            self.report["rows"].append(receipt)

    def validate(self, report):
        return gate.validate(self.source, report, self.vendored)

    def test_exact_population_and_rendering(self):
        rows = self.source["rows"]
        self.assertEqual(len(gate.cohort(rows[::-1])), 4)
        self.assertEqual(len(gate.mismatches(rows)), 3)
        summary = self.validate(self.report)
        self.assertEqual((summary["matched"], summary["unsupported"], summary["corrected"]), (3, 1, 2))
        for mutation in (rows[:-1], rows + [rows[0]], [dict(rows[0], sql="SELECT 0"), *rows[1:]],
                         [dict(rows[0], canonical="SELECT 1 AS other;"), *rows[1:]],
                         [dict(rows[0], nativeNodeOrState="ExplainStmt"), *rows[1:]]):
            with self.assertRaises(AssertionError):
                gate.cohort(mutation)
        gate.REGISTRY.read_bytes.return_value = self.raw + b" "
        with self.assertRaises(AssertionError):
            gate.cohort(rows)

    def test_live_replay_requires_the_complete_current_rendering(self):
        archived = self.source["rows"]
        current = copy.deepcopy(archived)
        for row in current[:2]:
            row["canonical"] = row["canonical"].replace("SELECT", "select")
        mixed = [current[0], *archived[1:]]
        pairs = sorted((gate.sha(row["sql"]), row) for row in current[:4])
        with patch.object(gate, "BINDING_PAIRS", gate.pair_hash(pairs)):
            self.assertEqual(len(gate.registry(current)), 4)
            with self.assertRaises(AssertionError):
                gate.registry(archived)
            self.assertEqual(len(gate.registry(archived, allow_archived=True)), 4)
            for allow_archived in (False, True):
                with self.assertRaises(AssertionError):
                    gate.registry(mixed, allow_archived=allow_archived)

    def test_receipt_identity_and_native_observations(self):
        for key in ("registrySha256", "vendoredReportSha256", "parserSha256", "postgresSha256",
                    "sourceJsonSha256", "serverVersion", "postgresCommit"):
            with self.subTest(key=key), self.assertRaises(AssertionError):
                self.validate(dict(self.report, **{key: gate.sha("other")}))
        rows = self.report["rows"]
        for mutation in (rows[:-1], rows[::-1], [rows[0], *rows[:-1]]):
            with self.assertRaises(AssertionError):
                self.validate(dict(self.report, rows=mutation))
        for key in ("sqlSha256", "canonicalSha256", "sourceNative", "canonicalNative", "contract"):
            with self.subTest(key=key), patch.dict(self.receipts[1], {key: self.receipts[0][key]}):
                with self.assertRaises(AssertionError):
                    self.validate(self.report)

    def test_descriptor_and_tiers(self):
        receipt = self.receipts[0]
        for tier in ("contract", "typed", "checked"):
            for field, value in (("columns", [["wrong_alias", "int32"]]), ("columns", [["n", "bigint"]]),
                                 ("status", "unsupported"), ("assurance", "syntax"), ("profile", "different"),
                                 ("evidence", "none"), ("code", "relation_binding")):
                with self.subTest(tier=tier, field=field), patch.dict(receipt["tiers"][tier], {field: value}):
                    with self.assertRaises(AssertionError):
                        self.validate(self.report)
            remaining = {k: v for k, v in receipt["tiers"].items() if k != tier}
            with patch.dict(receipt, tiers=remaining), self.assertRaises(AssertionError):
                self.validate(self.report)

    def test_old_refutations_and_new_codes(self):
        old = self.prior
        gate.check_decision(old, self.native[2], "missing")
        for claim, observation in ((old, self.native[0]), (old, self.native[1]),
                                   (dict(old, code="postgresql.42883"), self.native[1]),
                                   (old, dict(self.native[2], status="describe_error"))):
            with self.assertRaises(AssertionError):
                gate.check_decision(claim, observation, "mutation")
        with patch.dict(self.receipts[1]["tiers"]["checked"], code="postgresql.42883"):
            with self.assertRaises(AssertionError):
                self.validate(self.report)
        with patch.dict(self.receipts[3]["tiers"]["checked"], status="rejected"):
            with self.assertRaises(AssertionError):
                self.validate(self.report)

    def test_canonical_comparison_is_independent(self):
        receipt = self.receipts[0]
        tiers = receipt["tiers"]
        changed = copy.deepcopy(tiers)
        changed["typed"]["columns"][0][0] = "renamed"
        for native, canonical in ((self.native[0], changed), (self.native[2], tiers)):
            with patch.object(gate, "observe", side_effect=[self.native[0], native]), self.assertRaises(AssertionError):
                gate.replay(None, {}, receipt["sqlSha256"], self.entries[0], [tiers, canonical])

    def test_earlier_select_observations_bind_both_forms_and_descriptor(self):
        rec = copy.deepcopy(self.receipts[0])
        key = rec["sqlSha256"]
        rec["sourceNative"]["columns"] = [["n", '"bit"']]
        rec["canonicalNative"]["columns"] = [["n", '"bit"']]
        for tier in rec["tiers"].values():
            tier["columns"] = [["n", "bit"]]
        selected = {key: (self.entries[0][0], self.prior)}
        old = {"review": {key: {"native": copy.deepcopy(rec["sourceNative"])}},
               "nativeResultsSha256": gate.snapshot({key: rec["sourceNative"]})}
        report = {"earlierRegistrySha256": gate.EARLIER_SHA, "earlierSelects": [rec]}
        with patch.object(gate, "earlier_selects", return_value=(selected, old)):
            self.assertEqual(gate.validate_earlier(self.source, report)["counts"], {"valid": 1})
            for change in ({"canonicalNative": {}}, {"sqlSha256": "wrong"}, {"contract": self.prior}):
                with patch.dict(rec, change), self.assertRaises(AssertionError):
                    gate.validate_earlier(self.source, report)
            with patch.dict(rec["tiers"]["typed"], columns=[["n", "bit(1)"]]), self.assertRaises(AssertionError):
                gate.validate_earlier(self.source, report)
            with patch.dict(old, nativeResultsSha256="changed"), self.assertRaises(AssertionError):
                gate.validate_earlier(self.source, report)


    def test_pending_queries_keep_native_outcomes_and_require_matching_resolutions(self):
        row = self.source["rows"][3]
        key = gate.sha(row["sql"])
        native = {"status": "described", "parameters": [], "columns": [["n", "integer"]]}
        record = {"sqlSha256": key, "canonicalSha256": gate.sha(row["canonical"]),
                  "sourceNative": native, "canonicalNative": native}
        report = {"previouslyOpenSelects": [record], "resolvedSelects": {}}
        with patch.object(gate, "previous_queries", return_value=[(key, row)]), \
                patch.object(gate, "OPEN_NATIVE", gate.snapshot([record])):
            self.assertEqual(gate.validate_queries(self.source, report)["remainingByNativeSqlstate"], {"00000": 1})
            with patch.object(gate, "OPEN_LIST_PAIRS", gate.pair_hash([(key, row)])):
                # The matching legacy receipt digest cannot authorize the new rendering.
                with self.assertRaisesRegex(AssertionError, "changed paired"):
                    gate.validate_queries(self.source, report)
                with patch.object(gate, "OPEN_LIST_NATIVE", gate.snapshot([record])):
                    self.assertEqual(gate.validate_queries(self.source, report)["pairsSha256"], gate.OPEN_LIST_NATIVE)
            row["emptyCatalogContract"] = self.source["rows"][0]["emptyCatalogContract"]
            with self.assertRaisesRegex(AssertionError, "missing or extra"):
                gate.validate_queries(self.source, report)
            forms = {k: copy.deepcopy(self.receipts[0]["tiers"]) for k in ("source", "canonical")}
            report["resolvedSelects"][key] = forms
            summary = gate.validate_queries(self.source, report)
            self.assertEqual(summary["contracts"], {"valid": 1})
            self.assertEqual(summary["resolvedPairs"], 1)
            with patch.dict(forms["canonical"]["checked"], status="rejected"), self.assertRaises(AssertionError):
                gate.validate_queries(self.source, report)
            with patch.dict(forms["source"]["typed"], columns=[]), patch.dict(forms["canonical"]["typed"], columns=[]):
                with self.assertRaisesRegex(AssertionError, "wrong catalog descriptor"):
                    gate.validate_queries(self.source, report)
            row["emptyCatalogContract"] = {"status": "invalid", "code": "postgresql.42703"}
            with self.assertRaises(AssertionError):
                gate.validate_queries(self.source, report)
            record["canonicalNative"] = {}
            with self.assertRaisesRegex(AssertionError, "changed paired"):
                gate.validate_queries(self.source, report)


if __name__ == "__main__":
    unittest.main()
