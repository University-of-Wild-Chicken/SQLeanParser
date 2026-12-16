import copy
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import check_polymorphic_source_calls as calls


class ConcreteInvocationTests(unittest.TestCase):
    def setUp(self):
        self.rows = json.loads(calls.PRIOR.read_bytes())["calls"]
        self.index = {}
        for i, row in enumerate(self.rows):
            key = Path(row["source"]).name, row["line"]
            self.index[key] = i
            if row["status"] == "valid":
                self.rows[i] = calls.complete_prior(row, key)
                continue
            row["invocationTypes"] = [calls.TYPES[t] for t in row["formalOids"]]
            expected = calls.CONTROLS[key]
            del row["diagnostic"]
            row.update(status="valid", outputs=calls.expected_outputs(key),
                       native=copy.deepcopy(expected), canonicalNative=copy.deepcopy(expected))

    def reject_change(self, file, original_line, **changes):
        altered = self.rows.copy()
        i = self.index[file, original_line]
        altered[i] = {**altered[i], **changes}
        with self.assertRaises(AssertionError):
            calls.comparison(altered)

    def test_preserve_prior_calls_and_certify_each_remaining_signature(self):
        result = calls.comparison(self.rows)
        self.assertEqual((result["preserved"], result["newlyCertified"], result["nativeControls"]), (70, 38, 38))
        self.assertEqual(result["transitions"], {"sql/valid/valid": 56, "sql/unsupported/valid": 34,
                                                "plpgsql/valid/valid": 14, "plpgsql/unsupported/valid": 4})
        self.assertEqual(result["receiptsSha256"], calls.digest(calls.encoded(self.rows)))
        self.assertEqual(sum("callOutput" in row.get("native", {}) for row in self.rows), 4)
        self.reject_change("create_procedure.sql", 143, native={"callOutput": "3|3"})
        self.reject_change("rangetypes.sql", 617, native=calls.pair("integer[]", [3]))
        self.reject_change("enum.sql", 229, invocationTypes=["text"])
        self.reject_change("rangefuncs.sql", 532, outputs=[])
        self.reject_change("rangefuncs.sql", 550, canonicalNative=None)
        self.reject_change("polymorphism.sql", 791, diagnostic="routine.default_coercion")

    def test_no_deferred_call_can_replace_a_certified_result(self):
        for source, line in calls.CONTROLS:
            with self.subTest(source=source, line=line):
                self.reject_change(source, line, status="unsupported")

    def test_multirange_inputs_and_range_only_results(self):
        rows = [self.rows[self.index[key]] for key in calls.MULTIRANGES]
        self.assertEqual(sum("int4multirange" in row["invocationTypes"] for row in rows), 18)
        self.assertEqual({calls.TYPES[4537], calls.TYPES[4538]}, {"int4multirange"})
        converted = [row for row in rows if row["invocationTypes"] == ["int4range"]]
        self.assertEqual({row["line"] for row in converted}, {129, 145, 850, 868})
        for row in converted:
            name, typ = row["native"]["fields"][0]
            self.assertEqual((typ, row["native"]["rows"][0][name]), ("int4multirange", "{[2,7)}"))

    def test_both_spellings_require_the_signed_signature_fields_and_values(self):
        self.reject_change("multirangetypes.sql", 833, formalOids=[4538])
        self.reject_change("multirangetypes.sql", 833, invocationTypes=["int4range"])
        self.reject_change("multirangetypes.sql", 833, outputs=[])
        self.reject_change("multirangetypes.sql", 833, canonicalNative=calls.pair("int4multirange", "{[2,7)}"))
        wrong = calls.pair("int4range", "[2,7)")
        self.reject_change("multirangetypes.sql", 850, native=wrong, canonicalNative=wrong)
        self.reject_change("multirangetypes.sql", 868, sqlSha256="0" * 64)
        self.reject_change("postgres_fdw.sql", 926, source="src/test/regress/sql/create_aggregate.sql", line=100)

    def test_boolean_result_cannot_be_replaced_by_integer(self):
        wrong = calls.column("snoop", "boolean", 1)
        self.reject_change("updatable_views.sql", 1192, native=wrong, canonicalNative=wrong)

    def test_explicit_record_and_enum_contexts(self):
        ctx = calls.invocation_context("array_to_set", ["integer[]"])
        self.assertEqual([(c["name"], c["type"]) for c in ctx["plpgsqlExpectedRecord"]],
                         [("index", "integer"), ("value", "integer")])
        self.assertEqual(calls.expected_outputs(("rangefuncs.sql", 532)),
                         [{"name": c["name"], "type": "int32", "nullable": True}
                          for c in ctx["plpgsqlExpectedRecord"]])
        self.assertNotIn("typeCatalog", ctx)
        ctx = calls.invocation_context("echo_me", [calls.TYPES[3500]])
        self.assertEqual(ctx["routineInvocationTypes"], ["public.polymorphic_test_enum"])
        self.assertEqual(ctx["typeCatalog"]["enums"],
                         [{"schema": "public", "name": "polymorphic_test_enum", "labels": ["green", "blue"]}])
        self.assertNotIn("plpgsqlExpectedRecord", ctx)

    @patch.object(calls, "invoke")
    def test_concrete_tiers_must_agree_on_outputs(self, invoke):
        def result(status, evidence, outputs):
            return SimpleNamespace(returncode=0, stdout=json.dumps({
                "status": status, "profile": "sqlean-pg16-routine-body-v0.1",
                "evidence": evidence, "routineOutputColumns": outputs}))

        outputs = calls.expected_outputs(("multirangetypes.sql", 833))
        valid = result("valid", "declarative-derivation", outputs)
        invoke.side_effect = [valid, result("checked", "checker-acceptance", outputs)]
        self.assertEqual(calls.contract("definition", "schema"), {"status": "valid", "outputs": outputs})
        invoke.side_effect = [valid, result("checked", "checker-acceptance", [])]
        with self.assertRaisesRegex(AssertionError, "mismatched routine assurance"):
            calls.contract("definition", "schema")

    @patch.object(calls, "native", return_value='[["formarray","integer[]"]]\n[{"formarray":[3,4,5]}]')
    def test_variadic_call_uses_one_packed_array(self, native):
        proc = {"kind": "f", "name": "formarray", "schema": "public", "result": 2277,
                "parameterLayout": {"modes": ["i", "v"], "variadic": 2283}}
        observed = calls.observe([], "CREATE FUNCTION ...", proc, ["integer", "integer[]"], [])
        self.assertEqual(observed, calls.CONTROLS["polymorphism.sql", 690])
        query = native.call_args.args[1]
        self.assertIn('"public"."formarray"(3::integer, VARIADIC ARRAY[4,5]::integer[])', query)
        self.assertIn("json_agg(t.*)", query)


if __name__ == "__main__":
    unittest.main()
