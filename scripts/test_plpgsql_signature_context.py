"""A supplied domain may discharge body entry only in its own installation."""
from unittest import TestCase
from unittest.mock import patch

from plpgsql_signature_context import signature_caller


class SignatureContextTests(TestCase):
    def body(self, array=False, fallback=None):
        common = dict(assurance="declarative", stage="plpgsql-body", profile="routine")
        fact = dict(conditions="on entry", scope="conditional")
        if array:
            fact.update(stage="signature", rule="missing-array", sqlstate="42704")
            result = dict(rule="return-null", reachesReturn=True, value=None)
            missing = dict(position="result", name="void", array=True)
        else:
            fact.update(stage="on-entry", requiresBinaryInt4="myint", bothNull=True, fallback=fallback)
            result = dict(rule="integer-equality", comparisonTypeOid=23, resultTypeOid=16,
                          bothNull=True, singleNullReplacement=fallback)
            missing = dict(position="inputs", name="myint", array=False, arguments=[1, 2])
        contract = dict(kind="signature", stage="signature", invocation="unresolved",
                        evidence="declarative-derivation", conditions=["stock"], obligations=["supply type"],
                        registration=dict(status="invalid", sqlstate="42704"), missingType=missing,
                        conditionalResult=result)
        pending = dict(**common, independentBody=fact, status="unsupported", evidence="none",
                       diagnostic=dict(code="routine_signature", message="type"), staticContract=contract)
        entry = dict(schema="public", domain=missing["name"], baseTypeOid=23, installation="supplied-domain",
                     compiled=True, sqlstate="00000", rule=result["rule"], result="domain[]" if array else "boolean",
                     values=[None] if array else [None, False, True] if fallback is None else [False, True],
                     searchPath=["public", "pg_catalog"] if array else ["pg_catalog", "public"])
        creation = dict(stage="plpgsql-creation", status="invalid", diagnostic=dict(code="postgresql.42704"))
        return dict(**common, status="valid", evidence="declarative-derivation", signatureEntry=entry,
                    independentBody=fact, externalConditions=["install domain"], creationAssurance=creation,
                    invocationAssurance=pending)

    def test_preserve_original_refusal(self):
        body = self.body()
        prior = signature_caller(body)
        self.assertEqual(prior["creationAssurance"], body["creationAssurance"])
        self.assertEqual(prior["diagnostic"]["code"], "routine_signature")
        self.assertIs(signature_caller(prior), prior)
        for change in (dict(status="valid"), dict(diagnostic={"code": "postgresql.42P01"}), dict(outputRoutine={})):
            with patch.dict(body["creationAssurance"], change), self.assertRaises(AssertionError):
                signature_caller(body)

    def test_array_lookup_order(self):
        body = self.body(array=True)
        self.assertEqual(signature_caller(body)["status"], "unsupported")
        for change in (dict(searchPath=["pg_catalog", "public"]), dict(values=[[]]), dict(domain="int4"),
                       dict(result="integer[]"), dict(compiled=1)):
            with patch.dict(body["signatureEntry"], change), self.assertRaises(AssertionError):
                signature_caller(body)

    def test_nullable_equality(self):
        body = self.body(fallback=0)
        for change in (dict(bothNull=1), dict(fallback=False)):
            pending = body["invocationAssurance"]
            with patch.dict(pending, independentBody={**body["independentBody"], **change}), self.assertRaises(AssertionError):
                signature_caller(body)
        for fallback in (None, 0, 2147483647):
            body = self.body(fallback=fallback)
            prior = signature_caller(body)
            self.assertEqual(prior["independentBody"]["fallback"], fallback)
            wrong = [False, True] if fallback is None else [None, False, True]
            for change in (dict(values=wrong), dict(values=[0, 1]), dict(baseTypeOid=20), dict(domain="another")):
                with patch.dict(body["signatureEntry"], change), self.assertRaises(AssertionError):
                    signature_caller(body)

    def test_compact_replay(self):
        body = self.body()
        del body["assurance"], body["creationAssurance"]["diagnostic"]
        original = signature_caller(body, compact=True)
        self.assertNotIn("staticContract", original)
        self.assertNotIn("assurance", original)
        self.assertEqual(original["status"], "unsupported")
        with patch.dict(body["invocationAssurance"], status="valid"), self.assertRaises(AssertionError):
            signature_caller(body, compact=True)
