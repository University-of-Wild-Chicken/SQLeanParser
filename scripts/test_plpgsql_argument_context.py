"""Adversarial cases for the separate named argument catalog and stock caller."""
from copy import deepcopy
import unittest

from check_initial_pl_bodies_cli import argument_entries, stock_caller
from plpgsql_argument_context import argument_caller


def decrement():
    fact = dict(scope="positive domain", conditions="NOT NULL", stage="on-entry",
                requiresPositiveInt4="weight", subtract=7)
    contract = dict(kind="input-binding", stage="signature", evidence="declarative-derivation",
                    routine="adjust", missingType="weight", rule="domain", invocation="unresolved",
                    registration=dict(status="invalid", sqlstate="42704"),
                    signatureExample=dict(composite=False, inputs=[100000], oid=100000,
                                          result=100000, returnsSet=False),
                    conditions=["fresh"], obligations=["install separately"])
    old = dict(profile="pl", stage="plpgsql-body", status="unsupported", assurance="declarative",
               evidence="none", diagnostic=dict(code="routine_signature", message="missing"),
               staticContract=contract, independentBody=fact)
    binding = dict(schema="public", baseOid=23, layers=["weight"], default=None, checks=[],
                   notNull=False, typmod=-1)
    call = dict(domain="weight", operation="decrement", binding=binding, scope="every-admitted-input",
                schema="public", sqlstate="00000", subtract=[5, 2], minimumNonNull=-2147483641)
    return dict(profile="pl", stage="plpgsql-body", status="valid", assurance="declarative",
                evidence="declarative-derivation", independentBody=deepcopy(fact),
                invocationAssurance=old, argumentEntry=call, externalConditions=["nullable domain"])


class ArgumentContextTests(unittest.TestCase):
    def test_unbound_caller_is_preserved(self):
        body = decrement()
        prior = stock_caller(body)
        self.assertEqual(prior, body["invocationAssurance"])
        self.assertIs(argument_caller(prior), prior)
        self.assertIn("staticContract", body["invocationAssurance"])
        self.assertNotIn("staticContract", argument_caller(body, compact=True))

    def test_no_cross_profile_substitution(self):
        for change in (dict(notNull=True), dict(checks=["VALUE > 0"]), dict(baseOid=20),
                       dict(typmod=3), dict(default=0), dict(layers=["weight", "extra"])):
            body = decrement()
            body["argumentEntry"]["binding"].update(change)
            with self.assertRaises(AssertionError):
                argument_caller(body)

    def test_decrement_operands_and_lower_bound(self):
        for change in (dict(subtract=[8, -1]), dict(subtract=[7, False]), dict(subtract=[5, 1]),
                       dict(minimumNonNull=-2147483642), dict(sqlstate="22003")):
            body = decrement()
            body["argumentEntry"].update(change)
            with self.assertRaises(AssertionError):
                argument_caller(body)

    def test_check_caller_and_creation(self):
        for change in (dict(creationAssurance=dict(stage="plpgsql-creation", status="valid")),
                       dict(signatureEntry={}), dict(compositeReturn={}), dict(externalConditions=[]),
                       dict(status="checked"), dict(evidence="none"), dict(independentBody={})):
            with self.assertRaises(AssertionError):
                stock_caller(dict(decrement(), **change))

    def test_nonidentical_signature(self):
        for change in (dict(result=23), dict(inputs=[23]), dict(composite=True), dict(returnsSet=0)):
            body = decrement()
            body["invocationAssurance"]["staticContract"]["signatureExample"].update(change)
            with self.assertRaises(AssertionError):
                stock_caller(body)

    def test_bigint_fact_does_not_supply_int4_columns(self):
        body = decrement()
        pending = body["invocationAssurance"]
        sig = pending["staticContract"]
        sig.update(rule="finish", missingType="state_type")
        sig["signatureExample"].update(composite=True, result=23)
        pending["independentBody"] = dict(conditions="bigint", scope="row", stage="on-entry",
                                          requiresComposite="state_type", operation="divide",
                                          bigintFields=["total", "count"])
        body["independentBody"] = deepcopy(pending["independentBody"])
        body["argumentEntry"] = dict(type="state_type", fields=["total", "count"], fieldOid=23,
                                     schema="public", operation="divide", sqlstate="00000",
                                     scope="every-admitted-input")
        self.assertEqual(argument_caller(body), pending)
        for change in (dict(fieldOid=20), dict(fields=["count", "total"]), dict(operation="narrow")):
            with self.assertRaises(AssertionError):
                argument_caller(dict(body, argumentEntry=dict(body["argumentEntry"], **change)))

    def test_historical_and_current_population(self):
        self.assertEqual(argument_entries([]), [])
        with self.assertRaises(AssertionError):
            argument_entries([], required=True)
        with self.assertRaises(AssertionError):
            argument_entries([dict(source="unknown", line=1, nativeDefinition={},
                                   emptyCatalogContract=dict(bodyContext={}),
                                   initialBodyContract=dict(source=decrement()))])
