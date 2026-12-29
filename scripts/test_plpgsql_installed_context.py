import copy
import unittest

from plpgsql_installed_context import installed_caller, installed_entries


def fixture():
    fact = dict(stage="inline-entry", scope="assigned", conditions=["fresh"], requiresType="row_pair",
                selectWidths=[2, 1])
    proof = dict(stage="inline-entry", missingType="row_pair", invocation="unresolved", conditions=["stock"],
                 obligations=["descriptor"], kind="local-entry", error="42804", selectWidths=[2, 1])
    prior = dict(profile="PL", assurance="declarative", status="unsupported", evidence="none",
                 independentBody=fact, staticContract=proof,
                 diagnostic=dict(code="plpgsql_local_type", message="type absent"))
    binding = dict(attributeOids=[23, 23], typmods=[-1, -1], name="row_pair", schema="public",
                   strictMultiAssignment=True)
    result = dict(type="row_pair", sqlstate="42804", stage="inline-entry", rule="record-into",
                  value=None, failedWrite=2)
    entry = dict(kind="inline-local", initialSqlstate="42704", compiled=True, resolvedLocal=result,
                 environment=dict(tables=[], plpgsqlLocalBinding=binding))
    return dict(profile="PL", assurance="declarative", status="invalid", evidence="none", stage="plpgsql-body",
                invocationAssurance=prior, independentBody=copy.deepcopy(fact), installedBody=entry,
                diagnostic=dict(code="postgresql.42804"), externalConditions=["strict"])


class InstalledBodyTest(unittest.TestCase):
    def test_caller_is_distinct(self):
        body = fixture()
        before = copy.deepcopy(body)
        self.assertEqual(installed_caller(body), body["invocationAssurance"])
        self.assertNotIn("staticContract", installed_caller(body, direct=True))
        self.assertNotIn("assurance", installed_caller(body, compact=True))
        self.assertEqual(body, before)

    def test_first_invalid_write(self):
        for change in (dict(failedWrite=1), dict(failedWrite=True), dict(sqlstate="42704"), dict(value="ok")):
            body = fixture()
            body["installedBody"]["resolvedLocal"].update(change)
            with self.assertRaises(AssertionError):
                installed_caller(body)

    def test_compiler_is_independent(self):
        for change in (dict(compiled=1), dict(compiled=False), dict(initialSqlstate="42804")):
            body = fixture()
            body["installedBody"].update(change)
            with self.assertRaises(AssertionError):
                installed_caller(body)

    def test_shadow_declaration(self):
        for change in (dict(strictMultiAssignment=False), dict(name="other"), dict(attributeOids=[23]),
                       dict(typmods=[-1, 3]), dict(schema="pg_catalog")):
            body = fixture()
            body["installedBody"]["environment"]["plpgsqlLocalBinding"].update(change)
            with self.assertRaises(AssertionError):
                installed_caller(body)

    def test_conflicting_evidence(self):
        for change in (dict(status="valid"), dict(evidence="declarative-derivation"), dict(argumentEntry={}),
                       dict(externalConditions=[]), dict(diagnostic=dict(code="postgresql.42704"))):
            with self.assertRaises(AssertionError):
                installed_caller(dict(fixture(), **change))

    def test_changed_prior(self):
        for change in (dict(stage="plpgsql-body"), dict(status="invalid"), dict(creationAssurance={})):
            body = fixture()
            body["invocationAssurance"].update(change)
            with self.assertRaises(AssertionError):
                installed_caller(body)

    def test_no_incomplete_installation_cohort(self):
        self.assertEqual(installed_entries([]), [])
        with self.assertRaises(AssertionError):
            installed_entries([], required=True)


if __name__ == "__main__":
    unittest.main()
