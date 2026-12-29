import copy
import unittest

from check_initial_pl_bodies_cli import composite_entries, stock_caller
from plpgsql_composite_context import composite_caller


def scan():
    common = dict(profile="sqlean-pg16-routine-body-v0.1", stage="plpgsql-body")
    independent = dict(stage="on-entry", conditions="If reached", relation="items", scans=1, scope="one scan")
    contract = dict(kind="row-entry", stage="plpgsql-invocation-context", routine="f", returnsSet=True,
                    rule="scan", conditions=["on entry"], obligations=["registered-declaration"],
                    inputs=[], evidence="declarative-derivation",
                    registration=dict(missingType="items", sqlstate="42704"))
    caller = dict(**common, assurance="declarative", status="unsupported", evidence="none",
                  diagnostic=dict(code="routine_plpgsql_arguments", message="needs descriptor"),
                  staticContract=contract, independentBody=copy.deepcopy(independent))
    typ = dict(schema="public", name="items", exposeUnqualified=True,
               columns=[dict(name="x", type="integer")])
    env = dict(tables=[], plpgsqlCompositeTypes=[typ], routineInvocationArguments=[])
    entry = dict(operation="table-scan", environment=env, returnsSet=True, relationRead="items",
                 routine="f", sqlstate="42809")
    return dict(**common, assurance="declarative", invocationAssurance=caller, independentBody=independent,
                externalConditions=["standalone composite"], compositeReturn=entry,
                status="invalid", diagnostic=dict(code="postgresql.42809"), evidence="none")


class CompositeContextTests(unittest.TestCase):
    def test_scan_does_not_open_a_table(self):
        doc = scan()
        self.assertEqual(composite_caller(doc), doc["invocationAssurance"])
        self.assertIs(composite_caller(doc["invocationAssurance"]), doc["invocationAssurance"])
        for key, value in (("rows", []), ("sqlstate", "42P01"), ("relationRead", None),
                           ("routine", "g"), ("returnsSet", 1)):
            doc = scan()
            doc["compositeReturn"][key] = value
            with self.subTest(field=key), self.assertRaises(AssertionError):
                composite_caller(doc)
        doc = scan()
        env = doc["compositeReturn"]["environment"]
        env["tables"] = env.pop("plpgsqlCompositeTypes")
        with self.assertRaises(AssertionError):
            composite_caller(doc)

    def test_call_error_is_independent_of_creation(self):
        doc = scan()
        doc["creationAssurance"] = dict(stage="plpgsql-creation", status="invalid",
                                        diagnostic=dict(code="postgresql.42704"))
        caller = stock_caller(doc)
        self.assertEqual(caller["status"], "unsupported")
        self.assertEqual(caller["creationAssurance"], doc["creationAssurance"])
        self.assertNotIn("creationAssurance", doc["invocationAssurance"])
        for change in (dict(signatureEntry={}), dict(externalConditions=[]), dict(evidence="checker-acceptance"),
                       dict(status="valid"), dict(diagnostic=dict(code="postgresql.42704"))):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                stock_caller(dict(doc, **change))
        doc["creationAssurance"]["diagnostic"]["code"] = "postgresql.42809"
        with self.assertRaises(AssertionError):
            stock_caller(doc)

    def test_formal_positions_and_actuals_are_integers(self):
        doc = scan()
        caller = doc["invocationAssurance"]
        formal = dict(name=None, typeOid=23, position=1)
        caller["staticContract"].update(rule="stream", inputs=[formal], returnsSet=False)
        caller["independentBody"].update(integerKey="x")
        doc["independentBody"].update(integerKey="x")
        entry = doc["compositeReturn"]
        entry.update(operation="select-into", returnsSet=False)
        entry["environment"]["routineInvocationArguments"] = [0]
        self.assertEqual(composite_caller(doc), caller)
        for key, value in (("position", True), ("position", 1.0), ("typeOid", 23.0)):
            bad = copy.deepcopy(doc)
            bad["invocationAssurance"]["staticContract"]["inputs"][0][key] = value
            with self.subTest(key=key, value=value), self.assertRaises(AssertionError):
                composite_caller(bad)
        entry["environment"]["routineInvocationArguments"] = [False]
        with self.assertRaises(AssertionError):
            composite_caller(doc)

    def test_exact_row_image_preserves_nulls_and_types(self):
        doc = scan()
        caller = doc["invocationAssurance"]
        typ = doc["compositeReturn"]["environment"]["plpgsqlCompositeTypes"][0]
        typ["columns"].append(dict(name="y", type="varchar"))
        rows = [dict(number=1, label="λ"), None]
        fact = dict(stage="on-entry", conditions="If reached", requiresComposite="items",
                    columns=["integer", "varchar"], rows=rows, scope="row constructor")
        doc["independentBody"] = fact
        caller["independentBody"] = copy.deepcopy(fact)
        caller["staticContract"].update(rule="row-literal", descriptorCases=[
            dict(types=["integer", "varchar"], sqlstate="00000", rows=rows)])
        doc["compositeReturn"].update(operation="row-construction", relationRead=None,
                                      sqlstate="00000", rows=[[1, "λ"], [None, None]])
        doc.update(status="valid", evidence="declarative-derivation")
        del doc["diagnostic"]
        self.assertEqual(composite_caller(doc), caller)
        for bad in ([[True, "λ"], [None, None]], [[1, "λ"]], [[1, "λ"], None]):
            doc["compositeReturn"]["rows"] = bad
            with self.subTest(rows=bad), self.assertRaises(AssertionError):
                composite_caller(doc)

    def test_compact_projection_and_complete_cohort(self):
        doc = scan()
        del doc["assurance"]
        doc["creationAssurance"] = dict(stage="plpgsql-creation", status="invalid")
        prior = composite_caller(doc, compact=True)
        self.assertNotIn("assurance", prior)
        self.assertNotIn("staticContract", prior)
        self.assertEqual(composite_entries([dict(initialBodyContract={"source": prior, "canonical": prior})]), [])
        with self.assertRaises(AssertionError):
            composite_entries([], required=True)
        row = dict(source="src/test/regress/sql/create_view.sql", line=576, sqlSha256="a",
                   nativeDefinition=dict(stage="create", sourceSqlstate="42704", canonicalSqlstate="42704",
                                         canonicalSha256="b"),
                   initialBodyContract=dict(source=doc, canonical=copy.deepcopy(doc)),
                   emptyCatalogContract=dict(status="invalid", bodyContext=dict(
                       site="row", kind="row-result", priorDiagnostic=prior["diagnostic"],
                       facts=doc["compositeReturn"])))
        with self.assertRaisesRegex(AssertionError, "incomplete composite"):
            composite_entries([row])
        row["initialBodyContract"]["canonical"]["compositeReturn"]["returnsSet"] = 1
        with self.assertRaisesRegex(AssertionError, "unexpected composite"):
            composite_entries([row])

    def test_overflow_requires_int4_operands_and_an_out_of_range_sum(self):
        doc = scan()
        caller = doc["invocationAssurance"]
        entry = doc["compositeReturn"]
        entry["environment"]["plpgsqlCompositeTypes"][0]["columns"].append(dict(name="y", type="varchar"))
        entry.update(operation="row-construction", relationRead=None, returnsSet=False, sqlstate="22003")
        doc["diagnostic"] = dict(code="postgresql.22003")
        caller["staticContract"].update(rule="row-literal", coercion="positional", returnsSet=False,
                                       descriptorCases=[dict(types=["integer", "varchar"], sqlstate="22003")])
        for values in ([2147483647, 1], [2147483646, 1], [2147483648, 1], [2147483647, True]):
            fact = dict(stage="on-entry", conditions="If reached", requiresComposite="items",
                        columns=["integer", "varchar"], sqlstate="22003", scope="sum", overflowOperands=values)
            doc["independentBody"] = fact
            caller["independentBody"] = copy.deepcopy(fact)
            if values[0] == 2147483647 and type(values[1]) is int:
                self.assertEqual(composite_caller(doc), caller)
            else:
                with self.subTest(values=values), self.assertRaises(AssertionError):
                    composite_caller(doc)
