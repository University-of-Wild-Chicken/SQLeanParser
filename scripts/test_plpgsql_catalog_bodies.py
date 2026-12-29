"""Fail closed on changed PL source, first-use results, or supplied context."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import check_plpgsql_delayed_compilation_cli as delayed
import unittest
from unittest.mock import patch

import check_plpgsql_catalog_bodies_cli as gate


def fingerprint(obj):
    return gate.digest(gate.encoded(obj))


class CatalogBodyTests(unittest.TestCase):
    def setUp(self):
        # Tiny local sources keep these tests independent of Lean, psycopg and
        # the full set of real definitions. Exercise both a trigger and an erroring call.
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = Path(self.tmp.name)
        text = [""] * 3119
        text[336], text[3118] = "trigger source", "composite source"
        self.file = root / gate.PL
        self.file.parent.mkdir(parents=True)
        self.file.write_text("\n".join(text))
        cases = {(gate.PL, line): gate.CASES[gate.PL, line] for line in (337, 3119)}
        self.pl = {"postgresCommit": gate.COMMIT, "binarySha256": "b"*64, "definitions": [],
                   "nativeDefinitionReplay": {"serverVersion": "160015", "postgresSha256": "a"*64}}
        pairs = []
        for (src, line), state in zip(cases, ("42601", "42704")):
            sql = text[line-1]
            start = self.file.read_text().index(sql)
            source, printed = gate.digest(sql.encode()), gate.digest(sql.upper().encode())
            pairs.append([src, line, source, printed])
            self.pl["definitions"].append({
                "source": src, "line": line, "body": "typed", "startChar": start,
                "endChar": start + len(sql), "sqlSha256": source,
                "nativeDefinition": {"stage": "create", "sourceSqlstate": state,
                                     "canonicalSqlstate": state, "canonicalSha256": printed},
                "initialBodyContract": {f: {"status": "unsupported"} for f in gate.FORMS},
                "creationContracts": {f: {"status": "invalid", "diagnostic": {"code": "postgresql."+state}}
                                      for f in gate.FORMS}})
        context = {
            "tables": [],
            "plpgsqlScalarTypes": [{"oid": 12, "schema": "public", "name": "d", "parentOid": 23,
                                    "kind": "d", "checks": ["(VALUE > 0)"], "notNull": True}],
            "plpgsqlArrayInvocation": {"arrayOid": 13, "arrayElementOid": 11, "elementOid": 11,
                                        "elementArrayOid": 13, "elementKind": "c", "name": "t",
                                        "schema": "public", "relationOid": 14,
                                        "attributes": [{"typeOid": 23, "relationOid": 14}]},
            "languageRoutineState": {"types": [
                {"schema": "public", "name": "t", "oid": 11, "arrayOid": 13, "composite": True},
                {"schema": "public", "name": "d", "oid": 12, "ordinary": True, "composite": False},
                {"schema": "pg_catalog", "name": "int4", "oid": 23}]},
        }
        for mock in (patch.object(gate, "INDEPENDENT", {}),
                     patch.object(delayed, "CASES", {}),
                     patch.object(gate.inline, "validate", return_value={}),
                     patch.object(gate.late, "validate", return_value={}),
                     patch.object(gate, "SOURCES", root), patch.object(gate, "CASES", cases),
                     patch.object(gate, "REVIEWED", fingerprint(pairs)),
                     patch.object(gate, "DECLARED_FIELDS", {"t": [["key", 23]]}),
                     patch.object(gate, "DESCRIPTOR_DIGEST", fingerprint(gate.descriptors(context)))):
            mock.start()
            self.addCleanup(mock.stop)
        context["languageRoutineState"] = {
            "visibleRelations": [["public", "t"]],
            "declarationRelations": [{"schema": "public", "name": "t", "rowType": 11, "columns": [["key", 23]]}],
            "languages": [{"name": "plpgsql", "oid": 5, "validator": 4, "usage": True, "trusted": True}],
            "types": context["languageRoutineState"]["types"], "closedLanguages": ["plpgsql"],
            "actor": "sqlean_test", "existing": gate.BUILTINS, "closedRoutines": gate.NAMES, "creationSchema": "public",
            "searchPath": ["pg_temp_3", "pg_catalog", "public"], "temporarySchema": "pg_temp_3",
            "checkFunctionBodies": True, "closedTypes": True, "plpgsqlValidator": 4}
        selected = gate.reviewed(self.pl)
        observations, procedures = [], []
        for key, (name, _, expected) in cases.items():
            outcome = {"sqlstate": "42804"} if name == "compos" else {"sqlstate": "00000", "rows": [["HS.h.2"]]}
            facts = {"pgProc": {"name": name, "language": 5, "result": 11, "args": []}, "nativeCreationSqlstate": "00000",
                     "firstUse": outcome, "tiers": gate.expected_tiers(expected)}
            forms = {form: deepcopy(facts) for form in gate.FORMS}
            procedures.extend([{"name": name, "language": "plpgsql", "result": "public.t", "args": []}] * 2)
            observations.append(gate.record(key, selected[key], context, forms))
        mock = patch.object(gate, "PROC_DIGEST", fingerprint(procedures))
        mock.start()
        self.addCleanup(mock.stop)
        self.raw = {"catalog": context, "observations": observations, "inline": {"observations":[]}, "late": {"observations":[]}}

    def report(self, raw):
        return {**gate.provenance(self.pl), **raw, "observationsSha256": fingerprint(raw)}

    def test_registration_body_and_first_use_are_distinct(self):
        summary = gate.validate(self.pl, self.report(self.raw))
        self.assertEqual(summary["forms"], 4)
        self.assertEqual(summary["nativeCreations"], 2)
        self.assertEqual(summary["creationContracts"], {"valid": 2})
        self.assertEqual(summary["bodyContracts"], {"invalid": 1, "valid": 1})

    def test_initial_body_fact_cannot_fake_invocation(self):
        self.pl["definitions"][0]["initialBodyContract"]["canonical"]["independentBody"] = {"sqlstate": "2F005"}
        with self.assertRaisesRegex(AssertionError, "unexpected independent body proof"):
            gate.validate(self.pl, self.report(self.raw))

    def test_verified_compiler_defect_requires_no_invocation(self):
        case = gate.PL, 337
        proof = {"stage": "compilation", "sqlstate": "42601", "requiresComposite": None}
        for body in self.pl["definitions"][0]["initialBodyContract"].values():
            body.update(creationAssurance={"status": "invalid"}, independentBody=deepcopy(proof))
        for native in self.raw["observations"][0]["forms"].values():
            native.update(nativeCreationSqlstate="42601", firstUse=None, pgProc=None)
        with patch.object(gate, "INDEPENDENT", {case: proof}):
            self.assertEqual(gate.verify_independent(self.pl, self.raw)["compilationDefects"], 1)
            self.raw["observations"][0]["forms"]["source"]["firstUse"] = {"sqlstate": "42601"}
            with self.assertRaisesRegex(AssertionError, "compiler rejection became an invocation"):
                gate.verify_independent(self.pl, self.raw)

    def test_condition_controls_derive_execution(self):
        for proof, state in [
                ({"stage": "inline-entry", "selectWidths": [2, 3]}, "42804"),
                ({"stage": "inline-entry", "checkedValues": [1, 0]}, "23514"),
                ({"stage": "inline-entry", "checkedValues": [1, 1]}, "00000")]:
            native = {"nativeCompilation": "00000", "nativeExecution": state}
            gate.check_transfer((gate.PL, 1), proof, native)
            with self.assertRaisesRegex(AssertionError, "incorrect inline assignment"):
                gate.check_transfer((gate.PL, 1), proof, {**native, "nativeExecution": "42601"})

    def test_ambiguous_resolution_and_repeated_values(self):
        key = gate.PL, 3119
        native = {"nativeCreationSqlstate": "00000", "firstUse": {"sqlstate": "00000", "rows": [[42, 21], [42, 22]]}}
        gate.check_transfer(key, {"stage": "on-entry", "resolution": "variable", "local": 42}, native)
        for policy in ("column", "error"):
            with self.assertRaisesRegex(AssertionError, "incorrect on-entry obligation"):
                gate.check_transfer(key, {"stage": "on-entry", "resolution": policy, "local": 42}, native)

    def test_suffix_transfer_does_not_discharge_dynamic_sql(self):
        key = gate.PL, 3119
        proof = {"stage": "after-prefix", "result": [1, 2]}
        native = {"nativeCreationSqlstate": "00000", "firstUse": {"sqlstate": "00000", "rows": [[1, 2]]}}
        gate.check_transfer(key, proof, native)
        native["firstUse"] = {"sqlstate": "42P01"}
        with self.assertRaisesRegex(AssertionError, "incorrect on-entry obligation"):
            gate.check_transfer(key, proof, native)

    def test_dynamic_limit_choices_and_multiset_effects(self):
        proof = gate.dynamic_fact()
        effects = deepcopy(gate.late.DYNAMIC_EFFECTS)
        effects.update(before=[[8, 9], [8, 9]], after=[[8, 9], [10, 15], [8, 9]])
        effects["notices"][1] = ["NOTICE", "8 9"]
        gate.check_dynamic_effects(proof, effects)
        for change in (lambda data: data["after"].pop(),
                       lambda data: data["notices"][0].__setitem__(1, "8 9"),
                       lambda data: data["notices"][1].__setitem__(1, "0 1"),
                       lambda data: data["notices"][2].__setitem__(1, "8 9 21"),
                       lambda data: data["fields"][0].__setitem__(1, 20)):
            changed = deepcopy(effects)
            change(changed)
            with self.assertRaises(AssertionError):
                gate.check_dynamic_effects(proof, changed)

    def test_dynamic_scope_and_suffix_are_both_required(self):
        effects = gate.late.DYNAMIC_EFFECTS
        gate.check_dynamic_effects(gate.dynamic_fact(), effects)
        for change in (lambda proof: proof["requiresSite"].update(relationArgument="other"),
                       lambda proof: proof["requiresSite"].update(callerTypes=[20, 23]),
                       lambda proof: proof["emptyNotices"].reverse(),
                       lambda proof: proof["suffix"].update(result=[1, 3])):
            changed = deepcopy(gate.dynamic_fact())
            change(changed)
            with self.assertRaises(AssertionError):
                gate.check_dynamic_effects(changed, effects)

    def test_coverage_is_disjoint_and_complete(self):
        for group in ("inline", "late"):
            changed = deepcopy(self.raw)
            changed[group]["observations"].append(changed["observations"][0])
            with self.assertRaises(AssertionError):
                gate.verify_population(self.pl, changed)
            changed["observations"].pop(0)
            gate.verify_population(self.pl, changed)
            changed[group]["observations"].clear()
            with self.assertRaises(AssertionError):
                gate.verify_population(self.pl, changed)

    def test_pre_execution_review(self):
        for change in (lambda rows: rows.pop(), lambda rows: rows.append(rows[0]),
                       lambda rows: rows[0]["nativeDefinition"].update(canonicalSha256="f"*64),
                       lambda rows: rows[0]["creationContracts"]["canonical"].update(status="valid"),
                       lambda rows: rows[1]["initialBodyContract"]["source"].update(status="valid")):
            pl = deepcopy(self.pl)
            change(pl["definitions"])
            with self.assertRaises(AssertionError):
                gate.reviewed(pl)
        self.file.write_text(self.file.read_text().replace("trigger", "changed"))
        with self.assertRaises(AssertionError):
            gate.reviewed(self.pl)

    def test_changes_survive_neither_rehash_nor_reordering(self):
        for change in (
                lambda rows: rows.reverse(),
                lambda rows: rows.pop(),
                lambda rows: rows[0]["caller"].clear(),
                lambda rows: rows[0]["forms"].pop("canonical"),
                lambda rows: rows[0]["forms"]["source"]["firstUse"].update(rows=[]),
                lambda rows: rows[1]["forms"]["canonical"]["firstUse"].update(sqlstate="42702"),
                lambda rows: rows[1]["forms"]["source"].update(nativeCreationSqlstate="42804"),
                lambda rows: rows[0]["forms"]["canonical"]["tiers"]["contract"].update(
                    creation=["unsupported", "language_routine.catalog", "none"]),
                lambda rows: rows[1]["forms"]["canonical"]["tiers"]["checked"].update(
                    body=["checked", None, "checker-acceptance"]),
                lambda rows: rows[0]["forms"]["source"]["pgProc"].update(name="unreviewed")):
            raw = deepcopy(self.raw)
            change(raw["observations"])
            with self.assertRaises(AssertionError):
                gate.validate(self.pl, self.report(raw))

    def test_rehashed_declaration_facts(self):
        for change in (
                lambda s: s["visibleRelations"].append(["pg_temp_3", "t"]),
                lambda s: s["declarationRelations"][0].update(rowType=12),
                lambda s: s["declarationRelations"][0].update(columns=[["key", 25]]),
                lambda s: s["declarationRelations"].clear()):
            raw = deepcopy(self.raw)
            change(raw["catalog"]["languageRoutineState"])
            for row in raw["observations"]:
                row["catalogSha256"] = fingerprint({**raw["catalog"], **row["caller"]})
            with self.assertRaises(AssertionError):
                gate.validate(self.pl, self.report(raw))

    def test_rehashed_domain_and_array_facts(self):
        for change in (
                lambda c: c["plpgsqlScalarTypes"][0].update(oid=11),
                lambda c: c["plpgsqlScalarTypes"][0].update(checks=[]),
                lambda c: c["plpgsqlScalarTypes"][0].update(parentOid=12),
                lambda c: c["plpgsqlArrayInvocation"].update(arrayElementOid=12),
                lambda c: c["plpgsqlArrayInvocation"]["attributes"][0].update(typeOid=16),
                lambda c: c["plpgsqlArrayInvocation"]["attributes"][0].update(relationOid=15)):
            raw = deepcopy(self.raw)
            change(raw["catalog"])
            for row in raw["observations"]:
                row["catalogSha256"] = fingerprint({**raw["catalog"], **row["caller"]})
            with self.assertRaises(AssertionError):
                gate.validate(self.pl, self.report(raw))

    def test_stale_input_and_changed_fixture(self):
        for field in ("parserSha256", "postgresSha256", "plpgsqlReportSha256", "setupSha256", "observationsSha256"):
            report = self.report(self.raw)
            report[field] = "0"*64
            with self.assertRaises(AssertionError):
                gate.validate(self.pl, report)
        catalog = self.raw["catalog"]
        catalog["tables"].append({"name": "other"})
        for row in self.raw["observations"]:
            row["catalogSha256"] = fingerprint({**catalog, **row["caller"]})
        with self.assertRaises(AssertionError):
            gate.validate(self.pl, self.report(self.raw))


class InlineTests(unittest.TestCase):
    def setUp(self):
        inline = gate.inline
        self.inline = inline
        source = "0"*64
        row = {"source": gate.PL, "line": 2686, "sqlSha256":source,
               "nativeDefinition":{"sourceBodySha256":"1"*64, "canonicalBodySha256":"2"*64}}
        self.catalog = {
            "tables": [],
            "languageRoutineState": {
                "closedTypes":True, "types":[{"oid":17,"schema":"public","name":"test_01","composite":True}],
                "actor":"sqlean_test", "temporarySchema":"pg_temp_3",
                "searchPath":["pg_temp_3","pg_catalog","public"],
                "closedLanguages":["plpgsql"], "checkFunctionBodies":True, "plpgsqlValidator":27,
                "languages":[{"name":"plpgsql","usage":True,"trusted":True,"validator":27}],
                "visibleRelations":[["public","test_01"]],
                "declarationRelations":[{"schema":"public","name":"test_01","rowType":17,"columns":[["b",23]]}]},
            "plpgsqlScalarTypes":[], "plpgsqlStrictMultiAssignment":True,
            "plpgsqlInlineFacts":{"predicates":[], "handlers":[]}}
        for mock in (patch.object(inline, "review", return_value={2686:("",row)}),
                     patch.object(inline, "REVIEWED", {source:"3"*64}),
                     patch.object(inline, "RESULTS", {2686:"42804"}),
                     patch.object(inline, "INVENTORY", inline.digest(inline.normalized(self.catalog)))):
            mock.start()
            self.addCleanup(mock.stop)
        forms = {form: {"bodySha256":row["nativeDefinition"][form+"BodySha256"],
                        "nativeCompilation":"00000", "nativeExecution":"42804",
                        "tiers":[["invalid","postgresql.42804","none"],["rejected","postgresql.42804","none"]],
                        "control":["unsupported","unsupported"]} for form in inline.FORMS}
        self.raw = {"catalog":self.catalog, "observations":[inline.evidence(row,forms)],
                    "setupSha256":inline.digest([inline.SETUP,inline.SESSION])}

    def test_inline_compilation_and_execution(self):
        summary = self.inline.validate({},self.raw)
        self.assertEqual(summary["nativeCompilations"],1)
        self.assertEqual(summary["bodyContracts"],{"valid":0,"invalid":1})
        for field in ("nativeExecution", "nativeCompilation", "bodySha256", "control", "tiers"):
            changed = deepcopy(self.raw)
            changed["observations"][0]["forms"]["canonical"][field] = "changed"
            with self.assertRaises(AssertionError):
                self.inline.validate({},changed)

    def test_inline_declaration_and_guc_facts(self):
        for change in (
                lambda c: c.update(plpgsqlStrictMultiAssignment=False),
                lambda c: c["languageRoutineState"]["visibleRelations"].append(["pg_temp_3","test_01"]),
                lambda c: c["languageRoutineState"]["types"][0].update(composite=False),
                lambda c: c["languageRoutineState"]["declarationRelations"][0].update(columns=[])):
            changed = deepcopy(self.raw)
            change(changed["catalog"])
            with self.assertRaises(AssertionError):
                self.inline.validate({},changed)


if __name__ == "__main__":
    unittest.main()
