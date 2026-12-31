import copy
import hashlib
import unittest

from summarize_postgresql_typed_coverage import (check_backend_polling, check_decisions, check_plpgsql_sources,
                                                compare_catalog_rows, concrete_calls, inline_digest,
                                                pending_initial_bodies, plpgsql_execution)


class InvocationSummaryTests(unittest.TestCase):
    def test_concrete_receipts_and_original_hashes(self):
        source = {"source": "f.sql", "line": 3, "sqlSha256": "abc"}
        definition = {**source, "diagnostic": "routine_polymorphic_invocation"}
        call = {**source, "language": "sql", "status": "valid", "invocationTypes": ["integer"],
                "native": {"rows": [{"a": 4}]}, "canonicalNative": {"rows": [{"a": 4}]}}
        report = {"calls": [call], "counts": {"sql/valid": 1}}
        self.assertEqual(concrete_calls(report, [definition], [])["counts"], report["counts"])
        for change in ({"sqlSha256": "def"}, {"canonicalNative": {"rows": []}},
                       {"invocationTypes": []}, {"native": None}):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                concrete_calls({**report, "calls": [{**call, **change}]}, [definition], [])
        with self.assertRaises(AssertionError):
            concrete_calls({**report, "calls": [call, call]}, [definition], [])


class DefinitionSummaryTests(unittest.TestCase):
    def setUp(self):
        success = {"status": "valid", "matchedProcRow": {"name": "f"}}
        error = {"status": "invalid", "diagnostic": {"code": "postgresql.42601"}}
        self.rows = [
            {"source": "f.sql", "line": line, "nativeCreateSqlstate": state,
             "nativeCanonicalCreateSqlstate": state,
             "creationContracts": {"source": decision, "canonical": copy.deepcopy(decision)}}
            for line, state, decision in [(1, "00000", success), (2, "42601", error)]
        ]
        self.counts = {form + "/" + status: 1 for form in ("source", "canonical")
                       for status in ("valid", "invalid")}
        self.states = {"00000": 1, "42601": 1}
        self.report = {"registrationCounts": self.counts, "sourceSqlstates": self.states,
                       "canonicalSqlstates": self.states.copy()}

    def test_both_spellings_and_receipts(self):
        check_decisions(self.rows, self.report, None, 2)
        for index, bad in [(0, {"status": "unsupported"}), (0, {"status": "valid"}),
                           (1, {"status": "invalid", "diagnostic": {"code": "postgresql.42P01"}})]:
            changed = copy.deepcopy(self.rows)
            changed[index]["creationContracts"]["canonical"] = bad
            with self.assertRaises(AssertionError):
                check_decisions(changed, self.report, None, 2)

    def test_duplicate_and_changed_native_inputs(self):
        with self.assertRaises(AssertionError):
            check_decisions([self.rows[0]] * 2, self.report, None, 2)
        self.rows[1]["nativeCanonicalCreateSqlstate"] = "42P01"
        with self.assertRaises(AssertionError):
            check_decisions(self.rows, self.report, None, 2)

    def test_inline_stage_has_no_proc_row(self):
        for row in self.rows:
            row["nativeDefinition"] = {"stage": "compileInline", "sourceSqlstate": row["nativeCreateSqlstate"],
                                       "canonicalSqlstate": row["nativeCanonicalCreateSqlstate"]}
            row["inlineCompilation"] = row.pop("creationContracts")
            for result in row["inlineCompilation"].values():
                result.pop("matchedProcRow", None)
        report = {"inlineCompilationCounts": self.counts, "sourceSqlstates": {"compileInline": self.states},
                  "canonicalSqlstates": {"compileInline": self.states}}
        check_decisions(self.rows, report, "compileInline", 2)
        report["sourceSqlstates"]["compileInline"] = {"00000": 2}
        with self.assertRaises(AssertionError):
            check_decisions(self.rows, report, "compileInline", 2)


class PLProgramEvidenceTests(unittest.TestCase):
    def test_pending_bodies_partition_definition_and_execution(self):
        def row(stage, state, code):
            return {"initialBodyContract": {form: {"status": "unsupported", "diagnostic": {"code": code}}
                                            for form in ("source", "canonical")},
                    "nativeDefinition": {"stage": stage, "sourceSqlstate": state, "canonicalSqlstate": state}}
        cases = [row("create", "00000", "pending"), row("compileInline", "42704", "missing_type"),
                 row("create", "3F000", "missing_schema")]
        self.assertEqual(pending_initial_bodies(cases), {
            "nativeDefinition": {"create/00000": 1, "compileInline/42704": 1, "create/3F000": 1},
            "diagnosticsAfterSuccessfulDefinition": {"pending": 1}})
        cases[1]["nativeDefinition"]["canonicalSqlstate"] = "00000"
        with self.assertRaises(AssertionError):
            pending_initial_bodies(cases)

    def setUp(self):
        def digest(text):
            return hashlib.sha256(text.encode()).hexdigest()

        direct = "DO $body$begin perform 'abc'; end$body$ LANGUAGE plpgsql;"
        canonical = "DO LANGUAGE plpgsql 'BEGIN PERFORM ''abc''; END'"
        template = "DO :'body';"
        client = "\\set body 'begin null; end'\n" + template
        server = "DO 'begin '\n  'null; end';"
        self.source = {
            "rows": [
                {"sql": direct, "locations": [["f.sql", 1, 0, len(direct)]],
                 "native": "accepted", "canonical": canonical + ";"},
                {"sql": template, "locations": [["g.sql", 2, 12, 12 + len(template)]],
                 "native": "rejected", "clientContext": ["psql-variable"]},
            ],
            "files": {"g.sql": {"sha256": digest(client)}},
        }
        self.direct = {
            "source": "f.sql", "line": 1, "startChar": 0, "endChar": len(direct), "sqlSha256": digest(direct),
            "nativeDefinition": {"stage": "compileInline", "sourceSqlstate": "00000",
                                 "canonicalSha256": digest(canonical),
                                 "sourceBodySha256": digest("begin perform 'abc'; end"),
                                 "canonicalBodySha256": digest("BEGIN PERFORM 'abc'; END")},
            "emptyCatalogContract": {"status": "valid"},
        }
        self.expanded = {
            "source": "g.sql", "line": 2, "startChar": 12, "endChar": 12 + len(template),
            "sqlSha256": digest(template), "sourceFileSha256": digest(client), "kind": "psql-variable",
            "clientSql": client, "clientSha256": digest(client), "serverSql": server,
            "serverSqlSha256": digest(server), "canonicalSql": "DO 'BEGIN NULL; END'",
            "canonicalSqlSha256": digest("DO 'BEGIN NULL; END'"),
            "sourceExecutionSqlstate": "00000", "canonicalExecutionSqlstate": "00000",
            "nativeDefinition": {"stage": "compileInline", "sourceSqlstate": "00000",
                                 "canonicalSha256": digest("DO 'BEGIN NULL; END'"),
                                 "sourceBodySha256": digest("begin null; end"),
                                 "canonicalBodySha256": digest("BEGIN NULL; END")},
            "emptyCatalogContract": {"status": "unsupported"},
        }
        self.programs = {"definitions": [self.direct], "psqlTemplateBodies": [self.expanded]}

    def test_source_and_inline_hashes(self):
        check_plpgsql_sources(self.programs, self.source)
        for group, field, changed in [
            ("definitions", "line", 2), ("definitions", "endChar", 17),
            ("definitions", "sqlSha256", "1" * 64), ("definitions", "serverSqlSha256", "2" * 64),
            ("psqlTemplateBodies", "serverSql", "DO 'other';"),
            ("psqlTemplateBodies", "clientSql", "DO :'body';"),
            ("psqlTemplateBodies", "sourceFileSha256", "3" * 64),
            ("psqlTemplateBodies", "canonicalSqlSha256", "4" * 64),
            ("psqlTemplateBodies", "canonicalExecutionSqlstate", "42601"),
        ]:
            altered = copy.deepcopy(self.programs)
            altered[group][0][field] = changed
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_plpgsql_sources(altered, self.source)
        for group in self.programs:
            for field in ("canonicalSha256", "sourceBodySha256", "canonicalBodySha256"):
                altered = copy.deepcopy(self.programs)
                del altered[group][0]["nativeDefinition"][field]
                with self.subTest(group=group, field=field), self.assertRaises(AssertionError):
                    check_plpgsql_sources(altered, self.source)
        self.direct["nativeDefinition"]["canonicalBodySha256"] = "0" * 64
        with self.assertRaisesRegex(AssertionError, "canonical DO body"):
            check_plpgsql_sources(self.programs, self.source)

    def test_polling_binds_both_spellings_and_counter(self):
        template = "where pid = :'oldpid'"
        proof = dict(stage="inline-entry", pid=42, counter="c", initial=0, maxClears=2147483647,
                     overflowSqlstate="22003", refresh="pg_stat_clear_snapshot")
        body = dict(status="valid", externalConditions=["finite observation bound"], backendPolling=proof)
        row = dict(psqlInputs=dict(oldpid="42"), serverSql="where pid = '42'",
                   canonicalSql='WHERE ("pid" = 42)', emptyCatalogContract=body)
        check_backend_polling(template, row)
        for update in (dict(psqlInputs={}), dict(serverSql="where pid = '24'"),
                       dict(canonicalSql='WHERE ("pid" = 24)'),
                       dict(emptyCatalogContract=dict(body, externalConditions=[])),
                       dict(emptyCatalogContract=dict(body, backendPolling=None))):
            with self.subTest(update=update), self.assertRaises(AssertionError):
                check_backend_polling(template, dict(row, **update))
        for update in (dict(pid=24), dict(initial=False), dict(maxClears=10), dict(refresh="other")):
            with self.subTest(update=update), self.assertRaises(AssertionError):
                changed = dict(body, backendPolling=dict(proof, **update))
                check_backend_polling(template, dict(row, emptyCatalogContract=changed))

    def test_multiple_do_commands_are_not_one_body(self):
        for sql in ("DO $$one$$; DO $$two$$;", "DO 'one' 'two';"):
            with self.subTest(sql=sql), self.assertRaises(AssertionError):
                inline_digest(sql)

    def test_execution_includes_expansions_and_preserves_each_cross_tabulation(self):
        named = {"emptyCatalogContract": {"status": "invalid"},
                 "nativeDefinition": {"stage": "create", "sourceSqlstate": "00000"},
                 "creationContracts": {"source": {"status": "valid"}}}
        rows = [named, self.direct, self.expanded]
        replay = {"bodyVsRegistration": {"invalid/valid": 1},
                  "emptyBodyAndNativeCreation": {"invalid/00000": 1},
                  "emptyInlineAndNativeCompilation": {"valid/00000": 1, "unsupported/00000": 1}}
        self.assertEqual(plpgsql_execution(rows, replay), {"valid": 1, "invalid": 1, "unsupported": 1})
        for key in replay:
            with self.subTest(key=key), self.assertRaisesRegex(AssertionError, key):
                plpgsql_execution(rows, {**replay, key: {}})
        # The aggregate histogram is unchanged when the two statuses are exchanged.
        named["emptyCatalogContract"], self.direct["emptyCatalogContract"] = (
            self.direct["emptyCatalogContract"], named["emptyCatalogContract"])
        with self.assertRaisesRegex(AssertionError, "bodyVsRegistration"):
            plpgsql_execution(rows, replay)


class StaticComparisonTests(unittest.TestCase):
    def setUp(self):
        self.rows = [{"sql": sql, "native": "accepted", "emptyCatalogContract": {"status": status}}
                     for sql, status in [("SELECT 1", "valid"), ("SELECT x", "invalid")]]
        ordered = sorted((hashlib.sha256(row["sql"].encode()).hexdigest(), symbol)
                         for row, symbol in zip(self.rows, "VI", strict=True))
        keys = "".join(digest for digest, _ in ordered)
        self.baseline = {"sortedInputHashesSha256": hashlib.sha256(keys.encode()).hexdigest(),
                         "legend": {"V": "valid", "I": "invalid", "U": "unsupported"},
                         "statuses": ["".join(symbol for _, symbol in ordered)]}

    def test_order_independent_with_same_totals(self):
        self.assertEqual(compare_catalog_rows(self.rows[::-1], self.baseline), {"valid/valid": 1, "invalid/invalid": 1})
        a, b = self.rows
        a["emptyCatalogContract"], b["emptyCatalogContract"] = b["emptyCatalogContract"], a["emptyCatalogContract"]
        with self.assertRaisesRegex(AssertionError, "changed from"):
            compare_catalog_rows(self.rows, self.baseline)

    def test_changed_input_is_detected_even_when_status_is_unchanged(self):
        self.rows[0]["sql"] = "SELECT 2"
        with self.assertRaisesRegex(AssertionError, "population changed"):
            compare_catalog_rows(self.rows, self.baseline)


class RenderingHistoryTests(unittest.TestCase):
    def setUp(self):
        import json
        from summarize_postgresql_typed_coverage import historical_renderings

        proc = dict(source="functions.sql", line=7, stage="sql-creation",
                    sourceProcSha256="source", canonicalProcSha256="stored-old")
        self.old = [dict(sqlSha256="a", canonicalSha256="old", sourceSqlstate="00000",
                         initialCreation=[proc]),
                    dict(sqlSha256="b", canonicalSha256="other-old", sourceSqlstate="42P01")]
        self.current = [dict(self.old[0], canonicalSha256="new",
                             initialCreation=[dict(proc, canonicalProcSha256="stored-new")]),
                        dict(self.old[1], canonicalSha256="other-new")]
        changes = [["a", "old", "new", [[0, "functions.sql", 7, "sql-creation", "source",
                                         "stored-old", "stored-new"]]],
                   ["b", "other-old", "other-new", []]]
        pin = hashlib.sha256(json.dumps(changes, separators=(",", ":")).encode()).hexdigest()
        self.project = lambda rows: historical_renderings(rows, self.old, pin)

    def test_only_reviewed_spelling_changes_are_projected(self):
        before = copy.deepcopy(self.current)
        rows, report = self.project(self.current[::-1])
        self.assertEqual(rows, self.old[::-1])
        self.assertEqual(self.current, before)
        self.assertEqual((report["statements"], report["registrations"]), (2, 1))

    def test_changed_rendering_or_registration_cannot_borrow_a_receipt(self):
        changed = [dict(self.current[0], canonicalSha256="other-new"),
                   dict(self.current[1], canonicalSha256="new")]
        for rows in (changed, self.current[:1], self.old, self.current * 2):
            with self.assertRaises(AssertionError):
                self.project(rows)
        for field in ("source", "line", "sourceProcSha256", "canonicalProcSha256", "stage"):
            rows = copy.deepcopy(self.current)
            rows[0]["initialCreation"][0][field] = "changed"
            with self.subTest(field=field), self.assertRaises(AssertionError):
                self.project(rows)

    def test_reviewed_rendering_does_not_mask_a_changed_judgment(self):
        import json
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from summarize_postgresql_typed_coverage import preserve_static_cases

        with TemporaryDirectory() as tmp:
            ref = Path(tmp) / "prior.json"
            ref.write_text(json.dumps(dict(rows=self.old)))
            pin = hashlib.sha256(ref.read_bytes()).hexdigest()
            changed = [dict(self.current[0], sourceSqlstate="42883"), self.current[1]]
            rows, _ = self.project(changed)
            with self.assertRaisesRegex(AssertionError, "lost static result"):
                preserve_static_cases(rows, reference=ref, reference_sha=pin)


class BodyProgressTests(unittest.TestCase):
    def test_per_definition_before_after_and_template_identity(self):
        from summarize_postgresql_typed_coverage import PRIOR_INDEX, PL_TEMPLATES, definition_progress
        import csv
        import io

        records = list(csv.DictReader(io.StringIO(PRIOR_INDEX.read_text()), delimiter="\t"))
        for r in records:
            r["plpgsqlTemplateSha256"] = PL_TEMPLATES.get((r["source"], r["line"]), "")
            if r["plpgsqlTemplateSha256"]:
                r["serverSqlSha256"] = "1" * 64

        def render(rows):
            result = io.StringIO()
            writer = csv.DictWriter(result, delimiter="\t", fieldnames=rows[0].keys())
            writer.writeheader()
            writer.writerows(rows)
            return result.getvalue().encode()

        comparison = definition_progress(render(records[::-1]))
        self.assertEqual(sum(comparison["transitions"].values()), 1021)
        valid = next(i for i, row in enumerate(records) if row["emptyCatalogStatus"] == "valid")
        template = next(i for i, row in enumerate(records) if row["plpgsqlTemplateSha256"])
        for i, field, new in [
            (0, "serverSqlSha256", "1" * 64),
            (0, "sourceSqlstate", "00000"),
            (valid, "emptyCatalogStatus", "unsupported"),
            (template, "plpgsqlTemplateSha256", "1" * 64),
        ]:
            changed = records.copy()
            changed[i] = dict(records[i], **{field: new})
            with self.subTest(field=field), self.assertRaises(AssertionError):
                definition_progress(render(changed))

    def test_native_gains_cannot_be_replaced_by_an_equal_count(self):
        from summarize_postgresql_typed_coverage import STATIC_REFERENCE, preserve_static_cases
        import json

        rows = json.loads(STATIC_REFERENCE.read_text())["rows"]
        self.assertEqual(preserve_static_cases(rows[::-1]), 931)
        with self.assertRaises(AssertionError):
            preserve_static_cases([*rows[1:], rows[-1]])
        rows[0]["columns"][0][1] = "text"
        with self.assertRaises(AssertionError):
            preserve_static_cases(rows)

    def test_family_evidence_is_bound_to_each_prior_registration(self):
        import json
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from summarize_postgresql_typed_coverage import preserve_static_cases

        entries = [dict(stage="sql-creation", source="f.sql", line=line,
                        deferredBody={"code": "routine_polymorphic_invocation"},
                        sourceProcSha256="abc", canonicalProcSha256="def") for line in (1, 7)]
        row = dict(sqlSha256="sql", initialCreation=entries)
        context = {"count": 4, "admitted": 3, "refused": 1}
        contexts = {("sql", "f.sql", 7): context}
        updated = [entries[0], dict(entries[1], familyContext=context)]
        with TemporaryDirectory() as directory:
            ref = Path(directory) / "prior.json"
            ref.write_text(json.dumps({"rows": [row]}))
            prior = dict(reference=ref, reference_sha=hashlib.sha256(ref.read_bytes()).hexdigest(),
                         family_contexts=contexts)
            self.assertEqual(preserve_static_cases([dict(row, initialCreation=updated)], **prior), 1)
            for wrong in (entries, updated[::-1], updated[1:], updated + updated,
                          [dict(entries[0], familyContext=context), entries[1]]):
                with self.assertRaises(AssertionError):
                    preserve_static_cases([dict(row, initialCreation=wrong)], **prior)
            for change in (dict(familyContext={}), dict(deferredBody={}), dict(canonicalProcSha256="x"),
                           dict(sourceProcSha256="x"), dict(unexpected=True)):
                wrong = [updated[0], dict(updated[1], **change)]
                with self.subTest(change=change), self.assertRaises(AssertionError):
                    preserve_static_cases([dict(row, initialCreation=wrong)], **prior)

    def test_invocation_receipts_and_canonical_sql_are_preserved(self):
        import json
        from summarize_postgresql_typed_coverage import (
            BODIES_REFERENCE, BODIES_REFERENCE_SHA256, preserve_static_cases,
        )

        rows = json.loads(BODIES_REFERENCE.read_text())["rows"]
        prior = dict(reference=BODIES_REFERENCE, reference_sha=BODIES_REFERENCE_SHA256)
        self.assertEqual(preserve_static_cases(rows, **prior), 1516)
        i = next(i for i, row in enumerate(rows) if "sourceFunction" in row)
        for field in ("sourceFunction", "canonicalFunction", "canonicalSha256"):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                changed = rows.copy()
                changed[i] = dict(rows[i], **{field: None})
                preserve_static_cases(changed, **prior)

    def test_initial_catalog_observations_survive_followup_replays(self):
        import json
        from summarize_postgresql_typed_coverage import (
            CATALOG_REFERENCE, CATALOG_REFERENCE_SHA256, preserve_static_cases,
        )

        rows = json.loads(CATALOG_REFERENCE.read_text())["rows"]
        prior = dict(reference=CATALOG_REFERENCE, reference_sha=CATALOG_REFERENCE_SHA256)
        self.assertEqual(preserve_static_cases(rows, **prior), 8668)
        for field in ("storage", "skipped", "registration"):
            i = next(i for i, row in enumerate(rows) if field in row)
            with self.subTest(field=field), self.assertRaises(AssertionError):
                changed = rows.copy()
                changed[i] = {k: v for k, v in changed[i].items() if k != field}
                preserve_static_cases(changed, **prior)

    def test_initial_lookups_preserve_settings_and_execution_evidence(self):
        import json
        from summarize_postgresql_typed_coverage import (
            LOOKUPS_REFERENCE, LOOKUPS_REFERENCE_SHA256, preserve_static_cases,
        )
        rows = json.loads(LOOKUPS_REFERENCE.read_bytes())["rows"]
        prior = dict(reference=LOOKUPS_REFERENCE, reference_sha=LOOKUPS_REFERENCE_SHA256)
        self.assertEqual(preserve_static_cases(rows, **prior), 13230)
        for field in ("inline", "session", "sourceFunction", "canonicalFunction"):
            i = next(i for i, row in enumerate(rows) if field in row)
            changed = rows.copy()
            changed[i] = {**rows[i], field: None}
            with self.subTest(field=field), self.assertRaises(AssertionError):
                preserve_static_cases(changed, **prior)

    def test_session_preserves_role_and_registration_observations(self):
        import json
        from summarize_postgresql_typed_coverage import (
            SESSION_REFERENCE, SESSION_REFERENCE_SHA256, preserve_static_cases,
        )
        rows = json.loads(SESSION_REFERENCE.read_bytes())["rows"]
        prior = dict(reference=SESSION_REFERENCE, reference_sha=SESSION_REFERENCE_SHA256)
        self.assertEqual(preserve_static_cases(rows, **prior), 15177)
        for field in ("role", "initialSession", "initialCreation", "maintenanceSqlstate"):
            i = next(i for i, row in enumerate(rows) if field in row)
            changed = rows.copy()
            changed[i] = {**rows[i], field: None}
            with self.subTest(field=field), self.assertRaises(AssertionError):
                preserve_static_cases(changed, **prior)

    def test_invocation_preserves_receipts_and_prepared_failures(self):
        import json
        from summarize_postgresql_typed_coverage import (
            INVOCATION_REFERENCE, INVOCATION_REFERENCE_SHA256, preserve_static_cases,
        )
        rows = json.loads(INVOCATION_REFERENCE.read_bytes())["rows"]
        prior = dict(reference=INVOCATION_REFERENCE, reference_sha=INVOCATION_REFERENCE_SHA256)
        self.assertEqual(preserve_static_cases(rows, **prior), 16073)
        for field in ("initialInline", "executeIntoSqlstate", "sourceFunction", "canonicalFunction"):
            i = next(i for i, row in enumerate(rows) if field in row)
            changed = rows.copy()
            changed[i] = {**rows[i], field: None}
            with self.subTest(field=field), self.assertRaises(AssertionError):
                preserve_static_cases(changed, **prior)

    def test_foreign_preserves_observations_and_registrations(self):
        import json
        from summarize_postgresql_typed_coverage import (
            FOREIGN_REFERENCE, FOREIGN_REFERENCE_SHA256, preserve_static_cases,
        )
        rows = json.loads(FOREIGN_REFERENCE.read_bytes())["rows"]
        prior = dict(reference=FOREIGN_REFERENCE, reference_sha=FOREIGN_REFERENCE_SHA256)
        self.assertEqual(preserve_static_cases(rows, **prior), 16832)
        for field in ("foreign", "replication", "initialInlineRejection", "initialCreation"):
            i = next(i for i, row in enumerate(rows) if field in row)
            changed = rows.copy()
            changed[i] = {**rows[i], field: None}
            with self.subTest(field=field), self.assertRaises(AssertionError):
                preserve_static_cases(changed, **prior)

    def test_definition_observations_are_preserved(self):
        import json
        from summarize_postgresql_typed_coverage import (
            DEFINITIONS_REFERENCE, DEFINITIONS_REFERENCE_SHA256, preserve_static_cases,
        )
        rows = json.loads(DEFINITIONS_REFERENCE.read_bytes())["rows"]
        prior = dict(reference=DEFINITIONS_REFERENCE, reference_sha=DEFINITIONS_REFERENCE_SHA256)
        self.assertEqual(preserve_static_cases(rows, **prior), 17760)
        for field in ("initialDefinition", "languageCreation", "initialInline", "initialCreation"):
            i = next(i for i, row in enumerate(rows) if field in row)
            changed = rows.copy()
            changed[i] = {**rows[i], field: None}
            with self.subTest(field=field), self.assertRaises(AssertionError):
                preserve_static_cases(changed, **prior)

    def test_first_use_preserves_location_multiplicity_and_evidence(self):
        import json
        from summarize_postgresql_typed_coverage import FOREIGN_CHECKPOINT, preserve_invocations
        rows = json.loads(FOREIGN_CHECKPOINT.read_bytes())["plpgsql"]["initialInvocations"]
        self.assertEqual(preserve_invocations(rows), 21)
        for bad in (rows[1:], rows + rows[:1], [dict(rows[0], primary="different"), *rows[1:]]):
            with self.assertRaises(AssertionError):
                preserve_invocations(bad)


class OpenObligationsTests(unittest.TestCase):
    def test_distinct_statements_and_body_occurrences_remain_separate(self):
        import csv
        from summarize_postgresql_typed_coverage import open_obligations
        judgment = {"status": "unsupported", "code": "type"}
        row = {"native": "accepted", "nativeNodeOrState": "CreateFunctionStmt",
               "sql": "input", "canonical": "output", "emptyCatalogContract": judgment,
               "locations": [["a.sql", 3, 0, 9], ["a.sql", 1, 0, 9]]}
        source = {"rows": [row], "nativeAcceptedEmptyCatalogContracts": {"unsupported": 1},
                  "unsupportedDiagnostics": {"type": 1}}
        routine = {"source": "a.sql", "line": 1, "contract": "unsupported", "diagnostic": "type",
                   "nativeCreateSqlstate": "00000", "sqlSha256": "a" * 64, "canonicalSha256": "b" * 64}
        sql = {"definitions": [routine, dict(routine, line=3)], "emptyCatalogContracts": {"unsupported": 2}}
        block = {"source": "p.sql", "line": 7, "sqlSha256": "c" * 64,
                 "initialBodyContract": {"source": {"status": "unsupported", "diagnostic": {"code": "expr"}}},
                 "nativeDefinition": {"stage": "compileInline", "sourceSqlstate": "42704", "canonicalSha256": "d" * 64}}
        pl = {"definitions": [block], "initialBodyCounts": {"source/unsupported": 1}}
        content, counts = open_obligations(source, sql, pl)
        self.assertEqual(counts, {"statement": 1, "sql-body": 2, "plpgsql-body": 1})
        rows = list(csv.DictReader(content.decode().splitlines(), delimiter="\t"))
        statement, = [r for r in rows if r["population"] == "statement"]
        self.assertEqual((statement["line"], statement["occurrences"]), ("1", "2"))
        self.assertEqual([r["definitionSqlstate"] for r in rows if r["population"] == "plpgsql-body"], ["42704"])
        row["locations"].reverse()
        sql["definitions"].reverse()
        self.assertEqual(open_obligations(source, sql, pl)[0], content)
        for changed in [dict(source, rows=[row, row], unsupportedDiagnostics={"type": 2}),
                        dict(source, unsupportedDiagnostics={"other": 1}), dict(source, rows=[])]:
            with self.assertRaises(AssertionError):
                open_obligations(changed, sql, pl)
        block["nativeDefinition"]["canonicalSha256"] = ""
        with self.assertRaises(AssertionError):
            open_obligations(source, sql, pl)

    def test_only_exact_reviewed_withdrawals_can_reopen(self):
        import csv
        from summarize_postgresql_typed_coverage import ACCESS_OPEN, ACCESS_OPEN_SHA256, prior_obligations
        header = ACCESS_OPEN.read_bytes().splitlines(keepends=True)[0]
        line = b"statement\tp.sql\t3\t2\tSelectStmt\tsystem_catalog_snapshot\t\ta\tb\n"
        expected, = csv.DictReader((header + line).decode().splitlines(), delimiter="\t")
        withdrawn = {("statement", "p.sql", "3", "a"): expected}
        def compare(data):
            return prior_obligations(header + data, ACCESS_OPEN, ACCESS_OPEN_SHA256, withdrawn=withdrawn)
        self.assertEqual(compare(line)["reopened"], {"statement": 1})
        for data in (b"", line.replace(b"p.sql", b"q.sql"), line.replace(b"\tb\n", b"\tc\n"),
                     line.replace(b"snapshot", b"unknown"), line + line):
            with self.assertRaises(AssertionError):
                compare(data)

    def test_open_obligations_preserve_identity_across_checkpoints(self):
        from summarize_postgresql_typed_coverage import DEFINITIONS_OPEN, prior_obligations
        rows = DEFINITIONS_OPEN.read_bytes().splitlines(keepends=True)
        comparison = prior_obligations(b"".join(rows[:1] + rows[2:]))
        self.assertEqual(comparison["resolved"], {"plpgsql-body": 1})
        self.assertEqual(comparison["remaining"]["statement"], 3254)
        for column in (1, 2, 3, 4, 6, 7, 8):
            fields = rows[1].split(b"\t")
            fields[column] = b"other"
            with self.assertRaises(AssertionError):
                prior_obligations(rows[0] + b"\t".join(fields))
        with self.assertRaises(AssertionError):
            prior_obligations(rows[0] + rows[1] + rows[1])


class AdditionalInvocationTests(unittest.TestCase):
    def test_vectors_are_new_source_bound_and_include_the_full_result(self):
        from unittest.mock import patch
        from summarize_postgresql_typed_coverage import additional, additional_calls
        key = {"language": "sql", "source": "test.sql", "line": 12, "sqlSha256": "a" * 64}
        original = {"calls": [dict(key, formalOids=[2283], invocationTypes=["integer"])]}
        rows = [dict(key, family=family, types=types, outputs=[], fields=[["f", types[0]]], rows=[["2"]])
                for family, types, _ in additional.contexts([2283])]
        digest = additional.digest(additional.encoded(rows))
        report = {"calls": rows, "counts": {"sql/wide": 1, "sql/decimal": 1}, "receiptsSha256": digest}
        with patch.object(additional, "EXPECTED", digest):
            self.assertEqual(additional_calls(report, original)["invocations"], 2)
            for change in ({"line": 13}, {"types": ["integer"]}, {"family": "decimal"}, {"rows": [["3"]]},
                           {"fields": [["other", "bigint"]]}):
                bad = dict(report, calls=[dict(rows[0], **change), rows[1]])
                with self.subTest(change=change), self.assertRaises(AssertionError):
                    additional_calls(bad, original)
