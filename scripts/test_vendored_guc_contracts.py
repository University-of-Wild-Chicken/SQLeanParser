"""Invariants for the independent PostgreSQL session-settings replay."""
import json
import re
import unittest
from pathlib import Path
from unittest.mock import patch

import check_vendored_guc_contracts as checker


def entry(name, value):
    image = {"display": value, "overridden": False}
    return {"name": name, "current": image, "onCommit": image, "onRollback": image}


class VendoredSettingsTests(unittest.TestCase):
    def test_compact_progress_preserves_prior_actions_and_checks_hooks(self):
        archive = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
                   / "2026-12-22-running-modes/vendored-guc-contracts.json")
        rows = json.loads(archive.read_bytes())["rows"]
        changed = [row for row in rows if row["sqlSha256"] in checker.COMPACT_HOOKS]
        self.assertEqual(len(changed), 10)
        prior = next(row for row in rows if row["compactStatus"] == "invalid")
        from check_select_dependencies_cli import corpus
        names = {checker.sha(s): s for s in corpus()
                 if re.match(r"(?i)^SET (?:SESSION |LOCAL )?(?:ROLE|SESSION AUTHORIZATION) ", s)}
        selected = []
        for row in rows:
            sql = names.get(row["sqlSha256"])
            if not sql or row["compactStatus"] != "unsupported":
                continue
            name = sql.rstrip(";").split()[-1].strip("'").lower()
            action = checker.conditional_action("AUTHORIZATION" in sql.upper(), name)
            row.update(compactStatus="valid", compactAction=action)
            selected.append(row)
        self.assertEqual(len(selected), 159)
        for row in changed:
            self.assertEqual(row["compactStatus"], "unsupported")
            key = checker.COMPACT_HOOKS[row["sqlSha256"]]
            code = row["native"]["sqlstate"]
            action = (dict(kind="display", value=row["native"]["values"][key]) if code == "00000"
                      else dict(kind="refuse", sqlState=code))
            row.update(compactStatus=row["status"], compactAction=action)
        from check_parameter_effects_cli import changed as parameters
        new = {checker.sha(s): s for s in parameters()}
        for row in rows:
            sql = new.get(row["sqlSha256"])
            if sql is None:
                continue
            self.assertEqual(row["compactStatus"], "unsupported")
            key, = checker.targets(sql)
            if sql.upper().startswith("RESET "):
                action = dict(kind="restore")
            elif key in checker.QUOTED_LISTS:
                action = dict(kind="identifier", name=sql.rstrip(";").split()[-1].strip("'"))
            else:
                action = dict(kind="display", value=row["native"]["values"][key])
            row.update(compactStatus="valid", compactAction=action)
        result = checker.compact_progress(rows)
        self.assertEqual((result["preserved"], result["resolved"]), (401, {"valid": 233, "invalid": 2}))
        with patch.dict(action, kind="wrong"), self.assertRaisesRegex(AssertionError, "unexpected compact parameter"):
            checker.compact_progress(rows)
        action = selected[0]["compactAction"]
        for key, value in [("name", "other"), ("absent", "42501"), ("denied", "22023"),
                           ("allowSetMembership", not action["allowSetMembership"])]:
            with patch.dict(action, {key: value}), self.assertRaisesRegex(AssertionError, "changed identity"):
                checker.compact_progress(rows)
        for row in changed:
            key = "value" if row["compactStatus"] == "valid" else "sqlState"
            old = row["compactAction"][key]
            row["compactAction"][key] = "wrong"
            with self.assertRaisesRegex(AssertionError, "incorrect compact hook"):
                checker.compact_progress(rows)
            row["compactAction"][key] = old
        wrong = changed[0]["canonicalNative"]
        changed[0]["canonicalNative"] = {}
        with self.assertRaisesRegex(AssertionError, "unexpected new compact hook"):
            checker.compact_progress(rows)
        changed[0]["canonicalNative"] = wrong
        for q in ("SET client_encoding TO 'UTF8';", "SET client_encoding TO UTF8;"):
            previous = next(row for row in rows if row["sqlSha256"] == checker.sha(q))
            self.assertEqual(previous["compactAction"]["value"], "UTF8")
            previous["compactAction"]["value"] = "LATIN1"
            with self.assertRaisesRegex(AssertionError, "changed compact decision"):
                checker.compact_progress(rows)
            previous["compactAction"]["value"] = "UTF8"
        prior["compactStatus"] = "unsupported"
        with self.assertRaisesRegex(AssertionError, "changed compact decision"):
            checker.compact_progress(rows)

    def lookup(self, success):
        name = "temp_buffers" if success else "no_such_variable"
        sql = f"SET {name} = 100;"
        state, status = ("00000", "valid") if success else ("42704", "invalid")
        native = dict(sqlstate=state, values={name: "800kB" if success else None}, warnings=[], rows=[])
        receipt = dict(status=status, native=native, canonicalNative=native)
        before = dict(phase="idle", entries=[entry(name, "8MB")] if success else [],
                      closedNames=[] if success else [name])
        after = dict(phase="idle", entries=[entry(name, "800kB")], closedNames=[]) if success else None
        plan = dict(operation="SET", resolution="registration", status="unsupported", conditions=["catalog"],
                    obligations=[dict(field="sessionSettings", type="SessionGucContract.State")])
        lookup = dict(before=before, after=after, sqlstate=None if success else state, priorReason="guc_catalog")
        result = dict(status=status, staticContract=plan, sessionLookup=lookup, externalConditions=["fresh"])
        if success:
            result.update(evidence="declarative-derivation", commandTag="SET", warnings=[], resultRows=[])
        else:
            result.update(evidence="none", diagnostic=dict(code="postgresql." + state))
        self.assertEqual(checker.check_compact_action(sql, receipt, result, {}),
                         dict(kind="sessionLookup", sqlState=state, values=native["values"]))
        return sql, receipt, result

    def test_session_lookup_preserves_prerequisite(self):
        sql, receipt, result = self.lookup(True)
        for part, change in [(result["staticContract"], dict(status="valid")),
                             (result["staticContract"], dict(operation="RESET")),
                             (result, dict(warnings=["unexpected"])),
                             (result["sessionLookup"]["after"], dict(entries=[entry("temp_buffers", "8MB")]))]:
            with patch.dict(part, change), self.assertRaises(AssertionError):
                checker.check_compact_action(sql, receipt, result, {})

    def test_session_lookup_requires_closed_absence(self):
        sql, receipt, result = self.lookup(False)
        lookup = result["sessionLookup"]
        for part, change in [(lookup["before"], dict(closedNames=[])), (lookup, dict(after=lookup["before"])),
                             (lookup, dict(sqlstate="22023")), (receipt, dict(canonicalNative={}))]:
            with patch.dict(part, change), self.assertRaises(AssertionError):
                checker.check_compact_action(sql, receipt, result, {})

    def test_compact_display_distinguishes_local_autocommit(self):
        native = {"values": {"enable_sort": "on"}, "sqlstate": "00000", "rows": []}
        receipt = {"status": "valid", "native": native, "canonicalNative": native}
        plan = {"status": "valid", "key": "enable_sort", "scope": "localScope", "operation": "SET",
                "resolution": "stock-setting", "action": {"kind": "display", "value": "off"},
                "conditions": ["stock"], "obligations": []}
        result = {"status": "valid", "staticContract": plan, "externalConditions": ["stock"],
                  "outputColumns": [], "resultRows": [], "commandTag": "SET"}
        session = {"entries": [entry("enable_sort", "on")]}
        checker.check_compact_action("SET LOCAL enable_sort = off;", receipt, result, session)
        native["values"]["enable_sort"] = "off"
        with self.assertRaises(AssertionError):
            checker.check_compact_action("SET LOCAL enable_sort = off;", receipt, result, session)
        native["values"]["enable_sort"] = "on"
        plan["scope"] = "implicit"
        with self.assertRaises(AssertionError):
            checker.check_compact_action("SET enable_sort = off;", receipt, result, session)

    def test_compact_changes_use_session_images_and_identifier_rules(self):
        for key, sql, action, initial, expected, wrong in [
            ("datestyle", "SET DateStyle TO SQL;", dict(kind="dateStyle", style="SQL", order=None),
             "Postgres, YMD", "SQL, YMD", "SQL, MDY"),
            ("search_path", "SET search_path TO one, 'a,b', 'select';",
             dict(kind="searchPath", names=["one", "a,b", "select"]),
             "public", 'one, "a,b", "select"', 'one, a,b, select'),
            ("work_mem", "RESET work_mem;", dict(kind="restore"), "8MB", "4MB", "8MB"),
        ]:
            with self.subTest(key=key):
                target = entry(key, initial)
                target["reset"] = {"display": "4MB" if key == "work_mem" else initial}
                session = dict(entries=[target, entry("quote_all_identifiers", "off")], quoteKeywords=["select"])
                native = dict(values={key: expected}, sqlstate="00000", rows=[])
                receipt = dict(status="valid", native=native, canonicalNative=native)
                op = sql.split()[0]
                plan = dict(status="valid", key=key, scope="implicit", operation=op, resolution="stock-setting",
                            action=action, conditions=["stock"], obligations=[])
                result = dict(status="valid", staticContract=plan, externalConditions=["stock"],
                              outputColumns=[], resultRows=[], commandTag=op)
                checker.check_compact_action(sql, receipt, result, session)
                native["values"][key] = wrong
                with self.assertRaises(AssertionError):
                    checker.check_compact_action(sql, receipt, result, session)

    def test_compact_refusal_must_preserve_sqlstate(self):
        native = {"sqlstate": "22023"}
        receipt = {"status": "invalid", "native": native, "canonicalNative": native}
        plan = {"status": "invalid", "key": "xmloption", "operation": "SET", "resolution": "stock-setting",
                "action": {"kind": "refuse", "sqlState": "22023"}, "conditions": ["stock"], "obligations": []}
        result = {"status": "invalid", "staticContract": plan, "externalConditions": ["stock"],
                  "diagnostic": {"code": "postgresql.22023"}}
        session = {"entries": [entry("xmloption", "content")]}
        checker.check_compact_action("SET xmloption = bad;", receipt, result, session)
        plan["action"]["sqlState"] = "0A000"
        with self.assertRaises(AssertionError):
            checker.check_compact_action("SET xmloption = bad;", receipt, result, session)

    def test_original_targets(self):
        for sql, expected in [
            ('SET LOCAL custom."bad-guc" TO 42;', {"custom.bad-guc"}),
            ('SHOW special."weird name";', {"special.weird name"}),
            ('SET LOCAL TIME ZONE 10.5;', {"timezone"}),
            ('SET XML OPTION CONTENT;', {"xmloption"}),
            ('SET SESSION SESSION AUTHORIZATION DEFAULT;', checker.ROLES),
            ('SET SESSION ROLE foo;', checker.ROLES),
            ('RESET "session_authorization";', checker.ROLES),
            ('SET SESSION CHARACTERISTICS AS TRANSACTION READ ONLY;',
             checker.TX | {"default_" + n for n in checker.TX}),
            ('SET max_parallel_workers_per_gather=2;', {"max_parallel_workers_per_gather"}),
        ]:
            with self.subTest(sql=sql):
                self.assertEqual(checker.targets(sql), expected)

    def test_unpinned_cohort_rejected(self):
        with self.assertRaises(AssertionError):
            checker.population({"rows": []})

    def test_cohort_does_not_depend_on_current_diagnostics(self):
        sql = [f"SET variable{i} = 0;" for i in range(657)] + ["SHOW custom.x;", "RESET custom.y;"]
        rows = [{"native": "accepted", "nativeNodeOrState": checker.FAMILIES[q.split()[0]], "sql": q,
                 "emptyCatalogContract": {"status": "valid"}} for q in sql]
        with patch.object(checker, "COHORT", checker.sha("".join(sorted(map(checker.sha, sql))))):
            others = [{**rows[0], "sql": q} for q in ("RESET work_mem;", "SET enable_seqscan = 0;")]
            self.assertEqual(checker.initial_cohort(others + rows), rows)
            rows[0]["sql"] = "SET changed = 0;"
            with self.assertRaises(AssertionError):
                checker.initial_cohort(rows)

    def test_initial_projection_checks_roles_and_reset_images(self):
        keys = checker.ROLES | {"quote_all_identifiers", "search_path", "work_mem"}
        entries = {k: dict(entry(k, "demo"), reset={"display": "demo", "overridden": False}) for k in keys}
        inventory = {"entries": entries, "roles": [{"name": "sqlean_test", "parameterGrants": []}],
                     "authenticated": "sqlean_test", "quoteKeywords": ["all"]}
        state = {**inventory, "entries": list(entries.values()), "phase": "idle", "snapshotTaken": False,
                 "recovery": False, "allSettings": False, "reservedPrefixes": ["plpgsql"],
                 "timeZones": [], "closedNames": []}
        def run(projection):
            return checker.fresh_projection(inventory, {"work_mem"},
                                            {"status": "valid", "outputSessionSettings": projection})
        self.assertEqual(run(state), entries)
        for mutation in ({"roles": []}, {"authenticated": "unknown"}, {"snapshotTaken": True},
                         {"entries": [{**e, "reset": {}} for e in state["entries"]]}):
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                run({**state, **mutation})

    def test_equal_totals_cannot_hide_lost_decisions(self):
        hashes = sorted(checker.sha(str(i)) for i in range(132))
        with patch.object(checker, "COHORT", checker.sha("".join(hashes))), \
                patch.object(checker, "PRIOR_RESULTS", "vi" + "u" * 130):
            rows = [{"sqlSha256": key, "status": state}
                    for key, state in zip(hashes, ["valid", "invalid"] + ["valid"] * 123 + ["invalid"] * 7,
                                          strict=True)]
            comparison = checker.baseline(list(reversed(rows)))
            self.assertEqual(comparison["transitions"]["valid/valid"], 1)
            rows[0]["status"], rows[1]["status"] = rows[1]["status"], rows[0]["status"]
            with self.assertRaisesRegex(AssertionError, "lost session decision"):
                checker.baseline(rows)

    def test_latest_explicit_decisions_are_bound_to_their_inputs(self):
        import json
        keys = sorted(checker.sha(str(i)) for i in range(659))
        rows = [dict(sqlSha256=k, canonicalSha256=checker.sha(k), status="valid") for k in keys]
        rows[0].update(status="invalid", diagnostic="postgresql.22023")
        for i in sorted(checker.PROJECTED_GAPS)[:7]:
            rows[i].update(status="invalid", diagnostic="postgresql.42704")
        preserved = [r for i, r in enumerate(rows) if i not in checker.PROJECTED_GAPS]
        digest = checker.sha(json.dumps(preserved, sort_keys=True, separators=(",", ":")))
        with patch.object(checker, "COHORT", checker.sha("".join(keys))), \
                patch.object(checker, "PROJECTED_DIGEST", digest):
            result = checker.supplied_comparison(list(reversed(rows)))
            self.assertEqual(result["preserved"], 635)
            rows[0]["diagnostic"] = "postgresql.42501"
            with self.assertRaisesRegex(AssertionError, "lost a previously checked"):
                checker.supplied_comparison(rows)
            rows[0]["diagnostic"] = "postgresql.22023"
            rows[min(checker.PROJECTED_GAPS)]["status"] = "unsupported"
            with self.assertRaisesRegex(AssertionError, "settings hook frontier"):
                checker.supplied_comparison(rows)

    @patch.object(checker, "observed", return_value="t")
    @patch.object(checker, "hook_catalog", return_value={"tableMethods": ["heap"]})
    def test_new_hook_metadata_does_not_change_the_old_snapshot(self, catalog, observed):
        before = {"entries": [{"name": n} for n in ("work_mem", "session_preload_libraries",
                  "restrict_nonsystem_relation_kind")], "timeZones": ["UTC"]}
        enriched = checker.with_hooks([], before)
        self.assertNotIn("hooks", before)
        self.assertEqual(before["timeZones"], ["UTC"])
        self.assertTrue(all("listQuote" not in e for e in before["entries"]))
        self.assertEqual(enriched["hooks"], catalog.return_value)
        self.assertEqual(enriched["timeZones"], ["UTC", *checker.POSIX_ZONES])
        self.assertNotIn("listInput", enriched["entries"][0])
        for e, quote in zip(enriched["entries"][1:], [True, False], strict=True):
            self.assertTrue(e["listInput"])
            self.assertEqual(e["listQuote"], quote)
        self.assertEqual(observed.call_count, len(checker.POSIX_ZONES))

    def test_locale_probes_restore_the_process_locale(self):
        import locale
        current = locale.setlocale(locale.LC_TIME)
        self.assertTrue(checker.locale_fact("lc_time", "C")["installed"])
        self.assertFalse(checker.locale_fact("lc_time", "sqlean-uninstalled-locale")["installed"])
        self.assertEqual(locale.setlocale(locale.LC_TIME), current)

    def test_multiple_commands_never_sent(self):
        for sql in ("SET work_mem = 64; SELECT 1;", "SET work_mem = 64\n\\echo ok", "SELECT 1;"):
            with self.subTest(sql=sql), self.assertRaises(AssertionError):
                checker.native([], sql, {"work_mem"})

    @patch.object(checker, "native")
    def test_valid_transition_must_match_native_and_preserve_other_entries(self, native):
        sql = "SET work_mem = 64;"
        native.return_value = ("00000", {"work_mem": "64kB"}, [], [])
        before = {"work_mem": entry("work_mem", "1MB"), "role": entry("role", "none")}
        after = [entry("work_mem", "64kB"), before["role"]]
        result = {"status": "valid", "commandTag": "SET", "warnings": [], "resultRows": [],
                  "outputSessionSettings": {"entries": after}}
        checker.compare([], sql, {"work_mem"}, result, before)
        for name, changed in (("role", "other"), ("work_mem", "1MB")):
            with self.subTest(name=name), self.assertRaises(AssertionError):
                mutated = [entry(name, changed) if row["name"] == name else row for row in after]
                checker.compare([], sql, {"work_mem"}, {**result, "outputSessionSettings": {"entries": mutated}},
                                before)

    @patch.object(checker, "native")
    def test_rejected_command_must_preserve_state(self, native):
        sql = "SET work_mem TO 1;"
        before = {"work_mem": entry("work_mem", "1MB")}
        rejected = {"status": "invalid", "diagnostic": {"code": "postgresql.22023"}}
        for code, value in (("22023", "64kB"), ("00000", "1MB"), ("42501", "1MB")):
            with self.subTest(code=code), self.assertRaises(AssertionError):
                native.return_value = (code, {"work_mem": value}, [], [])
                checker.compare([], sql, {"work_mem"}, rejected, before)


if __name__ == "__main__":
    unittest.main()
