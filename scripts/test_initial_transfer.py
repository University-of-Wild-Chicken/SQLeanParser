"""Bind utility and temporary view receipts to reviewed SQL and native observations."""
import json
import unittest
from unittest.mock import Mock, call, patch

import check_initial_transfer_cli as gate


class UtilityTests(unittest.TestCase):
    def setUp(self):
        self.rows = []
        self.receipts = []
        self.pins = {"QUERY_COUNT": 0, "QUERY_REVIEWED": gate.fingerprint([]),
                     "QUERY_OBSERVATIONS": gate.sha("[]"), "REGISTRATION_COUNT": 0, "REGISTRATION_REVIEWED": gate.fingerprint([]),
                     "REGISTRATION_OBSERVATIONS": gate.sha("[]"), "COUNTS": {}, "SERIES_COUNT": 0, "REVIEWED": gate.fingerprint([]),
                     "SERIES_REVIEWED": gate.fingerprint([]), "OBSERVATIONS": gate.sha("[]"),
                     "SERIES_OBSERVATIONS": gate.sha("[]"), "TEMP_VIEW_COUNT": 0,
                     "TEMP_VIEW_REVIEWED": gate.fingerprint([]), "TEMP_VIEW_OBSERVATIONS": gate.sha("[]")}
        for name, profile, sql, rendered, code, reason, routine in (
            ("EXPLAIN", gate.PROFILE, "EXPLAIN CREATE TABLE t AS SELECT 1/0",
             'EXPLAIN CREATE TABLE "t" AS SELECT (1 / 0) WITH DATA;', "22012", "division by zero", "int4div"),
            ("PREPARE", gate.VIEW_PROFILE, "PREPARE p AS SELECT * FROM absent_f()",
             'PREPARE "p" AS SELECT * FROM "absent_f"();', "42883", "function absent_f() does not exist",
             "ParseFuncOrColumn"),
        ):
            node = name.title() + "Stmt"
            item = {"sqlstate": code, "endpoint": None, "primary": reason, name.lower() + "Routine": routine}
            self.rows.append(dict(native="accepted", nativeNodeOrState=node, sql=sql, canonical=rendered,
                                  emptyCatalogContract=dict(profile=profile, status="invalid", code="postgresql." + code)))
            entry = (gate.sha(sql), gate.sha(rendered), node, item)
            self.receipts.append(dict(sqlSha256=entry[0], canonicalSha256=entry[1], node=node, initialTransfer=item,
                                      status="invalid", sourceSqlstate=code, canonicalSqlstate=code))
            self.pins[name + "_COUNT"] = 1
            self.pins[name + "_REVIEWED"] = gate.fingerprint([(node, sql, rendered)])
            self.pins[name + "_OBSERVATIONS"] = gate.sha(json.dumps([entry], sort_keys=True))

    def test_pair_authorization(self):
        with patch.multiple(gate, **self.pins):
            self.assertEqual(len(gate.authorize(self.rows)), 4)
            for row in self.rows:
                for edit in ({"canonical": row["sql"]}, {"sql": row["canonical"]}, {"nativeNodeOrState": "ViewStmt"}):
                    with patch.dict(row, edit), self.assertRaises(AssertionError):
                        gate.authorize(self.rows)

    def test_receipt_integrity(self):
        with patch.multiple(gate, **self.pins):
            self.assertEqual(gate.validate_observations(self.receipts), 2)
            for row, receipt in zip(self.rows, self.receipts, strict=True):
                gate.validate(receipt, row)
                item = receipt["initialTransfer"]
                key, = [k for k in item if k.endswith("Routine")]
                with patch.dict(item, {key: "unrelated"}):
                    with self.assertRaises(AssertionError):
                        gate.validate(receipt, row)
                    with self.assertRaises(AssertionError):
                        gate.validate_observations(self.receipts)
                with patch.dict(item, {"primary": "changed text"}), self.assertRaises(AssertionError):
                    gate.validate_observations(self.receipts)

    def test_described_query_requires_both_spellings_and_wire_types(self):
        sql = "create table t as select 1 as a"
        canonical = 'CREATE TABLE "t" AS SELECT 1 AS "a" WITH DATA;'
        node = "CreateTableAsStmt"
        row = dict(native="accepted", nativeNodeOrState=node, sql=sql, canonical=canonical,
                   emptyCatalogContract=dict(profile=gate.DESCRIBED_PROFILE, status="valid"))
        query = {"columns": [["a", "integer", -1]]}
        item = dict(sqlstate="00000", endpoint=None, query=query)
        entry = (gate.sha(sql), gate.sha(canonical), node, item)
        receipt = dict(sqlSha256=entry[0], canonicalSha256=entry[1], node=node, initialTransfer=item,
                       status="valid", sourceSqlstate="00000", canonicalSqlstate="00000")
        self.pins.update(QUERY_COUNT=1, QUERY_REVIEWED=gate.fingerprint([(node, sql, canonical)]),
                         QUERY_OBSERVATIONS=gate.sha(json.dumps([entry], sort_keys=True)))
        with patch.multiple(gate, **self.pins):
            gate.authorize(self.rows + [row])
            gate.validate(receipt, row)
            gate.validate_observations(self.receipts + [receipt])
            with patch.dict(row, canonical=sql), self.assertRaises(AssertionError):
                gate.authorize(self.rows + [row])
            with patch.dict(query, columns=[]), self.assertRaises(AssertionError):
                gate.validate(receipt, row)
            for c in [["b", "integer", -1], ["a", "bigint", -1], ["a", "integer", 0]]:
                with patch.dict(query, columns=[c]), self.assertRaises(AssertionError):
                    gate.validate_observations(self.receipts + [receipt])

    def test_temporary_view_pins(self):
        sql = "create temp view v as select * from unnest(array[1], array[2]) as t(a,b)"
        rendered = 'CREATE TEMPORARY VIEW "v" AS SELECT * FROM "unnest"(ARRAY[1], ARRAY[2]) AS "t"("a", "b");'
        row = dict(native="accepted", nativeNodeOrState="ViewStmt", sql=sql, canonical=rendered,
                   emptyCatalogContract=dict(profile=gate.TEMP_VIEW_PROFILE, status="valid"))
        columns = [dict(name=n, type="integer", nullable=True, collation=None) for n in ("a", "b")]
        view = dict(name="v", schema="pg_temp", kind="v", persistence="t", owner="sqlean_test", options=[], columns=columns)
        item = dict(sqlstate="00000", endpoint=None, temporaryView=view)
        entry = (gate.sha(sql), gate.sha(rendered), "ViewStmt", item)
        receipt = dict(sqlSha256=entry[0], canonicalSha256=entry[1], node="ViewStmt", initialTransfer=item,
                       status="valid", sourceSqlstate="00000", canonicalSqlstate="00000")
        self.pins.update(TEMP_VIEW_COUNT=1, TEMP_VIEW_REVIEWED=gate.fingerprint([("ViewStmt", sql, rendered)]),
                         TEMP_VIEW_OBSERVATIONS=gate.sha(json.dumps([entry], sort_keys=True)))
        with patch.multiple(gate, **self.pins):
            rows = self.rows + [row]
            receipts = self.receipts + [receipt]
            self.assertEqual(len(gate.authorize(rows)), 6)
            gate.validate(receipt, row)
            self.assertEqual(gate.validate_observations(receipts), 3)
            for edit in (dict(sql=rendered), dict(canonical=sql), dict(nativeNodeOrState="CreateTableAsStmt")):
                with patch.dict(row, edit), self.assertRaises(AssertionError):
                    gate.authorize(rows)
            for edit in (dict(columns=columns[:1]), dict(columns=columns[::-1]), dict(persistence="p")):
                with patch.dict(view, edit), self.assertRaises(AssertionError):
                    gate.validate_observations(receipts)
            with patch.dict(view, persistence="p"), self.assertRaises(AssertionError):
                gate.validate(receipt, row)

    def test_destination_descriptor_records_catalog_only(self):
        row = (1201, "pg_temp_5", True, "t", "r", "t", True, "sqlean_test", "heap", 0, [], "t", "_t")
        field = dict(name="relname", sqlType="name", collation="C", nullable=True)
        descriptor = dict(schema="pg_temp", name="t", kind="r", owner="sqlean_test", accessMethod="heap",
                          tablespace=0, arrayType="_t", columns=[field])
        result = dict(materializationRegistration=descriptor)

        def observe(relation=row, typmod=-1):
            conn, catalog, columns = Mock(), Mock(), Mock()
            catalog.fetchall.return_value = [relation]
            columns.fetchall.return_value = [("relname", "name", typmod, "C", True)]
            conn.execute.side_effect = [catalog, columns]
            actual = gate.descriptor(conn, result)
            self.assertEqual(conn.execute.call_count, 2)
            return actual

        self.assertEqual(observe(), descriptor)
        for edit in [dict(schema="public"), dict(columns=[]), dict(columns=[dict(field, collation="default")])]:
            with patch.dict(descriptor, edit), self.assertRaises(AssertionError):
                observe()
        with patch.dict(result, outputMaterializationState={}), self.assertRaises(AssertionError):
            observe()
        with self.assertRaises(AssertionError):
            observe(typmod=10)
        with self.assertRaises(AssertionError):
            observe(relation=(*row[:5], "p", *row[6:]))

    def test_temporary_view_reads_only_catalogs(self):
        row = (901, "v", "v", "t", True, 2, [], "sqlean_test")
        fields = [("a", "INTEGER", True, None), ("b", "TEXT", True, "default")]
        a = dict(name="a", type="integer", nullable=True, collation=None)
        b = dict(name="b", type="text", nullable=True, collation="default")
        result = dict(viewName="v", viewSchema="pg_temp", viewTemporary=True, viewReplaced=False,
                      viewOptions=[], viewColumns=[a, b])

        def observe(target=row):
            conn, catalog = Mock(), Mock()
            catalog.fetchall.return_value = [target]
            conn.execute.side_effect = [catalog, fields]
            got = gate.temporary_view(conn, result)
            self.assertEqual(conn.execute.call_args_list, [call(gate.TEMP_VIEW), call(gate.FIELDS, (901,))])
            return got

        self.assertEqual(observe()["columns"], [a, b])
        for altered in ([a], [b, a], [a, dict(b, type="numeric")], [a, dict(b, name="c")],
                        [a, dict(b, collation=None)], [a, dict(b, nullable=False)]):
            with patch.dict(result, viewColumns=altered), self.assertRaises(AssertionError):
                observe()
        for index, value in ((1, "other"), (2, "r"), (3, "p"), (4, False), (5, 1), (6, ["security_barrier=true"])):
            with self.assertRaises(AssertionError):
                observe((*row[:index], value, *row[index + 1:]))
