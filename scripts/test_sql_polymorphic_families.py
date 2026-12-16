"""Mutation controls for saved finite-domain SQL invocation evidence."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_polymorphic_source_calls as source_calls
import check_sql_polymorphic_families_cli as gate


def body_hash(sql):
    return gate.digest((json.dumps(sql, indent=2) + "\n").encode())


def fixture(root, aggregate):
    """Two miniature LEAST cases include both successes and refusals outside the certificate."""
    args = [2283, 2277] if aggregate else [5077, 5077]
    declaration = "anyelement, VARIADIC anyarray" if aggregate else "anycompatible, anycompatible"
    result = "anyelement" if aggregate else "anycompatible"
    query = ("SELECT least($1, min($2[i])) FROM generate_subscripts($2,1) g(i)"
             if aggregate else "SELECT least($1, $2)")
    sql = f"CREATE FUNCTION f({declaration}) RETURNS {result} LANGUAGE SQL AS '{query}';"
    path = root / ("aggregate.sql" if aggregate else "comparison.sql")
    path.write_text(sql)
    proc = {"schema": "public", "name": "f", "args": args, "kind": "f", "source": query, "result": args[0]}
    if aggregate:
        proc["parameterLayout"] = {"modes": ["i", "v"], "variadic": 2283}
    identity = {"source": path.name, "line": 1, "sqlSha256": gate.digest(sql.encode()),
                "canonicalSha256": gate.digest(sql.replace(" f(", ' "f"(').encode())}
    calls, gaps, members, refusals = [], [], [], []
    for t, value in (("integer", "3"), ("bigint", "3000000000"), ("numeric", "3.125"),
                     ("boolean", "t"), ("text", "abc"), ("json", "42"), ("date", "2020-01-12")):
        vector = {"types": [t, t + "[]" if aggregate else t], "expectedRecord": None}
        native = {"sqlstate": "00000", "fields": [["f", t]], "rows": [[value]]}
        typed = {"status": "valid", "code": None, "outputs": []}
        kind = "widerSuccess"
        if t in ("integer", "bigint", "numeric"):
            members.append(vector)
            kind = "member"
        elif (aggregate and t == "boolean") or t == "json":
            typed.update(status="invalid", code="postgresql.42883")
            kind = "widerRejected"
            gaps.append({"call": vector, "status": typed["status"], "code": typed["code"]})
            refusals.append({"call": vector, "sqlstate": "42883", "cause": "min" if aggregate else "ordering"})
            native = {"sqlstate": "42883", "primary": f"function min({t}) does not exist" if aggregate
                      else "could not identify a comparison function for type json"}
        calls.append({**vector, "kind": kind, "typed": typed, "native": native, "sql": gate.command(proc, vector)})
    family = {"domain": "arithmetic", "scope": gate.SCOPE, "count": 3, "vectors": members, "broaderGaps": gaps}
    evidence = {"parametricProjection": None, "outputShape": gate.output_shape(proc),
                "broadDecisions": {"count": 7, "validCount": 7 - len(refusals), "refutations": refusals}}
    family["broadVectors"] = [{"types": c["types"], "expectedRecord": c["expectedRecord"]} for c in calls]
    evidence["broadDecisions"]["accepted"] = [v for v, c in zip(family["broadVectors"], calls, strict=True)
                                                if c["typed"]["status"] == "valid"]
    family.update(evidence)
    token = ["leastMin", ["input", 1], 2] if aggregate else ["least", ["input", 1], ["input", 2]]
    family["symbolicBody"] = {"tokens": [token], "discarded": False, "scope": gate.GUARDED_VALUE_SCOPE}
    forms = ("source", "canonical")
    definition = {**identity, "startChar": 0, "endChar": len(sql), "name": "f", "body": "typed",
                  "contract": "unsupported", "contractProfile": "sqlean-pg16-routine-body-v0.1",
                  "definitionBody": "polymorphic-raw-body", "diagnostic": "routine_polymorphic_invocation",
                  "nativeCreateSqlstate": "00000", "nativeCanonicalCreateSqlstate": "00000",
                  "initialPolymorphicFamily": {k: deepcopy(family) for k in forms},
                  "initialCreationContract": {k: {"stage": "sql-creation", "status": "valid"} for k in forms},
                  "creationContracts": {k: {"status": "valid", "matchedProcRow": deepcopy(proc)} for k in forms}}
    return definition, {**identity, **evidence, "formalOids": args, "domain": "arithmetic", "count": 3, "calls": calls}


class FamilyValidation(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        definitions, records = map(list, zip(fixture(root, True), fixture(root, False)))
        self.sql = {"binarySha256": "a" * 64, "postgresCommit": gate.COMMIT, "definitions": definitions,
                    "definitionReplay": {"serverVersion": "160015", "postgresSha256": "b" * 64}}
        self.report = {"parserSha256": "a" * 64, "postgresSha256": "b" * 64, "postgresCommit": gate.COMMIT,
                       "serverVersion": 160015, "sqlBodiesSha256": body_hash(self.sql), "counts": gate.counts(records),
                       "observationsSha256": gate.digest(gate.encoded(records)), "occurrences": records}
        reviewed = gate.digest(gate.encoded([[r["sqlSha256"], r["canonicalSha256"]] for r in records]))
        cohort = gate.digest("".join(r["sqlSha256"] for r in records).encode())
        for context in (patch.dict(source_calls.COHORT, sql=(2, cohort)),
                        patch.multiple(gate, SOURCES=root, REVIEWED=reviewed, EXPECTED=deepcopy(self.report["counts"]),
                                       OBSERVATIONS=self.report["observationsSha256"])):
            context.start()
            self.addCleanup(context.stop)

    def test_summary(self):
        summary = gate.validate(self.sql, self.report, body_hash(self.sql))
        self.assertEqual((summary["occurrences"], summary["members"], summary["vectors"]), (2, 6, 14))
        self.assertEqual(summary["counts"]["widerSuccess/00000"], 5)
        self.assertEqual(summary["validDecisions"], 11)
        self.assertEqual((summary["symbolicBodies"], summary["symbolicBodyCalls"]), (2, 11))
        self.assertEqual(summary["firstFailures"], {"min": 2, "ordering": 1})
        self.assertEqual(summary["parametricProjections"], 0)
        self.assertEqual(summary, gate.validate(self.sql, self.report))

    def test_nullable_and_empty_containers(self):
        def check(args, output, source, inputs, result):
            proc = {"kind": "f", "args": args, "result": output, "source": "SELECT " + source}
            program = gate.symbolic_body(proc)
            self.assertIsNotNone(program, source)
            self.assertEqual(gate.symbolic_rows(program, inputs), [[result]])

        check([2277], 2283, "$1[0]", [{"lower": -1, "cells": ["a", "b"]}], "b")
        check([2277], 2283, "$1[0]", [{"lower": 1, "cells": ["a", "b"]}], None)
        check([2277, 2283], 2277, "array_append($1, $2)", [None, None], "{NULL}")
        check([2277, 2283], 2277, "array_prepend($2, $1)", [{"lower": 0, "cells": ["a"]}, "b"],
              "[0:1]={b,a}")
        check([2277, 25], 25, "array_to_string($1, $2)", [{"lower": 1, "cells": [None, "a", "b"]}, "+"], "a+b")
        check([3831], 4537, "multirange($1)", [None], None)
        check([3831], 4537, "multirange($1)", [{"span": None}], "{}")
        check([4537], 3831, "range_merge($1)", [{"parts": []}], "empty")
        parts = [("1", "3", True, False), ("5", "9", False, True)]
        check([4537], 3831, "range_merge($1)", [{"parts": parts}], "[1,9]")
        check([4537], 2277, "ARRAY[upper($1), lower($1)]", [{"parts": parts}], "{9,1}")
        check([3831], 2277, 'ARRAY["lower"($1), "upper"($1)]', [{"span": (None, "infinity", False, False)}],
              "{NULL,infinity}")

    def test_same_dimension_and_input_required(self):
        proc = {"kind": "f", "args": [2277, 2277], "result": 2283, "setResult": True}
        source = "SELECT $1[i] FROM generate_subscripts($1,1) g(i)"
        def body(text):
            return gate.symbolic_body({**proc, "source": text})
        self.assertEqual(body(source)["tokens"], [["scan", 1]])
        for mutation in (source.replace("($1,1)", "($1,2)"), source.replace("($1,1)", "($2,1)"),
                         source.replace("[i]", "[j]"), source + " LIMIT 1", source + " WHERE false",
                         source.replace("$1[i]", "$1[i][i]"), source.replace("g(i)", "g(j)")):
            self.assertIsNone(body(mutation), mutation)
        values = [{"lower": -2, "cells": ["x", None, "y"]}, None]
        self.assertEqual(gate.symbolic_rows(body(source), values, ["text[]", "text[]"]), [["x"], [None], ["y"]])

    def test_rejects_spoofed_operations_and_bad_positions(self):
        proc = {"kind": "f", "args": [3831], "result": 2283}
        for body in ('"LOWER"($1)', "public.lower($1)", "lower($0)", "upper($2)", "upper($1,$1)",
                     "lower($1)+1+1", "lower($1) FROM tab", "lower($1); SELECT $1", "lower($1)::text"):
            self.assertIsNone(gate.symbolic_body({**proc, "source": "SELECT " + body}), body)
        for expr in ("$1[2147483648]", "$1[1:2]", "$1[-1]", "$1[0][1]", "$1[]"):
            self.assertIsNone(gate.symbolic_body({**proc, "args": [2277], "source": "SELECT " + expr}), expr)

    def test_conditional_values_keep_nulls_and_operator_order(self):
        def rows(token, values, types):
            return gate.symbolic_rows({"scope": gate.GUARDED_VALUE_SCOPE, "tokens": [token]}, values, types)
        x, y = ["input", 1], ["input", 2]
        self.assertEqual(rows(["distinct", True, x, y], [None, None], ["text", "text"]), [["t"]])
        self.assertEqual(rows(["sum", x, y], ["2", None], ["integer", "integer"]), [[None]])
        self.assertEqual(rows(["offset", x, 2], ["2020-02-28"], ["date"]), [["2020-03-01"]])
        a = {"cells": ["10", None, "2"], "lower": 0}
        self.assertEqual(rows(["min", 1], [a], ["integer[]"]), [["2"]])
        self.assertEqual(rows(["leastMin", x, 2], ["5", a], ["integer", "integer[]"]), [["2"]])
        self.assertEqual(rows(["greatestMin", x, 2], ["5", a], ["integer", "integer[]"]), [["5"]])
        self.assertEqual(rows(["indexed", 1], [a], ["integer[]"]), [["0", "10"], ["1", None], ["2", "2"]])

    def test_default_and_explicit_null_text_values(self):
        p = {"kind": "f", "args": [2283], "result": 25, "source": "SELECT 'Hi ' || $1::text"}
        q = "CREATE FUNCTION sample(anyelement = 'World'::text)"
        proof = gate.symbolic_body(p, q)
        self.assertEqual(proof["omittedText"], "World")
        self.assertEqual(gate.symbolic_rows(proof, [proof["omittedText"]], ["text"]), [["Hi World"]])
        self.assertEqual(gate.symbolic_rows(proof, [None], ["text"]), [[None]])
        self.assertIsNone(gate.symbolic_body(p, q.replace("::text", "")))
        target = "SELECT coalesce($1,'') || '/' || quote_nullable($2)"
        proof = gate.symbolic_body({**p, "args": [25, 2283], "source": target})
        self.assertEqual(gate.symbolic_rows(proof, [None, None]), [["/NULL"]])
        self.assertEqual(gate.symbolic_rows(proof, [None, "NULL"]), [["/'NULL'"]])
        self.assertEqual(gate.symbolic_rows(proof, [None, "f"], ["text", "boolean"]), [["/'false'"]])

    def test_rewrites_tokens_and_numeric_observations_rejected_after_rehash(self):
        body, raw = deepcopy(self.sql), deepcopy(self.report)
        for family in body["definitions"][0]["initialPolymorphicFamily"].values():
            family["symbolicBody"]["tokens"][0][0] = "greatestMin"
        raw["sqlBodiesSha256"] = body_hash(body)
        with self.assertRaisesRegex(AssertionError, "changed symbolic row program"):
            gate.validate(body, raw)
        raw = deepcopy(self.report)
        raw["occurrences"][0]["calls"][0]["native"]["rows"] = [["9999"]]
        raw["observationsSha256"] = gate.digest(gate.encoded(raw["occurrences"]))
        with patch.object(gate, "OBSERVATIONS", raw["observationsSha256"]), self.assertRaisesRegex(
                AssertionError, "symbolic value mismatch"):
            gate.validate(self.sql, raw)

    def test_case_after_literal_defaults_keeps_explicit_nulls(self):
        proc = {"kind": "f", "result": 2283, "args": [2283, 2283, 16],
                "source": "select case when $3 then $1 else $2 end;"}
        source = "create function f(a anyelement, b anyelement = null, flag bool default true)"
        program = gate.symbolic_body(proc, source)
        self.assertEqual(program["tokens"], ["case:3,1,2"])
        self.assertIn("omitted", program["scope"])
        self.assertEqual(gate.symbolic_rows(program, ["1", None, "t"]), [["1"]])
        self.assertEqual(gate.symbolic_rows(program, ["1", "2", None]), [["2"]])
        for changed in (source.replace("null", "9"), source.replace("true", "NULL"),
                        source.replace("bool", "text"), source.replace(" = null", "")):
            self.assertIsNone(gate.symbolic_body(proc, changed))

    def test_symbolic_value_transfer(self):
        proc = {"kind": "p", "source": "SELECT a, $1", "args": [2283], "argumentNames": ["a", "b"],
                "parameterLayout": {"modes": ["b", "o"], "allTypes": [2283, 2283]}, "result": 2249}
        program = gate.symbolic_body(proc)
        self.assertEqual(program["tokens"], ["input:1", "input:1"])
        self.assertEqual(gate.symbolic_rows(program, [None]), [[None, None]])
        self.assertEqual(gate.symbolic_rows(program, ["x"]), [["x", "x"]])
        for body in ("SELECT a, b", "SELECT a, $0", "SELECT a, $2", "SELECT a, $1 FROM t",
                     "SELECT a", "SELECT a, NULL::int", "SELECT a, $1; SELECT a, $1"):
            self.assertIsNone(gate.symbolic_body({**proc, "source": body}), body)
        discard = {"kind": "p", "args": [2283], "result": 2278, "source": "SELECT NULL::int"}
        self.assertEqual(gate.symbolic_rows(gate.symbolic_body(discard), ["input"]), [])
        mixed = {**proc, "source": "SELECT a, 'x'::text",
                 "parameterLayout": {"modes": ["b", "o"], "allTypes": [2283, 25]}}
        self.assertEqual(gate.symbolic_rows(gate.symbolic_body(mixed), [None]), [[None, "x"]])

    def test_array_value_transfer(self):
        proc = {"kind": "f", "args": [5077, 5077], "result": 5078, "argumentNames": ["x", "y"],
                "source": "SELECT ARRAY[y,$1,y]"}
        program = gate.symbolic_body(proc)
        self.assertEqual(program["tokens"], ["array:2,1,2"])
        self.assertEqual(gate.symbolic_rows(program, ["NULL", None]), [['{NULL,"NULL",NULL}']])
        self.assertEqual(gate.symbolic_rows(program, [None, "a,b"]), [['{"a,b",NULL,"a,b"}']])
        self.assertEqual(gate.symbolic_rows(program, [None, None]), [["{NULL,NULL,NULL}"]])
        self.assertEqual(program, gate.symbolic_body({**proc, "source": 'SELECT ARRAY["y", "x", $2]'}))
        for body in ("SELECT ARRAY[]", "SELECT ARRAY[ARRAY[x]]", "SELECT ARRAY[missing]",
                     "SELECT ARRAY[x, $3]", "SELECT ARRAY[x + 1]", "SELECT ARRAY[x] FROM t"):
            self.assertIsNone(gate.symbolic_body({**proc, "source": body}), body)
        for change in ({"args": [5077, 2283]}, {"args": [5078, 5078]}, {"result": 2277}):
            self.assertIsNone(gate.symbolic_body({**proc, **change}))

    def test_case_value_transfer(self):
        proc = {"kind": "f", "args": [16, 2283, 2283], "result": 2283,
                "source": "SELECT CASE WHEN $1 THEN $2 ELSE $3 END"}
        program = gate.symbolic_body(proc)
        self.assertEqual(program["tokens"], ["case:1,2,3"])
        self.assertEqual(gate.symbolic_rows(program, ["t", None, "right"]), [[None]])
        for flag in (None, "f"):
            self.assertEqual(gate.symbolic_rows(program, [flag, "left", "right"]), [["right"]])
        self.assertIsNone(gate.symbolic_body(proc, "CREATE FUNCTION p(bool, anyelement, anyelement = NULL)"))
        for args in ([23, 2283, 2283], [16, 2283, 5077], [16, 2283]):
            self.assertIsNone(gate.symbolic_body({**proc, "args": args}))
        for body in ("SELECT CASE WHEN $1 THEN $2 END", "SELECT CASE $1 WHEN TRUE THEN $2 ELSE $3 END",
                     "SELECT CASE WHEN $1 THEN $2 ELSE NULL END"):
            self.assertIsNone(gate.symbolic_body({**proc, "source": body}), body)

    def test_unproved_value_transfer(self):
        for family in self.sql["definitions"][0]["initialPolymorphicFamily"].values():
            family["symbolicBody"] = {"tokens": ["input:1"], "discarded": False}
        self.report["sqlBodiesSha256"] = body_hash(self.sql)
        with self.assertRaisesRegex(AssertionError, "changed symbolic row program"):
            gate.validate(self.sql, self.report)

    def test_projected_slots_exclude_out_only_parameters(self):
        proc = {"source": "SELECT x, $2", "args": [2283, 2277], "argumentNames": ["x", "u", "a", "v"],
                "result": 2249, "parameterLayout": {"allTypes": [2283, 2283, 2277, 2277],
                                                   "modes": ["i", "o", "i", "o"]}}
        self.assertEqual(gate.parametric_projection(proc)["parameterPositions"], [1, 2])
        for bad in ("SELECT $2, $1", "SELECT $1, $1", "SELECT $1, $2::text", "SELECT $1, v",
                    "SELECT x, $2 FROM a", "SELECT x, $2 LIMIT 1"):
            self.assertIsNone(gate.parametric_projection({**proc, "source": bad}), bad)

    def test_output_shapes_apply_each_axis_independently(self):
        proc = {"source": "SELECT lower(a), ARRAY[upper(a), lower(a)], $2[1]",
                "args": [4538, 2277], "argumentNames": ["a", "b", "", "", ""],
                "parameterLayout": {"modes": ["i", "i", "o", "o", "o"],
                                    "allTypes": [4538, 2277, 5077, 5078, 2283]}}
        result = gate.output_shape(proc)
        self.assertEqual(result["resultTypes"], ["anycompatible", "anycompatiblearray", "anyelement"])
        vector = {"types": ["tstzmultirange", "boolean[]"]}
        self.assertEqual(gate.concrete_shape(proc, vector, result),
                         ["timestamp with time zone", "timestamp with time zone[]", "boolean"])
        for body in ("SELECT lower(a), ARRAY[upper(a), $2[1]], $2[1]",
                     "SELECT lower(a), ARRAY[upper(a)], b", "SELECT lower(a), ARRAY[upper(a)], b[1:2]",
                     "SELECT upper(b), ARRAY[lower(a)], b[1]", "SELECT a, ARRAY[upper(a)], b[1]"):
            self.assertIsNone(gate.output_shape({**proc, "source": body}), body)

    def test_array_operations_do_not_mix_independent_axes(self):
        proc = {"args": [2283, 2277, 5077, 5078], "result": 2277}
        for expr in ("$1 || $2", "$2 || $1", "ARRAY[$1] || $2",
                     "array_append($2, $1) || array_prepend($1,$2)"):
            shape = gate.output_shape({**proc, "source": "SELECT " + expr})
            self.assertEqual(shape["resultTypes"], ["anyarray"])
        for expr in ("$1 || $4", "$2 || $3", "$2 || $4", "ARRAY[$3] || $2",
                     "array_append($2, $3)", "array_prepend($4,$1)", "$4 || $3"):
            self.assertIsNone(gate.output_shape({**proc, "source": "SELECT " + expr}), expr)

    def test_text_context_for_unknown_arguments(self):
        proc = {"args": [25, 2283, 2277], "result": 25}
        for expr in ("coalesce($1, '') || ',' || quote_nullable($2)",
                     "'Hello, ' || $2::text", "array_to_string($3, $1)"):
            shape = gate.output_shape({**proc, "source": "SELECT " + expr})
            self.assertEqual(shape["resultTypes"], ["text"])
        for expr in ("$2 || ','", "array_to_string($1, $3)", "coalesce($2, '') || $1",
                     "quote_nullable($4)", "array_to_string($3, $2)"):
            self.assertIsNone(gate.output_shape({**proc, "source": "SELECT " + expr}), expr)

    def test_output_shape_requires_boolean_case_and_exact_branch_types(self):
        proc = {"source": "SELECT CASE WHEN $1 THEN $2 ELSE $3 END", "args": [16, 2283, 2283],
                "result": 2283}
        self.assertEqual(gate.output_shape(proc)["resultTypes"], ["anyelement"])
        for args in ([23, 2283, 2283], [16, 2283, 5077], [16, 2277, 2277]):
            self.assertIsNone(gate.output_shape({**proc, "args": args}))

    def test_operator_conditions_and_generators(self):
        proc = {"result": 2283, "args": [2283, 2277], "kind": "f"}
        def shape(body):
            return gate.output_shape({**proc, "source": "SELECT " + body})
        base = "least($1, min($2[i])) FROM generate_subscripts($2,1) g(i)"
        self.assertEqual(shape(base)["operation"], "orderedMinimum")
        self.assertIsNone(shape(base.replace("$2[i]", "$2[j]")))
        self.assertIsNone(shape(base.replace("subscripts($2", "subscripts($1")))
        self.assertIsNone(shape(base + ", generate_subscripts($2,2) g(j)"))
        self.assertIsNone(shape(base + ", generate_subscripts($2,2) g2(i)"))
        self.assertIsNone(gate.output_shape({**proc, "source": "SELECT " + base, "argumentNames": ["i", "a"]}))
        self.assertIsNone(shape("$1 + $2"))
        for elem, minimum, homogeneous, offset in (("date", True, False, True), ("json", False, False, False),
                                                   ("text", True, False, False), ("integer", True, True, True)):
            v = {"types": [elem, elem + "[]"]}
            self.assertEqual(gate.applicable(proc, v, shape(base)), minimum)
            self.assertEqual(gate.applicable(proc, v, shape("$1 + $1")), homogeneous)
            self.assertEqual(gate.applicable(proc, v, shape("$1 + 1")), offset)

    def test_first_failure_evidence_even_with_rehashed_reports(self):
        for edit in (lambda x: x["broadDecisions"].update(validCount=7),
                     lambda x: x["broadDecisions"]["accepted"].reverse(),
                     lambda x: x["broadDecisions"]["accepted"].pop(),
                     lambda x: x["outputShape"].update(operation="ordering"),
                     lambda x: x["outputShape"].update(generatorColumns=[]),
                     lambda x: x["outputShape"].update(compatible=True),
                     lambda x: x.update(outputShape={"resultTypes": ["anyelement"], "scope": gate.SHAPE_SCOPE}),
                     lambda x: x["broadDecisions"]["refutations"].pop(),
                     lambda x: x["broadDecisions"]["refutations"][0].update(cause="ordering"),
                     lambda x: x["broadDecisions"]["refutations"][0].update(sqlstate="42P13"),
                     lambda x: x.update(parametricProjection={"parameterPositions": [1]})):
            body, bad = deepcopy(self.sql), deepcopy(self.report)
            for family in body["definitions"][0]["initialPolymorphicFamily"].values():
                edit(family)
            edit(bad["occurrences"][0])
            bad.update(observationsSha256=gate.digest(gate.encoded(bad["occurrences"])), sqlBodiesSha256=body_hash(body))
            with patch.object(gate, "OBSERVATIONS", bad["observationsSha256"]), self.assertRaises(AssertionError):
                gate.validate(body, bad)

    def test_provenance(self):
        with self.assertRaises(AssertionError):
            gate.validate(self.sql, self.report, "0" * 64)
        for key in ("parserSha256", "postgresSha256", "sqlBodiesSha256", "serverVersion", "postgresCommit",
                    "observationsSha256", "counts"):
            with self.subTest(key=key), self.assertRaises(AssertionError):
                gate.validate(self.sql, {**self.report, key: "0" * 64})
        with self.assertRaises(AssertionError):
            gate.validate({**self.sql, "extra": True}, self.report)
        (gate.SOURCES / "aggregate.sql").write_text("SELECT 1;")
        with self.assertRaises(AssertionError):
            gate.validate(self.sql, self.report)

    def test_body_mutations_even_with_updated_file_hash(self):
        edits = [lambda r: r.update(line=2), lambda r: r.update(startChar=1),
                 lambda r: r.update(canonicalSha256="f" * 64), lambda r: r.update(contract="valid"),
                 lambda r: r["initialCreationContract"]["canonical"].update(status="invalid"),
                 lambda r: r["creationContracts"]["source"]["matchedProcRow"].update(args=[2283, 2283]),
                 lambda r: r["initialPolymorphicFamily"]["canonical"].update(domain="broad"),
                 lambda r: [v["broadVectors"].reverse() for v in r["initialPolymorphicFamily"].values()],
                 lambda r: [v["vectors"].pop() for v in r["initialPolymorphicFamily"].values()],
                 lambda r: [v["broaderGaps"].pop() for v in r["initialPolymorphicFamily"].values()]]
        for i, edit in enumerate(edits):
            sql = deepcopy(self.sql)
            edit(sql["definitions"][0])
            with self.subTest(edit=i), self.assertRaises(AssertionError):
                gate.validate(sql, {**self.report, "sqlBodiesSha256": body_hash(sql)}, body_hash(sql))

    def test_vector_reconstruction_independent_of_receipt_pin(self):
        edits = [lambda x: x.update(domain="broad"), lambda x: x.update(formalOids=[2283, 2283]),
                 lambda x: x.update(line=3), lambda x: x.update(source="other.sql"),
                 lambda x: x.update(canonicalSha256="d" * 64), lambda x: x["calls"].pop(),
                 lambda x: x["calls"].reverse(), lambda x: x["calls"][0].update(types=["text", "text[]"]),
                 lambda x: x["calls"][0].update(expectedRecord=[]), lambda x: x["calls"][2].update(sql="SELECT 0"),
                 lambda x: x["calls"][4].update(kind="member"), lambda x: x["calls"][3]["typed"].update(code="other")]
        for i, edit in enumerate(edits):
            bad = deepcopy(self.report)
            edit(bad["occurrences"][0])
            bad["observationsSha256"] = gate.digest(gate.encoded(bad["occurrences"]))
            with self.subTest(edit=i), patch.object(gate, "OBSERVATIONS", bad["observationsSha256"]), \
                    self.assertRaises(AssertionError):
                gate.validate(self.sql, bad)

    def test_native_observations_even_with_rehashed_report(self):
        for row, index, key in [(0, 0, "rows"), (0, 4, "fields"), (1, 3, "rows"),
                                (0, 3, "primary"), (1, 5, "primary")]:
            bad = deepcopy(self.report)
            bad["occurrences"][row]["calls"][index]["native"][key] = "altered"
            bad["observationsSha256"] = gate.digest(gate.encoded(bad["occurrences"]))
            with self.subTest(row=row, index=index, key=key), self.assertRaises(AssertionError):
                gate.validate(self.sql, bad)


if __name__ == "__main__":
    unittest.main()
