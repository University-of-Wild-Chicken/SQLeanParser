#!/usr/bin/env python3
"""Check conditional query proofs for an explicit empty table inventory.

Only hash-pinned query pairs are sent to the disposable server, using Parse
and Describe without Bind or Execute. Preserve the complete earlier open
contract separately from the decision under additional catalog assumptions.
"""
import argparse
import ast
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from audit_initial_catalog_inputs import TSQUERY_INPUTS
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from collation_source_contracts import builtin_snapshot

# Zero-based, inclusive ranges of SELECT and WITH literals in the existing
# controls. Pin the complete ordered set of sources, renderings and typed ASTs
# before any of these statements can reach the server.
SOURCES = [
    ("call_contexts", "GUARDS", "20 23 28 34-36"),
    ("call_contexts", "INPUTS", "0-10 12-24 26-27 30-36 38-45 50"),
    ("call_contexts", "VARIANTS", "0-25 27-31 34-45 47-54"),
    ("call_resolution", "CONTROLS", "0-2 4-30 32"),
    ("call_resolution", "OTHER", "3-4 6 13"),
    ("call_resolution", "VARIANTS", "0-33"),
    ("catalog_scopes", "CONTROLS", "0 5-6 8 13-14 33-34 38 49 55"),
    ("catalog_select", "CONTROLS", "9-11 26"),
    ("catalog_vectors", "GUARDS", "8"),
    ("contextual_literals", "EXAMPLES", "0-4 7-46 48-68"),
    ("contextual_literals", "GUARDS", "0 2 7-8 10"),
    ("contextual_literals", "TEXT", "0"),
    ("describe", "BOUNDARIES", "2-3 6"),
    ("expressions", "NEGATIVE", "1 3 6-7"),
    ("extended_queries", "CONTROLS", "22-23 33-34 36-41"),
    ("functions", "COLLATED", "1 3 5-6"),
    ("jsonb_expressions", "EXAMPLES", "0-1 4 8-12 15-18 22-23 28 32-35 38-40"),
    ("jsonb_expressions", "GUARDS", "3 6"),
    ("pl_stock_relations", "QUERIES", "0-1 3"),
    ("prefix_operators", "EXAMPLES", "0-1 4-7 9-10"),
    ("prefix_operators", "PRIOR", "0-3 5-6"),
    ("query_scopes", "CONTROLS", "2-7 9-27 30-56"),
    ("scalar_boundaries", "CASES", "0-2 5 8-29 31 33-53"),
    ("system_relations", "CATALOG_BOUNDARIES", "4"),
    ("system_relations", "CATALOG_REJECTIONS", "7"),
    ("system_relations", "CATALOG_RESULTS", "2"),
]
REVIEWED = "c61008df61349bda86401b0e29cae85b584af53845c56971bfb3869922995cbe"
PRIOR = "ede4aa091ea84483aabf05acda1c9e725b8a07b2d1ec348e93a3c9b7f3d63f76"
PRIOR_SUPPLIED = "9dbd6e3dbbf0f283cd7abff57f16e93c1c36fa4548423cf1ae91335a47c3b7e8"
SUPPLIED = "3b87cbcbe31af5455a4404ee09fb1d534a4a5eb0937d4e96c2b323a968fceae0"
DIRECT_SUPPLIED = "221515b6c6f195df0b7a92f80985d973f4eef4d9284bc0d387343a147441e467"
NATIVE = "39802087f3a70f703cf3e9806cbbaf541493be998a6109d6c7768391e1a90087"

# Reviewed targets whose historical application obligations are now
# decided by the scalar signature rules, even with a richer catalog.
JSON_PATH = ("unresolved", "unknown-string", "unknown-null")
JSON_CALLS = {
    "SELECT pg_catalog.to_json(val) AS j FROM (VALUES(true),(false)) AS tab(val)": ("pg_catalog.to_json", ("unresolved",)),
    "SELECT pg_catalog.to_jsonb(t.k) FROM (VALUES(1)) t(k)": ("pg_catalog.to_jsonb", ("unresolved",)),
    "SELECT to_json('untyped')": ("to_json", ("unknown-string",)),
    "SELECT pg_catalog.to_jsonb('word')": ("pg_catalog.to_jsonb", ("unknown-string",)),
    "SELECT jsonb_set_lax(j, 'bad', NULL) FROM (VALUES ('[]'::jsonb)) v(j)": ("jsonb_set_lax", JSON_PATH),
    "SELECT jsonb_set_lax(j, 'bad', NULL) FROM (VALUES (true)) v(j)": ("jsonb_set_lax", JSON_PATH),
}
JSON_BEFORE = "a7cfa9983478cf1b35c3ab87a53823d5ffb42dfa5c3074bba2509c2fc7b1504c"
JSON_AFTER = "76a3237bccdbb46bb04beb40d3796ba0138a5a33f34722387a86bba94adda89d"
DELETE_CALLS = {
    "SELECT jsonb_delete('[]'::jsonb, 'k') AS b": ("jsonb_delete", ("unresolved", "unknown-string")),
    "SELECT jsonb_delete('[]'::jsonb, 3) AS v": ("jsonb_delete", ("unresolved", "int4")),
    "SELECT jsonb_delete('null'::jsonb, 'a') AS z": ("jsonb_delete", ("unresolved", "unknown-string")),
    "SELECT pg_catalog.jsonb_delete('[]'::jsonb, -1)": ("pg_catalog.jsonb_delete", ("unresolved", "unresolved")),
}
DELETE_BEFORE = "0efc519d1f8583a85089a413020099cc24bf598b7bea603bc169daa42e8de1f2"
DELETE_AFTER = "e203eac6d3b4bb09397a493ba7e9a9442d4740748ae5c88e7424010f95f6d9c2"
DELETE_SUPPLIED = "4f96d99464cc1dd8b948b2d80fa635ab292e56dece65e5dc2e56ceddf7cd815a"
TO_CHAR_CALLS = {
    "SELECT to_char('abc',NULL::char)": ("unknown-string", "unresolved"),
    "SELECT to_char(NULL,NULL)": ("unknown-null", "unknown-null"),
}
TO_CHAR_BEFORE = "b57bbe525a2756ca25e6284f1b89f02887f7185f36f5c1529e60320ca51935f3"
TO_CHAR_PRE_NULL = "e3c62fa1d3dfb7e285b07c5daa2e66795a8f344cb1d0da1b6f6a20f52a48af68"
TO_CHAR_AFTER = "4094e9b0ae4da4ddea142de1d54b81ee6985f237780d2bfeee42238cbd567173"
TO_CHAR_SUPPLIED = "1fc2125e2e6758349cabae8324f0e52c9716c4f3400cc802461cf54107f822b6"
GCD_NULL = "SELECT gcd(NULL, NULL)"
GCD_CALLS = {"SELECT gcd(CAST(1 AS SMALLINT), CAST(1 AS INTEGER))", "SELECT gcd(5::smallint,1::smallint)", GCD_NULL}
GCD_TYPED_BEFORE = "aff7fdc7aec34c6cfe8e35511b9c4ac24ce405d16295dc38cc11b48a1f4574ba"
GCD_TYPED_AFTER = "3d2e9e151e2f0fe0030877e6b56c797552ef0583d595b88362ce96b0f03f5f4a"
GCD_BEFORE = "c8c663e1a9df630b75bd9ef0b2edc028d9687cd8ef946e279aa7e2ae453b60af"
GCD_AFTER = "1fed85c37334ac5ad19e16ac717ff1a267dde98c496f86f80af5e448708888f7"
GCD_SUPPLIED = "ddd739b2ca21c72f1315fdb47eb39688b3d72347687d45433bae2520494c7e1f"
PRE_NESTED_ROW = "c254c1ae6d15365527f37abc52d315678feac5e0c9ae7dfbb3f7e0f7aa4c2fb6"
TABLE_SUPPLIED = "000443fb905db83b1c08b901eb6c4e4a12c1bf58072fa077464af8ae7756dcaa"
ROW_IN = "SELECT (2,3) IN (SELECT k.x, 3) FROM (SELECT 2 AS x) k"
CORRELATED = {
    ROW_IN: True,
    "SELECT 1 = ALL(SELECT src.k) FROM (SELECT 1 AS k) src": False,
}
NULL_SUPPLIED = "5f69a8e9f87d34432555762223ba7e4e26e68af7b7dc0fde17b81491d2af45a4"
UNKNOWN_AMBIGUITY = "The unknown inputs do not select a unique stock overload"
STOCK_AMBIGUITY = "More than one stock function matches the supplied argument types"


def check_direct_gcd(sql, reply, native, contract, checked):
    """Check the direct overload decision before replaying the former application obligation."""
    base = dict(assurance="declarative", profile="sqlean-basic-select-v0.37")
    if sql not in (GCD_NULL, "SELECT gcd(5::smallint,1::smallint)"):
        require(native == dict(status="described", parameters=[], columns=[["gcd", "integer"]]), native)
        # The generated signature conservatively allows a nullable result.
        # Parse/Describe establishes the column name and type only.
        expected = dict(base, status="valid", evidence="declarative-derivation", catalogUnchanged=True,
                        outputColumns=[dict(name="gcd", type="int32", nullable=True)], outputCollations=[None],
                        typePrecision="exact")
        executable = dict(expected, assurance="executable", status="checked", evidence="checker-acceptance",
                          typePrecision="family")
    else:
        require(native == dict(status="prepare_error", sqlstate="42725"), native)
        expected = dict(base, status="invalid", evidence="none", diagnostic=dict(
            code="postgresql.42725", message=STOCK_AMBIGUITY))
        executable = dict(expected, assurance="executable", status="rejected")
    require(reply == contract == expected and checked == executable, (native, reply, contract, checked))


def previous_gcd(sql, compact=True):
    inputs = ("unknown-null", "unknown-null") if sql == GCD_NULL else ("unresolved", "unresolved")
    return previous_application("gcd", inputs, compact,
                                "These arguments require inference outside the exact built-in signature profile")


def check_direct_to_char(sql, reply, native, contract, checked):
    message = STOCK_AMBIGUITY if TO_CHAR_CALLS[sql] == ("unknown-null", "unknown-null") else UNKNOWN_AMBIGUITY
    expected = dict(assurance="declarative", profile="sqlean-basic-select-v0.37", status="invalid",
                    evidence="none", diagnostic=dict(code="postgresql.42725", message=message))
    require(native == dict(status="prepare_error", sqlstate="42725") and reply == contract == expected
            and checked == dict(expected, assurance="executable", status="rejected"),
            (native, reply, contract, checked))


def before_null_resolution(sql, reply):
    """Recover the prior basic SELECT diagnostic in each historical to_char replay."""
    if sql != "SELECT to_char(NULL,NULL)":
        return reply
    require(reply["diagnostic"] == dict(code="postgresql.42725", message=STOCK_AMBIGUITY), reply)
    return dict(reply, diagnostic=dict(code="postgresql.42725", message=UNKNOWN_AMBIGUITY))


def check_direct_json(reply, native, contract, checked, *, deletion=False, supplied=False):
    """Require a direct signature decision without conditional catalog evidence."""
    base = dict(assurance="declarative", profile="sqlean-basic-select-v0.37")
    if native["status"] == "prepare_error":
        messages = {
            "22P02": "The unknown string cannot be converted to the selected input type",
            "42804": "An unknown input does not determine the polymorphic JSON argument type",
            "42883": ("No stock JSON key or path function accepts these arguments" if deletion else
                      "No stock array or JSON function accepts these arguments"),
        }
        state = native["sqlstate"]
        expected = dict(base, status="invalid", evidence="none",
                        diagnostic=dict(code="postgresql." + state, message=messages[state]))
        executable = dict(expected, assurance="executable", status="rejected")
    else:
        require(native["status"] == "described" and not native["parameters"], native)
        (name, typ), = native["columns"]
        require(typ in ("json", "jsonb"), native)
        expected = dict(base, status="valid", evidence="declarative-derivation", catalogUnchanged=True,
                        outputColumns=[dict(name=name, type=typ, nullable=True)], outputCollations=[None],
                        typePrecision="exact")
        executable = dict(expected, assurance="executable", status="checked", typePrecision="family",
                          evidence="checker-acceptance")
        if deletion and supplied:
            # The expanded checker already accepts these simple calls in
            # supplied catalogs. Its family report omits collation metadata.
            executable["profile"] = "sqlean-expanded-v0"
            del executable["outputCollations"]
    require(reply == contract == expected and checked == executable, (native, reply, contract, checked))


def previous_json(sql, compact=True):
    name, inputs = DELETE_CALLS[sql] if sql in DELETE_CALLS else JSON_CALLS[sql]
    return previous_application(name, inputs, compact,
                                "User-defined functions and other built-ins require a separate signature profile")


def previous_to_char(sql, compact=True):
    return previous_application("to_char", TO_CHAR_CALLS[sql], compact,
                                "These arguments require inference outside the exact built-in signature profile")


def previous_application(name, inputs, compact, message):
    """Recover the earlier unresolved call only for the historical digests."""
    result = dict(assurance="declarative", evidence="none", profile="sqlean-basic-select-v0.37",
                  status="unsupported", diagnostic=dict(code="function_signature", message=message))
    if compact:
        result["staticContract"] = dict(
            kind="select-application", profile="sqlean-pg16-select-obligations-v0.1",
            site="target", stage="catalog-check", status="conditional", path=name.split("."),
            actualArity=len(inputs), arguments=[dict(input=kind, name=None) for kind in inputs],
            bindingAlternatives=["routine", "type-conversion"] if len(inputs) == 1 else ["routine"],
            formalNames=[], minimumResultFields=0,
            obligations=["visible-binding", "argument-coercions", "result-type", "enclosing-query"])
    return result


def review_prior_json(binary, path, observed, *, deletion=False):
    """Replay the exact conditional reports and the compact obligations they carried."""
    texts = sorted(DELETE_CALLS if deletion else JSON_CALLS)
    fresh = typed(binary, path, texts, None)
    compact = typed(binary, path, texts, {"tables": []})
    reports = {}
    for sql, a, b in zip(texts, fresh, compact, strict=True):
        initial, conditional = a["static"], b["static"]
        require(previous(conditional, observed[sql]) == previous_json(sql), (sql, conditional))
        if initial["status"] == "valid" and not deletion:
            # The former VALUES-specific proof recorded non-null inputs.
            # The direct signature conservatively allows a null result.
            require(initial["outputColumns"] == conditional["outputColumns"]
                    and initial["outputColumns"][0]["nullable"] is False, (sql, initial, conditional))
        reports[sql] = [initial, conditional]
    require(fingerprint(reports) == (DELETE_BEFORE if deletion else JSON_BEFORE),
            ("prior JSON reports", fingerprint(reports)))


def review_prior_to_char(binary, path, observed):
    texts = sorted(TO_CHAR_CALLS)
    reports = {}
    for schema in (None, {"tables": []}):
        rows = typed(binary, path, texts, schema)
        printed = typed(binary, path, [r["canonical"] for r in rows], schema)
        for sql, row, other in zip(texts, rows, printed, strict=True):
            doc = row["static"]
            require(doc == other["static"] and doc["diagnostic"]["code"] == "postgresql.42725"
                    and doc["externalConditions"], (sql, doc))
            if schema is None:
                require(doc["refutation"] == "initial-call-resolution", (sql, doc))
            else:
                require(previous(doc, observed[sql]) == previous_to_char(sql), (sql, doc))
            reports.setdefault(sql, []).append(doc)
    require(fingerprint(reports) == TO_CHAR_BEFORE, ("prior to_char reports", fingerprint(reports)))


def review_prior_gcd(binary, path, observed):
    texts = sorted(GCD_CALLS)
    reports = {}
    for schema in (None, {"tables": []}):
        rows = typed(binary, path, texts, schema)
        printed = typed(binary, path, [r["canonical"] for r in rows], schema)
        for sql, row, other in zip(texts, rows, printed, strict=True):
            doc = row["static"]
            require(doc == other["static"], (sql, doc, other["static"]))
            if observed[sql]["status"] == "described":
                require(doc["outputColumns"] == [dict(name="gcd", type="int32", nullable=False)], (sql, doc))
            else:
                require(doc["diagnostic"]["code"] == "postgresql.42725", (sql, doc))
            if schema is not None:
                require(previous(doc, observed[sql]) == previous_gcd(sql), (sql, doc))
            reports.setdefault(sql, []).append(doc)
    require(fingerprint({q: r for q, r in reports.items() if q != GCD_NULL}) == GCD_TYPED_BEFORE,
            "prior typed gcd calls changed")
    require(fingerprint(reports) == GCD_BEFORE, ("prior gcd reports", fingerprint(reports)))


def sources():
    statements = []
    for module, group, ranges in SOURCES:
        path = Path(__file__).with_name(f"check_initial_{module}_cli.py")
        value, = (node.value for node in ast.parse(path.read_text()).body
                  if isinstance(node, ast.Assign) and ast.unparse(node.targets[0]) == group)
        sql = [node.value.strip().removesuffix(";").rstrip() for node in ast.walk(value)
               if isinstance(node, ast.Constant) and isinstance(node.value, str)
               and node.value.strip().startswith(("SELECT ", "WITH "))]
        for segment in ranges.split():
            low, _, high = segment.partition("-")
            statements.extend(sql[int(low):int(high or low) + 1])
    require(len(statements) == len(set(statements)) == 421, "changed query inventory")
    return sorted(statements)


def compare(reply, native, tier="contract"):
    require("standaloneCalls" in reply, ("missing conditional decision", tier, reply, native))
    proof = reply["standaloneCalls"]
    good, bad = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
    require(reply["externalConditions"] and proof["rule"] and proof["profile"]
            and proof["priorDiagnostic"]["code"] and proof["sqlstate"] == native.get("sqlstate")
            and reply["assurance"] == ("declarative" if tier == "contract" else "executable"),
            (tier, reply, native))
    if native["status"] == "prepare_error":
        require(reply["status"] == bad and reply["evidence"] == "none" and "outputColumns" not in reply
                and reply["diagnostic"]["code"] == "postgresql." + native["sqlstate"], (tier, reply, native))
        return
    require(native["status"] == "described" and reply["status"] == good and reply["catalogUnchanged"]
            and reply["evidence"] == ("declarative-derivation" if tier == "contract" else "checker-acceptance")
            and reply.get("inferredParameterTypes", []) == native["parameters"], (tier, reply, native))
    columns = reply["outputColumns"]
    sql_types = reply.get("sqlOutputTypes", [c["type"] for c in columns])
    require(len(columns) == len(reply["outputCollations"]) == len(native["columns"])
            and len(columns) == len(sql_types)
            and all(c["name"] == name and same_type(c["type"], ty) and same_type(sql_type, ty)
                    for c, sql_type, (name, ty) in zip(columns, sql_types, native["columns"])),
            (tier, reply, native))


def previous(reply, native):
    """Validate a new decision before replaying an older obligation digest."""
    if "standaloneCalls" not in reply:
        return reply
    compare(reply, native)
    prior = dict(status="unsupported", evidence="none", assurance="declarative",
                 profile=reply["profile"], diagnostic=reply["standaloneCalls"]["priorDiagnostic"])
    if "staticContract" in reply:
        prior["staticContract"] = reply["staticContract"]
    return prior


def check_tsquery(sql, reply, native, contract, checked):
    """Require the same unconditional literal failure across all three CLI views."""
    pin = TSQUERY_INPUTS[sql]
    require(native == dict(status="prepare_error", sqlstate=pin["sqlstate"])
            and reply["diagnostic"]["code"] == "postgresql." + native["sqlstate"]
            and fingerprint([reply, reply]) == pin["literal"]
            and contract == reply and checked == dict(reply, assurance="executable", status="rejected"),
            (sql, native, reply, contract, checked))


def previous_tsquery(reply):
    # Before the literal rule, both the standalone prior obligation and the
    # supplied catalog report were this unsupported input conversion.
    return dict(reply, status="unsupported", diagnostic=dict(
        code="literal_input", message="The selected contextual type requires additional input rules"))


def review(binary, path, texts):
    fresh = typed(binary, path, texts, None)
    pairs = [(q, item["canonical"], fingerprint(item["ast"])) for q, item in zip(texts, fresh, strict=True)]
    require(fingerprint(pairs) == REVIEWED, ("review query syntax", fingerprint(pairs)))
    return fresh


def observations(bins, texts, fresh):
    cache, results = {}, []
    with local_cluster(bins.resolve()) as conn:
        conn.execute("SET default_transaction_read_only=on")
        for sql, item in zip(texts, fresh, strict=True):
            src, canonical = (observe(conn, text, cache) for text in (sql, item["canonical"]))
            require(src == canonical, (sql, item["canonical"], src, canonical))
            results.append(src)
    require(fingerprint(results) == NATIVE, ("PostgreSQL observation drift", fingerprint(results)))
    return results


def check_correlation(binary, path, schema, sql, item, result, native):
    nullable = CORRELATED[sql]
    profile = "sqlean-pg16-supplied-nested-scopes-v0.1"
    printed, = typed(binary, path, [item["canonical"]], schema)
    require(printed["static"] == result and printed["ast"] == item["ast"]
            and native["status"] == "described" and len(native["columns"]) == 1
            and native["columns"][0][0] == "?column?" and same_type("bool", native["columns"][0][1]),
            (sql, printed, native))
    for text in (sql, item["canonical"]):
        contract = assurance(binary, text, "contract", path)
        checked = assurance(binary, text, "checked", path)
        require(contract == result and result["status"] == "valid" and result["typePrecision"] == "exact"
                and result["evidence"] == "declarative-derivation" and result["catalogUnchanged"] is True
                and checked == dict(result, assurance="executable", status="checked",
                                    typePrecision="family", evidence="checker-acceptance"),
                (text, result, contract, checked))
        for report in (contract, checked):
            require(report["profile"] == profile and report["externalConditions"]
                    and report["outputColumns"] == [dict(name="?column?", type="bool", nullable=nullable)]
                    and report["outputCollations"] == [None], (text, report))


def check(binary, bins, path, prior_binary=None, before_delete_binary=None, before_to_char_binary=None,
          before_gcd_binary=None):
    before = digest(binary)
    texts = sources()
    fresh = review(binary, path, texts)
    native = observations(bins, texts, fresh)
    if prior_binary:
        review_prior_json(prior_binary, path, dict(zip(texts, native, strict=True)))
    if before_delete_binary:
        review_prior_json(before_delete_binary, path, dict(zip(texts, native, strict=True)), deletion=True)
    if before_to_char_binary:
        review_prior_to_char(before_to_char_binary, path, dict(zip(texts, native, strict=True)))
    if before_gcd_binary:
        review_prior_gcd(before_gcd_binary, path, dict(zip(texts, native, strict=True)))
    original = typed(binary, path, texts, {"tables": []})
    canonical = typed(binary, path, [r["canonical"] for r in fresh], {"tables": []})
    old, rules = [], Counter()
    literals, direct_json, deletes, formats, gcd = set(), {}, {}, {}, {}
    for sql, a, b, initial, expected in zip(texts, original, canonical, fresh, native, strict=True):
        require(a["ast"] == b["ast"] == initial["ast"] and a["canonical"] == b["canonical"] == initial["canonical"]
                and a["static"] == b["static"], ("query round trip", sql, a, b))
        result = a["static"]
        require(initial["static"]["status"] == result["status"] and
                all(result.get(k) == initial["static"].get(k) for k in ("outputColumns", "outputCollations")),
                ("initial descriptor changed", sql, result, initial["static"]))
        if sql in TSQUERY_INPUTS:
            require(result == initial["static"], ("conditional literal failure", sql, result))
            for text in (sql, a["canonical"]):
                check_tsquery(sql, result, expected, assurance(binary, text, "contract", path),
                              assurance(binary, text, "checked", path))
            old.append(previous_tsquery(result))
            literals.add(sql)
            continue
        if sql in TO_CHAR_CALLS or sql in GCD_CALLS:
            printed, = typed(binary, path, [a["canonical"]], None)
            require(result == initial["static"] == printed["static"], (sql, result, initial["static"]))
            check_direct = check_direct_gcd if sql in GCD_CALLS else check_direct_to_char
            for text in (sql, a["canonical"]):
                for schema in (None, path):
                    check_direct(sql, result, expected, assurance(binary, text, "contract", schema),
                                 assurance(binary, text, "checked", schema))
            old.append(previous_gcd(sql) if sql in GCD_CALLS else previous_to_char(sql))
            reports = gcd if sql in GCD_CALLS else formats
            reports[sql] = [initial["static"], result]
            continue
        if sql in JSON_CALLS or sql in DELETE_CALLS:
            require(result == initial["static"], (sql, result, initial["static"]))
            for text in (sql, a["canonical"]):
                for schema in (None, path):
                    check_direct_json(result, expected, assurance(binary, text, "contract", schema),
                                      assurance(binary, text, "checked", schema),
                                      deletion=sql in DELETE_CALLS, supplied=schema is not None)
            old.append(previous_json(sql))
            reports = deletes if sql in DELETE_CALLS else direct_json
            reports[sql] = [initial["static"], result]
            continue
        old.append(previous(result, expected))
        rules[result["standaloneCalls"]["rule"]] += 1
        for text in (sql, a["canonical"]):
            require(assurance(binary, text, "contract", path) == result, ("direct contract", text))
            checked = assurance(binary, text, "checked", path)
            compare(checked, expected, "checked")
            require(all(result.get(k) == checked.get(k) for k in
                        ("standaloneCalls", "staticContract", "outputColumns", "outputCollations",
                         "inferredParameterTypes", "sqlOutputTypes")), (text, result, checked))
    require(fingerprint(old) == PRIOR, ("changed prior contracts", fingerprint(old)))
    require(literals == TSQUERY_INPUTS.keys(), ("missing literal checks", literals))
    require(fingerprint(direct_json) == JSON_AFTER, ("changed direct JSON calls", fingerprint(direct_json)))
    require(fingerprint(deletes) == DELETE_AFTER, ("changed deletion calls", fingerprint(deletes)))
    require(fingerprint(formats) == TO_CHAR_AFTER, ("changed to_char calls", fingerprint(formats)))
    require(fingerprint(gcd) == GCD_AFTER, ("changed gcd calls", fingerprint(gcd)))
    require(fingerprint({q: r for q, r in gcd.items() if q != GCD_NULL}) == GCD_TYPED_AFTER,
            "typed gcd calls changed")
    require(fingerprint({q: [before_null_resolution(q, v) for v in r] for q, r in formats.items()})
            == TO_CHAR_PRE_NULL, "earlier to_char reports changed")
    direct_count = len(direct_json) + len(deletes)
    direct_total = direct_count + len(formats) + len(gcd)
    # Validate the new decisions before replaying each generation of
    # historical supplied obligations in reverse chronological order.
    tables = {"tables": [{"name": "occupied", "columns": [{"name": "i", "type": "int"}]}]}
    baseline = {}
    for schema, pinned in ((builtin_snapshot(), NULL_SUPPLIED), (tables, TABLE_SUPPLIED)):
        supplied = [item["static"] for item in typed(binary, path, texts, schema)]
        require(fingerprint(supplied) == pinned, ("changed supplied catalog", schema, fingerprint(supplied)))
        if schema == tables:
            require({q for q, r in zip(texts, supplied, strict=True) if r != baseline[q]} == CORRELATED.keys(),
                    "unexpected difference between table and collation inventories")
            # The nested rule now proves the row-valued IN before the composite
            # rule. Only the proof profile and its catalog assumptions changed.
            earlier = supplied.copy()
            row = texts.index(ROW_IN)
            earlier[row] = dict(supplied[row], profile="sqlean-pg16-supplied-composite-scopes-v0.1",
                                externalConditions=[
                                    "The supplied public tables are the ordinary visible relations and supply their "
                                    "named composite types. Table aliases preserve type identity. Join aliases have "
                                    "anonymous record type.",
                                    "The stock PostgreSQL 16.15 scalar signatures, comparison operators, casts, "
                                    "aggregate functions and sampling handlers are unchanged. Query analysis does "
                                    "not establish cardinality or execution success."])
            require(fingerprint(earlier) == PRE_NESTED_ROW, "changed pre-nested row comparison")
            for i, sql in enumerate(texts):
                if sql in CORRELATED:
                    check_correlation(binary, path, schema, sql, fresh[i], supplied[i], native[i])
                    # Reuse the unchanged deferral only for earlier generations of the gate.
                    supplied[i] = baseline[sql]
        else:
            baseline = dict(zip(texts, supplied, strict=True))
        require(fingerprint(supplied) == NULL_SUPPLIED, "changed pre-correlation inventory")
        before_null = []
        before_gcd, before_format, before_delete, previous_supplied, prior = [], [], [], [], []
        for sql, item, result, expected in zip(texts, fresh, supplied, native, strict=True):
            if sql in formats or sql in gcd:
                printed, = typed(binary, path, [item["canonical"]], schema)
                require(printed["static"] == result, (sql, printed))
                check_direct = check_direct_gcd if sql in gcd else check_direct_to_char
                for text in (sql, item["canonical"]):
                    check_direct(sql, result, expected, assurance(binary, text, "contract", path),
                                 assurance(binary, text, "checked", path))
            # Earlier supplied catalogs already resolved both typed gcd calls.
            # The all-NULL gcd was open and to_char had a different ambiguity diagnostic.
            if sql == GCD_NULL:
                result = previous_gcd(sql, compact=False)
            else:
                result = before_null_resolution(sql, result)
            before_null.append(result)
            if sql in gcd:
                result = previous_gcd(sql, compact=False)
            before_gcd.append(result)
            if sql in formats:
                result = previous_to_char(sql, compact=False)
            before_format.append(result)
            if sql in direct_json or sql in deletes:
                for text in (sql, item["canonical"]):
                    check_direct_json(result, expected, assurance(binary, text, "contract", path),
                                      assurance(binary, text, "checked", path), deletion=sql in deletes, supplied=True)
            if sql in deletes:
                result = previous_json(sql, compact=False)
            before_delete.append(result)
            if sql in direct_json:
                result = previous_json(sql, compact=False)
            previous_supplied.append(result)
            if sql in literals:
                for text in (sql, item["canonical"]):
                    check_tsquery(sql, result, expected, assurance(binary, text, "contract", path),
                                  assurance(binary, text, "checked", path))
                result = previous_tsquery(result)
            prior.append(result)
        require(fingerprint(before_null) == GCD_SUPPLIED, ("changed pre-NULL catalog", fingerprint(before_null)))
        require(fingerprint(before_gcd) == TO_CHAR_SUPPLIED, ("changed pre-gcd catalog", fingerprint(before_gcd)))
        require(fingerprint(before_format) == DELETE_SUPPLIED, ("changed pre-format catalog", fingerprint(before_format)))
        require(fingerprint(before_delete) == DIRECT_SUPPLIED, ("changed pre-delete catalog", fingerprint(before_delete)))
        require(fingerprint(previous_supplied) == SUPPLIED, ("changed pre-JSON catalog", fingerprint(previous_supplied)))
        require(fingerprint(prior) == PRIOR_SUPPLIED, ("changed prior supplied catalog", fingerprint(prior)))
    require(digest(binary) == before, "binary changed during comparison")
    return dict(postgresql="16.15", binarySha256=before, reviewedSha256=REVIEWED, priorSha256=PRIOR,
                nativeSha256=NATIVE, priorSuppliedSha256=PRIOR_SUPPLIED, suppliedSha256=TABLE_SUPPLIED, collationSuppliedSha256=NULL_SUPPLIED,
                preNestedRowSuppliedSha256=PRE_NESTED_ROW, preNullSuppliedSha256=GCD_SUPPLIED,
                preGcdSuppliedSha256=TO_CHAR_SUPPLIED, directGcdCalls=len(gcd),
                gcdReportsSha256=GCD_AFTER, priorGcdReportsSha256=GCD_BEFORE if before_gcd_binary else None,
                preToCharSuppliedSha256=DELETE_SUPPLIED, directToCharCalls=len(formats),
                toCharReportsSha256=TO_CHAR_AFTER, priorToCharReportsSha256=TO_CHAR_BEFORE if before_to_char_binary else None,
                preJsonSuppliedSha256=SUPPLIED, preDeleteSuppliedSha256=DIRECT_SUPPLIED,
                directJsonCalls=direct_count, directDeleteCalls=len(deletes), deleteReportsSha256=DELETE_AFTER,
                priorDeleteReportsSha256=DELETE_BEFORE if before_delete_binary else None,
                jsonReportsSha256=JSON_AFTER, priorJsonReportsSha256=JSON_BEFORE if prior_binary else None,
                statements=len(texts), forms=2*len(texts),
                assuranceChecks=4*len(texts) + 8*len(literals) + 12*direct_total + 4*len(CORRELATED),
                literalRejections=len(literals), suppliedResolved=2*(len(literals) + direct_total) + len(CORRELATED),
                suppliedChecks=2*len(texts), rules=rules, counts=Counter(r.get("sqlstate", "00000") for r in native),
                priorReasons=Counter(r["diagnostic"]["code"] for r in old),
                obligations=sum("staticContract" in r for r in old))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, help="also replay the six earlier JSON decisions")
    parser.add_argument("--before-delete-binary", type=Path, help="also replay the four earlier jsonb_delete reports")
    parser.add_argument("--before-to-char-binary", type=Path, help="also replay the two earlier to_char ambiguities")
    parser.add_argument("--before-gcd-binary", type=Path, help="also replay the three earlier conditional gcd reports")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = check(args.binary, args.local_bin, Path(tmp) / "empty.json", args.prior_binary,
                       args.before_delete_binary, args.before_to_char_binary, args.before_gcd_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Standalone Parse/Describe passed", json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
