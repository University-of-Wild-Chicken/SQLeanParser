"""The same calls have an open namespace in application snapshots and a closed one at initdb."""
from check_assurance_cli import BASIC_SCHEMA


CALLS = {
    "scalar_forms": [
        ("SELECT application_function(1)", "42883"),
        ("SELECT private.abs(1)", "3F000"),
    ],
    "array_concatenation": [
        ("SELECT unknown_function() || ARRAY[1]", "42883"),
    ],
    "array_predicates": [
        ("SELECT unknown_function() @> ARRAY[1]", "42883"),
        ("SELECT unknown_function() <@ ARRAY[1]", "42883"),
        ("SELECT unknown_function() && ARRAY[1]", "42883"),
    ],
    "context_values": [
        ("SELECT \"CURRENT_USER\"()", "42883"),
        ("SELECT app.current_schema()", "3F000"),
    ],
    "extract": [
        ("SELECT EXTRACT(YEAR FROM unknown_function())", "42883"),
    ],
    "interval_fields": [
        ("SELECT unknown_function(INTERVAL '1' YEAR)", "42883"),
    ],
    "json_containment": [
        ("SELECT unknown_function() <@ '{}'::JSONB", "42883"),
    ],
    "json_existence": [
        ("SELECT unknown_function() ?& ARRAY['a']", "42883"),
    ],
    "json_extraction": [
        ("SELECT unknown_function() #> '{a}'", "42883"),
    ],
    "keyword_functions": [
        ("SELECT \"LEFT\"('abc',1)", "42883"),
        ("SELECT app.left('abc',1)", "3F000"),
        ("SELECT left(unknown_fn(),1)", "42883"),
        ("SELECT join(1)", "42883"),
        ("SELECT ilike(1)", "42883"),
    ],
    "named_arguments": [
        ("SELECT custom_fn(x => 1)", "42883"),
        ("SELECT app.make_interval(days => 1)", "3F000"),
        ("SELECT \"MAKE_INTERVAL\"(days => 1)", "42883"),
        ("SELECT make_interval(days => unknown_fn())", "42883"),
    ],
    "null_predicates": [
        ("SELECT unknown_fn() ISNULL", "42883"),
        ("SELECT isnull(1)", "42883"),
        ("SELECT notnull(1)", "42883"),
    ],
    "pattern_matching": [
        ("SELECT unknown_function() ILIKE 'x'", "42883"),
    ],
    "substring": [
        ("SELECT SUBSTRING(unknown_function() FROM 2)", "42883"),
        ("SELECT private.substring('abc',2)", "3F000"),
    ],
}


def check_open_calls(assert_report, group):
    """Missing routine declarations in the partial schema leave these calls unresolved."""
    for sql, _ in CALLS[group]:
        assert_report(["--assurance", "contract", "--schema", str(BASIC_SCHEMA), sql], "unsupported", "contract")
    return len(CALLS[group])


CALL_CONTEXT_PROFILE = "sqlean-pg16-initial-call-contexts-v0.1"


def check_call_context(assert_report, sql, state):
    """Keep the open application behavior and pin the initial Parse result."""
    assert_report(["--assurance", "contract", "--schema", str(BASIC_SCHEMA), sql], "unsupported", "contract")
    status = "valid" if state == "00000" else "invalid"
    answer = assert_report(["--assurance", "contract", sql], status, "contract", profile=CALL_CONTEXT_PROFILE)
    if status == "invalid":
        assert answer["diagnostic"]["code"] == "postgresql." + state, (sql, answer)
