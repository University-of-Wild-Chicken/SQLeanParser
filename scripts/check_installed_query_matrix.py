"""Enumerate distinct installed SELECTs from pinned polymorphic FROM tests.

The existing tests supply the caller alongside a declaration. Here the
statement is the caller and the catalog supplies one installed routine.
Keep both declaration spellings for native checks, but count just the
stored text and the original caller when identifying a standalone input.
"""
import json

import check_plpgsql_polymorphic_entry_cli as entries
import check_plpgsql_range_cli as plpgsql_range
import check_polymorphic_aggregates_cli as aggregates
import check_polymorphic_distinct_on_cli as distinct_on
import check_polymorphic_filters_cli as filters
import check_polymorphic_grouping_cli as grouping
import check_polymorphic_order_cli as order
import check_polymorphic_pagination_cli as pagination
import check_polymorphic_predicates_cli as predicates
import check_polymorphic_projection_cli as projection
import check_polymorphic_record_projection_cli as record_projection
from check_polymorphic_obligations_cli import typed
from check_polymorphic_search_path_cli import statements
from check_polymorphic_source_calls import digest
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require


INPUTS = "6b4fb4fd7d8140a64ab559ad73570df17fcff2efa10397635114e0b28205dbfc"
CLAUSES = {
    "filters": filters,
    "order": order,
    "distinct_on": distinct_on,
    "grouping": grouping,
    "aggregates": aggregates,
    "pagination": pagination,
    "predicates": predicates,
}


def declarations(binary):
    for forms, proc in projection.functions(binary):
        yield "sql", forms, proc, None
    # Render with the requested executable even when replaying a prior build.
    # The PL/pgSQL pins omit the final semicolon from canonical definitions.
    for line, (source, original, rendered) in entries.PINS.items():
        sql = dict(statements(source))[line]
        require(entries.digest(sql) == original, ("changed PL/pgSQL declaration", source, line))
        item = typed(binary, sql)
        canon = item["canonical"].removesuffix(";")
        require(entries.digest(canon) == rendered and item["ast"] == typed(binary, canon)["ast"],
                ("changed PL/pgSQL rendering", source, line))
        yield "plpgsql", (sql, canon), item["static"]["outputRoutine"], line


def cohorts(declarations, records):
    """Reuse each parsed declaration across generators, checking each original pair digest."""
    pairs = [[lang, *forms, query] for lang, forms, proc, line in declarations
             for query in dict.fromkeys(projection.queries(proc, line))]
    require(fingerprint(pairs) == projection.PAIRS, "changed projection inputs")
    yield "projection", pairs

    pairs = [[key, *forms, query] for key, forms in records
             for query in record_projection.queries(key)]
    require(fingerprint(pairs) == record_projection.PAIRS, "changed record projection inputs")
    yield "record_projection", [["record", *entry[1:]] for entry in pairs]

    for name, module in CLAUSES.items():
        pairs = [[lang, *forms, query] for lang, forms, proc, line in declarations
                 for query in module.calls(proc, line)]
        pairs += [["record", *forms, query] for key, forms in records
                  for query in module.record_calls(key)]
        require(fingerprint(pairs) == module.PAIRS, ("changed range inputs", name))
        yield name, pairs

    # The PL/pgSQL driver pins [definition line, query] with JSON's default spacing.
    rows = [(line, forms, query) for lang, forms, proc, line in declarations if lang == "plpgsql"
            for query in dict.fromkeys(q for _, q in plpgsql_range.queries(line, proc))]
    require(digest(json.dumps([(line, q) for line, _, q in rows]).encode()) == plpgsql_range.PAIRS,
            "changed PL/pgSQL range inputs")
    yield "plpgsql_range", [["plpgsql", *forms, query] for _, forms, query in rows]


def programs(binary):
    declared = list(declarations(binary))
    records = [(key, (src, canon)) for key, src, canon in record_projection.declarations(binary)]
    names = {canon: proc["name"] for _, (_, canon), proc, _ in declared}
    names.update({canon: typed(binary, canon)["static"]["outputRoutine"]["name"]
                  for _, (_, canon) in records})
    stored = {}
    for text, name in names.items():
        prefix, token, suffix = text.partition(sql_identifier(name))
        require(prefix in ("CREATE FUNCTION ", "CREATE OR REPLACE FUNCTION ") and suffix.startswith("("),
                ("missing routine name", text))
        stored[text] = prefix + "public." + token + suffix
    distinct = {}
    for cohort, rows in cohorts(declared, records):
        for language, source, canon, query in rows:
            key = stored[canon], query
            item = distinct.setdefault(key, dict(language=language, definition=source, canonical=canon,
                                                 installed=stored[canon], caller=query, cohorts=[]))
            require((item["language"], item["definition"], item["canonical"]) == (language, source, canon)
                    and cohort not in item["cohorts"], ("inconsistent installation or duplicate", cohort, key))
            item["cohorts"].append(cohort)
    rows = list(distinct.values())
    require(fingerprint(rows) == INPUTS, "changed installed query matrix")
    return rows
