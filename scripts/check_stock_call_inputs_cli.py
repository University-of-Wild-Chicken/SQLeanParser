#!/usr/bin/env python3
"""PostgreSQL 16.15 Parse and Describe replay for conditional SELECT calls.

Never Bind or Execute the input queries, including the cursor functions
and the SQL strings passed to user-defined test functions.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, observe, previous

PROFILE = "sqlean-pg16-stock-call-inputs-v0.1"
XML_PROFILE = "sqlean-pg16-supplied-xml-v0.1"
ORDER = "select.range_argument_order"
RANGE = "select.missing_range_function"
INPUT = "select.missing_search_input"
MALFORMED = {33125, 33133}
REGISTRY = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[]))
SEARCH = dict(tables=[], textSearchState=dict(
    database="postgres", namespaces=["public"], searchPath=["public"],
    dictionaries=[], configurations=[], stopLists=[], synonymFiles=[]))
XML = dict(tables=[], xmlOption="content", typeCatalog=dict(
    searchPath=["pg_catalog", "public"], closedNamespaces=["pg_catalog", "public"],
    enums=[], otherTypes=[], relations=[]))


def ids(text):
    """Inclusive runs of sorted, unique upstream statement IDs."""
    result = []
    for run in text.split():
        ends = list(map(int, run.split("-")))
        result.extend(range(ends[0], ends[-1] + 1))
    require(result == sorted(set(result)), text)
    return result


@dataclass(frozen=True)
class Cohort:
    schema: dict
    reviewed: list[int]
    held: list[int]
    forms: str
    prior: str
    checked: str
    preserved: str
    current: str
    list_forms: str | None = None

    def forms_pin(self, historical):
        """Earlier binaries printed comma-separated FROM lists as CROSS JOINs."""
        return self.forms if historical or self.list_forms is None else self.list_forms


COMPACT = Cohort(
    EMPTY,
    ids("""
        17797-17817 18805-18807 19901 33112-33114 33117 33121-33133 34589-34594 36964-36972
        37265-37266"""),
    ids("17797-17817 19901 33112-33114 33117 33121-33124 33126-33132 37265-37266"),
    "589f5c44e134f843e3b3274c71eb94ab1cf0fa21e22ee4f598ed32db05aa8979",
    "15aab1c9633061845546f53ed5a62f719c1e1b915321f8689893084bde739540",
    "bac7d3b6401fa21c73ef9ede85ac33cc39767283862e5e47ffe51693c9ba4151",
    "645cbd137b6b506660327c1776fd47b25439a428563b9b4dcfccf2d135f92fdc",
    "cb49444f2d736a134a828d6a7ab920a2f9598431c8c6af8bd2700c17b841dea8",
)
ROUTINES = Cohort(
    REGISTRY,
    ids("""
        16600-16611 16613-16623 16663 16675 16678-16681 16684-16686 16689-16696 16703-16706
        16745-16748 16878-16879 16887-17044 17088-17102 17106-17131 17141 17155 17166 17223-17247
        17294-17298 17342-17343 17345 17460-17462 17464-17465 17467 17469-17470 17472 17474 17476
        17478 17539 17564 17598-17606 17635 17722-17725 17744 17776-17779 17797-17817 17821
        17845-17846 17857-17859 17863 17885 17980-17981 18353 18892-18893 19044 19174 19228-19229
        21000 22173-22174 25171 32566 33048-33052 33099 33102 33111-33133 33139-33141 33143
        33145-33147 33171-33172 33193-33194 33278 33280-33287 33329-33330 33346-33347 33371-33375
        33377 33389-33392 33398-33403 33430 33435 33439-33441 33444-33445 33456 33502-34240
        34245-34246 34266-34267 34291 34448-34450 34454 34638 34721 34734-34736 34738-34739 34768
        35176-35177 36065 36243-36245 36624 36839 36995 37134-37135 37137 37235-37237 37239-37243
        37245-37247 37249-37252 37254-37266 37268-37269 37272-37273"""),
    ids("""
        16747 17155 17166 17539 19174 25171 32566 33048-33052 33139 33141 33193 33282-33286
        33329-33330 33375 33377 33439 33456 34266-34267 34291 34448-34450 36624 37135 37137
        37265-37266"""),
    "0a586670dc71997c1f9113d58ee62ce6e2d8c8eda60a224c624985fcf9652a03",
    "8ec772b3b3b3aec2ebd3391cb4a70977a8ef082f7a4b8c828709efe2334230aa",
    "fb7d5619d38aa54efde30844349b103e505c5769e0ab7ca0baa106c89793f105",
    "7e988476c39402235734fd99f929548de7393d24644a8be4f1899348bcac629c",
    "c56272cf3f2db0c056578aeedc160c03b5b66cfe6b4efdc9c43c4678b024f144",
    list_forms="483c1c0673c83faeb2119e8c58a976fa182d6faaee7d0e4de402c2e891dd47d6",
)
OBJECTS = Cohort(
    SEARCH,
    ids("21636 23152-23156 23158-23159 23164-23172 23241 23244-23322 23741 37003-37056"),
    ids("23741"),
    "cbd291a8620f6d0a40d69def613179c5ad6dac4e35c63cd396e6604b330d0fa7",
    "d00a5b5f6b15324017a77d9f686050d11bf5c9d3b3077c6e90c3f98a9cdaf832",
    "6466bc80bd71ef683637c69a45878065c47cad53854b8b5f15651d76e1bf6cef",
    "de729cfa264142cc15379a1f18fbb823abb25edd96c8bb38d473b27f7c3cd60d",
    "89a9fc3f691fe3c0d886ffb4b14cb54d89022cbd97ed3ca53dd3d1735851cffd",
)
DOCUMENTS = Cohort(
    XML,
    ids("""
        15943 16663 16760-16761 16763 17841 17845-17846 19662-19665 23596-23605 23633-23634 23638
        23649-23650 23652 23695-23701 23704 23710-23711 23713-23714 23718 23724 23726 23728 23741
        23761-23766 34719 35075 36582-36584 37098 37281-37283"""),
    ids("""
        15943 16663 16760-16761 16763 17841 17845-17846 23596-23597 23600 23633 23764-23766 34719
        35075 36582-36584 37098 37281-37283"""),
    "474fb1eb09d8956a6f1aec351d63255635645daa42d1ce477921836e2aa1242f",
    "5990a8e398c6be2456284827c31be522785f1a4e60b6823162ef886a44f5ef11",
    "52a35b4b517f2009034eb2dadd7032ff06748b933fe765f18a70bb971d0453f0",
    "b7d18a8ae0ddc48e4d5c28835f30cdcb268152c5239b548da703c76a19f75b00",
    "d7340345f65668fd88a0c45c150c8d3da036cadd90c0937eb25850f46f1bf475",
)


NESTED_RANGES = set(ids("""
    16747 17155 33049-33052 33139 33141 33193 33282-33286 33329-33330 33375 33377
    33456 34266-34267 36624 37135 37137"""))


def verdict(group, i):
    if group is ROUTINES:
        return "invalid", RANGE
    if group is OBJECTS:
        return "invalid", INPUT
    if i in MALFORMED:
        return "invalid", ORDER
    return "valid", None


def changes(group):
    sql = corpus()
    return {sql[i]: verdict(group, i) for i in group.reviewed if i not in group.held}


def changed():
    """Only the changes under the compact empty table snapshot."""
    return changes(COMPACT)


def changed_registry():
    return changes(ROUTINES)


def changed_search():
    return changes(OBJECTS)


def changed_xml():
    return changes(DOCUMENTS)


# PG type OID, type modifier and projected collation.
TYPES = {
    "integer[]": (1007, -1, None), "text[]": (1009, -1, "default"), "json": (114, -1, None),
    "tsquery": (3615, -1, None),
    "bool": (16, -1, None), "xml": (142, -1, None), "xml[]": (143, -1, None),
    "char(10)": (1042, 14, "default"), "text": (25, -1, "default"),
}


def describe(db, row):
    from psycopg import pq
    desc = db.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK and desc.nfields == 1, row)
    column, = row["outputColumns"]
    actual = (desc.fname(0).decode(), desc.ftype(0), desc.fmod(0))
    oid, typmod, collation = TYPES[column["type"]]
    require(actual == (column["name"], oid, typmod) and row["outputCollations"] == [collation] and
            row["typePrecision"] == "exact" and row["evidence"] == "declarative-derivation" and
            row["catalogUnchanged"], (actual, row))


def inspect(group, i, row):
    require((row["status"], code(row)) == verdict(group, i) and
            row["profile"] == (XML_PROFILE if group is DOCUMENTS else PROFILE), (i, row))
    if code(row) != ORDER:
        require(row["externalConditions"], row)
    if row["status"] == "valid":
        if group is COMPACT:
            require(row["stockFunction"] in {"array_cat", "array_replace", "to_json"}, row)
        return
    require(row["evidence"] == "none" and "outputColumns" not in row, row)
    if group is OBJECTS:
        require(row["searchKind"] in ("configuration", "dictionary") and row["missingObject"] and
                row["refutation"] == "text-search-input", row)
    elif group is ROUTINES:
        require(row["missingRoutine"] and row["refutation"] == "range-function", row)
    else:
        require(row["refutation"] == "range-argument-order", row)


def replay(args, path, db, texts, group, label):
    ids = group.reviewed
    queries = [texts[i] for i in ids]
    forms, rows = paired(args.binary, path, group.schema, queries)
    triples = list(zip(ids, queries, forms, strict=True))
    historical = (args.baseline or args.before_required_calls or args.before_obligations or
                  args.before_search or args.before_range_actions or args.before_casts or
                  args.before_bindings or args.before_range)
    require(digest(triples) == group.forms_pin(historical), (label, "SQL spelling drift"))
    held = [(i, r) for i, r in zip(ids, rows, strict=True) if i in group.held]
    pin = group.preserved
    unchanged = held
    if group is COMPACT and not (args.baseline or args.before_required_calls or args.before_obligations):
        if not args.before_range_actions:
            import check_call_bindings_cli as bindings
            from check_table_source_lookup_cli import restore_sources
            held = restore_sources(held, 38)
            subset = [(i, r) for i, r in held if i in bindings.RESOLVED]
            require([i for i, _ in subset] == [19901] and digest(subset) ==
                    "d71cfd259ea9d61550508cd9ec501b4a034ca6ad02d80d52d0898fc08fadf1bd",
                    "compact argument binding changed")
            held = [(i, bindings.previous(r) if i in bindings.RESOLVED else r) for i, r in held]
        pin = "980991e7a60c13f186b400b1fdbf47a44ad20972a0615faa30f1122df39ce835"
    if group is ROUTINES and not (args.baseline or args.before_required_calls):
        # Nested and independently typed arguments now supply additional
        # witnesses. check_required_calls_cli.py tests both spellings.
        revised = NESTED_RANGES
        unchanged = [(i, r) for i, r in held if i not in revised]
        require(len(unchanged) == 13 and digest(unchanged) ==
                "4dae65fa9cadd0af9ad8699fca203ec4f11890919876933d38f4c08b3f0ab846",
                "unrelated range reports changed")
        pin = "469e1a19945dd0f03f2b4a19432febf358b5e4b1175a3391f844430a13b48e74"
    require(len(held) == len(group.held) and digest(held) == pin, (label, "control reports changed"))
    cases, expected, states = [], [], Counter()
    for triple, row in zip(triples, rows, strict=True):
        i, sql, form = triple
        if i in group.held:
            continue
        if not args.baseline:
            inspect(group, i, row)
        state = ("42601" if i in MALFORMED else "42883" if group is ROUTINES else
                 "42704" if group is OBJECTS else "00000")
        for spelling in (sql, form):
            require(observe(db, spelling) == state, (label, i, spelling))
            if state == "00000" and not args.baseline:
                describe(db, row)
        cases.append(triple)
        expected.append(row)
        states[state] += 1
    if args.baseline:
        require(digest(rows) == group.prior, (label, "prior declarative reports changed"))
        previous(args.binary, path, cases, expected, group.checked)
    else:
        require(digest([(t[0], r) for t, r in zip(cases, expected, strict=True)]) == group.current,
                (label, "current reports changed"))
        direct(args.binary, path, cases, expected)
    print("PostgreSQL 16.15", label, "decisions", len(cases), "held", len(unchanged), "native", dict(states))


def replay_open(args, path, texts):
    # The two malformed range calls fail independently of routine lookup.
    indices = sorted({i for group in (ROUTINES, OBJECTS, DOCUMENTS)
                      for i in group.reviewed if i not in group.held and i not in MALFORMED})
    _, rows = paired(args.binary, path, EMPTY, [texts[i] for i in indices])
    if not (args.baseline or args.before_required_calls or args.before_obligations or args.before_search):
        # Pin the new conditional descriptors separately. All of the old data,
        # including the open state of the search lookups, must still match.
        keys = set(OBJECTS.reviewed) - set(OBJECTS.held)
        if not (args.before_range or args.before_bindings or args.before_casts):
            if not args.before_range_actions:
                import check_type_bindings_cli as bindings
                from check_scalar_operands_cli import restore
                from check_table_source_lookup_cli import restore_sources
                from check_expression_resolution_cli import restore_expressions
                indexed = restore_expressions(zip(indices, rows, strict=True), 2)
                indexed = restore(restore_sources(indexed, 59), 12,
                                  "30417f276ebb84c0308675d822c9a4deee6b7787d0d8a566dc26055bf21f1c36")
                typed = [(i, row) for i, row in indexed if i in bindings.RESOLVED]
                require([i for i, _ in typed] == [23598, 23599, 23601] and digest(typed) ==
                        "b1a2b6a671d730f6d75af5ee7d96f35ff5cffef5281ef2ae2e5b6328f8626026",
                        "typed XML arguments changed")
                rows = [bindings.previous(i, row) if i in bindings.RESOLVED else row for i, row in indexed]
                import check_range_actions_cli as actions
                matched = {i: r for i, r in zip(indices, rows, strict=True) if i in actions.RESOLVED}
                rest = [i for i in actions.RESOLVED if i not in matched]
                if rest:
                    _, extra = paired(args.binary, path, EMPTY, [texts[i] for i in rest])
                    matched.update(zip(rest, extra, strict=True))
                actions.verify_changed([(i, matched[i]) for i in actions.RESOLVED])
                rows = [actions.previous(i, row) if i in matched else row
                        for i, row in zip(indices, rows, strict=True)]
            from check_cast_actions_cli import XML_RESOLVED, previous as prior_xml, verify_xml
            indexed = list(zip(indices, rows, strict=True))
            verify_xml([(i, row) for i, row in indexed if i in XML_RESOLVED])
            rows = [prior_xml(i, row) if i in XML_RESOLVED else row for i, row in indexed]
        if not (args.before_range or args.before_bindings):
            from check_search_projection_cli import verify_changed as check_bindings, previous as unbound
            indexed = list(zip(indices, rows, strict=True))
            check_bindings([(i, row) for i, row in indexed if i in keys])
            rows = [unbound(row) if i in keys else row for i, row in indexed]
        plans = [(i, row.pop("staticContract")) for i, row in zip(indices, rows, strict=True) if i in keys]
        require(len(plans) == 151 and digest(plans) ==
                "f0089acf9cdcf9e7b71e24b143930c04d56dcae4f8cb586f5317a7df43deff6b",
                "unexpected conditional text search plans")
        if not args.before_range:
            from check_range_projection_cli import RESOLVED, previous as prior_range, verify_changed
            # Verify the exact new reports against the full range replay,
            # then restore the original application for the historical pin.
            overlap = set(RESOLVED).intersection(indices)
            rest = sorted(set(RESOLVED) - overlap)
            require(len(overlap) == 975 and rest == [33377, 37137] and
                    overlap <= set(ROUTINES.reviewed) - set(ROUTINES.held), "range cohort changed")
            _, extra = paired(args.binary, path, EMPTY, [texts[i] for i in rest])
            indexed = list(zip(indices, rows, strict=True))
            selected = [(i, row) for i, row in indexed if i in overlap]
            verify_changed(sorted(selected + list(zip(rest, extra, strict=True))))
            rows = [prior_range(i, row) if i in overlap else row for i, row in indexed]
    require(len(rows) == 1387 and all(r["status"] == "unsupported" for r in rows) and
            digest(list(zip(indices, rows, strict=True))) ==
            ("a8a0abfba64eeee22721d234528bddbe4bdeb3eab7d9dbaf553ce87b1e5a4a42"
             if args.baseline or args.before_required_calls or args.before_obligations else
             "81f67e1983167e74014405facd8fd9597952a185c9f4c13207cff152fb558610"),
            "table list inferred a closed routine, text search or XML environment")


def controls(args, path, db):
    projection = "sqlean-pg16-search-projection-v0.1"
    def check(snapshot, queries, outcomes):
        forms, reports = paired(args.binary, path, snapshot, queries)
        for query, form, row, (expected, native) in zip(queries, forms, reports, outcomes, strict=True):
            active = expected is not None and not args.baseline
            if active and expected == "conditional-xml":
                from check_cast_actions_cli import PROFILE as cast_profile
                require(row["status"] == "valid" and row["profile"] == cast_profile and
                        row["externalConditions"] and row["staticContract"], (query, row))
            elif active and expected == "scalar-xml":
                require(row["status"] == "valid" and row["scalarOperands"]["rule"] == "xml-input" and
                        row["externalConditions"] and row["profile"] == "sqlean-basic-select-v0.37", (query, row))
            elif active and expected == "conditional":
                require(row["status"] == "valid" and row["profile"] == projection and
                        row["staticContract"]["resolution"] == "conditional", (query, row))
            elif active and expected == "valid":
                require(row["status"] == "valid" and row["profile"] in (PROFILE, XML_PROFILE, projection), (query, row))
            elif active:
                require(row["status"] == "invalid" and code(row) == expected and row["profile"] == PROFILE,
                        (query, row))
            else:
                require(row["profile"] not in (PROFILE, XML_PROFILE, projection), (query, row))
                if expected is not None:
                    require(row["status"] == "unsupported", (query, row))
            for text in (query, form):
                # A failing Parse aborts an explicit transaction. Restore the
                # previous XML setting before comparing the second spelling.
                with db.transaction(force_rollback=True):
                    require(observe(db, text) == native, (query, native))
                    if active and expected in {"valid", "scalar-xml"}:
                        describe(db, row)
        _, replayed = paired(args.binary, path, dict(snapshot, rawModeVariables=[]), queries)
        # Rich inventories may have unrelated profiles that do not admit rawModeVariables.
        for row, other, (expected, _) in zip(reports, replayed, outcomes, strict=True):
            if expected and not args.baseline:
                require(row == other, (row, other))

    success = ("valid", "00000")
    compact = [
        "SELECT array_cat(ARRAY[1],ARRAY[2])", "SELECT array_replace(ARRAY[1],1,NULL)",
        "SELECT to_json(date '2001-02-03')", "SELECT * FROM array_cat(ARRAY[1],ARRAY[2]) AS f(a)",
        "SELECT pg_catalog.array_cat(ARRAY[1],ARRAY[2])",
    ]
    check(EMPTY, compact + ["SELECT to_json('x')", "SELECT array_cat(ARRAY[1],ARRAY['a'])"],
          [success] * 5 + [(None, "42804"), (None, "42883")])
    check(EMPTY, ["SELECT * FROM f(x=>1,x=>2)", "SELECT * FROM f(x:=1,2)"], [(ORDER, "42601")] * 2)

    routines = ["SELECT * FROM app_demo('x')", "SELECT * FROM app_demo(a=>'x')"]
    check(REGISTRY, routines + [
        "SELECT * FROM app_demo(ROW(1,2))", "SELECT * FROM pg_catalog.app_demo('x')",
        "SELECT * FROM int4('1')", "SELECT * FROM generate_series(1,3)",
    ], [(RANGE, "42883")] * 2 + [(None, "42883")] * 2 + [(None, "00000")] * 2)
    check(EMPTY, routines, [(None, "42883")] * 2)
    search = ["SELECT ts_lexize('custom_dict','Word')", "SELECT to_tsquery('custom_cfg','word')",
              "SELECT ts_lexize('CUSTOM_DICT','word')"]
    check(SEARCH, search + ["SELECT ts_lexize('public.custom_dict','word')", "SELECT ts_lexize('1234','word')"],
          [(INPUT, "42704")] * 3 + [(None, "42704"), (None, "00000")])
    conditional = not (args.baseline or args.before_required_calls or args.before_obligations
                       or args.before_search or args.before_range or args.before_bindings)
    check(EMPTY, search, [("conditional" if conditional else None, "42704")] * 3)

    # A catalog change can supply missing entries and a more specific overload.
    with db.transaction(force_rollback=True):
        definition = "CREATE FUNCTION public.app_demo(a text) RETURNS integer LANGUAGE sql AS 'SELECT 1'"
        overload = "CREATE FUNCTION public.array_cat(integer[],integer[]) RETURNS int LANGUAGE sql AS 'SELECT 42'"
        db.execute(definition)
        db.execute(overload)
        db.execute("CREATE TEXT SEARCH DICTIONARY public.custom_dict (TEMPLATE=pg_catalog.simple)")
        db.execute("CREATE TEXT SEARCH CONFIGURATION public.custom_cfg (PARSER=pg_catalog.default)")
        registered = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[definition, overload]))
        check(registered, routines + compact[:1], [(None, "00000")] * 3)
        for sql, result in [(compact[0], 23), (compact[-1], 1007)]:
            require(observe(db, sql) == "00000" and db.pgconn.describe_prepared(b"").ftype(0) == result, sql)
        populated = dict(SEARCH, textSearchState=dict(
            SEARCH["textSearchState"],
            dictionaries=[dict(id=["public", "custom_dict"], owned=True, template="simple", options=[])],
            configurations=[dict(id=["public", "custom_cfg"], owned=True, tokens=[], mappings=[])]))
        if args.baseline or args.before_required_calls or args.before_obligations or args.before_search:
            check(populated, search, [(None, "00000")] * 3)
        else:
            check(populated, search, [success] * 3)

    documents = [
        "SELECT xml 'text<a/>tail' IS DOCUMENT", "SELECT xmlroot(xml '<foo/>',version no value)",
        "SELECT xpath_exists('//foo', '<foo/>'::xml)", "SELECT xmlserialize(content 'x<a/>y' as text)",
        "SELECT cursor_to_xml('missing'::refcursor,3,false,true,'')",
    ]
    check(XML, documents + ["SELECT xml '<a></b>'"], [success] * 5 + [(None, "2200N")])
    for data in (EMPTY, dict(EMPTY, typeCatalog=XML["typeCatalog"]), dict(EMPTY, xmlOption="content"),
                 dict(XML, typeCatalog=dict(XML["typeCatalog"], searchPath=["public", "pg_catalog"]))):
        bound = conditional and not args.before_casts and data == EMPTY
        # XMLSERIALIZE here has no explicit XML cast to bind.
        expected = ["conditional-xml"] * 3 + ["scalar-xml", "conditional-xml"]
        check(data, documents, [(result if bound else None, "00000") for result in expected])
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL xmloption = DOCUMENT")
        check(dict(XML, xmlOption="document"), documents[:1], [(None, "2200M")])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-required-calls", action="store_true")
    versions.add_argument("--before-obligations", action="store_true")
    versions.add_argument("--before-search", action="store_true", help="before supplied search projections")
    versions.add_argument("--before-range-actions", action="store_true", help="before additional table calls")
    versions.add_argument("--before-casts", action="store_true", help="before conditional XML casts")
    versions.add_argument("--before-bindings", action="store_true", help="before text search bindings")
    versions.add_argument("--before-range", action="store_true", help="before conditional FROM projections")
    args = parser.parse_args()
    texts = corpus()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        controls(args, path, db)
        replay_open(args, path, texts)
        for group, label in ((COMPACT, "compact"), (OBJECTS, "textSearchState"),
                             (DOCUMENTS, "xmlOption with typeCatalog"), (ROUTINES, "routineRegistry")):
            replay(args, path, db, texts, group, label)


if __name__ == "__main__":
    main()
