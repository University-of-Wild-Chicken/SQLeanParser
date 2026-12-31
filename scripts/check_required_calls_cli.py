#!/usr/bin/env python3
"""Replay mandatory SELECT call and recursive-input certificates.

Use Parse and Describe only for the tested statements, including user
calls and sequence functions. The compact and supplied cohorts differ.
"""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, observe, previous
from check_stock_call_inputs_cli import REGISTRY, Cohort, ids

PROFILE = "sqlean-pg16-required-calls-v0.1"
UNBOUND = "select.unbound_call"
RELATION = "select.missing_routine_input"
CYCLE = "select.cte_cycle"
COUNT = "select.recursive_count"
CTES = {25074: ("valid", None), 25081: ("invalid", CYCLE), 25132: ("invalid", COUNT)}


COMPACT = Cohort(
    EMPTY,
    ids("19232 25074 25079-25081 25092-25093 25110 25116 25118 25125 25132 25137 25187 36138 37740"),
    ids("19232 25079-25080 25092-25093 25110 25116 25118 25125 25137 25187 36138 37740"),
    "d583046d1f2916b981a50468e7f50dd01a7859aee22762674333d15cb546e978",
    "5cb643c9bbf1357e695e4a8cb7a6e790f40d4ed652e4311a5872f1873315ffbf",
    "446a3782381b9144d1f32059cbf7446cfbcf3d9742fe4b48ddff8ee85250b7cc",
    "e5ff503cd1faa3f40c8b442677e24c8a72d31fee84cae2a0c778859c78b899c7",
    "933d85dd56630ba000aea07648d339368b21785ad1c04e1a9627aaa45d1c8fa1",
)
COMPACT_NATIVE = "97667cff7c398dae037883c484ec2f2bb5346731d5c331cec6215829ebc5ccb8"
CALLS = Cohort(
    REGISTRY,
    ids("""
        15330-15331 15336-15338 16217 16328 16343 16517-16518 16525 16612 16747 17155 17166 17195
        17248-17254 17539 17784 18109 18115-18117 18147 18417-18418 18488 18776-18779 18814-18815
        18851-18858 18941 18991-18997 19102 19118-19166 19174 19465 19521-19523 19525-19638 19659
        19824-19826 19828-19830 19890-19893 19901 19908-19910 19912-19940 19942 19967-19969
        20176-20184 20187-20197 20204 20654-20673 20683 20805-20824 20863 20895-20898 20929-20931
        20934-20939 20955-20958 20961-20970 20972-20974 21227-21236 21279-21280 21284 21364-21365
        21525-21537 21544-21549 21554 21651 21713-21714 21962-21963 22014 22118 22145-22152
        22227-22230 22331-22333 22614 22694-22695 22699 22701-22702 22716 22766-22769 22772-22773
        23384 23405-23406 23410-23412 23414-23415 23420-23425 23451 23638 25073 25150 25171 25182
        25187 32566 32712-32715 32895 32909-32912 32947-32948 32963-32964 33048-33052 33139
        33141-33142 33193 33282-33286 33329-33331 33375 33377 33439 33442 33446 33456 34266-34267
        34291 34297-34299 34418 34448-34450 34470 34482 34487-34488 34491-34502 34515-34516
        34518-34519 34604-34605 34619-34620 34720 34722 34737 34742 34890-34895 34904 34922-34936
        34998 35006 35106-35107 35109-35114 35173-35175 35178-35181 35201 35203-35205 35281-35283
        35380-35385 35387 35392-35393 35441 35443-35444 35603 36014-36016 36130 36132-36135
        36137-36145 36147 36159 36164 36178-36179 36297 36300-36301 36303-36304 36386-36387
        36391-36392 36419 36471-36472 36482 36484-36496 36498 36500-36503 36529-36530 36535-36538
        36570-36571 36584 36606-36621 36624 36726 36732-36735 36741 36869 36926 36938-36944
        37093-37095 37098 37135 37137 37238 37244 37248 37253 37265-37267 37270-37271 37274 37281
        37283"""),
    ids("""
        17166 17539 18417-18418 18814-18815 18941 19102 19174 19541-19545 19584-19589 19617-19618
        19942 19969 20863 20929 20964-20968 20972-20974 21554 21651 21713 22014 22118 22694 22699
        22701-22702 22766-22768 23638 25150 25171 25182 32566 32947-32948 33048 33331 33439 33442
        33446 34291 34299 34448-34450 34487-34488 34619-34620 34737 34742 34890 34892 35114
        35173-35175 35178-35179 35201 35203 35383-35385 35387 35392 36137-36144 36386-36387
        36391-36392 36471-36472 36498 36926 37265-37266"""),
    "bd63425f9f4451c717cf981121603b3acda8fa1b0d00dcc75597bf03918b1f18",
    "c08257b477bc6ab8c4d78f14140bc380c25b2b82f03b7c84d87e97296f89bd0b",
    "30df0bc0f0ae39269783230815ea7f0dd3d94a5e782ff356fb228a3ed310036f",
    "42f745b7dfe5900a80b2cd3b9ebe32574b3e9c1bda54ef410a43cbad21339c44",
    "40c2aa8f75d94b97b601b72b1b7c4e3867ad521cb77923c8bbf0ffc29ae9a931",
    list_forms="cd92d3e5e9c44ded82b3e43e64168759252b535946971fe292290a401a0ec882",
)
CALLS_NATIVE = "d6e99caf0fc1594b1d067de42bd897f70d29655af481e583be64b72f66181733"
REFERENCES = set(ids("""
        16217 16328 16343 18991-18997 19659 20955-20958 20961-20963 20969-20970 21525-21537
        21544-21549 21962-21963 25187 34904 35281-35283 36164"""))
OPEN_DIGEST = "1e13a548a9a1d406ae6d1453fb1fe0f90dd0fb585ff204c592fe10aabb9cccaf"
SHARED_TYPE_BINDINGS = "c6e73a143b2aa855f818e4fd0c557c7f069e95fb89c824355bbc0a321c090494"


def changed():
    sql = corpus()
    return {sql[i]: answer for i, answer in CTES.items()}


def registry_cases():
    return {i: ("invalid", RELATION if i in REFERENCES else UNBOUND)
            for i in CALLS.reviewed if i not in CALLS.held}


def changed_registry():
    sql = corpus()
    return {sql[i]: answer for i, answer in registry_cases().items()}


def check_signature(db, row):
    name = row["routinePath"][-1]
    require(row["missingRelation"] and row["argumentOids"] == [2205] and
            any(name in s and str(row["procedureOid"]) in s for s in row["externalConditions"]), row)
    alternatives = db.execute("""
        SELECT oid::int, proargtypes::text, provariadic::int
          FROM pg_catalog.pg_proc WHERE pronamespace = 11 AND proname = %s
           AND ((provariadic = 0 AND 1 BETWEEN pronargs-pronargdefaults AND pronargs)
                 OR (provariadic <> 0 AND 1 >= pronargs-pronargdefaults-1))
    """, (name,)).fetchall()
    require(alternatives == [(row["procedureOid"], "2205", 0)], (name, alternatives, row))


def inspect(db, i, row, expected):
    require((row["status"], code(row)) == expected and row["profile"] == PROFILE, (i, row))
    if expected[0] == "valid":
        require(row["analysisOrder"] == ["y", "x"] and row["externalConditions"] and
                row["catalogUnchanged"] and row["typePrecision"] == "exact" and
                row["evidence"] == "declarative-derivation" and row["outputCollations"] == [None] and
                row["outputColumns"] == [dict(name="id", type="int32", nullable=True)], row)
        return
    require(row["evidence"] == "none" and not any(k.startswith("output") for k in row), row)
    if code(row) == CYCLE:
        require(row["refutation"] == "recursive-order" and row["bindings"] == ["x", "y"], row)
    elif code(row) == COUNT:
        require(row["refutation"] == "recursive-count" and row["binding"] == "x", row)
    else:
        require(row["refutation"] == "required-call" and row["externalConditions"], row)
        if code(row) == RELATION:
            check_signature(db, row)
        else:
            require(row["missingRoutine"], row)


def replay(args, path, db, texts, group):
    compact = group is COMPACT
    expected = CTES if compact else registry_cases()
    ids = group.reviewed
    queries = [texts[i] for i in ids]
    forms, rows = paired(args.binary, path, group.schema, queries)
    triples = list(zip(ids, queries, forms, strict=True))
    historical = (args.baseline or args.before_select_requirements or args.before_obligations or
                  args.before_call_actions or args.before_call_resolution or args.before_call_bindings)
    require(digest(triples) == group.forms_pin(historical) and sorted([*expected, *group.held]) == ids,
            "required SELECT calls changed")
    held = [(i, row) for i, row in zip(ids, rows, strict=True) if i in group.held]
    if compact and not (args.baseline or args.before_select_requirements):
        if not historical:
            from check_scalar_operands_cli import restore
            from check_expression_resolution_cli import restore_expressions
            held = restore_expressions(held, 8)
            held = restore(held, 2, "63a0503ae9c4ef057052d9c9285788c10038f6b2b6777e3b1fcdd15aa05e8930")
        require(digest(held) == "b98ef70c66eece130767f2af431940b4d8c90206b46af9d5027dd09523a11f53",
                "recursive collation or mutation controls changed")
        held = [(i, r) for i, r in held if i not in {25092, 25093, 25125}]
        require(len(held) == 10 and digest(held) ==
                "07b1908dfc0f44df7d50536248e7a7340071fef16e87c58d7215d851383780f5",
                "unrelated recursive reports changed")
    else:
        require(digest(held) == group.preserved, "unrelated reports changed")
    cases, answers, states = [], [], []
    for triple, row in zip(triples, rows, strict=True):
        i, sql, form = triple
        if i not in expected:
            continue
        if not args.baseline:
            inspect(db, i, row, expected[i])
        state = observe(db, sql)
        require(state == observe(db, form) and (state == "00000") == (expected[i][0] == "valid"),
                (i, state, sql, form))
        if state == "00000":
            descriptor = db.pgconn.describe_prepared(b"")
            require(descriptor.nfields == 1 and descriptor.fname(0) == b"id" and
                    descriptor.ftype(0) == 23 and descriptor.fmod(0) == -1, (i, row))
        states.append((i, state))
        cases.append(triple)
        answers.append(row)
    require(digest(states) == (COMPACT_NATIVE if compact else CALLS_NATIVE), "native SQLSTATE drift")
    if args.baseline:
        require(digest(rows) == group.prior, "prior SELECT deferrals changed")
        previous(args.binary, path, cases, answers, group.checked)
    else:
        require(digest([(case[0], row) for case, row in zip(cases, answers, strict=True)]) == group.current,
                "SELECT certificate details changed")
        direct(args.binary, path, cases, answers)
    if not compact:
        # This profile needs a supplied inventory, even for names absent
        # from the PostgreSQL bootstrap catalog.
        _, fallback = paired(args.binary, path, EMPTY, [query for _, query, _ in cases])
        if not (args.baseline or args.before_select_requirements or args.before_obligations):
            # Verify every compact report, including conditional calls
            # outside the registry, before reconstructing the older pins.
            import check_call_actions_cli as actions
            import check_cast_actions_cli as conversions
            import check_extension_projection_cli as extensions
            import check_function_projection_cli as functions
            import check_range_projection_cli as ranges
            indexed = list(zip(expected, fallback, strict=True))
            if not args.before_call_actions:
                if not args.before_call_resolution:
                    import check_call_resolution_cli as resolution
                    import check_range_actions_cli as range_actions
                    if not args.before_call_bindings:
                        from check_call_bindings_cli import restore
                        import check_type_bindings_cli as types
                        from check_window_sources_cli import restore_windows
                        from check_table_source_lookup_cli import restore_sources
                        from check_expression_resolution_cli import restore_expressions
                        indexed = restore_expressions(indexed, 41)
                        indexed = restore_windows(restore_sources(indexed, 0, 2), 7)
                        indexed = restore(indexed, registry=True)
                        # One hstore array argument and four multirange casts
                        # in this registry gained compact type evidence too.
                        shared = [(i, r) for i, r in indexed if i in types.RESOLVED]
                        require(len(shared) == 5 and digest(shared) == SHARED_TYPE_BINDINGS,
                                "shared compact type binding reports changed")
                        indexed = [(i, types.previous(i, r) if i in types.RESOLVED else r)
                                   for i, r in indexed]
                    require(digest(indexed) == "6b68823f4bbc8aa78f18076b1f83a7f6709c646081ca2b74a4050d2b34866c30",
                            "expanded scalar and table-call snapshots changed")
                    covered = [(i, *resolution.inspect(row, resolution.INVALID.get(i)))
                               for i, row in indexed if i in resolution.RESOLVED]
                    require(len(covered) == 72 and
                            digest(covered) == "09eba54b8a93786c7b84d147767a015da253598adfd82e6496752956dd1f22b2",
                            "expanded compact call resolutions changed")
                    indexed = [(i, range_actions.previous(i, resolution.previous(i, r))) for i, r in indexed]
                require(digest(indexed) == "2faf3ffadf5b45bbbbcf80f7bcd4244e6d754e0b557103b77e183e89df3bf449",
                        "conditional call or cast outputs changed")
                indexed = [(i, conversions.previous(i, r) if i in conversions.RESOLVED else actions.previous(i, r))
                           for i, r in indexed]
            require(digest(indexed) == "66cfeec43cd0160df59fefddae2e5137d96b6c427a28ea6ddfb8d5cd43ec35f5",
                    "prior compact outputs changed")
            fallback = [ranges.previous(i, r) if i in ranges.RESOLVED else
                        functions.previous(r) if i in functions.RESOLVED else
                        extensions.previous(i) if i in extensions.RESOLVED else r for i, r in indexed]
        require(all(row["status"] == "unsupported" for row in fallback) and
                digest(list(zip(expected, fallback, strict=True))) ==
                (OPEN_DIGEST if args.baseline or args.before_select_requirements or args.before_obligations else
                 "d3b27d4cf3344263be2335efc0fa847150743eb1cfe7b5e077200f4b9b6fedcc"),
                "a table list closed the routine namespace")
    print("PostgreSQL 16.15", "compact" if compact else "routineRegistry",
          "decisions", len(cases), "held", len(held), "native", dict(Counter(s for _, s in states)))


def controls(args, path, db):
    def test(data, queries, decisions, states):
        forms, rows = paired(args.binary, path, data, queries)
        for query, canonical, row, target, state in zip(queries, forms, rows, decisions, states, strict=True):
            if target is None or args.baseline:
                require(row["profile"] != PROFILE, (query, row))
                if target is not None:
                    require(row["status"] == "unsupported", (query, row))
            else:
                expected = ("valid", None) if target == "valid" else ("invalid", target)
                require((row["status"], code(row)) == expected and row["profile"] == PROFILE, (query, row))
            for text in (query, canonical):
                with db.transaction(force_rollback=True):
                    require(observe(db, text) == state, (query, state))

    recursive = [
        "WITH RECURSIVE later(v) AS (TABLE base), base(v) AS (VALUES(7)) TABLE later",
        "WITH RECURSIVE a(v) AS (TABLE b), b(v) AS (TABLE a) TABLE b",
        "WITH RECURSIVE a(v) AS (SELECT 1 UNION ALL SELECT count(*) FROM a) TABLE a",
        "WITH RECURSIVE a(v) AS (SELECT 1 UNION ALL SELECT sum(v) FROM a) TABLE a",
        "WITH RECURSIVE a(v) AS (TABLE b), b(v) AS (SELECT 42) TABLE a",
        "WITH RECURSIVE a(v) AS (TABLE b), b(v) AS (VALUES(a())) TABLE a",
    ]
    test(EMPTY, recursive, ["valid", CYCLE, COUNT, None, None, None],
         ["00000", "0A000", "42P19", "42P19", "00000", "42883"])
    with db.transaction(force_rollback=True):
        db.execute("CREATE FUNCTION public.count() RETURNS int LANGUAGE sql AS 'SELECT 1'")
        db.execute("CREATE FUNCTION public.sum(integer) RETURNS int LANGUAGE sql AS 'SELECT $1'")
        db.execute("SET LOCAL search_path = public, pg_catalog")
        test(EMPTY, recursive[2:4], [COUNT, None], ["42809", "00000"])

    nested = [
        "SELECT lower(app_demo('x'))", "SELECT coalesce(app_demo('x'),'z')",
        "SELECT CASE WHEN false THEN app_demo('x') ELSE 'z' END",
        "SELECT ARRAY[app_demo('x')]", "SELECT app_demo('x') IN ('z')",
    ]
    references = ["SELECT nextval('missing')", "SELECT pg_partition_root('missing')",
                  "SELECT pg_relation_size('missing') > 0"]
    test(REGISTRY, nested + references, [UNBOUND] * 5 + [RELATION] * 3, ["42883"] * 5 + ["42P01"] * 3)
    test(EMPTY, nested + references, [None] * 8, ["42883"] * 5 + ["42P01"] * 3)
    test(REGISTRY, ["SELECT nextval('1234')", "SELECT nextval('pg_class')", "SELECT nextval('Missing')",
                    "SELECT app_demo(ROW(1,2))", "SELECT * FROM app_demo(int4range(1,2))"],
         [None] * 4 + [UNBOUND], ["00000", "00000", "42P01", "42883", "42883"])
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE missing(i int)")
        supplied = dict(REGISTRY, tables=[dict(name="missing", columns=[dict(name="i", type="int")])])
        test(supplied, references, [None] * 3, ["00000"] * 3)
    with db.transaction(force_rollback=True):
        app = "CREATE FUNCTION public.app_demo(value text) RETURNS text LANGUAGE sql AS 'SELECT $1'"
        overload = "CREATE FUNCTION public.nextval(text) RETURNS bigint LANGUAGE sql AS 'SELECT 1::bigint'"
        db.execute(app)
        db.execute(overload)
        registered = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[app, overload]))
        test(registered, nested + references[:1], [None] * 6, ["00000"] * 6)
        # A composite's field can use function notation without a routine.
        db.execute("CREATE TYPE public.payload AS (field int)")
        test(registered, ["SELECT field(ROW(1)::payload)"], [None], ["00000"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-call-bindings", action="store_true")
    versions.add_argument("--before-select-requirements", action="store_true")
    versions.add_argument("--before-obligations", action="store_true")
    versions.add_argument("--before-call-actions", action="store_true")
    versions.add_argument("--before-call-resolution", action="store_true")
    args = parser.parse_args()
    texts = corpus()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        controls(args, path, db)
        replay(args, path, db, texts, COMPACT)
        replay(args, path, db, texts, CALLS)


if __name__ == "__main__":
    main()
