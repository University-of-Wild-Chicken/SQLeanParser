#!/usr/bin/env python3
"""Replay recursive restrictions and simultaneous SELECT catalog checks.

The server receives only Parse for reviewed SELECT statements. These
queries include volatile routines, writes in WITH, and sequence inputs.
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
from check_stock_call_inputs_cli import REGISTRY, ids

PROFILE = "sqlean-pg16-select-requirements-v0.1"
TYPE_PATH = ["pg_catalog", "public"]
COMBINED = dict(REGISTRY, typeCatalog=dict(searchPath=TYPE_PATH, closedNamespaces=TYPE_PATH,
                                           enums=[], relations=[]))
COLLATION = "select.recursive_collation"
WRITE = "select.recursive_write"
CAST = "select.required_type"
CALL = "select.required_call"
SPECIAL = "select.required_function"
RELATION = "select.required_relation"
PROCEDURE = "select.required_procedure"

# Inclusive indices in the pinned sorted upstream SQL corpus.
CTES = {25092: COLLATION, 25093: COLLATION, 25125: WRITE}
COMPACT = ids("""
    15352-15353 16217 16328 16343 18147 18991-18997 19174 19232 19659 20955-20958 20961-20970 21369
    21525-21537 21544-21549 21554 21622 21962-21963 21999 22014 25073-25074 25079-25081 25092-25093
    25097 25102-25104 25108 25110 25116 25118 25120 25125 25132 25137 25150 25170-25171 25175 25182
    25185 25187 34641 34904 35281-35283 36138 36164 36588-36589 36602-36603 36950 37740 37796-37799
    37801""")
COMPACT_FORMS = "bca20a8200e7232dd86ecd0481dedfddb95d6035341ed03491e523cb161495b7"
COMPACT_PRIOR_FORMS = "fb43dcf2d3b2a372ed484f7c1bbd5f6319c8d1582e5990d027accd4034dc093a"
COMPACT_PRIOR = "063433e0da427e0252726842216c98490ab9c0a3ffe3b717316d1d31ac369282"
COMPACT_CHECKED = "2bd3c6367ca00d4cf800619fa2509ed34afcf208357c41aa3fa0debabe94a785"
# initdb imports the installed host locales. A missing collation fails at
# lookup (42704), while distinct existing identities conflict (42P21).
COMPACT_NATIVE = {
    (True, True): "5c22f8c192a773124d56b07ed6232c0424ed7bfd1f0edf759b28d4c776751b3a",
    (True, False): "c36369ee07a88bc07002e88ca4d61489f0be08f6bc741db913ba2533983ba6de",
    (False, True): "8c69e3180bf44934f68967c72b4b56a40a299cfd6e3b92533cd97c34f308bd01",
    (False, False): "4b61dea7ba0c4192cbac3abd6dd19291093cfcf25df25434177877d2c1bd1fdc",
}
COMPACT_HELD = "089e2c8f2afa8f7832b0c9da34c4ccec8840039a2309006c4631d12ff703c0dd"
COMPACT_CURRENT = "24e3fd4123c544bf4258d64aa5a4835a38f9a8f3da2e27704a98a4b3d0a47ba3"
COMPACT_BINDINGS = "f88bc1380e206b68ae50e25fccd279a835c79d298423fa693746fa162735d039"
SINGLE_BINDINGS = "e94c247337c9caa4c6cd7ced2d8e9e8eb67a05da07ffcf079d433267f9f2fff0"
COMPACT_CALL_ACTIONS = "d0dd246c04fab0aa70f86ed447a4fdc9ef12004b4c016af11e785fcbd4d3dc5e"
COMPACT_ROUTINE_CASTS = "820e2689e861d630abac2476e8dc1aaaca95113f0d10059f0ce9283c164955b5"

JOINT = ids("""
    15330-15331 15336-15338 15352-15354 15364 15370 15380 15390 15392 15404 15406-15407 15411-15426
    15428 15434 15437 15439-15441 15454-15553 15556-15559 15581-15627 15631-15652 15656-15670
    15672-15675 15679-15691 15693-15766 15769-15775 15777-15786 15789-15804 15806-15808 15810-15811
    15813-15828 15844-15865 15869-15870 15872 15882-15893 15897-15900 15905-15908 15917-15943
    15945-15952 15955-15969 15972-15973 15987 15992 16002-16009 16011-16038 16044 16051-16052
    16055-16077 16079-16159 16162-16171 16185-16189 16192-16195 16203-16212 16217 16227-16230
    16232-16233 16241-16249 16294 16307 16312 16324 16328-16345 16350-16362 16365 16374-16375 16379
    16388 16390-16399 16402 16404-16406 16409-16415 16446-16452 16454-16459 16466-16482 16486 16488
    16500-16502 16517-16518 16525-16527 16600-16623 16663 16675 16678-16681 16684-16686 16689-16696
    16703-16706 16745-16748 16760-16761 16763 16878-16879 16887-17044 17088-17102 17106-17131 17141
    17155 17166 17195 17223-17254 17294-17298 17341-17343 17345 17460-17462 17464-17465 17467
    17469-17470 17472 17474 17476 17478 17515-17523 17526-17529 17539 17564 17598-17606 17635
    17722-17725 17744 17776-17779 17784 17797-17817 17821 17841 17845-17846 17857-17859 17863 17885
    17888 17980-17981 18002 18054-18060 18068-18069 18084 18109 18115-18117 18144 18147 18179-18180
    18353 18417-18418 18488 18493-18500 18763 18776-18779 18808 18814-18815 18851-18858 18884-18886
    18892-18893 18941 18947 18980 18991-18997 19018-19021 19023-19029 19031-19036 19038-19041 19044
    19046-19049 19070-19071 19073 19079-19082 19088-19092 19095-19099 19101-19102 19106-19111
    19118-19166 19174 19185-19186 19210 19228-19229 19232 19283-19285 19465 19470-19472 19498-19638
    19659 19662-19665 19674 19692-19718 19801-19862 19864 19866 19872-19874 19890-19893 19898-19910
    19912-19942 19950-19960 19967-19969 19972-19992 20069 20086-20093 20155 20161 20164-20172
    20176-20184 20187-20197 20203-20205 20210 20212 20214 20216 20303 20307-20309 20339-20367 20396
    20398-20414 20423 20479 20497-20514 20567 20570-20572 20577-20578 20654-20686 20708-20714
    20805-20824 20851-20856 20858-20860 20863-20868 20882-20883 20886 20894-20903 20929-20931
    20934-20939 20955-20958 20961-20974 20979 21000 21008-21015 21227-21236 21238-21239 21277
    21279-21281 21284 21301-21302 21304-21309 21313 21345-21365 21369 21374-21391 21509-21510 21517
    21525-21537 21544-21549 21554 21622 21627-21628 21636 21648-21651 21653 21655-21658 21713-21716
    21725-21729 21775-21785 21828-21836 21849-21856 21858 21878-21882 21898-21905 21913-21917 21943
    21948-21963 21966-21976 21983 21987 21989-21992 21994-22005 22014 22021 22027-22029 22031-22036
    22039 22043 22075-22100 22118 22126-22132 22145-22152 22156-22166 22173-22174 22180 22189-22190
    22212-22213 22215 22222-22231 22237-22241 22271-22272 22291-22296 22303-22308 22315-22318
    22320-22327 22329-22333 22338-22343 22459 22614-22620 22622-22631 22694-22740 22756-22758
    22765-22786 22792 22931 22933 22965-22967 23005-23007 23025-23027 23152-23156 23158-23159
    23164-23172 23176 23184-23187 23191-23194 23204 23213 23241 23244-23322 23347 23365 23368-23384
    23405-23407 23410-23426 23433-23435 23438 23451 23492-23495 23497 23500-23502 23532 23596-23605
    23633-23634 23638 23649-23650 23652 23695-23701 23704 23710-23711 23713-23714 23718 23724 23726
    23728 23741 23761-23766 25073 25079-25080 25092-25093 25110 25116 25118 25125 25137 25150
    25170-25171 25182 25185 25187 32566 32580-32584 32586-32603 32612-32643 32658-32662 32667
    32670-32678 32693-32716 32719-32751 32757 32780-32785 32831-32839 32842-32853 32855-32863
    32865-32882 32888 32890 32895-32898 32907 32909-32912 32918 32947-32948 32963-32964 33048-33052
    33099 33102 33111-33133 33139-33143 33145-33147 33171-33172 33193-33194 33224-33234 33278
    33280-33287 33329-33331 33346-33347 33371-33375 33377 33389-33392 33398-33403 33430 33435
    33439-33442 33444-33446 33456 33502-34240 34245-34246 34266-34267 34291 34293-34299 34350
    34387-34391 34398 34401 34418 34448-34450 34454 34470-34488 34491-34502 34515-34520 34525 34555
    34558-34561 34595 34603-34607 34617-34620 34638 34641 34660-34664 34674-34680 34694-34695
    34719-34722 34734-34739 34742 34768 34890-34895 34897 34904 34917-34920 34922-34936 34967-35007
    35010 35026-35035 35037-35040 35042-35043 35045-35053 35068-35097 35105-35114 35172-35181
    35200-35210 35273 35275-35276 35278-35283 35316-35325 35332-35385 35387-35393 35438-35444 35603
    36014-36016 36065 36085-36086 36126 36130-36154 36159-36166 36171 36177-36180 36240 36243-36247
    36263-36265 36284-36288 36290-36301 36303-36304 36375-36380 36382-36384 36386-36387 36391-36392
    36394-36399 36402-36403 36414-36415 36419 36426-36469 36471-36477 36479-36498 36500-36503
    36529-36530 36532-36538 36570-36571 36581-36584 36587-36594 36596-36604 36606-36621 36623-36624
    36630-36680 36683 36692 36712-36715 36717-36724 36726-36730 36732-36741 36770-36771 36798 36839
    36869-36870 36924 36926-36927 36929-36933 36937-36948 36950 36961 36983 36995 37003-37056
    37059-37060 37093-37096 37098 37131-37135 37137 37140 37212 37222 37235-37274 37281-37283 37740
    37796-37799""")
UNCHANGED = ids("""
    15352-15354 15390 15392 15428 15434 15506 15522 15943 15951 15973 16011-16018 16020 16159 16166
    16169-16171 16192-16195 16203-16212 16388 16398-16399 16402 16404-16406 16409 16458-16459
    16466-16476 16479 16486 16488 16760-16761 16763 17166 17539 17841 18084 18144 18179-18180
    18417-18418 18763 18808 18941 19070-19071 19073 19079-19082 19174 19185 19210 19232 19283-19285
    19662-19665 19674 19969 19992 20863 20865-20868 20900-20903 20929 20964-20968 21008-21015
    21238-21239 21301-21302 21313 21369 21509 21517 21554 21622 21636 21651 21653 21948-21950
    21966-21976 21983 21987 21989-21992 21994-22005 22014 22118 22212-22213 22291-22296 22459
    22619-22620 22622-22631 22766-22768 22931 22933 23152-23156 23158-23159 23164-23172 23241
    23244-23322 23365 23407 23426 23596-23605 23633-23634 23638 23649-23650 23652 23695-23701 23704
    23710-23711 23713-23714 23718 23724 23726 23728 23741 23761-23763 25079-25080 25092-25093 25110
    25116 25118 25125 25137 25150 25170-25171 25182 32566 32580-32581 32624 32918 32947-32948 33048
    33331 33439 34291 34401 34488 34641 34737 34742 35114 35173-35175 35178 35276 35316-35325
    35332-35337 35385 36263-36265 36386-36387 36391-36392 36471-36472 36498 36587-36594 36596-36604
    36692 36870 36950 36961 37003-37056 37265-37266 37740""")
CASTS = ids("""
    15364 15370 15380 15404 15406-15407 15411-15426 15437 15439-15441 15454-15505 15507-15521
    15523-15553 15556-15559 15581-15627 15631-15652 15656-15670 15672-15675 15679-15691 15693-15766
    15769-15775 15777-15786 15789-15804 15806-15808 15810-15811 15813-15828 15844-15865 15869-15870
    15872 15882-15893 15897-15900 15905-15908 15917-15942 15945-15950 15952 15955-15969 15972 15987
    15992 16002-16009 16019 16021-16038 16044 16051-16052 16055-16077 16079-16158 16162-16165
    16167-16168 16185-16189 16227-16230 16232-16233 16241-16249 16294 16307 16312 16324 16329-16342
    16350-16362 16365 16374-16375 16379 16390-16397 16410-16415 16446-16452 16454-16457 16477-16478
    16480-16482 16500-16502 16526-16527 17341 17888 18002 18054-18060 18068-18069 18116-18117 18488
    18776-18779 18947 19036 19038-19041 19046-19049 19088-19092 19095-19099 19102 19118-19166
    19541-19545 19550-19589 19594-19602 19617-19618 19625-19638 19866 19890-19893 19942 19950-19960
    20307-20309 20339-20366 20423 20497-20514 20567 20570-20572 20577-20578 20851-20854 20856
    20858-20860 20972-20974 21650 21775-21784 21828-21836 21849-21856 21858 21878-21882 21898-21905
    21913-21917 22021 22027-22029 22031-22036 22126-22132 22238-22241 22303-22308 22329-22330
    22338-22343 22615-22618 22694-22695 22699 22701-22702 22965-22967 23005-23007 23025-23027
    23184-23187 23191-23194 23204 23425 23433-23435 23438 23451 25185 32582-32584 32586-32603
    32612-32623 32625-32643 32658-32662 32667 32670-32678 32693-32716 32719-32751 32757 32780-32785
    32831-32839 32842-32853 32855-32863 32865-32882 32888 32890 32895-32898 32907 33224-33234 33442
    33446 34293-34296 34299 34350 34387-34391 34398 34487 34517 34520 34525 34555 34619-34620
    34674-34675 34922-34936 35010 35032-35035 35038 35201 35203 35354-35367 35383-35384 35387 35392
    36171 36177-36180 36290-36301 36303-36304 36402-36403 36414-36415 36500-36503 36630-36680 36683
    36732-36735 36941-36944 37222 37796-37799""")
SPECIALS = ids("""
    18814-18815 20155 20212 20214 20216 21281 21713 34448-34450 34471-34481 34483-34484 34890 34892
    35179 35181 35207 35210 36136-36144 36152-36154 36926 37133""")
RELATIONS = ids("""
    16217 16328 16343 17515-17523 17526-17529 18991-18997 19470 19659 20955-20958 20961-20963
    20969-20970 21525-21537 21544-21549 21951-21963 25187 34904 35281-35283 36164""")
PROCEDURES = ids("""
    16344-16345 21374-21391 36240""")
JOINT_FORMS = "f9ff48352d3cde05632bb5d63af522d52a5f5e71a5bbd0be5fd961226a77e4cc"
JOINT_PRIOR_FORMS = "e1ffe84aeffac8242a0fc0ffb04977b0eb8decb04a80f1fb9184153e4f8a5c3d"
JOINT_PRIOR = "c78b5db100081685736a83eb6abcbda22868b9f4592485ce07e48f899130d239"
JOINT_CHECKED = "cb34c59b2cd062abb4596157f6395aa291f6621802d8ece6f716cd1a960af036"
JOINT_NATIVE = "2ab528016c5453a31a0c30d30a9ac1208c6477a683ad51fe507197771c27804e"
JOINT_HELD = "dd6a30555d6ae7f76e40fae020017316129542a4745a5deb6cb2a2df0c118414"
JOINT_CURRENT = "b770868df26102ed6331de21c94a1bd04d0414e3b9e2dfbb0429a54b6b4e4d48"


def joint_cases():
    rest = set(UNCHANGED)
    special = {}
    for cohort, reason in ((CASTS, CAST), (SPECIALS, SPECIAL), (RELATIONS, RELATION),
                           (PROCEDURES, PROCEDURE)):
        require(not (set(cohort) & (rest | special.keys())), ("overlapping requirement", reason))
        special.update(dict.fromkeys(cohort, reason))
    require((set(special) | rest) <= set(JOINT), "indices outside the reviewed corpus")
    answers = {i: special.get(i, CALL) for i in JOINT if i not in rest}
    require(Counter(answers.values()) == {CALL: 2361, CAST: 1394, RELATION: 72, SPECIAL: 44,
                                          PROCEDURE: 21}, "joint requirement membership changed")
    return answers


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", why) for i, why in CTES.items()}


def changed_combined():
    texts = corpus()
    return {texts[i]: ("invalid", why) for i, why in joint_cases().items()}


def inspect(db, row, reason):
    require(row["status"] == "invalid" and row["profile"] == PROFILE and code(row) == reason and
            row["evidence"] == "none" and not any(k.startswith("output") for k in row), row)
    if reason == WRITE:
        require(row["refutation"] == "recursive-mutation" and row["binding"] == "x", row)
    elif reason == COLLATION:
        require(row["refutation"] == "recursive-collation" and len(set(row["collations"])) == 2, row)
    else:
        require(row["refutation"] == "joint-lookup" and row["externalConditions"] and
                row["typePath"] == TYPE_PATH and row["routinePath"] == ["public"], row)
        if reason == RELATION:
            name = row["procedureName"]
            require(row["missingRelation"] and row["argumentOids"] == [2205], row)
            alternatives = db.execute("""
                SELECT oid::int, proargtypes::text, provariadic::int
                  FROM pg_catalog.pg_proc WHERE pronamespace = 11 AND proname = %s
                   AND ((provariadic = 0 AND 1 BETWEEN pronargs-pronargdefaults AND pronargs)
                         OR (provariadic <> 0 AND 1 >= pronargs-pronargdefaults-1))
            """, (name,)).fetchall()
            require(alternatives == [(row["procedureOid"], "2205", 0)], (row, alternatives))
        elif reason == CAST:
            require(row["missingType"] and len(row["missingType"]) <= 2, row)
        else:
            name = row["missingRoutine"]
            require(name and not db.execute(
                "SELECT 1 FROM pg_catalog.pg_proc WHERE proname = %s", (name,)).fetchall(), row)


def collation_pair(db, first, second):
    a, b = db.execute("SELECT to_regcollation(%s)::oid, to_regcollation(%s)::oid",
                      (f'"{first}"', f'"{second}"')).fetchone()
    if a is None or b is None:
        return False
    require(a != b, (first, second, a, b))
    return True


def before_bindings(indexed, count, pin):
    """Check the successor reports before restoring prior compact obligations."""
    import check_call_bindings_cli as calls
    import check_type_bindings_cli as types
    members = set(calls.RESOLVED) | set(types.RESOLVED)
    current = [(i, r) for i, r in indexed if i in members]
    require(len(current) == count and digest(current) == pin, "compact type or call bindings changed")
    return [(i, types.previous(i, r) if i in types.RESOLVED else calls.previous(r) if i in calls.RESOLVED else r)
            for i, r in indexed]


def restore_compact_controls(held, expression_count=14):
    """Review the same compact reports in both the inputs and requirements gates."""
    import check_call_actions_cli as calls
    from check_scalar_operands_cli import restore
    from check_window_sources_cli import restore_windows
    from check_table_source_lookup_cli import restore_sources
    from check_expression_resolution_cli import restore_expressions
    held = restore_expressions(held, expression_count)
    held = restore_windows(restore_sources(held, 2, 15), 1)
    held = restore(held, 2, "63a0503ae9c4ef057052d9c9285788c10038f6b2b6777e3b1fcdd15aa05e8930")
    held = before_bindings(held, 7, COMPACT_BINDINGS)
    # The compact calls now fail on a missing relation. Check these
    # full reports before comparing the original application plans.
    affected = [(i, r) for i, r in held if i in calls.RESOLVED]
    require(len(affected) == 43 and all(i in calls.INVALID for i, _ in affected)
            and digest(affected) == COMPACT_CALL_ACTIONS, "compact call actions changed")
    return [(i, calls.previous(i, r)) for i, r in held]


def replay(args, path, db, texts, joint):
    if joint:
        snapshots, selected, expected = COMBINED, JOINT, joint_cases()
        sql_pin, old_pin, held_pin = JOINT_FORMS, JOINT_PRIOR, JOINT_HELD
        checked_pin, native_pin, current_pin = JOINT_CHECKED, JOINT_NATIVE, JOINT_CURRENT
    else:
        snapshots, selected, expected = EMPTY, COMPACT, CTES
        sql_pin, old_pin, held_pin = COMPACT_FORMS, COMPACT_PRIOR, COMPACT_HELD
        locale = collation_pair(db, "en-x-icu", "de-x-icu"), collation_pair(db, "en_US", "de_DE")
        checked_pin, native_pin, current_pin = COMPACT_CHECKED, COMPACT_NATIVE[locale], COMPACT_CURRENT
    if args.baseline or args.before_obligations or args.before_actions:
        sql_pin = JOINT_PRIOR_FORMS if joint else COMPACT_PRIOR_FORMS
    queries = [texts[i] for i in selected]
    forms, rows = paired(args.binary, path, snapshots, queries)
    triples = list(zip(selected, queries, forms, strict=True))
    require(digest(triples) == sql_pin, "SELECT inputs or canonical spelling changed")
    held = [(i, r) for i, r in zip(selected, rows, strict=True) if i not in expected]
    if not (args.baseline or args.before_obligations):
        # The obligations gate covers new conditional reports and the seven
        # joint witnesses in these controls. Preserve the full older pins too.
        held_pin = ("de2cf532ea2be31de0ec6f0c8ad7fa8c126154ef4e2066d5cbb8a12470886fc3"
                    if joint else
                    "4257782e3bcdcad713bd0bffc576423748972f275dc1569ad7a599bf4ba2a596")
        if not joint and not args.before_actions:
            held = restore_compact_controls(held)
    require(digest(held) == held_pin, "SELECT control reports changed")
    cases, answers, states = [], [], []
    for item, row in zip(triples, rows, strict=True):
        i, sql, form = item
        if i not in expected:
            continue
        if not args.baseline:
            inspect(db, row, expected[i])
        state = observe(db, sql)
        require(state != "00000" and state == observe(db, form), (i, state, sql))
        cases.append(item)
        answers.append(row)
        states.append((i, state))
    require(digest(states) == native_pin, "PostgreSQL Parse SQLSTATE drift")
    if args.baseline:
        require(digest(rows) == old_pin, "previous SELECT deferrals changed")
        previous(args.binary, path, cases, answers, checked_pin)
    else:
        require(digest([(c[0], r) for c, r in zip(cases, answers, strict=True)]) == current_pin,
                "SELECT requirement certificate drift")
        direct(args.binary, path, cases, answers)
    print("PostgreSQL 16.15", "joint" if joint else "compact", "invalid", len(answers),
          "controls", len(held), "native", dict(Counter(s for _, s in states)))


def controls(args, path, db):
    def test(env, samples):
        forms, rows = paired(args.binary, path, env, [q for q, _, _ in samples])
        for (sql, reason, state), form, row in zip(samples, forms, rows, strict=True):
            if args.baseline or reason is None:
                require(row["profile"] != PROFILE, (sql, row))
                if reason is not None:
                    require(row["status"] == "unsupported", (sql, row))
            else:
                require(row["profile"] == PROFILE and code(row) == reason and row["status"] == "invalid",
                        (sql, row))
            for text in (sql, form):
                with db.transaction(force_rollback=True):
                    require(observe(db, text) == state, (sql, state))

    mutation = "WITH RECURSIVE u AS (WITH v AS (TABLE u) DELETE FROM log RETURNING id) TABLE u"
    different = """WITH RECURSIVE f(x) AS
      (SELECT v FROM (VALUES('a' COLLATE seed_a),('b')) s(v)
       UNION ALL SELECT x COLLATE seed_b FROM f) TABLE f"""
    test(EMPTY, [(mutation, WRITE, "42P19"),
                 (mutation.replace("TABLE u)", "TABLE public.u)"), None, "42P01")])
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE log(id int)")
        test(EMPTY, [(mutation, WRITE, "42P19")])
    with db.transaction(force_rollback=True):
        # These collations have the same provider and different OIDs.
        db.execute('CREATE COLLATION public.seed_a FROM pg_catalog."C"')
        db.execute('CREATE COLLATION public.seed_b FROM pg_catalog."C"')
        test(EMPTY, [(different, COLLATION, "42P21"),
                     (different.replace("seed_b", "seed_a"), None, "00000"),
                     (different.replace("seed_b", "public.seed_a"), None, "00000")])

    special = ["demo(DISTINCT 1)", "demo(1 ORDER BY 1)", "demo(VARIADIC ARRAY[1])",
               "demo(1) WITHIN GROUP (ORDER BY 2)", "demo(1) FILTER (WHERE true)",
               "demo(x) FROM (VALUES (1),(2)) t(x)", "demo(ARRAY(SELECT 1))"]
    required = [("SELECT " + expr, SPECIAL, "42883") for expr in special]
    required.extend([("SELECT 'demo'::regproc", PROCEDURE, "42883"),
                     ("SELECT 'DeMo()'::regprocedure::oid", PROCEDURE, "42883"),
                     ("SELECT lower(demo('x'))", CALL, "42883"),
                     ("SELECT nextval('missing')", RELATION, "42P01"),
                     ("SELECT 'x'::demo", CAST, "42704")])
    test(COMBINED, required)
    test(COMBINED, [("SELECT f1(ALL ROW(1,2))", None, "00000"),
                    ("SELECT 'lower(text)'::regprocedure", None, "00000"),
                    ("SELECT demo(ROW(1,2))", None, "42883")])
    open_queries = [(sql, None, state) for sql, _, state in required]
    test(EMPTY, open_queries)
    test(dict(COMBINED, routineRegistry=dict(searchPath=["alt","public"], definitions=[])), open_queries)
    test(dict(COMBINED, typeCatalog=dict(COMBINED["typeCatalog"], closedNamespaces=["pg_catalog"])),
         open_queries)
    with db.transaction(force_rollback=True):
        definition = "CREATE FUNCTION public.demo() RETURNS int LANGUAGE sql AS 'SELECT 1'"
        db.execute(definition)
        declared = dict(COMBINED, routineRegistry=dict(searchPath=["public"], definitions=[definition]))
        test(declared, [("SELECT 'demo'::regproc", None, "00000"),
                        ("SELECT 'DeMo()'::regprocedure::oid", None, "00000"),
                        ("SELECT demo(DISTINCT 1)", None, "42883")])
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE public.demo AS ENUM ('x')")
        enum = dict(schema="public", name="demo", labels=["x"])
        supplied = dict(COMBINED, typeCatalog=dict(COMBINED["typeCatalog"], enums=[enum]))
        test(supplied, [("SELECT 'x'::demo", None, "00000"), ("SELECT demo('x')", None, "00000")])
    with db.transaction(force_rollback=True):
        # A field-like expression may actually invoke a function.
        sql = "SELECT (r).f3 FROM (SELECT ROW(1,2) AS r) s"
        test(EMPTY, [(sql, None, "42703")])
        db.execute("CREATE FUNCTION public.f3(anyelement) RETURNS int LANGUAGE sql AS 'SELECT 1'")
        test(EMPTY, [(sql, None, "00000")])


def single_catalog_controls(args, path, texts):
    # These 59 all deferred with tables alone or either separate inventory.
    selected = ids("""
        16344-16345 18814-18815 21374-21391 21713 34448-34450 34471-34481 34483-34484
        34890 34892 35179 35207 35210 36136-36144 36152-36154 36240 36926 37133""")
    matched = joint_cases()
    require(Counter(matched[i] for i in selected) == {SPECIAL: 38, PROCEDURE: 21},
            "distinct joint obligations changed")
    base = "af7f398615c173984d8c3b6b9c3ca9465f54832b25101ed9a6d82ca4d61b27df"
    cast = "6459ea97e0b7286895fc23ca2d5cad3b4313f83585519fc53e7b96d83dd3b012"
    compact = (base if args.baseline or args.before_obligations else
               "3a87f3aa308c627db40bdc2f3a476a5bf08d60fa90beb6bd3aaaf1f222793eac")
    for schema, pin in ((EMPTY, compact), (REGISTRY, base),
                        (dict(EMPTY, typeCatalog=COMBINED["typeCatalog"]), cast)):
        _, rows = paired(args.binary, path, schema, [texts[i] for i in selected])
        if schema == EMPTY and not (args.baseline or args.before_obligations or args.before_actions):
            import check_cast_actions_cli as casts
            # Only the compact context can require a unique regproc or
            # regprocedure binding. Keep both separate inventory pins intact.
            from check_scalar_operands_cli import restore
            from check_window_sources_cli import restore_windows
            from check_table_source_lookup_cli import restore_sources
            from check_expression_resolution_cli import restore_expressions
            indexed = restore_expressions(zip(selected, rows, strict=True), 3)
            indexed = restore_windows(restore_sources(indexed, 3), 1)
            indexed = restore(indexed, 20,
                              "6de26d72a8774cff818d2dcda8ac1e850c7f88c5816080c04685ff1c171258bc")
            indexed = before_bindings(indexed, 14, SINGLE_BINDINGS)
            affected = [(i, r) for i, r in indexed if i in casts.RESOLVED]
            require([i for i, _ in affected] == casts.MISSING_CALLS and
                    digest(affected) == COMPACT_ROUTINE_CASTS, "compact routine cast actions changed")
            rows = [casts.previous(i, r) if i in casts.RESOLVED else r for i, r in indexed]
        require(all(row["status"] == "unsupported" for row in rows) and
                digest(list(zip(selected, rows, strict=True))) == pin, "single-catalog decisions drifted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-obligations", action="store_true")
    versions.add_argument("--before-actions", action="store_true", help="after obligations, before call and cast actions")
    args = parser.parse_args()
    texts = corpus()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        controls(args, path, db)
        single_catalog_controls(args, path, texts)
        for joint in (False, True):
            replay(args, path, db, texts, joint)


if __name__ == "__main__":
    main()
