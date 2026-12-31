#!/usr/bin/env python3
"""Check application obligations and evidence from the same supplied table component.

Send corpus statements to PostgreSQL with Parse and Describe only, never
Bind or Execute. Four compact successes and 626 joint decisions are separate
from the open contracts which continue to report unsupported.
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
from check_select_requirements_cli import COMBINED, collation_pair
from check_stock_call_inputs_cli import OBJECTS, ids

PROFILE = "sqlean-pg16-select-obligations-v0.1"
JOINT = "sqlean-pg16-joint-select-v0.1"

# Inclusive positions in the sorted unique upstream corpus. Each review
# population consists of all prior unsupported SELECTs in that environment.

COMPACT_REVIEW = ids("""
    15330-15331 15336-15338 15352-15354 15364 15370 15380 15390 15392 15404 15406-15407 15411-15426 15428
    15434 15437 15439-15441 15454-15553 15556-15559 15581-15627 15631-15652 15656-15670 15672-15675
    15679-15691 15693-15766 15769-15775 15777-15786 15789-15804 15806-15808 15810-15811 15813-15828
    15844-15865 15869-15870 15872 15882-15893 15897-15900 15905-15908 15917-15943 15945-15952 15955-15969
    15972-15973 15987 15992 16002-16009 16011-16038 16044 16051-16052 16055-16077 16079-16159 16162-16171
    16185-16189 16192-16195 16203-16212 16217 16227-16230 16232-16233 16241-16249 16294 16307 16312 16324
    16328-16345 16350-16362 16365 16374-16375 16379 16388 16390-16399 16402 16404-16406 16409-16415
    16446-16452 16454-16459 16466-16482 16486 16488 16500-16502 16517-16518 16525-16527 16600-16623 16663
    16675 16678-16681 16684-16686 16689-16696 16703-16706 16745-16748 16760-16761 16763 16878-16879
    16887-17044 17088-17102 17106-17131 17141 17155 17166 17195 17223-17254 17294-17298 17341-17343 17345
    17460-17462 17464-17465 17467 17469-17470 17472 17474 17476 17478 17539 17564 17598-17606 17635
    17722-17725 17744 17776-17779 17784 17797-17817 17821 17841 17845-17846 17857-17859 17863 17885 17888
    17980-17981 18002 18054-18060 18068-18069 18084 18109 18115-18117 18144 18147 18179-18180 18353
    18417-18418 18488 18493-18500 18763 18776-18779 18808 18814-18815 18851-18858 18884-18886 18892-18893
    18941 18947 18980 18991-18997 19018-19021 19023-19029 19031-19036 19038-19041 19044 19046-19049
    19070-19071 19073 19079-19082 19088-19092 19095-19099 19101-19102 19106-19111 19118-19166 19174
    19185-19186 19210 19228-19229 19232 19283-19285 19465 19471-19472 19498-19638 19659 19662-19665 19674
    19692-19718 19801-19862 19864 19866 19872-19874 19890-19893 19898-19910 19912-19942 19950-19960
    19967-19969 19972-19992 20069 20086-20093 20155 20161 20164-20172 20176-20184 20187-20197 20203-20205
    20210 20212 20214 20216 20303 20307-20309 20339-20367 20396 20398-20414 20423 20479 20497-20514 20567
    20570-20572 20577-20578 20654-20686 20708-20714 20805-20824 20851-20856 20858-20860 20863-20868
    20882-20883 20886 20894-20903 20929-20931 20934-20939 20955-20958 20961-20974 20979 21000 21008-21015
    21227-21236 21238-21239 21277 21279-21281 21284 21301-21302 21304-21309 21313 21345-21365 21369
    21374-21391 21509-21510 21517 21525-21537 21544-21549 21554 21622 21627-21628 21636 21648-21651 21653
    21655-21658 21713-21716 21725-21729 21775-21785 21828-21836 21849-21856 21858 21878-21882 21898-21905
    21913-21917 21943 21948-21950 21962-21963 21966-21976 21983 21987 21989-21992 21994-22005 22014 22021
    22027-22029 22031-22036 22039 22043 22075-22100 22118 22126-22132 22145-22152 22156-22166 22173-22174
    22180 22189-22190 22212-22213 22215 22222-22231 22237-22241 22271-22272 22291-22296 22303-22308
    22315-22318 22320-22327 22329-22333 22338-22343 22459 22614-22620 22622-22631 22694-22740 22756-22758
    22765-22786 22792 22931 22933 22965-22967 23005-23007 23025-23027 23152-23156 23158-23159 23164-23172
    23176 23184-23187 23191-23194 23204 23213 23241 23244-23322 23365 23368-23384 23405-23407 23410-23426
    23433-23435 23438 23451 23492-23495 23497 23500-23502 23532 23596-23605 23633-23634 23638 23649-23650
    23652 23695-23701 23704 23710-23711 23713-23714 23718 23724 23726 23728 23741 23761-23766 25073
    25079-25080 25110 25116 25118 25137 25150 25170-25171 25182 25185 25187 32566 32580-32584 32586-32603
    32612-32643 32658-32662 32667 32670-32678 32693-32716 32719-32751 32757 32780-32785 32831-32839
    32842-32853 32855-32863 32865-32882 32888 32890 32895-32898 32907 32909-32912 32918 32947-32948
    32963-32964 33048-33052 33099 33102 33111-33124 33126-33132 33139-33143 33145-33147 33171-33172
    33193-33194 33224-33234 33278 33280-33287 33329-33331 33346-33347 33371-33375 33377 33389-33392
    33398-33403 33430 33435 33439-33442 33444-33446 33456 33502-34240 34245-34246 34266-34267 34291
    34293-34299 34350 34387-34391 34398 34401 34418 34448-34450 34454 34470-34488 34491-34502 34515-34520
    34525 34555 34558-34561 34595 34603-34607 34617-34620 34638 34641 34660-34664 34674-34680 34694-34695
    34719-34722 34734-34739 34742 34768 34890-34895 34897 34904 34917-34920 34922-34936 34967-35007 35010
    35026-35035 35037-35040 35042-35043 35045-35053 35068-35097 35105-35114 35172-35181 35200-35210 35273
    35275-35276 35278-35283 35316-35325 35332-35337 35353-35385 35387-35393 35438-35444 35603 36014-36016
    36065 36085-36086 36126 36130-36154 36159-36166 36171 36177-36180 36240 36243-36247 36263-36265
    36284-36288 36290-36301 36303-36304 36375-36380 36382-36384 36386-36387 36391-36392 36394-36399
    36402-36403 36414-36415 36419 36426-36469 36471-36477 36479-36498 36500-36503 36529-36530 36532-36538
    36570-36571 36581-36584 36587-36594 36596-36604 36606-36621 36623-36624 36630-36680 36683 36692
    36712-36715 36717-36724 36726-36730 36732-36741 36770-36771 36798 36839 36869-36870 36924 36926-36927
    36929-36933 36937-36948 36950 36961 36983 36995 37003-37056 37093-37096 37098 37131-37135 37137 37140
    37212 37222 37235-37274 37281-37283 37740 37796-37799""")
COMPACT_ANSWERS = {
    **dict.fromkeys(ids("15354 21369 21517 21622"), ("valid", None)),
}

PENDING = {
    **dict.fromkeys(ids("""
        16217 16328 16343 16517 16525 16612 17195 17248-17254 17784 18109 18115-18117 18147 18488
        18493-18500 18776-18779 18814-18815 18851-18858 18884-18886 18980 18991-18997 19018-19021
        19023-19029 19031-19035 19101 19106-19111 19186 19465 19471-19472 19498-19540 19546-19549
        19590-19593 19603-19616 19619-19624 19659 19692-19718 19801-19862 19864 19872-19874 19898-19910
        19912-19941 19967-19969 19972-19991 20069 20086-20093 20155 20161 20164-20172 20176-20184
        20187-20196 20203-20205 20210 20212 20214 20216 20303 20367 20396 20398-20414 20479 20654-20686
        20708-20714 20805-20824 20855 20863-20864 20882-20883 20886 20894-20899 20929-20931 20934-20939
        20955-20958 20961-20971 20979 21227-21236 21277 21279-21281 21284 21304-21309 21345-21365 21510
        21525-21537 21544-21549 21627-21628 21648-21649 21651 21655-21658 21713-21716 21725-21729 21785
        21943 22039 22043 22075-22100 22118 22145-22152 22156-22166 22180 22189-22190 22215 22222-22231
        22237 22271-22272 22315-22318 22320-22327 22331-22333 22614 22696-22698 22700 22703-22740
        22756-22758 22765-22786 22792 23176 23213 23368-23384 23410-23424 23492-23495 23497 23500-23502
        23532 23764-23766 32909-32911 32963-32964 33142 33331 34297-34298 34418 34470 34482 34485-34486
        34488 34491-34502 34515-34516 34518-34519 34558-34561 34595 34603-34607 34617-34618 34660-34664
        34676-34680 34694-34695 34719-34720 34722 34890-34895 34897 34904 34917-34920 34967-34971
        34976-34987 35006-35007 35026-35031 35037 35039-35040 35042-35043 35045-35053 35068-35097
        35105-35114 35172-35175 35178 35180 35200 35202 35204-35206 35208-35209 35273 35275 35278-35283
        35353 35368-35382 35385 35388-35391 35393 35438-35444 35603 36014-36016 36085-36086 36126
        36130-36135 36139-36151 36159-36166 36246-36247 36284-36288 36300-36301 36375-36380 36382-36384
        36391-36392 36394-36399 36419 36426-36469 36473-36477 36479-36498 36529-36530 36532-36538
        36570-36571 36581-36584 36606-36621 36623 36712-36715 36717-36724 36726-36730 36736-36741
        36770-36771 36798 36869 36924 36927 36929-36933 36937-36940 36945-36948 36983 37093-37096 37098
        37131-37132 37140 37212 37238 37244 37248 37253 37267 37270-37271 37274 37281-37282"""), ("unsupported", "function_signature")),
    **dict.fromkeys(ids("32912 34972-34975 34988-35005"), ("unsupported", "named_function_signature")),
    **dict.fromkeys(ids("17797-17817 33112-33114 33117 33121-33124 33126-33132"), ("unsupported", "table_function_call")),
    **dict.fromkeys(ids("""
        16600-16611 16613-16623 16663 16675 16678-16681 16684-16686 16689-16696 16703-16706 16745-16748
        16878-16879 16887-17044 17088-17102 17106-17131 17141 17155 17166 17223-17247 17294-17298
        17342-17343 17345 17460-17462 17464-17465 17467 17469-17470 17472 17474 17476 17478 17539 17564
        17598-17606 17635 17722-17725 17744 17776-17779 17821 17845-17846 17857-17859 17863 17885
        17980-17981 18353 18892-18893 19044 19174 19228-19229 21000 22173-22174 25171 32566 33048-33052
        33099 33102 33111 33115-33116 33118-33120 33139-33141 33143 33145-33147 33171-33172 33193-33194
        33278 33280-33287 33329-33330 33346-33347 33371-33375 33377 33389-33392 33398-33403 33430 33435
        33439-33441 33444-33445 33456 33502-34240 34245-34246 34266-34267 34291 34448-34450 34454 34638
        34721 34734-34736 34738-34739 34768 35176-35177 36065 36243-36245 36624 36839 36995 37134-37135
        37137 37235-37237 37239-37243 37245-37247 37249-37252 37254-37264 37268-37269 37272-37273"""), ("unsupported", "table_function_descriptor")),
}

COMPACT_FORMS = "594d0061d6d66ec43543eabc521275c8fb222d657910ccb02528abc3318ae0d2"
COMPACT_BASELINE_FORMS = "6b5ed7cf658a1597e5c445e086233e76958ffea2c71fa18442c3001549ac8e91"
COMPACT_PRIOR = "fd622438c979ce4495f58f14e84d7e9d96380559fba49453362f31a06344a4ae"
COMPACT_CURRENT = "bd0002d31f080c3d0bef0e55b6b4e99550c4dc91ab8899a591ec95be38afa1d9"
SEARCH_PLANS = "f0089acf9cdcf9e7b71e24b143930c04d56dcae4f8cb586f5317a7df43deff6b"
COMPACT_KEPT = "72c3b91bc1a957ce947b5adf1b18c99b2932a8190a7d379d82a3b696ae45504f"
COMPACT_NATIVE = "8de7a993ddb905b1eb3bee7b3d6e6a3944ec0da544e1d4d3022f85f7fbd6bdda"
COMPACT_CHECKED = "89f6f8493c8a3f16f6ca7c6f77281cd7779cf8d2e6b64ac542603f64f4b240bf"

JOINT_REVIEW = ids("""
    15323 15325 15342 15352-15355 15371-15372 15390-15392 15428 15434 15506 15522 15943 15951 15970-15971
    15973 16011-16018 16020 16159 16166 16169-16171 16192-16195 16203-16216 16297-16303 16346-16347 16388
    16398-16399 16402 16404-16406 16409 16458-16461 16466-16476 16479 16486-16488 16599 16633 16647
    16699-16702 16760-16761 16763 17166 17525 17531 17536 17539 17542-17545 17781-17783 17841 18084 18144
    18179-18180 18271 18416-18418 18636 18757 18763 18786-18787 18805-18808 18843 18891 18931 18941
    18981-18990 18998-19017 19022 19030 19070-19073 19079-19082 19173-19174 19177-19178 19185 19210 19232
    19283-19285 19361-19368 19415 19421 19449 19652-19658 19660 19662-19665 19674 19877-19878 19966 19969
    19992 20094-20098 20130 20134 20152 20236-20250 20252-20264 20266-20277 20283 20285-20294 20480 20517
    20554-20562 20647 20653 20695 20724-20739 20741-20742 20745-20749 20755-20756 20770-20771 20783
    20786-20789 20862-20863 20865-20868 20900-20903 20929 20959 20964-20968 21008-21015 21215-21219
    21238-21239 21262 21301-21302 21310-21313 21323-21328 21341-21344 21366 21369-21373 21392-21435 21438
    21440 21446-21447 21507-21509 21517-21518 21539 21554-21556 21565-21584 21587-21588 21590-21592 21598
    21602-21603 21610 21613 21615-21625 21632-21634 21636 21651-21653 21753-21755 21837-21848 21857
    21859-21860 21948-21950 21964-21985 21987 21989-22012 22014-22018 22111 22116 22118 22137 22139-22143
    22187-22188 22192-22196 22199-22213 22248-22250 22291-22296 22344 22357 22370 22385-22386 22459
    22619-22620 22622-22631 22639-22653 22692-22693 22766-22768 22931 22933 23152-23156 23158-23159
    23164-23172 23241 23244-23322 23365 23407 23426 23462 23468-23469 23584-23586 23596-23605 23626-23630
    23633-23634 23638 23649-23650 23652 23695-23701 23704 23710-23711 23713-23714 23718 23724 23726 23728
    23741 23761-23763 25074 25079-25081 25092-25093 25097 25102-25104 25108 25110 25116 25118 25120 25125
    25132 25137 25150 25170-25171 25175 25182 32551-32553 32566 32580-32581 32624 32916-32918 32921
    32927-32929 32932-32933 32946-32948 32952 32959-32960 32962 32971-32974 32997 33003 33015 33017-33019
    33023-33024 33048 33164 33220-33223 33331 33351-33354 33376 33439 34291 34320 34399-34401 34443-34444
    34488 34508 34511 34589-34594 34641 34691-34692 34724 34730 34737 34742 34766 34876 35011 35014-35015
    35019 35041 35114 35173-35175 35178 35259 35276 35284 35298 35307-35309 35316-35325 35332-35337 35385
    35609-35612 35625-35629 35631-35653 36082-36084 36107 36114 36248 36256-36257 36263-36268 36281-36283
    36289 36305 36307 36310-36313 36365-36366 36381 36386-36392 36471-36472 36498 36516-36517 36525 36579
    36587-36605 36692 36700-36701 36704 36767 36861 36868 36870 36950 36961 36964-36972 36987 37003-37056
    37069-37070 37129 37136 37141-37144 37265-37266 37285-37289 37740 37745 37801""")
JOINT_ANSWERS = {
    **dict.fromkeys(ids("34508 36579"), ("invalid", "postgresql.42803")),
    **dict.fromkeys(ids("36256-36257"), ("invalid", "postgresql.42809")),
    **dict.fromkeys(ids("16487"), ("invalid", "postgresql.54000")),
    **dict.fromkeys(ids("25081"), ("invalid", "select.cte_cycle")),
    **dict.fromkeys(ids("""
        18981-18990 18998-19017 22192-22194 22199-22203 22639-22653 36283"""), ("invalid", "select.missing_call_relation")),
    **dict.fromkeys(ids("""
        16213-16216 16346 17536 18271 18786-18787 19022 19030 19072 19177-19178 19421 19660 19966 20959
        21217-21219 21393-21397 21399-21403 21446-21447 21588 21603 21623 21964-21965 21993 22006-22012
        22015-22018 22137 22195-22196 22250 33376 34691-34692 35041 36281-36282 36307 36310-36313 36381
        36516-36517 36605 37136"""), ("invalid", "select.missing_regclass")),
    **dict.fromkeys(ids("""
        15371-15372 16647 17781-17783 18757 18891 18931 19173 19361-19368 19415 19877-19878 20152 20647
        20862 21215-21216 21652 21977-21982 21984-21985 22248-22249 22357 22370 22385-22386 22692-22693
        23462 23468-23469 23584-23586 32971-32974 33017-33019 33023 33164 34320 34443-34444 34724 34766
        34876 35014-35015 35019 36107 36248 36266-36268 36595 36767 36861 36868 37069-37070"""), ("invalid", "select.missing_relation")),
    **dict.fromkeys(ids("25097"), ("invalid", "select.missing_with_regclass")),
    **dict.fromkeys(ids("25108 25175 37801"), ("invalid", "select.missing_with_relation")),
    **dict.fromkeys(ids("25102-25104 25120"), ("invalid", "select.missing_with_target")),
    **dict.fromkeys(ids("25092-25093"), ("invalid", "select.recursive_collation")),
    **dict.fromkeys(ids("25132"), ("invalid", "select.recursive_count")),
    **dict.fromkeys(ids("25125"), ("invalid", "select.recursive_write")),
    **dict.fromkeys(ids("""
        15323 15325 15342 15354-15355 15391 15970-15971 16297-16303 16347 16460-16461 16599 16633
        16699-16702 17525 17531 17542-17545 18416 18636 18805-18807 18843 19449 19652-19658 20094-20098
        20130 20134 20236-20250 20252-20264 20266-20277 20283 20285-20294 20480 20517 20554-20562 20653
        20695 20724-20739 20741-20742 20745-20749 20755-20756 20770-20771 20783 20786-20789 21262
        21310-21312 21323-21328 21341-21344 21366 21369-21373 21392 21398 21404-21435 21438 21440
        21507-21508 21517-21518 21539 21555-21556 21565-21584 21587 21590-21592 21598 21602 21610 21613
        21615-21622 21624-21625 21632-21634 21753-21755 21837-21848 21857 21859-21860 22111 22116
        22139-22143 22187-22188 22204-22211 22344 23626-23630 25074 32551-32553 32916-32917 32921
        32927-32929 32932-32933 32946 32952 32959-32960 32962 32997 33003 33015 33024 33220-33223
        33351-33354 34399-34400 34511 34589-34594 34730 35011 35259 35284 35298 35307-35309 35609-35612
        35625-35629 35631-35653 36082-36084 36114 36289 36305 36365-36366 36388-36390 36525 36700-36701
        36704 36964-36972 36987 37129 37141-37144 37285-37289 37745"""), ("valid", None)),
}

JOINT_FORMS = "255c65ba6102e32339964bff8c88344533bffd9bba48865ffb21ca03620d4cc9"
JOINT_BASELINE_FORMS = "f96f71af977b69aeb32b4def6ab933c87b4fc983b90c23c2b6b3ece02fa19992"
JOINT_PRIOR = "f1179cc6316856a72f2277235ea00987d05accd1e48b06bc53ce24f87b9cc44c"
# These 32 valid expressions now have direct basic SELECT derivations.
# Their descriptors must still match PostgreSQL under the joint catalog.
JOINT_BASIC = set(ids("""
    18805-18807 20094-20098 20130 20134 34589-34594 35638 36082-36084
    36114 36704 36964-36972 36987"""))
# The nine to_json calls have a separate executable derivation.
JOINT_EXPANDED = set(range(36964, 36973))
JOINT_CURRENT = "73a1996f63fa5492efe5034eb39cb79c75a22ebfc777f7c7f279814aedafc97a"
JOINT_KEPT = "8b4e04fea6771f654f2374370a00c52ac3ec913d26a397991f309df2390d907d"
JOINT_NATIVE = "69fe3c16495b198d6e2c00b5f46fcf7ed3a8590f02193d7fec79bb09041aa5c2"
JOINT_CHECKED = "9078be41ab071b3f89b26e0d5daf9d36a0a833a519970ff099d2752b015c32de"

OIDS = {
    "bigint": 20,
    "bigint[]": 1016,
    "bool": 16,
    "bytea": 17,
    "double precision": 701,
    "double precision[]": 1022,
    "int32": 23,
    "integer[]": 1007,
    "json": 114,
    "numeric": 1700,
    "oid": 26,
    "pg_lsn": 3220,
    "record": 2249,
    "regclass": 2205,
    "regnamespace": 4089,
    "text": 25,
    "text[]": 1009,
    "tid": 27,
    "time": 1083,
    "timestamp with time zone": 1184,
    "tsvector": 3614,
    "void": 2278,
    "xml": 142,
}


def outcomes(indexed):
    sql = corpus()
    return {sql[i]: verdict for i, verdict in indexed.items()}


def changed():
    return outcomes(COMPACT_ANSWERS)


def changed_combined():
    return outcomes(JOINT_ANSWERS)


def conditional():
    return outcomes(PENDING)


def inspect_pending(row):
    item = row["staticContract"]
    names = [a["name"] for a in item["arguments"] if a["name"] is not None]
    width, site = item["minimumResultFields"], item["site"]
    alternatives, arity = item["bindingAlternatives"], item["actualArity"]
    require(row["status"] == "unsupported" and row["evidence"] == "none" and
            "outputColumns" not in row and item["kind"] == "select-application" and
            item["status"] == "conditional" and item["profile"] == PROFILE and
            item["stage"] == "catalog-check" and item["path"] and
            item["formalNames"] == names and arity == len(item["arguments"]) and
            alternatives[0] == "routine" and ("type-conversion" in alternatives) == (arity == 1) and
            site in {"range", "function-table-member", "target", "operand"}, row)
    if "field-projection" in alternatives:
        require(arity == 1 and not names and len(item["path"]) == 1, row)
    remaining = ["visible-binding", "argument-coercions", "result-type"]
    if site in {"range", "function-table-member"}:
        remaining.append("range-descriptor")
    if site == "range":
        require(width == max(0, len(item["columnAliases"]) - int(item["withOrdinality"])), row)
    else:
        require(width == 0 and "columnAliases" not in item and "withOrdinality" not in item, row)
    require(item["obligations"] == remaining + ["enclosing-query"], row)
    return item


def native(db, sql):
    from psycopg import pq
    state = observe(db, sql)
    if state != "00000":
        return [state, []]
    desc = db.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK, desc.status)
    return [state, [[desc.fname(i).decode(), desc.ftype(i), desc.fmod(i)] for i in range(desc.nfields)]]


def inspect(row, joint, columns, *, basic=False):
    if basic:
        require(joint and row["profile"] == "sqlean-basic-select-v0.37" and row["status"] == "valid"
                and "externalConditions" not in row and "derivationProfile" not in row, row)
    else:
        require(row["profile"] == (JOINT if joint else PROFILE) and row["externalConditions"] and
                bool(row.get("derivationProfile")) == joint, row)
    if row["status"] == "valid":
        descriptor = [[col["name"], OIDS[col["type"]], -1] for col in row["outputColumns"]]
        require(row["typePrecision"] == "exact" and row["catalogUnchanged"] and
                row["evidence"] == "declarative-derivation" and descriptor == columns, (row, columns))
    else:
        require(row["status"] == "invalid" and row["evidence"] == "none" and
                "outputColumns" not in row and columns == [], row)


def upstream(args, path, db, texts, joint):
    if joint:
        schema, selected, expected, pending = COMBINED, JOINT_REVIEW, JOINT_ANSWERS, {}
        forms_pin = JOINT_BASELINE_FORMS if args.baseline else JOINT_FORMS
        row_pin = JOINT_PRIOR if args.baseline else JOINT_CURRENT
        kept_pin, pg_pin, checked_pin = JOINT_KEPT, JOINT_NATIVE, JOINT_CHECKED
    else:
        schema, selected, expected, pending = EMPTY, COMPACT_REVIEW, COMPACT_ANSWERS, PENDING
        forms_pin = COMPACT_BASELINE_FORMS if args.baseline else COMPACT_FORMS
        row_pin = COMPACT_PRIOR if args.baseline else COMPACT_CURRENT
        kept_pin, pg_pin, checked_pin = COMPACT_KEPT, COMPACT_NATIVE, COMPACT_CHECKED
    require((len(selected), len(expected), len(pending)) ==
            ((1090, 626, 0) if joint else (4315, 4, 2434)) and
            expected.keys().isdisjoint(pending) and (expected.keys() | pending.keys()) <= set(selected),
            "SELECT reviewed populations drifted")
    sqls = [texts[i] for i in selected]
    forms, rows = paired(args.binary, path, schema, sqls)
    items = list(zip(selected, sqls, forms, strict=True))
    if not joint and not args.baseline:
        from check_scalar_operands_cli import restore
        from check_window_sources_cli import restore_windows
        from check_table_source_lookup_cli import restore_sources
        from check_expression_resolution_cli import restore_expressions
        indexed = restore_expressions(zip(selected, rows, strict=True), 109)
        indexed = restore_windows(restore_sources(indexed, 72, 64), 8)
        rows = [row for _, row in restore(indexed, 62,
                                          "f0abc3fa508a7e31546a0d18916bf5b570aa418a8c5b6d791cf01ae09bf9f300")]
        import check_call_resolution_cli as resolution
        import check_range_actions_cli as from_calls
        import check_call_actions_cli as applications
        import check_cast_actions_cli as conversions
        import check_extension_projection_cli as casts
        import check_function_projection_cli as calls
        import check_range_projection_cli as ranges
        import check_type_projection_cli as types
        import check_search_projection_cli as search
        # Check the complete projected reports first. Restore their previous
        # obligations for the historical empty-database comparison below.
        positions = {i: j for j, i in enumerate(selected)}
        import check_call_bindings_cli as bound_calls
        import check_type_bindings_cli as bound_types
        import check_collation_bindings_cli as bound_collations
        # Check the full new compact reports before replaying earlier pins.
        bindings_by_kind = [
            (bound_calls.RESOLVED, bound_calls.verify_changed, lambda i, row: bound_calls.previous(row)),
            (bound_types.RESOLVED, bound_types.verify_changed, bound_types.previous),
            (bound_collations.READ, bound_collations.verify_reads, lambda i, row: bound_collations.previous(row)),
        ]
        covered = set()
        for indices, verify, restore in bindings_by_kind:
            require(covered.isdisjoint(indices) and set(indices) <= positions.keys(), "binding index overlap")
            cohort = [(i, rows[positions[i]]) for i in indices]
            verify(cohort)
            for i, row in cohort:
                rows[positions[i]] = restore(i, row)
            covered.update(indices)
        require(len(covered) == 299, "compact expression binding cohort changed")
        projected_calls = set(calls.RESOLVED) | set(ranges.RESOLVED)
        require(len(projected_calls) == 1322 and projected_calls <= pending.keys()
                and set(casts.RESOLVED).isdisjoint(pending), "overlapping binding checks")
        bindings = set(types.RESOLVED) | set(search.RESOLVED)
        require(len(bindings) == 519 and bindings <= positions.keys() and
                bindings.isdisjoint(pending) and bindings.isdisjoint(casts.RESOLVED), "binding cohorts changed")
        new_calls, new_casts = set(applications.RESOLVED), set(conversions.RESOLVED)
        require(len(new_calls) == 493 and new_calls <= pending.keys() and
                new_calls.isdisjoint(projected_calls), "call decisions changed")
        require(len(new_casts) == 371 and new_casts <= positions.keys() and
                new_casts.isdisjoint(pending) and new_casts.isdisjoint(bindings | set(casts.RESOLVED)),
                "cast decisions changed")
        additional = set(resolution.RESOLVED) | set(from_calls.RESOLVED)
        require(len(additional) == 358 and additional <= pending.keys() and
                additional.isdisjoint(projected_calls | new_calls), "overlapping application decisions")
        for group in (ranges, calls, casts, types, search, applications, conversions, resolution, from_calls):
            indexed = [(i, rows[positions[i]]) for i in group.RESOLVED]
            group.verify_changed(indexed)
            for i, row in indexed:
                if group is casts:
                    prior = casts.previous(i)
                elif group in (types, applications, conversions, resolution, from_calls):
                    prior = group.previous(i, row)
                elif group is search:
                    prior = search.previous(row)
                elif group is calls:
                    prior = calls.previous(row)
                else:
                    prior = ranges.previous(i, row)
                rows[positions[i]] = prior
        from check_catalog_projection_cli import RESOLVED, previous as before_projection, verify_changed
        # Preserve the previous compact comparison after independently
        # checking the stock relation derivations at their original indices.
        projected = set(RESOLVED)
        require(projected.isdisjoint(expected) and projected.isdisjoint(pending), "overlapping catalog cases")
        verify_changed([(i, row) for i, row in zip(selected, rows, strict=True) if i in projected])
        rows = [before_projection(i) if i in projected else row for i, row in zip(selected, rows, strict=True)]
        # The compact replay now carries separate text search obligations.
        # Check their exact positions and descriptors, then retain the old
        # pins for every other field, including all application obligations.
        search = set(OBJECTS.reviewed) - set(OBJECTS.held)
        require(search.isdisjoint(expected) and search.isdisjoint(pending), "overlapping SELECT obligations")
        plans = [(i, row.pop("staticContract", None)) for i, row in zip(selected, rows, strict=True) if i in search]
        require(len(plans) == 151 and digest(plans) == SEARCH_PLANS, "conditional search projections changed")
    require(digest(items) == forms_pin and digest(rows) == row_pin, "SELECT static or spelling drift")
    if joint and not args.baseline:
        basic = {i for i, row in zip(selected, rows, strict=True)
                 if i in expected and row["profile"] == "sqlean-basic-select-v0.37"}
        require(len(basic) == 32 and basic == JOINT_BASIC, ("basic SELECT derivations changed", basic))
    cases, answers, kept, observations = [], [], [], []
    for item, row in zip(items, rows, strict=True):
        i, sql, form = item
        answer = (row["status"], code(row))
        if args.baseline:
            require(answer[0] == "unsupported", (i, row))
        if i not in expected:
            original = dict(row)
            if i in pending:
                require(answer == pending[i], (i, answer))
                if not args.baseline:
                    inspect_pending(row)
                    del original["staticContract"]
            kept.append(original)
            if i not in pending:
                continue
        result = native(db, sql)
        require(result == native(db, form), (i, sql, result))
        state, columns = result
        if i in expected:
            require((state == "00000") == (expected[i][0] == "valid"), (i, result))
            if not args.baseline:
                require(answer == expected[i], (i, row))
                inspect(row, joint, columns, basic=joint and i in JOINT_BASIC)
            cases.append(item)
            answers.append(row)
        if i in {25092, 25093}:
            names = ("en-x-icu", "de-x-icu") if i == 25092 else ("en_US", "de_DE")
            require(state == ("42P21" if collation_pair(db, *names) else "42704"), (i, state))
            result = ["catalog-checked", []]
        observations.append((i, result))
    require(digest(kept) == kept_pin and digest(observations) == pg_pin,
            "unrelated SELECT reports or native descriptors changed")
    if args.baseline:
        previous(args.binary, path, cases, answers, checked_pin)
    else:
        direct(args.binary, path, cases, answers, expanded_indices=JOINT_EXPANDED if joint else ())
    print("PostgreSQL 16.15", "joint" if joint else "tables", "decisions", len(cases),
          "pending", len(pending), "native", dict(Counter(v[0] for _, v in observations)))


def controls(args, path, db):
    sql = ["SELECT probe_x(1)", "SELECT * FROM probe_x(1) AS t(a,b)",
           "SELECT * FROM probe_x(1) WITH ORDINALITY AS t(a,b,c)",
           "SELECT f1(ROW(1,2))", "SELECT demo('x')", "SELECT f(a=>1,b:=NULL)",
           "SELECT c(1,2147483648,true,NULL,'x')", "SELECT '(1,0)'::tid, '(-1,2)'::tid AS z",
           "SELECT '(4294967296,1)'::tid", "SELECT '(1,65536)'::tid",
           "SELECT pg_catalog.pg_my_temp_schema()::pg_catalog.regnamespace",
           "SELECT pg_get_function_arg_default('pg_class'::regclass,0)",
           "SELECT * FROM probe_x(1) AS t(a int,b int)", "SELECT 1 WHERE probe_x(1)"]
    forms, rows = paired(args.binary, path, EMPTY, sql)
    if not args.baseline:
        from check_type_bindings_cli import previous as prior_type
        # The two overflowing TIDs now fail during input conversion. Pin
        # both successor reports before replaying their older deferrals.
        overflows = [(15522, rows[8]), (15506, rows[9])]
        require(digest(overflows) == "2378b80cf2f27631da9167cbd58cf882733ccc213ee4abbcaed9f7965e425661" and
                all(code(row) == "postgresql.22P02" for _, row in overflows), "TID input reports changed")
        rows[8:10] = [prior_type(index, row) for index, row in overflows]
        from check_expression_resolution_cli import previous as prior_expression
        for i, name in ((0, "probe_x"), (4, "demo"), (6, "c"), (13, "probe_x")):
            row = rows[i]
            require(row["status"] == "invalid" and code(row) == "postgresql.42883" and
                    row["expressionResolution"]["name"] == name and row["externalConditions"], row)
            rows[i] = prior_expression(row)
        from check_table_source_lookup_cli import previous as prior_range
        for i in (1, 2, 12):
            row = rows[i]
            require(row["status"] == "invalid" and code(row) == "postgresql.42883" and
                    row["externalConditions"] and row["tableSourceLookup"]["name"] == "probe_x", row)
            rows[i] = prior_range(row)
        named = rows[5]
        info = named["describeLookup"]
        require(named["status"] == "invalid" and code(named) == "postgresql.42883" and
                named["externalConditions"] and info["rule"] == "absent-routine" and
                info["priorDiagnostic"]["code"] == "named_function_signature", named)
        # Retain the open argument plan independently of the stock namespace failure.
        rows[5] = dict(status="unsupported", diagnostic=info["priorDiagnostic"],
                       evidence="none", staticContract=named["staticContract"])
    for i, (source, form, row) in enumerate(zip(sql, forms, rows, strict=True)):
        state = "00000" if i in {3, 7, 10, 11} else "22P02" if i in {8, 9} else "42883"
        observed = native(db, source)
        require(observed[0] == state and observed == native(db, form), (source, observed))
        if args.baseline or i in {8, 9}:
            require(row["status"] == "unsupported" and "staticContract" not in row, (source, row))
        elif i in {7, 10, 11}:
            inspect(row, False, observed[1])
        else:
            if i == 3:
                from check_stock_query_analysis_cli import MODES, compare
                # PostgreSQL resolves f1(ROW(...)) as a field projection in the
                # stock catalog. Keep the original application plan checked too.
                require(observed == ["00000", [["f1", 23, -1]]], (source, observed))
                compare(row, "function_signature",
                        dict(occurrence=source, sqlstate=state, fields=[["f1", 23]]))
                rich_forms, (rich,) = paired(args.binary, path, MODES["rich"], [source])
                require(rich_forms == [form] and rich["status"] == "unsupported" and
                        rich["diagnostic"] == row["priorDiagnostic"] and
                        "queryAnalysis" not in rich and "staticContract" not in rich, rich)
                row = dict(rich, staticContract=row["staticContract"])
            item = inspect_pending(row)
            if i in {1, 2}:
                require(item["minimumResultFields"] == 2, item)
            elif i == 3:
                require("field-projection" in item["bindingAlternatives"], item)
            elif i == 5:
                require(item["formalNames"] == ["a", "b"], item)
            elif i == 6:
                require([a["input"] for a in item["arguments"]] ==
                        ["int4", "int8", "bool", "unknown-null", "unknown-string"], item)
            elif i == 12:
                require(item["site"] == "function-table-member", item)
            elif i == 13:
                require(item["site"] == "operand", item)
    # Same SQL and table list. A scalar candidate binds but cannot accept
    # these aliases. A two-field candidate can, including WITH ORDINALITY.
    for signature, state in (("integer LANGUAGE SQL AS 'SELECT $1'", "42P10"),
                             ("TABLE(a int,b int) LANGUAGE SQL AS 'SELECT $1, $1'", "00000")):
        with db.transaction(force_rollback=True):
            db.execute("CREATE FUNCTION public.probe_x(integer) RETURNS " + signature)
            for source in (sql[0], forms[0]):
                require(observe(db, source) == "00000", source)
            for source in sql[1:3] + forms[1:3]:
                with db.transaction(force_rollback=True):
                    require(observe(db, source) == state, (source, state))
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE public.demo AS ENUM ('x')")
        for source in (sql[4], forms[4]):
            require(observe(db, source) == "00000", source)
    relations = dict(COMBINED["typeCatalog"], relations=[dict(schema="public", name="a")])
    definitions = ["CREATE FUNCTION public.f() RETURNS int LANGUAGE sql AS 'SELECT 1'"]
    registry = dict(COMBINED["routineRegistry"], definitions=definitions)
    for schema in (dict(COMBINED, typeCatalog=relations), dict(COMBINED, routineRegistry=registry), COMBINED):
        _, (row,) = paired(args.binary, path, schema, ["SELECT pg_stat_force_next_flush()"])
        ok = schema == COMBINED and not args.baseline
        require(row["status"] == ("valid" if ok else "unsupported") and
                (row["profile"] == JOINT) == ok, row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    texts = corpus()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        controls(args, path, db)
        for joint in (False, True):
            upstream(args, path, db, texts, joint)


if __name__ == "__main__":
    main()
