#!/usr/bin/env python3
"""Check obligatory first use separately from PL/pgSQL creation and compilation."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import check_plpgsql_delayed_compilation_cli as delayed
from plpgsql_signature_context import signature_caller
from plpgsql_argument_context import argument_caller
from plpgsql_installed_context import installed_caller, installed_entries
from plpgsql_composite_context import composite_caller, same
from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_raw_actions_cli import digest
import check_initial_pl_stock_relations_cli as pl_stock
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_prepared_materialization_cli import canon
from check_procedure_call_cli import native
from check_plpgsql_source_entry_cli import PINS as ENTRY_PINS
from check_plpgsql_polymorphic_entry_cli import UNIVERSAL, check_return
from check_plpgsql_concrete_entry_cli import ANONYMOUS


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


# Only these reviewed source/renderer pairs may run. No control reaches a
# connection attempt or a write to user data. Two outer functions occur twice.
# The tuple is (rendered digest without final semicolon, invocation or DO, SQLSTATE,
# native primary diagnostic). Both spellings run in independent transactions.
REVIEWED = {
    # dblink:459
    "40ba7195aa58658e1ba2940e3f7e14a54066d44384c48cf444fdee9f940550a9": (
        "5a4146e7e1b0f62ea4d30c04809dd46ae6aad606cb8d5d963c74d69edee528e2",
        None, "42704", 'foreign-data wrapper "dblink_fdw" does not exist'),
    # _int:80
    "e04cdab3a402a5ec3cad418276a9d5964d8aa7fb52524726c1cb5a3cea737f15": (
        "8a92897ee93fdd212cd9f134f7c87953aedf4e123cd3275aadd3810802159ee6",
        None, "42704", 'type "query_int" does not exist'),
    # ltree:257
    "72c04dadc0f18624d283585dfc1fec57c450d801ab843f57a164a04c760fb9bb": (
        "10775a5701ae450e4ac23f812add05361336f185a70d0afdc85095558e14bdf3",
        None, "42704", 'type "ltxtquery" does not exist'),
    # postgres_fdw:8
    "7524cf781862e8cfe4577e6df3ec81599f42fdb7f9a10480a537f4f08d794aa5": (
        "4cbffbfe1de359fe1ac4cb524268347ea991750fb8abe54b4139a2c081517673",
        None, "42704", 'foreign-data wrapper "postgres_fdw" does not exist'),
    # postgres_fdw:228
    "34aa19805f40f199856b3d997b7f714780c09019646714afe645555975a4d250": (
        "bf04f9d3a632e017433aa4cd77bdc1013c93a15a883d1ecb9477bad57b5bda77",
        None, "42704", 'server "loopback" does not exist'),
    # postgres_fdw:3192
    "8046deca2a51eab5c16030691c8a39f4f67a679873754beeaf20b7754421af86": (
        "c3a2bc6e2f3ebda26febbe9ac83db85dba3490167809a48782ef9915874a0c43",
        None, "42704", 'foreign-data wrapper "postgres_fdw" does not exist'),
    # incremental_sort:69
    "dfd9a49add15d069d8cfe8fa273f70763d63f82f9b96593ecf8c367f310866b2": (
        "1e2f018da392fcb1878bec437be2704a0673282c9ba3f04a11017c7525956b96",
        "explain_analyze_inc_sort_nodes_without_memory('SELECT 1')", "42883", 'function explain_analyze_inc_sort_nodes(text) does not exist'),
    # incremental_sort:92
    "4da7edbf43c5b22d56a319412d9b6c1eed8131dc83251ec03b344883d8f3ff80": (
        "62492c77cf62a5118d60a280e237bd01483bb8e15e13169974a5042e1b58e04e",
        "explain_analyze_inc_sort_nodes_verify_invariants('SELECT 1')", "42883", 'function explain_analyze_inc_sort_nodes(text) does not exist'),
    # plpgsql:1834
    "8b164b080a4628c672b0ee98ff3ebdb34727157cbd6ce2cc3ff8df6953dfa006": (
        "5ca104bb5bacb86d048966ddaa214e1ec757e0bb3aeddec2e406976cd2c0fb85",
        "sp_add_user('first')", "42883", 'function sp_id_user(text) does not exist'),
    # plpgsql:1877
    "eb2a8a799e1b960d7d6293543c355d6d0ac6ff8b4314b080311d286d3f5e8522": (
        "f70bc0c8db9b911b10f9e362a6459cd054fa41fbccd7310b4e64198ed5f5b1d3",
        'use_refcursor(NULL)', "42883", 'function return_unnamed_refcursor() does not exist'),
    # plpgsql:1897
    "f6dee42a6efb315302f724550e8577c4a651ae25645ecd439b7963d9e19588fa": (
        "9192b31ca6c4c3ce0e7d2f2d2539ff70b9c4459dd456ec3f4f72106dcfcdf306",
        "refcursor_test1('first')", "42883", 'function return_refcursor(refcursor) does not exist'),
    # plpgsql:3211
    "f500922254535a28e24167b86b938b858b364ae6e8cb7b70635cceb384f11d49": (
        "2a19f6b222e8e68379f89c3277af4e971bc3965bb09f3e0ca520c6848f7e712f",
        'compos()', "42704", 'type "compostype" does not exist'),
    # plpgsql:3684
    "960fa70e41a7f4e0bb97f022071c0f849b348cd9e347a6efb740b4aa7603e096": (
        "c44a8277e03a4cdf8cf4567456c929a260d1b61ef9b3e5984820586a036fe0bc",
        "error2('first')", "42883", 'function error1(text) does not exist'),
    # plpgsql:4081
    "f17b0e07df612c76e4dd774f5d0fbaf3c323fa3ab517bc183ac868111df393bc": (
        "bf4a26325d0ddea7e3930118efab100a998d70da7dd76350dbff6ed95f28e08a",
        'arrayassign1()', "42704", 'type "rtype" does not exist'),
    # plpgsql:4182
    "10766739aaffdd884893ca180d33d0bb4d4ee7ab3554c283ec4f5b664dace35c": (
        "bbb6513d94b96b148a4e25188bc5646332ae86110751bf38c9e348f5d8aee57a",
        'outer_func(1)', "42883", 'function inner_func(integer) does not exist'),
    # plpgsql:4194
    "669996bb94c4f6ac75290146891671ba3b657c4ac5e01d05819e629dd4eab94a": (
        "c134d4c6c780c2c83fdcce96424ec46767b994bce12477f8174a1752adcf1152",
        'outer_outer_func(1)', "42883", 'function outer_func(integer) does not exist'),
    # polymorphism:978
    "5b9bb1fc6f2ed35ff9b6db099106cc6d0df4f0c3430eef6f2b66da27d1fa778f": (
        "de767aa5ddc88b07c9a188b512486bfdc6cb907f276d73089bf49ae2d8364f43",
        None, "42883", 'function dfunc(a => integer) does not exist'),
    # select_into:101
    "cdd03790743153ae6ca804f0fc2310195e70bf565a3ccbcc66c17f680368eca4": (
        "8c590ecc42729becd76556b7291a547f905e7542ac6934e05605013b6596d250",
        None, "42P01", 'relation "int8_tbl" does not exist'),
    # stats:779
    "cfe80781cf26d097e8e825e5f079e22584b0fa1b297a5253a934186664bfde42": (
        "550567303ba0e54e6ffd9e27f38df7005c68a03fc19af7f289e7164c6ccdc209",
        'wait_for_hot_stats()', "42P01", 'relation "brin_hot" does not exist'),
}


# Additional reviewed definitions. Successful calls record actual result
# lines (including empty void fields) and selected handler notices separately.
# A trigger marker denotes an actual firing on a new ordinary table.
ADDITIONS = {
    # conversion:60
    "f60abd5163dd25d2c04c67880dccb2522cb12aa0db2e9a636c49c1a3bdec8b35": (
        "0852b569ff0fbcd696af3db0021446331a4c78a4b55ef6894418936480347f4e",
        "test_conv('x'::bytea,'UTF8','UTF8')", "42883", 'function test_enc_conversion(bytea, text, text, boolean) does not exist'),
    # matview:253
    "1be4e3839a99a8aab2fda7609bc953562a656e7ebbec3b861417517c25b7d7d3": (
        "e33725ccf6c384e86967ccb1a153a32690f6f7a901613be926d9f4b8c7e9b968",
        'mvtest_func()', "00000", '\nmvtest1|t\nmvtest2|f'),
    # plpgsql:2261
    "5784f2f2f74527d08978a86f880f17e51c2f3235335af6fdd9be55547bbde264": (
        "b672746c2f3d222e4a2334ae5b006719f65dc2596708fba3a6b75c07b6ddfed3",
        'excpt_test4()', "00000", 'division by zero'),
    # plpgsql:3367
    "3bb7ffcb43dacb6321259f3ab9e18e7ccc33aa2bb23aa6dd00b371717b2d8f14": (
        "5b1034fc2bce50507eeed86a226eb26ea534eb4a200aa939501db5e57d39eee5",
        'stacked_diagnostics_test()', "00000", ''),
    # plpgsql:3385
    "b0a98f5645f6e8d747919257994aae4412559b68b191beb54b83d75196a27066": (
        "183ba53823d76f54ebfe40d5863bd6f7b0068d7cd4399fb99f856ae6c5a632d0",
        'stacked_diagnostics_test()', "00000", ''),
    # plpgsql:3587
    "88eb2bc3cce7d3cd8742ebbf654df223c18eea65534c806b9a702dc948fd4e51": (
        "bd1e7d2a39c911c52cc2e4347e57819e8b5d71dca8cb8f161c6e47706dcc4ee9",
        'leaker_1(true)', "00000", '0'),
    # plpgsql:3640
    "97d34bc9422568efe6fe422dd5a867ffc39799cb0d8f5700b79cb5d0349a58ec": (
        "6592ae66fec7f7c9ebd94adfac29ba50cc56a9df1e825f6f9cfe4e2aa21a2de5",
        'nonsimple_expr_test()', "00000", '1'),
    # privileges:1288
    "3c0c4d8fe02925cd69a49cb4b5fa1e9ab4f5d6b3cfd6ae21c67219d087f79100": (
        "4b4260473db0c492891c48cda17e371323d8683cf497f8d8dba846b0fed96108",
        'trigger:sro_trojan', "42883", 'function unwanted_grant() does not exist'),
    # privileges:1302
    "cc1fd2698f008d2761803d69382e859d58972b7f12c5027c376e7d88c932d3c2": (
        "0ce4fe9cd25bc16bb51ad809de39d695f0ae203901df20da9dcb23a970294593",
        'unwanted_grant_nofail(1)', "00000", '2'),
    # privileges:1479
    "ce15033ce41385493032efa5cc8bec4013c1c5b4bae85537c2e9f8f10c1a3159": (
        "93aa822e2443250ad9b368f058a9624e2c5a1d80980dc28ba5e57609f7e17ba9",
        None, "42704", 'role "regress_priv_group2" does not exist'),
    # select_parallel:200
    "d8a29baffe32c6fca9a4b09c74440cb2bfcb2956b5296585afa60367788e81e5": (
        "e3d990e16cbad8e76c981b21f826702790d6e91b15cd713faa39547adc8c015f",
        None, "00000", '50'),
    # triggers:1402
    "9d8f7948e87dfa791f28f402c6711c19481da571d8b4e02b9abd175be4958703": (
        "1f47ef83a3e827b0aa6be0762f4b262cba8f3b0bc6509ed1c9bcc0c1a52a37dc",
        'trigger:my_trigger_function', "2F005", 'control reached end of trigger procedure without RETURN'),
    # triggers:1413
    "ac79f8e1b40d2ef7c7de40c18f672794bcbea7c0dc46c833430f78ec341e924c": (
        "08b0305899c4c3ee81bc839a84d10d3465db4969c349cbff47e3f24449cbc6cc",
        'trigger:trigger_nothing', "2F005", 'control reached end of trigger procedure without RETURN'),
    # triggers:2751
    "64e0e7e7e06800089aec9835b1381bc4618a8c0438d0a3c6f58960b6fc65502a": (
        "74dad980d1eeaa6f4fb3d1c46c41ac994fb21f0fe90f73923fb354bb158a4d16",
        'trigger:trigger_parted_trigfunc', "2F005", 'control reached end of trigger procedure without RETURN'),
    # truncate:256
    "b34619a3e47d6f46c810024de48fcc889763dd5f87be93cad8518a221fc383cc": (
        "35e71af487f374e0fb6a176ed169ccb617785d41d6f1095dd2dbf175022d36bc",
        '* FROM tp_chk_data()', "42P01", 'relation "truncprim" does not exist'),
}
EXTENDED = {
    # arrays.sql:454
    "b8e38d7dbdba413825f935dffc101108f881c876546df0a42313efdcc50d09a6": (
        "b922d9820f71e61336be710ba423f6d372ad1ec61cf6bfb7d5f7d47dd81c62de",
        None, "54000", 'array size exceeds the maximum allowed (134217727)'),
    # collate.icu.utf8.sql:363
    "608d0e510a6b17b9cd7dcb76de9e2500cadf9658bfe3c1720d70718f7a7affcc": (
        "3303bb661e8b3ef8b744ef669993eef07f19d1cad2d8bce10d7e8a589ee6dc53",
        None, "00000", 'test0|i|t|-1|||C|t'),
    # collate.icu.utf8.sql:370
    "4f4e1f1e2be32b9aaa9957ada2db7848fa8524578080aa6abec71637c1ca30ba": (
        "4484e5a69a18f9719c491b1f1318c05b985a2ce698212d20ebc1b7b606b047dc",
        None, "00000", 'test1|i|t|-1|||C|t'),
    # collate.linux.utf8.sql:362
    "829823b1365c6abfa7f762ceffc8067e78d71b55a9c99809c453d858911fc2f6": (
        "d70a6c2868bb49a01b853b5b895b5d9b4973ff753451744ce51b6e900b87ecbd",
        None, "00000", 'test0|c|t|6|C|C||t'),
    # collate.linux.utf8.sql:371
    "5570154e97e1729c163430bc11c82a66633ab49382991c5e3ac64cec4727931b": (
        "45a719fc5e6ae287181ee2db47327eff71333d89386639a5a480c0b5fdfe27fc",
        None, "00000", 'test1|c|t|6|C|C||t'),
    # plpgsql.sql:3820
    "69e669cbc987ec9cdb9b9e92d463514708d53efde71b5b25d60b942a2ed2d81e": (
        "7ed5817769ac1d43636b8fa1b6a8c3b4e992c8fb1f0d2620a0565d4bace14f0b",
        None, "00000", ''),
    # matview.sql:236
    "d6f05d537dae56406cbb55954b78258ee23648cf166245a6ac53551fe949ac6e": (
        "8898580afc6839eb04bbc020a516017b0cbf64e3e23f6ee3a07c671eefaf62f6",
        'mvtest_drop_the_index()', "00000", 't'),
    # create_index.sql:511
    "b79633d616f3495f159be60bc33aa2386206c07233b47aa4b456d35fc58fb7bb": (
        "feb06421ef02bd0a70009ad6f25dcff83ea5d46d5191ba9cbd0e8bc0dbef76f5",
        'predicate_stable()', "00000", 't'),
    # plpgsql.sql:3945
    "47b351ac710036b0bb37d642ae08e8672d97878db1ad44abd8395c28c7425071": (
        "4555092d28bb136796e557ceffcf9cadefa5655c13d585fac3a89b9bd8dba6ea",
        'unreserved_test()', "00000", '42\nthis is a test'),
    # plpgsql.sql:4270
    "64f3979bbb1d3fb5586117eb6a7a868c24afad117ff8932b4764978402304c8f": (
        "52db71efe1d43a8d728e4fbd438c5c82d5d56a5c13fb3702fcd0a0af52807049",
        "current_function('hi')", "00000", 'current_function(text)'),
    # guc.sql:244
    "02d9feffbc73d2dfad2e2865480b726db5965e8bea9ed1c4c25d64a126abce96": (
        "c5c525ce70b3ec7fac7db39aadb3e9392e4ae6d7710ca773961ec00531bc8eca",
        'myfunc(1)', "00000", '2MB\n4MB'),
    # guc.sql:261
    "2eb754e1223a9b6d2a0183e9ef4e67b54773c572d99955f764db36d1b6cb8cac": (
        "5037339ae3b11913a0071280eb5107847f15c38c61eac68146bf38a36ac7b58f",
        'myfunc(1)', "00000", '2MB\n2MB'),
    # guc.sql:274
    "ae4dcbf39fe0a554c334bbe2cd88e1694138f2f9ecd1c3b4a9424035f39ebeab": (
        "ba6160e5f0e539ddbfd68d36183de7fa04d9164c7cc4c3228242f7c221ceb9c2",
        'myfunc(1)', "00000", '2MB\n2MB'),
    # transactions.sql:416
    "31ad2f18df0c06be238f038afd9a0fe63ec98cd80736eec849ae7e007e7f23c9": (
        "00ce44c44512dd1dc995d94b09f8fe9a03e463a08dbfe409030eb74bf79ec28c",
        'create_temp_tab()', "42883", 'function invert(numeric) does not exist'),
}
# Independent, reviewed firing sites. Pin both spellings before executing
# any trigger. Every valid data trigger checks the exact nullable columns
# reported by the conditional contract, not a fixture-specific superset.
# Tuples extend the usual four fields with the descriptor, inputs and notices.
FIRINGS = {
    # postgres_fdw:1588
    "d07ff8295a4a46b605289c42965b3257eb29ed4a5fad5e9262bb39ff499dee2a": (
        "0f9873ba16c97d7c8e2788397978b035dd451386e03a8d1414c928f5d9580c3b",
        'trigger:row_before_insupd_trigfunc', '00000', '1\n11',
        [['a', 'integer']], ['1'], []),
    # postgres_fdw:1915
    "ebd8d655723706f515dbf12429dfb4b12d4444868f9879679845a17b5ed77147": (
        "9cec631f59b0bd56fc7e650f276101531d317dc1cf43a47c90f3d32c51810242",
        'trigger:trig_row_before_insupdate', '00000', '1\nx triggered !',
        [['f2', 'text']], ["'x'"], []),
    # postgres_fdw:2444
    "1e052d6e774e8f4184ed8770eb1f4a0a12540546808a48c7294363d09aa0317c": (
        "b2620246f0594295f96bdcf6a7d2d789770967c079d4bd7353d71ad31d02de30",
        'trigger:br_insert_trigfunc', '00000', '1\nx triggered !',
        [['b', 'text']], ["'x'"], []),
    # alter_table:2958
    "a9ef566bb61d77833e2805466a3458849621438abe0c1b58a81e9cf331cccae2": (
        "bc52e47cc6272d18edfcb383f19084b8a1dc363536eb2c7ede89a089674d225d",
        'trigger:func_part_attach', '42P01', 'relation "tab_part_attach" does not exist',
        [['i', 'integer']], ['1'], []),
    # copy2:9
    "94c7f5f1eee83b10f2e4bd966a7ba2107e7221a4471ee41ed63c4cca72802ae9": (
        "b0d10238e200dc017755402ecb47fe0c0882340da572a9ffaefcd41215f68dd6",
        'trigger:fn_x_before', '00000', '1\nbefore trigger fired',
        [['e', 'text']], ["'x'"], []),
    # copydml:74
    "c6cf3baf500200b46fcf2f53f149d1dc0457a5074435a2ea6b268bd2491ffeb4": (
        "ad57f96a31b2b0c1190ad220bef423ef4c7165d28839454dbfd4a4e0829d7ac0",
        'trigger:qqq_trig', '00000', '1\n1',
        [['id', 'integer']], ['1'], ['BEFORE INSERT 1']),
    # create_table:690
    "5a1909e0a69089ffffd04662237ded9bdaf05f29cae36b7a4d58b503f2935d93": (
        "b7d0c5ca6009f0afb873cfb2db292acd605650d0e5a3eb2ed23cfc4ce92ff2e1",
        'trigger:func_part_create', '42P01', 'relation "tab_part_create" does not exist',
        [['i', 'integer']], ['1'], []),
    # event_trigger:289
    "9f510e0b5143954e2ae01e77a10a1b9c3538133c5588f40a881e41de39139e64": (
        "6d53ff051e63fb527318cab52f4ae3c74ba7a6444dea9fd904a227d5553e2ddd",
        'sql_drop:event_trigger_report_dropped', '00000', '',
        [['i', 'integer']], ['1'], ['NORMAL: orig=t normal=f istemp=f type=table identity=public.probe schema=public name=probe addr={public,probe} args={}']),
    # event_trigger:308
    "9cbb3dc21a40f7dac6cafd96c464feb7bf5e0bcfc6a922a8f2389eff4a398170": (
        "140b9eab35a0e985e6f9d094d53f2a89129c3acec7322d2172c735d1c4f6be1b",
        'ddl_command_end:event_trigger_report_end', '00000', '',
        [['i', 'integer']], ['1'], ['END: command_tag=CREATE TABLE type=table identity=public.probe']),
    # event_trigger:354
    "ffd665be0b6f4e7de7d1c7cf537f8aaabcbc677804621dd27cf2ed51905d1d3a": (
        "48be394a26946ba36f4d0c71461f166937e78dbc66fd026eec42c22a344a776f",
        'sql_drop:event_trigger_report_dropped', '00000', '',
        [['i', 'integer']], ['1'], ['DROP: orig=t normal=f istemp=f type=table identity=public.probe schema=public name=probe addr={public,probe} args={}', 'DROP: orig=f normal=f istemp=f type=type identity=public.probe schema=public name=probe addr={public.probe} args={}', 'DROP: orig=f normal=f istemp=f type=type identity=public.probe[] schema=public name=_probe addr={public.probe[]} args={}']),
    # generated:626
    "155d7c8fde6da45ef65deaaa6bf8922f9c9a2f63f483742e887bbb10bcddf749": (
        "e0b8bd304cca85a8563cdabd3372a8600cca62eb544444f080ec02c37bfa1247",
        'trigger:gtest_trigger_func4', '00000', '1\n10|300',
        [['a', 'integer'], ['b', 'integer']], ['1', '2'], []),
    # indirect_toast:47
    "524d27e85f19d60830813eeaeeaa6c329548cd4d4c6450bbadfc3de14f32a2a6": (
        "c3708965c93a0b991efa58015bcb5930a9029862f3e048faef8de5ebfb5397f5",
        'trigger:update_using_indirect', '42883', 'function make_tuple_indirect(probe) does not exist',
        [['i', 'integer']], ['1'], []),
    # insert:402
    "fcd752fb2fbd12afe546b4eb23d0e3c0dea5fd53cb057823ab736ae06aa60177": (
        "191ce926c64051651ed75a254f58f9872825b849009fa311a70e8e19778d59f6",
        'trigger:mlparted11_trig_fn', '00000', '1\n4',
        [['b', 'integer']], ['1'], []),
    # insert:453
    "60662fab16bcadc136ef355e1a09fdfc11462cd8e9793b8f793364759689c810": (
        "cb2d59f96d8c472d0889d117db548ff3f646c0806fd5155499247a6eb1893102",
        'trigger:mlparted5abrtrig_func', '00000', '1\nb',
        [['c', 'text']], ["'x'"], []),
    # insert:592
    "d0453ac39a610730fe7f1f8c68c1f2d085b94bdca34a197e904e2a23dc07b3ac": (
        "1c24203164d060804b9defe9949b01252cf625d37a730a33792d31f73573362e",
        'trigger:brtrigpartcon1trigf', '00000', '1\n2',
        [['a', 'integer']], ['1'], []),
    # insert:622
    "09ab5b482d4deac7c40f565b0c89e12589e8037b5f321cef94038817f3d4ece0": (
        "6424cb2327d9ccaaae5d7c214feb05f0656755e49daacbb3c60864bc8d398016",
        'trigger:donothingbrtrig_func', '00000', '0',
        [['b', 'integer']], ['1'], ['b: 1']),
    # plpgsql:426
    "84a26ca20be000e7a1caac24a2daf0da80c09e19e5c440e74a826e636f271c2f": (
        "aed1846dd0b54240793f8be86b1079a0154bf0f902f7a82ec329f0ce4db907db",
        'trigger:tg_chkslotlink', '00000', '1\n',
        [['slotlink', 'text']], ['NULL'], []),
    # plpgsql:455
    "6cc172378b419a19e3c025c3e7075aae3b1b963382e5f3e8427f4028f496f575": (
        "3dd82fcd6a6cf3c292a1e3cb9d540e3d4b3adaa73cb29ee459f2591252009b53",
        'trigger:tg_chkbacklink', '00000', '1\n',
        [['backlink', 'text']], ['NULL'], []),
    # plpgsql:4393
    "4eca082901d048a6a8d3bfe36f3cb160ad4c41c91b6172ec2b84cc7345d8b871": (
        "c48803246fbb5a457582dfb14c4d4db63acdd35119f872f9f9b2f264d1fe58d3",
        'trigger:transition_table_base_ins_func', '42P01', 'relation "newtable" does not exist',
        [['i', 'integer']], ['1'], []),
    # plpgsql:4430
    "38d6cc77a658e8bd2e2a56146c994b2824e95f7e756bb7b7308f0a79b600182f": (
        "401dce25569769793af08f7849ebe7c64873fa0ed19dfe42ae7ff2fdd3d63bc3",
        'trigger:transition_table_base_upd_func', '42P01', 'relation "oldtable" does not exist',
        [['i', 'integer']], ['1'], []),
    # rangefuncs:492
    "379ed5bfcef6dfb410f818b4d92c3447b6d01c62d20af085602d6e33a2ce99b6": (
        "35cde56039e80edb58b55e172b3d9efa7f3c25f6f3254e4894213b9751ffe517",
        'trigger:noticetrigger', '00000', '0',
        [['f1', 'integer'], ['data', 'integer']], ['1', '2'], ['noticetrigger 1 2']),
    # triggers:154
    "8d7d03c1f81c36f656ed21cfbf0bd04258fef48ff7d3a1b02631407b96394abe": (
        "0233534e0237b27e651bb8f747131ab74dfbcac60fa38ab9eab9306957da40d7",
        'trigger:f1_times_10', '00000', '1\n10',
        [['f1', 'integer']], ['1'], []),
    # triggers:650
    "25db29713181526bd04da27186b533bcd8b441698914af0d35499117b37428f7": (
        "debdf22bdbf6bc2c661f675c13d41c8738dc2d73bcdeb3107c798c636544d247",
        'trigger:serializable_update_trig', '00000', '1\nupdated in trigger',
        [['description', 'text']], ["'x'"], []),
    # triggers:1315
    "70e4dfe907b394994fdcfed5716c313dc354fabb939d9629ce3923ce5b94d11d": (
        "768afc8efec2fc2908866cb3193f34555b8f2a34190cdd5bc02d31d63ca3507a",
        'trigger:trigger_ddl_func', '42P01', 'relation "trigger_ddl_table" does not exist',
        [['i', 'integer']], ['1'], []),
    # triggers:1326
    "8b1ccfb4c50311656a3a6a93b65871acceb01a699c00574e9eebdb9605d824a0": (
        "bf0e00eba224126d99bafdd5cc9b3cf1b4211edde5f6ef3485cdbd48921b65a9",
        'trigger:trigger_ddl_func', '42P01', 'relation "trigger_ddl_table" does not exist',
        [['i', 'integer']], ['1'], []),
    # triggers:1653
    "a28c672ece1e58b708e42dd8a666fb1481df55d875e8ea4a5e97d8a16c4ff4cf": (
        "3d84820ddb4f818f795af460f09b60b0f39f0f548cbf32c7de88262bc695c3c8",
        'trigger:trigger_notice_ab', '00000', '1\n1|2',
        [['a', 'integer'], ['b', 'integer']], ['1', '2'], ['trigger t on probe BEFORE INSERT for ROW: (a,b)=(1,2)']),
    # triggers:1693
    "53c0b49e39ae6441d8ea2f596a6273520f8e0dcb217bcb13d6e21308f001155c": (
        "cd6b5e14b154097892fa351ed3417af900606448f18535ee8effc7777c104f40",
        'trigger:parted_trigfunc', '00000', '1\n2',
        [['a', 'integer']], ['1'], []),
    # triggers:1704
    "76064c5015c8a22eb68a4c203e896445d34f9f9417484e79b950c12e40bf9076": (
        "907ebcd4ec1d8acf8daa535d2ed74188219793fdb7e0984cb181e9dd0886cd66",
        'trigger:parted_trigfunc', '00000', '1\n2',
        [['b', 'integer']], ['1'], []),
    # triggers:1712
    "691560d00caa3e718ece64f42e3e0261c027eb05fe92154f86e4a123a0d9d48c": (
        "a7eeeff5b52c90c0a2c72da8139cb6dff4902c04cf4499f22967a793957debbe",
        'trigger:parted_trigfunc', '00000', '1\nx did INSERT',
        [['c', 'text']], ["'x'"], []),
    # triggers:1730
    "2d7d46991337931fc2bb6958268907f580d925b72eff60c961f91dfc832fae09": (
        "c02c557e74375ede2e0aa4c3defac0a0ef95a7f0ad6ff3d6163a38a2ffa9bcac",
        'trigger:parted_trigfunc2', '00000', '1\n2',
        [['a', 'integer']], ['1'], []),
    # triggers:1750
    "bb1b6ccb809dffd891235b51b0993e84ea414f7e6d2e30cc5f706834f832cab3": (
        "64101cde45481b9e73fb59cfc70e46c01dc66a1639b1e68bbaf06a8e74401db2",
        'trigger:parted_trigfunc', '00000', '1\n3|2',
        [['a', 'integer'], ['b', 'integer']], ['1', '2'], []),
    # triggers:2166
    "3d5ae1a9874ba14018e0130002bd8716a7073bbdc257f6e60e39cb06c50bb0b1": (
        "b79e0336028b3911d606a139706600e53bd1e5493ea927daa5b849ba81181a93",
        'trigger:intercept_insert', '00000', '1\n1001',
        [['b', 'integer']], ['1'], []),
    # updatable_views:1089
    "0fb044b425a19495207a767ccce86ec87db5f16d77a7f7e388ddb479c02345fa": (
        "99430867c7ecc9ba47e7ed9ef821bf6f664e7dbecb07bd1d2a7989dae1df959e",
        'trigger:base_tbl_trig_fn', '00000', '1\n10',
        [['b', 'integer']], ['1'], []),
    # update:307
    "214577f00fc63887aab5fefaaca22b70c5cf32e8b2e7de4dc8e2ff06414e8ad0": (
        "4448dfcbf9b23cea72639ae7a85d930e2b152b33e3a0071a2dda2335ecfe04cb",
        'trigger:func_parted_mod_b', '00000', '1\n2',
        [['b', 'integer']], ['1'], []),
    # update:355
    "45ea319c0ea19b422e4e1bb2c0af84012c2368828822ebd4c5233a56949eb015": (
        "f245b17365ca7c550e9c6efa4bfaee94c0c7aead4d88d8736b2be7e773e1cb60",
        'trigger:func_d_1_15', '00000', '1\n2',
        [['c', 'integer']], ['1'], []),
    # update:594
    "29a55850e14b757a0c3e8c78b0ce69b78336595489cf3828ce4e6ef70b1ace2d": (
        "de5743af1460ac2b9b5cb398607610ecd582704b1e53c75b6f45b166809c0ad6",
        'trigger:func_parted_mod_b', '00000', '1\n2',
        [['b', 'integer']], ['1'], []),
    # with:1560
    "80852f73d984491a068b03f278ae4b3af7c8fe1e9772ff4ec4b6a70532eabaa9": (
        "f8a53b90cf8383b27c20ae19cc9343ef8a882dc334a50ab1b0ab317ffe22c381",
        'trigger:y_trigger', '00000', '1\n1',
        [['a', 'integer']], ['1'], ['y_trigger: a = 1']),
}
# These arguments differ from the integer cohort used by the independent
# source-calls replay. Numeric uses the same values in a distinct signature.
POLYMORPHIC = {
    # aggregates:1256
    "d79a119062c423f7daeb3475fa4c1ad4a69ae969bddcb8ea0ee5330b91affe33": (
        "cdfa22b3faae65282dc8688da2719ca55bd1b9f133cc4b5f0cc0be3d8f867338",
        'rwagg_sfunc', ['bigint[]', 'bigint[]'],
        [['rwagg_sfunc', 'bigint[]']], '{5,5,5,5}', []),
    # aggregates:1263
    "49c4db4986c06f45c6faeb128fa669493c8f29de77a00f5b0a537dc286425ae8": (
        "8a367772e27373682c5bd0a5c1e276ef866c73fcead84f738f9511267e697f75",
        'rwagg_finalfunc', ['bigint[]'],
        [['rwagg_finalfunc', 'bigint[]']], '{5,5,5,5}', []),
    # enum:229
    "34007497a080a73071a79116271069d43aeb868e0c9620286225a79015a7d9c3": (
        "0a4b91b8f2ed951f227cf2b5741b80d01663bbeb07958c982d24c5cd13d14503",
        'echo_me', ['public.probe_metal'],
        [['echo_me', 'text']], 'goldomg', []),
    # multirangetypes:868
    "e1900abd4bd1f551ee2d6c07599cbe15ba2aed49fdc289db5deeabbf68f6c8e7": (
        "a47bfd172cd55419e571d3122903cbb8c87d7e00c5f85f4e7e174254a65c525a",
        'mr_polymorphic', ['int8range'],
        [['mr_polymorphic', 'int8multirange']], '{[2,8)}', []),
    # plpgsql:1565
    "eb2dbcdf80b29557be2d02c27a56c491156f8ade31a1e4302fbe62ed775aae83": (
        "50ff7c1148db536579e43315ccc39d188df082e598b37b5d786751be779b3ab4",
        'f1', ['bigint'],
        [['f1', 'bigint']], '8', []),
    # plpgsql:1575
    "cf26c720e98a9ac25f7827c5f76fda42a3a34c2d86b7ac82fc1c1e8b19e57a00": (
        "d5c1c7e182b020df6ed8d4d4fd55915c9772a51929c7205e0a46390df3ebb5fe",
        'f1', ['bigint'],
        [['f1', 'bigint[]']], '{8,9}', []),
    # plpgsql:1584
    "74f4fc7e5247c896a130ced57b972150e4bbb8937f4417a273b149c194506559": (
        "9c429c829ade30198c578fc3e129291f55789e7b2909e69dbba8cdf7045af1b5",
        'f1', ['bigint[]'],
        [['f1', 'bigint']], '5', []),
    # plpgsql:1595
    "04539f22d805dff02a32dfa30ca1db7c2a1c42e45f23cce6bd92ce648a0e7ff6": (
        "d5d0171fafbcd05772457b1268d288c2f5b53c7c3bc27613fc3304f16b86d413",
        'f1', ['bigint[]'],
        [['f1', 'bigint[]']], '{5,11}', []),
    # plpgsql:1612
    "33585276d5107aa4ab6020ee8da0e835d4c4e52e95949ad59759e9eec6cb9010": (
        "db1ddd25ebc2ce8b38b7791fe1a94d6ca0461d21250d1e65de09ff7b13118737",
        'f1', ['int8range'],
        [['f1', 'bigint[]']], '{2,8}', []),
    # plpgsql:1621
    "888c9975bfffc7475bcb2c3994915f5df557e37f61458ddbce740777cdd8feb5": (
        "0f9edd7fc361d4bc2a5d18dbbe5a0728ddf0e50705cb96aa5eb30793e598b693",
        'f1', ['bigint', 'bigint'],
        [['f1', 'bigint[]']], '{7,7}', []),
    # plpgsql:1630
    "ca859a83aba7a34cfc90345b279d01a9ebcc14c00edf2d4ff25654e675f79678": (
        "33f74be6ed902f3699d9812eeee5afbca7c1e11486b0cd2c4618c144bcef4be0",
        'f1', ['int8range', 'bigint', 'bigint'],
        [['f1', 'bigint[]']], '{2,8,7,7}', []),
    # plpgsql:1647
    "0fa1faf59ca5c429fbd2dced9041b41cc69ae1fbe4384ccc3dfee9b245d0279b": (
        "d2c4dde0a01846dbf19c9c36b2e22a91466dcd85d710867702f1396a6ebb3d7c",
        'f1', ['int8range', 'bigint[]'],
        [['f1', 'int8range']], '[2,8)', []),
    # plpgsql:1656
    "dbcb978571e606486a5261262d5b5a6c7efbd7253fc268dc72486258fc60c793": (
        "a1b704ee271dc655dd252bc9e300706b5b8d1f7e5b29fe925137d102aba94240",
        'f1', ['bigint', 'bigint[]', 'bigint', 'bigint'],
        [['x', 'bigint[]'], ['y', 'bigint[]']], '("{7,5,11}","{7,7}")', []),
    # plpgsql:1746
    "40c39330def0203e182a2e990ffd994c962e043d3563c99e6bdd68baadbfe23e": (
        "ff47b117939764831ede3572ae2350afd69b438716a340810baca973e3e94d5b",
        'duplic', ['bigint'],
        [['j', 'bigint'], ['k', 'bigint[]']], '(7,"{7,7}")', []),
    # plpgsql:1758
    "f2326974c49b492011ddfba9538529f298b493eb95fa29a5f9222fbde547e3f0": (
        "c91986872aef3f7046cdd970cc4a955d28844b22116ea4b04fde074f3272c358",
        'duplic', ['int8range'],
        [['j', 'bigint'], ['k', 'bigint[]']], '(2,"{2,8}")', []),
    # polymorphism:587
    "795bf086e1e821e32ea420dd47fce7fe04c23b274c442c418cfa98a2d9c70aca": (
        "fa54e715bac5a9c468777eccd176fa71237f454d1eba141ece4700e16446bbc7",
        'add_group', ['bigint[]', 'bigint', 'integer'],
        [['add_group', 'bigint[]']], '{5,11,7}', []),
    # updatable_views:1192
    "03eb9c34131dffe7619a93deed76d683fbc0838021e66fcc2784526b2835c033": (
        "82a380db2efd7995d59729da96e82837bbccd37dce2660ffd0fe5e47faa5782a",
        'snoop', ['bigint'],
        [['snoop', 'boolean']], 't', [['NOTICE', '00000', 'snooped value: 7']]),
    # updatable_views:1202
    "77d7dde133b1148ce1e62a5be4f3a0eb58409576b7619657e4a3e639098e2935": (
        "7e55ab3b55bd18afcedee0218fe87837b3d52a7b1423e76beca90fd157fcbb2d",
        'leakproof', ['bigint'],
        [['leakproof', 'boolean']], 't', []),
}
ENUM = "public.probe_metal"
SAMPLES = {
    "bigint": "7::bigint", "numeric": "7::numeric", "integer": "4::integer",
    "bigint[]": "ARRAY[5,11]::bigint[]", "numeric[]": "ARRAY[5,11]::numeric[]",
    "int8range": "int8range(2,8)", "numrange": "numrange(2,8)", ENUM: "'gold'::public.probe_metal",
}


def polymorphic_witness(record):
    rendered, name, types, fields, value, messages = record

    def decimal(t):
        return t.replace("bigint", "numeric").replace("int8", "num")

    def call(ts, cols):
        args = "(" + ", ".join(SAMPLES[t] for t in ts) + ")"
        return {"invocation": name + args, "actuals": args, "types": ts, "fields": cols}

    first = call(types, fields)
    calls = [first]
    if types == [ENUM]:
        condition = "A fresh public.probe_metal enum has labels silver and gold. The call uses " + first["actuals"] + "."
    else:
        other = call([decimal(t) for t in types], [[n, decimal(t)] for n, t in fields])
        calls.append(other)
        condition = "The two independent calls use " + first["actuals"] + " and " + other["actuals"] + "."
    return (rendered, first["invocation"], "00000", value,
            {"condition": condition, "calls": calls, "messages": messages})


# Additional first-use witnesses. The final field pins the caller inputs or
# the row descriptor, the operation and any observable messages or effects.
WITNESSES = {
    **{k: polymorphic_witness(v) for k, v in POLYMORPHIC.items()},
    # dblink:144
    "a6a7c1dbda7ac0075f590b188c6f32ebc2e7bb0dcc2baf5590ca16a343cc4599": (
        "2e2bc3d2a5b397572429ba3a0a16076f35f838ea5571aefa780f440678b5e401",
        None, "42883", 'function connection_parameters() does not exist',
        {'withoutDetail': True}),
    # incremental_sort:32
    "ec6ae93568c128a2f91b1816faebc5b9835c954bfa44371fe7fc05d8fa82a3ae": (
        "03992e175c2347107c16e32263941c82effd37a002cb4e8a2ac58c6383674472",
        "explain_analyze_inc_sort_nodes('SELECT 1')", "00000", '[]',
        {'condition': 'The text argument is SELECT 1.'}),
    # object_address:67
    "6ad2835d1f53bb54def54aa6372e78339d10c9973866ab30817c6d4caf49e826": (
        "572760252fb0c033bc3622818a365f47837ca71f00662d6fc4c618bad1cb5e4c",
        None, "00000", '',
        {'warnings': 6, 'warningsSha256': '94e268b06df208df11d8da2d3c70743d1f21b4e33006f916d146c1d8bc44f4fc'}),
    # object_address:89
    "8b00cc5a4acf702c303abd6ccd83bd624a6fbf7941eaf0d76a373bfee31b75b1": (
        "d1fcf56456b99e2b363de16b149105e2be2868534fbc65462f859becb2d8c8e6",
        None, "00000", '',
        {'warnings': 204, 'warningsSha256': 'cd65ad35115dcf7f1ba6d837f293837cbfb732bee49c347f0c361d8294060bc9'}),
    # privileges:1453
    "ce7ca46f3be7b1ce745a60dc27a9fa67c4733e93b1b27e2f278b1046afccf16e": (
        "3fd9ffe5a48b1a8bb2ce9a88f704808accbc5d6347a692c35c75fa6f8295502b",
        'terminate_nothrow(NULL::integer)', "00000", '<NULL>',
        {'condition': 'The integer argument is NULL. The stock pg_terminate_backend function is strict.', 'strictOid': 2096}),
    # temp:106
    "f1c7de64a40604dd497ddedaa7ec7548b45d198b9b46e140ea71653471318e70": (
        "d5d482c5d90bff0aa6170543bb871279ef4cdb0a36d858122ae74f1b3855efb0",
        None, "00000", 't',
        {'temporaryCheck': 'temptest'}),
    # xml:257
    "d7947da87544abe3ae6c3897bb62ed2a35426d5d31669b969218210cbc59053f": (
        "a487d8f8071f895b9036107ccf3558507687310e55167c5945a7cd13bd337bbb",
        None, "00000", '',
        {'serverEncoding': 'UTF8'}),
    # file_fdw:21
    "c6f2bbd0b21d457b91814e34b7c6c039388006d46192d713e8c4296a1dc415cb": (
        "2108e1dfd5816bd8a59c8a4d61c61988918011bd2377db779d869869035b3bf2",
        "explain_filter('SELECT ''[]''::text')", "00000", '[]',
        {'condition': "The text argument is SELECT '[]'::text. Literal regular expressions are valid and replacement results fit in text."}),
    # rewrite:10
    "4583d31582ffa6899afff424fc6850f86cd63e24435ec1291005d9986bf1ba8d": (
        "3896804d9b0d42f77a78a688ee0348e87081ed737a82315a2f0cf192f200181d",
        "exec('SELECT ''[]''::text')", "00000", '',
        {'condition': "The text argument is SELECT '[]'::text."}),
    # event_trigger:421
    "86b18e74a3c12095391da2f52d23f6edc8fcc02ce5dc2d1410bd8a6bb06d44ef": (
        "b4d6ba34abe27e92953687fb332d1f465b71c38214ca45fbce47762b80f103ac",
        'table_rewrite:test_evtrig_no_rewrite', "00000", '',
        {'operation': 'table_rewrite', 'messages': [['NOTICE', '00000', "Table 'probe' is being rewritten (reason = 4)"]]}),
    # explain:13
    "21c7b827ae3fdb84777044e7d35875880cd2403193655eb13456fa01d472188a": (
        "ad8ea16a6774e88951e91f0687c61369167b203dd5a6a8ca850368ab01ce798f",
        "explain_filter('SELECT ''[]''::text')", "00000", '[]',
        {'condition': "The text argument is SELECT '[]'::text. Literal regular expressions are valid and replacement results fit in text."}),
    # explain:37
    "0ffda2d4917ffc48ed2097523b4cea4e27ac67dc9b2d2590dcf26eebab2e0fc4": (
        "e39af400255c853798ae884801b836755e430e072262088331db18f3b6c2b014",
        "explain_filter_to_json('SELECT ''[]''::text')", "00000", '[]',
        {'condition': "The text argument is SELECT '[]'::text."}),
    # gin:80
    "735b08e59132899335691872a61a39091890f92802ab8ff503a77b83187dd00f": (
        "bae2906e6094cd2ca175d384ed9e1888de4cbcf207d1cf4671431f7329eea205",
        "explain_line->0->'Plan'->>'Node Type' FROM explain_query_json('SELECT 1')", "00000", 'Result\noff\non',
        {'condition': 'The text argument is SELECT 1.', 'settings': True}),
    # gin:91
    "073ddbd7d65e8049ff194e423617c823478ba856bba369cd8673667c5213f020": (
        "7035f349c8fa3ed4457fa02c3b5e11a84bee060128597d6dc677a6dc977f7a47",
        "execute_text_query_index('SELECT ''[]''::text')", "00000", '[]\noff\non',
        {'condition': "The text argument is SELECT '[]'::text.", 'settings': True}),
    # gin:103
    "4ce9585dcf913b974cc9ebac6656faa0b2215f89e6020ff1afb7f11763fb02f6": (
        "429ec9b7b5940d3d94a0a0d17692da2b03822e538cba8bda07e10c71ede38623",
        "execute_text_query_heap('SELECT ''[]''::text')", "00000", '[]\non\noff',
        {'condition': "The text argument is SELECT '[]'::text.", 'settings': True}),
    # incremental_sort:16
    "564d96147f531421aee06864389b01251a3d5a73f07a87e3c45e66bdc277e7ff": (
        "67b4f88db127fb01998c497bfa3f1879fc6984dd9ef5d45ded85e96b675a004d",
        "explain_analyze_without_memory('SELECT 1')", "00000", 'Result (actual rows=1 loops=1)',
        {'condition': 'The text argument is SELECT 1. Literal regular expressions are valid and replacement results fit in text.'}),
    # join_hash:37
    "d69b55fc1db6e8422c215dd5ca38796a1b7fa7907d11702e15b350f56f264643": (
        "ec874dc3bc1133edc1d6b39ee41320768908cbc940299de9a9ffd875bb4d7653",
        "hash_join_batches('SELECT 1')", "42883", 'function find_hash(json) does not exist',
        {'condition': 'The text argument is SELECT 1.'}),
    # memoize:7
    "46653e89c9292e8abf0af977905e10ea2954d2335fcf60c8e88f7f142455edf6": (
        "e50d9e7889f07dd4496713f9369a1d7c6f9d5af4f08bdb3b74e9b53757a0a299",
        "explain_memoize('SELECT 1', true)", "00000", 'Result (actual rows=1 loops=N)',
        {'condition': 'The text argument is SELECT 1. The Boolean argument is true. Literal regular expressions are valid and replacement results fit in text.'}),
    # merge:891
    "3719ec34482af1fe2f26926681b0c9410dd4aead12393bdb07905a1e97b50120": (
        "39b6d47156db5a16a4b255a6dd906294be5271240adeaeb53bacbbf68c1b64f7",
        "explain_merge('SELECT 1')", "00000", 'Result (actual rows=1 loops=1)',
        {'condition': 'The text argument is SELECT 1. Literal regular expressions are valid and replacement results fit in text.'}),
    # merge:1418
    "808e7586a98be26eb4204fce9b038acf78fd18efaf2e3c5391692a5ddc6f3ba7": (
        "304c5f2acce08bb6f21a4eb93d1ee1306ef1069b714128c21da812df5ab963f2",
        'trigger:measurement_insert_trigger', "42P01", 'relation "measurement_y2006m02" does not exist',
        {'operation': 'INSERT', 'columns': [['logdate', 'date']]}),
    # partition_prune:639
    "ea183477cdf876c1a45843ec64a8337e066bf1a6ad81fe1dfb7abb38ff34b187": (
        "366426894f856fc3a19035c9dba93c0cbcc28e7f3ce263eb0be2da655a48de5c",
        "explain_parallel_append('SELECT 1')", "00000", 'Result (actual rows=N loops=N)',
        {'condition': 'The text argument is SELECT 1. Literal regular expressions are valid and replacement results fit in text.'}),
    # plancache:59
    "daf1a8a331d71197b30a849059153e8ba243f85b261e627312703e229f1a75e7": (
        "19f22a1950dbfd476221b739667747d79adb28824f7d52bc055c2d2bfb03dcdc",
        'cache_test(4)', "00000", '40',
        {'condition': 'The integer argument is 4, temporary table creation is permitted, and the session has no temporary relations.', 'dropTable': 't1'}),
    # plpgsql:130
    "99910f3ef00841939b29e7a38caaef242e05dfad931cb0bdfce240f9f16c3c53": (
        "953364ac0e1372df8d3fe05fe800d4cc365876308a770645d1b9d4074a867997",
        'trigger:tg_room_au', "42P01", 'relation "wslot" does not exist',
        {'operation': 'UPDATE', 'columns': [['roomno', 'integer']]}),
    # plpgsql:179
    "def6108bcb862502f0bc1dbcd75dbf21d41ff2b74237fefc1857748257ea361d": (
        "3825ab687c4762f00fcc4706a25d7690c31ebba0ec6a29692e789a8c3a13a631",
        'trigger:tg_pfield_au', "42P01", 'relation "pslot" does not exist',
        {'operation': 'UPDATE', 'columns': [['name', 'integer']]}),
    # plpgsql:232
    "64457681939767375e11efc81a2f9560a12e149d769fb6d09270bd8f67500a7b": (
        "688b6d482ba99a4aff14ca455be3ffcb1958677e8d17c41c69636dad8023f875",
        'trigger:tg_system_au', "42P01", 'relation "iface" does not exist',
        {'operation': 'UPDATE', 'columns': [['name', 'integer']]}),
    # plpgsql:277
    "16ec82569febd597850b32961889a2882fe7b7d5fa9eff0121b9c5cecd658b81": (
        "34ff05a05a90b654db33052f944a6b1fb4f5589439d5c670961180eb99d41de4",
        'trigger:tg_hub_a', "42883", 'function tg_hub_adjustslots(integer, integer, integer) does not exist',
        {'operation': 'INSERT', 'columns': [['name', 'integer'], ['nslots', 'integer']]}),
    # plpgsql:397
    "33087f075e1029b8f435dbaf1826176266db3a761fd14cc52dbe3baa8f88755d": (
        "e6563c51773c7a0cade12ad3d42911adff68840bbc831e986c998288fee76018",
        'trigger:tg_chkslotname', "00000", '1\nbb',
        {'operation': 'INSERT', 'columns': [['slotname', 'text']]}),
    # plpgsql:478
    "cce12f16c0e39398cc0767347c5a4d588e856736559aaf450269d04ad54a38df": (
        "a4295823768b116d58fac4f81cfa513f73fe89db6ff6b40e188d769b868d6a1f",
        'trigger:tg_pslot_bu', "42P01", 'relation "pslot" does not exist',
        {'operation': 'UPDATE', 'columns': [['slotname', 'integer']]}),
    # plpgsql:507
    "d68fc5bd5ad3ca51d3710ebb249f313b03382a5becaa6a94f3539d8b548de718": (
        "817a2e2b5b8a4668469a97901462976a74ef49e8dc6a374e0fee835810a22a97",
        'trigger:tg_wslot_bu', "42P01", 'relation "wslot" does not exist',
        {'operation': 'UPDATE', 'columns': [['slotname', 'integer']]}),
    # plpgsql:536
    "89dce362c1ad0c74275ad39377631077cbf7b6318342b462a124a6b0b61115e5": (
        "79f6535eadcbc9f5141f3d0d39b4d500b2427d789e779e4754e8bb33fc723634",
        'trigger:tg_pline_bu', "42P01", 'relation "pline" does not exist',
        {'operation': 'UPDATE', 'columns': [['slotname', 'integer']]}),
    # plpgsql:565
    "84e78fafcf5a57c95417f8586e03cefcee2916d396a6349c4b2ccd612ef5b4de": (
        "ca2618257ac56b3ced3bab28827caf01df738ceee5a0064148b8f6b702d34c76",
        'trigger:tg_iface_bu', "42P01", 'relation "iface" does not exist',
        {'operation': 'UPDATE', 'columns': [['slotname', 'integer']]}),
    # plpgsql:594
    "59042b983a997540a10914e494e38157a2ea83304302b6729c9e0e87c41047bf": (
        "a665c435c83f0553909e718cf4d8c386377d273efa15b836d0346433b1446459",
        'trigger:tg_hslot_bu', "42P01", 'relation "hslot" does not exist',
        {'operation': 'UPDATE', 'columns': [['slotname', 'integer'], ['hubname', 'integer']]}),
    # plpgsql:623
    "f44b947f310554889a1046c1324bfa97337d953edacf886c0ac0d51524ca98fc": (
        "4ed3883753861026d448268352d721630c3160f118c84c79078fcc6b9b6b4be0",
        'trigger:tg_phone_bu', "42P01", 'relation "phone" does not exist',
        {'operation': 'UPDATE', 'columns': [['slotname', 'integer']]}),
    # plpgsql:650
    "2d0ce5dbfcf4fc5478df427e887c548372ecad924323f951475a4a100c08d966": (
        "ab8a401eb1313beaf94fc3c36e0b40b855a87682ed2009ea715637eafc999709",
        'trigger:tg_backlink_a', "42883", 'function tg_backlink_set(text, text) does not exist',
        {'operation': 'INSERT', 'columns': [['backlink', 'text'], ['slotname', 'text']]}),
    # plpgsql:802
    "e9cb78dfb53c183e9df356e6284ef2b7c30415b55649d3e711c082e7d1809166": (
        "6f8872e7d1c4e301b23d0b66c845dcfefa82259f08cf786fecd250f33207753e",
        'trigger:tg_slotlink_a', "42883", 'function tg_slotlink_set(text, text) does not exist',
        {'operation': 'INSERT', 'columns': [['slotlink', 'text'], ['slotname', 'text']]}),
    # plpgsql:1429
    "0b9f056e92c4116db530b3bb90a49d6578a3e08fe69744ad3b35d929a3953d29": (
        "5111e0f2f925c8dccadbb87329291602666bd07d4c1b10041e822cde81d3a6ef",
        'recursion_test(0, 3)', "00000", '3',
        {'condition': 'The two integer arguments are 0 and 3.'}),
    # plpgsql:1526
    "4111ba5054a64d3e3221cbb9ec686552263d2f5d99739f78a020034ab48d2bdf": (
        "13021d94d89a511b51ee0fdc4699a98eb31030d1384490a1a327f090f0dec2ef",
        '* FROM test_ret_set_rec_dyn(12) AS q(x int,y int,z int)', "00000", '5|10|15\n5|10|15',
        {'condition': 'The set-returning function is called with integer 12 and a three-integer column definition list.'}),
    # plpgsql:1545
    "25942e72fa5193ab8d839a28aa0916ed85c819d34523f107e45c8064182ae82f": (
        "e9b4f9f8e0e1ea7c48f8f76dd5997072d763c3b0ccb60e56206a4c9557dfc668",
        'test_ret_rec_dyn(12)', "00000", '(5,10,15)',
        {'condition': 'The scalar RECORD function is called with integer 12 in an expression.'}),
    # plpgsql:3664
    "1621fa5f353f5b5a850be5a6aeefe31ee9f1847e5f6b0a5058de92214480f595": (
        "47c1f1fe243e4b3829ca283411625eaf7eabf8dd01d1133eaf60b157b82a56da",
        'recurse(1::float8)', "42883", 'function sql_recurse(double precision) does not exist',
        {'condition': 'The double precision argument is 1. The positive arm calls its helper with a double precision difference.'}),
    # plpgsql:3708
    "8549eff12d21311afcb3ec7cde05c9ca5c176c54d86a76af16877ec52c297d0e": (
        "f1202c3becdf9bacaa6e58a48a3f5fd2b583750a4f3ba5939bd1fba0f512f217",
        'cast_invoker(20200101)', "00000", '2020-01-01',
        {'condition': 'The integer argument is 20200101 under the initial DateStyle.'}),
    # plpgsql:3965
    "1d6e5203da325185c81458e627bebefbce7aca31844baaec6992072e39d22e96": (
        "8bdce59ec909f82c34590c0b123277f42d286551c9cb7ddc772c87f77d49792e",
        'foreach_test(ARRAY[[1,2],[3,4]])', "00000", '',
        {'condition': 'The anyarray input is the two-dimensional integer array ARRAY[[1,2],[3,4]].', 'messages': [['NOTICE', '00000', '1'], ['NOTICE', '00000', '2'], ['NOTICE', '00000', '3'], ['NOTICE', '00000', '4']]}),
    # plpgsql:3979
    "da9bbf476bba975f6848b1378235d02a0b290cb23d54413c26ab86dc3c24102d": (
        "8c617cca72aeef3d6ef913162bb9c9397c935cd9a7b03600e688ea09987e9a8c",
        'foreach_test(ARRAY[[1,2],[3,4]])', "42804", 'FOREACH ... SLICE loop variable must be of an array type',
        {'condition': 'The anyarray input is the two-dimensional integer array ARRAY[[1,2],[3,4]].'}),
    # plpgsql:3994
    "273fa8d683dfe4196785ca1fef8884aa1ba2c71ebf4c071bfc0a0ee17ca14481": (
        "51e5913aaa6dfa9b0526bb6af1bb298c4f500a7fdd898c68f297cce551acadb6",
        'foreach_test(ARRAY[[1,2],[3,4]])', "00000", '',
        {'condition': 'The anyarray input is the two-dimensional integer array ARRAY[[1,2],[3,4]].', 'messages': [['NOTICE', '00000', '{1,2}'], ['NOTICE', '00000', '{3,4}']]}),
    # plpgsql:4009
    "10bf209fccfd7cafebc2726fca49006d8ea5f1a3f194d4ee54ef4e0ee96de7d3": (
        "d6f9b7cf113b8bc8f267a5bef411ee176c2d4c1d5faa1a2b390592026e659e4c",
        'foreach_test(ARRAY[[1,2],[3,4]])', "00000", '',
        {'condition': 'The anyarray input is the two-dimensional integer array ARRAY[[1,2],[3,4]].', 'messages': [['NOTICE', '00000', '{{1,2},{3,4}}']]}),
    # plpgsql:4043
    "ddcba423da6ec14bdf70eee75080ab40fd77a1df061beeffe4d868d4117683e3": (
        "eb649acd1356dc5db274c1e4666a5ea22041e90cf4481e1c387b485cebbb1b81",
        'foreach_test(ARRAY[ROW(1,2),ROW(3,4)]::public.probe_pair[])', "00000", '',
        {'condition': 'A fresh public.probe_pair(a integer,b integer) composite supplies the array elements (1,2) and (3,4).', 'composite': True, 'messages': [['NOTICE', '00000', 'x = 1, y = 2'], ['NOTICE', '00000', 'x = 3, y = 4']]}),
    # select_parallel:353
    "75ecd7662ed52e7e86c56d3c1a1524645a3572d98bcf0ac497d78dbab0fc4670": (
        "12f2f465b6bf5d0e2fc96bdd8ca8ae0ce26dea3eb442c6d032434f150d9ebb01",
        'make_record(3)', "00000", '(1,2,3)',
        {'condition': 'The scalar RECORD function is called with integer 3 in an expression, without an expected tuple descriptor.'}),
    # triggers:607
    "a49f0cd953216f04a1b54fcf99a7456510339a4b6e391fa77202fca42d8eb2f2": (
        "833dbaa30f245cff81991bb8c3444c593231de36594c40baf8cf92cc4b05891f",
        'trigger:mytrigger', "00000", '1\n2',
        {'operation': 'UPDATE', 'columns': [['f1', 'integer']], 'messages': [['NOTICE', '00000', 'row 2 changed']]}),
    # triggers:630
    "b84e4ac5b1b1e2a0228cd7682b6e5603df88a13f007310980b170f827485a0c3": (
        "7bf7bb2941ade7548a3865de916cadbac18f783f0b58492c18ece3992219015c",
        'trigger:mytrigger', "00000", '1\n2',
        {'operation': 'UPDATE', 'columns': [['f1', 'integer']], 'messages': [['NOTICE', '00000', 'row 2 changed']]}),
    # triggers:892
    "b594612b3385ecaef31b829c7a7c38ac36dbb533af67e8d8389e5c4d59367d7c": (
        "83f1daa6aa402c3f8d49f946148e254e56be661fb199505d2d10f6b722e06ebb",
        'trigger:city_insert', "42P01", 'relation "country_table" does not exist',
        {'operation': 'INSERT', 'columns': [['country_name', 'integer'], ['continent', 'integer']]}),
    # triggers:933
    "f521b3a01e76f42e22e22e93e155006b052b947aac22914775559108d29b0261": (
        "717e3adfd2f69f8df563ddc81d05bb935665126d190d5dd9c998da30b3855780",
        'trigger:city_update', "42P01", 'relation "country_table" does not exist',
        {'operation': 'UPDATE', 'columns': [['country_name', 'integer'], ['continent', 'integer']]}),
    # triggers:1075
    "b7992fda1d4f6ff6eedb20f9d40f1079c4cbbdcfed3c0a553226e3eaddd412f6": (
        "31b5756b72a8fdfb8d2460a706a93c174d6034799cc00b01893f26a2e3296f42",
        'trigger:depth_b_tf', "42P01", 'relation "depth_c" does not exist',
        {'operation': 'INSERT', 'columns': [['id', 'integer']], 'messages': [['NOTICE', '00000', 't: depth = 1']]}),
    # triggers:1095
    "6f348db14e839c1c5ad0772bc911c66564ad7c3e9236305ac6c75780a8aae74a": (
        "3f64d756bcf4b2d4ef13f457e65fa73c2d5725f229a03fda8b64f99811cee33e",
        'trigger:depth_c_tf', "00000", '1\n2',
        {'operation': 'INSERT', 'columns': [['id', 'integer']], 'messages': [['NOTICE', '00000', 't: depth = 1'], ['NOTICE', '00000', 't: depth = 1']]}),
    # triggers:1137
    "e13f378e77e0a08266e8e1a9cbed17714fdc2ddcab6ce5225df1028dd7749313": (
        "e3bf484f42029db8f159c094f58e83a677b57ae5d75a2e936eb7929735e699e2",
        'trigger:parent_upd_func', "42P01", 'relation "child" does not exist',
        {'operation': 'UPDATE', 'columns': [['val1', 'integer'], ['val2', 'integer']]}),
    # triggers:1233
    "a575b4493e6becc091d4f504793fd154485c8bebbd06e71c379dd14b4fcdbc51": (
        "099ba5e516769a3744822ca05bb90860bf4044a8ba4c7440d78b3686b346ef38",
        'trigger:self_ref_trigger_ins_func', "42P01", 'relation "self_ref_trigger" does not exist',
        {'operation': 'INSERT', 'columns': [['parent', 'integer']]}),
    # triggers:1247
    "5bc908cf59883cf95fa34a4e3a0a7d966803ad56290cba18347abc2f520bf23a": (
        "cc5d8da00d7d42356b75362eeb9100722213c80acde7fd9232c7f90edd6868c7",
        'trigger:self_ref_trigger_del_func', "42P01", 'relation "self_ref_trigger" does not exist',
        {'operation': 'DELETE', 'columns': [['parent', 'integer']]}),
    # triggers:1343
    "2e792cd250c3527286bd34a843229c399e3acb25f3942b1ed09195d69e72da7f": (
        "534a8bf4671ed1f279a743b490539a25d8b2804445a3f69d58929261aaf71f3e",
        'trigger:upsert_before_func', "00000", '1\n2',
        {'operation': 'UPDATE', 'columns': [['i', 'integer']], 'messages': [['WARNING', '01000', 'before update (old): (1)'], ['WARNING', '01000', 'before update (new): (2)']]}),
    # triggers:1364
    "affe053a41e4fe51b7cc755dc8e18ce8956d32e7fd1c25e4130f55cd96373a98": (
        "c4dbbc8bfe6e414cf4cb4166d080d9ad29700ec7cb7502a050a1654916129ac5",
        'trigger:upsert_after_func', "00000", '1\n1',
        {'operation': 'UPDATE', 'columns': [['i', 'integer']], 'messages': [['WARNING', '01000', 'after update (old): (1)'], ['WARNING', '01000', 'after update (new): (2)']]}),
    # triggers:1629
    "5caad126b54e70416a9acbe8b26e7f793fb567dfc1df2491ee1829e676fcf284": (
        "e10ccee8aa425da24d32267dfdd3baba02d4c38b156039e6fc50851d51e4ca9d",
        'trigger:trigger_notice', "00000", '0',
        {'operation': 'INSERT', 'columns': [['i', 'integer']], 'messages': [['NOTICE', '00000', 'trigger t on probe BEFORE INSERT for ROW args <NULL> <NULL>']]}),
    # postgres_fdw:1788
    "1cfe3dc17e9be06646ba6fc3fda2cc04ad5e9d6fb9da94efc9945a7c781e659e": (
        "969a1dabf0bbb7bf198217165170e337b4b3a13e13fdf2d4c1d1a473f0b69876",
        'trigger:trigger_data', "00000", '1\n2',
        {'operation': 'INSERT', 'columns': [['i', 'integer']], 'messages': [['NOTICE', '00000', 't() BEFORE ROW INSERT ON probe'], ['NOTICE', '00000', 'NEW: (2)']]}),
    # postgres_fdw:4212
    "ddb958ba6d93d9ea4bb24e45a3a11684e421e97424f9e24e02d2939b31c427df": (
        "27d4ccedf4236e9299d7fbe3883b3bc29ef998eae5541c8baa0cdcb68f00f1c3",
        'wait_for_backend_termination(-1)', "00000", '',
        {'condition': 'The integer argument is -1. PostgreSQL backend process identifiers are positive.'}),
    # decoding_into_rel:32
    "e7c078e596aa243733275505a85f5b2a2c7d7fd0bb6e4b1e96917464141f6c2a": (
        "d294a894649bb3ee74de85803547e601f62fd5e1846a5d7507ef5ee8ddcf687e",
        "slot_changes_wrapper('probe'::name)", "55000", 'logical decoding requires wal_level >= logical',
        {'condition': 'The slot_name argument is probe on a primary with wal_level=replica.', 'walLevel': 'replica'}),
    # test_ddl_deparse:3
    "6b3a24870658121b42edeca02afef9c36cd3dee1f6ff19d6a2a2210658e54d60": (
        "311346992d071b00a711e1a22b2e4f7031541bb2d6694bc39bc3b41f9797e5c7",
        'ddl_command_end:test_ddl_deparse', "42883", 'function public.get_command_tag(pg_ddl_command) does not exist',
        {'condition': 'Event trigger t fires on ddl_command_end for CREATE TABLE public.probe(i integer).', 'operation': 'ddl_command_end'}),
    # test_extensions:79
    "29810b9e5569b49ed72c64818dee93058d19f1a7c3fc9c0af64df5ac393b90c2": (
        "93c7c1eff5f0696d0223d56481f84ddb1559363a59c9dcceddb338aa80849081",
        'create_extension_with_temp_schema()', "42601", 'syntax error at or near "-"',
        {'condition': 'The session has never allocated a temporary namespace. pg_my_temp_schema() returns OID zero.', 'tempNamespace': False, 'messages': [['NOTICE', '00000', 'query CREATE EXTENSION test_ext4 SCHEMA - CASCADE;']]}),
    # alter_table:1663
    "d4f2bb7aa00ffbc4399d705393a48bd3da65344d5136eee430c9bef6b565bda3": (
        "9fae57b0fc2c7a62c81948bff40ef85cb8692f5054fd015b13d81d806565009e",
        "check_ddl_rewrite('public.probe'::regclass, 'ALTER TABLE public.probe ADD COLUMN j integer')", "00000", 'f\n0',
        {'condition': 'The arguments are public.probe::regclass for a new heap probe(i integer) and ALTER TABLE public.probe ADD COLUMN j integer.', 'addColumn': 'j'}),
    # encoding:100
    "92ba4b7b4ac59582300192383d50caee85b9f9be4d5a50a6969becfe5cccacc0": (
        "820ce7d2e1237373060512004b19f0d397040df4cbacea4cee3d2164e918842c",
        "test_encoding('UTF8','test','abc'::bytea)", "42883", 'function test_valid_server_encoding(text) does not exist',
        {'condition': 'The encoding, description and bytea inputs are UTF8, test and the three bytes abc.'}),
    # event_trigger:241
    "7cacf6233780855be0a2088f335ad9d93eda21c0f62b5b6cb6478c3e413ddb94": (
        "e9da39d7071a4c0178caa1607c70b2f5a55ca6cef2980fdd58797aba124f918c",
        'sql_drop:test_evtrig_dropped_objects', "42P01", 'relation "dropped_objects" does not exist',
        {'condition': 'Event trigger t fires on sql_drop for DROP TABLE public.probe with no audit_tbls schema.', 'operation': 'sql_drop', 'messages': [['NOTICE', '00000', 'schema "audit_tbls" does not exist, skipping']]}),
    # join_hash:15
    "3db480c55f0d889167c05fbaec3a8b3e68041beca30cd005f8106859040979cd": (
        "4184ed30e2cf0d779a3226b2c4452303a8434bb60a38042b47d7dd448fdabf49",
        'find_hash(\'{"Node Type":"Hash"}\'::json)', "00000", '{"Node Type":"Hash"}',
        {'condition': 'The input is a JSON object whose Node Type field contains the string Hash.'}),
    # merge:580
    "0013edf0991939ecc7898493cfa4051bc24b6c7d554377564fe1d811552dfc9f": (
        "9df068c7b03430f3cc0f583f73f7753daf65f538386baa1057d1d7b1875d8d78",
        'trigger:merge_trigfunc', "00000", '1\n2',
        {'operation': 'INSERT', 'columns': [['i', 'integer']], 'messages': [['NOTICE', '00000', 'BEFORE INSERT ROW trigger row: (2)']]}),
    # plancache:146
    "19e4bebc757a6f2fc42b09faf547fbc7e0f0539a4327e476fe9d4b1ac06098f2": (
        "2a5d8e5791432548e71e8330aab16dfc2430dc7fa3b49d3acb68be295d770cdb",
        'cachebug()', "00000", '\n1\n2\n3',
        {'condition': 'The caller permits temporary table and view creation and has an empty temporary namespace.', 'tempView': 'vv', 'messages': [['NOTICE', '00000', 'table "temptable" does not exist, skipping'], ['NOTICE', '00000', '1'], ['NOTICE', '00000', '2'], ['NOTICE', '00000', '3']]}),
    # plpgsql:4029
    "2e1e7104813bb805a183657cb1946808dd7f28c2a756a47f214ed769e5f42d82": (
        "cd93d772bc877bd9bd7ac8acedad7c891ab9f7ce3368c7d5987cb3e7101c0508",
        'foreach_test(ARRAY[ROW(1,2),ROW(3,4)]::public.probe_pair[])', "00000", '',
        {'condition': 'A fresh public.probe_pair(a integer,b integer) composite supplies the array elements (1,2) and (3,4).', 'composite': True, 'messages': [['NOTICE', '00000', '(1,2)'], ['NOTICE', '00000', '(3,4)']]}),
    # stats_ext:10
    "bf83d4c82b72156d6d49dbefd8d937dda3ddaf3546895f4d617c4449cc3a16d8": (
        "96e65b770ba0a37717b7b6c5ce6bca9b5988f187f66489e815cc37149808246e",
        "check_estimated_rows('SELECT 1')", "00000", '(1,1)',
        {'condition': 'The text argument is SELECT 1.'}),
    # stats_ext:1657
    "0feac6fe464edb0b8d3baa01954ba8007f3ae58f755d52fe2380252f0ef25523": (
        "af530deb0e91d24f88dd80c73dbfa519448f1daa7ee897790cc51781d4b15018",
        'op_leak(ROW(1,2),ROW(3,4))', "00000", 't',
        {'condition': 'The two record arguments are ROW(1,2) and ROW(3,4).', 'messages': [['NOTICE', '00000', 'op_leak => (1,2), (3,4)']]}),
    # triggers:534
    "da78e5c0accc4d542a718a172cc2773715b060eebaa9f7eb406f9a7010f3e1c3": (
        "4df3dfaad68ebfce15ad23d79acc5591530f04711f0e127847b86db52ac707e8",
        'trigger:trigger_data', "00000", '1\n2',
        {'operation': 'INSERT', 'columns': [['i', 'integer']], 'messages': [['NOTICE', '00000', 'TG_NAME: t'], ['NOTICE', '00000', 'TG_WHEN: BEFORE'], ['NOTICE', '00000', 'TG_LEVEL: ROW'], ['NOTICE', '00000', 'TG_OP: INSERT'], ['NOTICE', '00000', 'TG_RELID::regclass: probe'], ['NOTICE', '00000', 'TG_RELNAME: probe'], ['NOTICE', '00000', 'TG_TABLE_NAME: probe'], ['NOTICE', '00000', 'TG_TABLE_SCHEMA: public'], ['NOTICE', '00000', 'TG_NARGS: 0'], ['NOTICE', '00000', 'TG_ARGV: []'], ['NOTICE', '00000', 'NEW: (2)']]}),
    # truncate:136
    "95ca4efef39086cc88acec718262558644b1aa54c8a6d9526f1d34c2547bcb00": (
        "1e448f01ab648c792a1143e86a5acc2069516b9e52b751c09ae4c78433cfdf01",
        'BEFORE TRUNCATE FOR EACH STATEMENT:trunctrigger', "42P01", 'relation "trunc_trigger_log" does not exist',
        {'condition': 'Trigger t fires BEFORE TRUNCATE FOR EACH STATEMENT on public.probe(i integer) without other triggers.', 'operation': 'BEFORE TRUNCATE FOR EACH STATEMENT'}),
    # copy:153
    "be21ccc50bb7e9129e12447dc2afca3914a96fe760c26ed65017cc28c6ed62f8": (
        "5bd2c6c0aa46cd54cdcdfcf7ed8527ece96886dae1c0975b48228c0fcabf005b",
        'trigger:notice_after_tab_progress_reporting', "00000", '1\n2',
        {'operation': 'INSERT', 'columns': [['i', 'integer']], 'outsideCopy': True, 'messages': [['INFO', '00000', 'progress: <NULL>']]}),
    # create_index:1005
    "90856b71749ba7d58d3dfed51cb108d235a287c42f7c4f06088701c1e845ac15": (
        "00831173881f1efccba4ffffa95bf070870e2d170c644559b9faacade373d96b",
        "create_relfilenode_part('probe','pg_class')", "00000", '\n0\noid:oid,relname:name,relfilenode:oid,relkind:"char",reltoastrelid:oid',
        {'condition': 'The text arguments are probe and pg_class. The public schema is empty.', 'createdTable': 'probe'}),
    # create_index:1018
    "d3b1a4aac5eb03e6804051ce3f9670a2d7135570cfa5154b170a49a7fc21a28f": (
        "95a4c1def32cf8ca651f3cc6c504fe76d99d9bb9e9573d18ae8e5d6de1cac4a7",
        "bool_and(state='relfilenode is unchanged') FROM compare_relfilenode_part('pg_class')", "00000", 't',
        {'condition': 'The text argument is pg_class.'}),
}
ALL = {**REVIEWED, **ADDITIONS, **EXTENDED, **{k: v[:4] for k, v in FIRINGS.items()},
       **{k: v[:4] for k, v in WITNESSES.items()}}
COLLATIONS = {
    "608d0e510a6b17b9cd7dcb76de9e2500cadf9658bfe3c1720d70718f7a7affcc",
    "4f4e1f1e2be32b9aaa9957ada2db7848fa8524578080aa6abec71637c1ca30ba",
    "829823b1365c6abfa7f762ceffc8067e78d71b55a9c99809c453d858911fc2f6",
    "5570154e97e1729c163430bc11c82a66633ab49382991c5e3ac64cec4727931b",
}
WORK_MEM = {
    "02d9feffbc73d2dfad2e2865480b726db5965e8bea9ed1c4c25d64a126abce96",
    "2eb754e1223a9b6d2a0183e9ef4e67b54773c572d99955f764db36d1b6cb8cac",
    "ae4dcbf39fe0a554c334bbe2cd88e1694138f2f9ecd1c3b4a9424035f39ebeab",
}
DIVISION_LOOP = "69e669cbc987ec9cdb9b9e92d463514708d53efde71b5b25d60b942a2ed2d81e"
DIVISION_PARAMETER = "ae4dcbf39fe0a554c334bbe2cd88e1694138f2f9ecd1c3b4a9424035f39ebeab"
SELF_COMMENT = "47b351ac710036b0bb37d642ae08e8672d97878db1ad44abd8395c28c7425071"
SKIPPED_INDEX = "d6f05d537dae56406cbb55954b78258ee23648cf166245a6ac53551fe949ac6e"

COLLATION_ROWS = '''SELECT collname,collprovider,collisdeterministic,collencoding,
       collcollate,collctype,colliculocale,collversion IS NOT DISTINCT FROM pg_collation_actual_version(oid)
    FROM pg_catalog.pg_collation
    WHERE collnamespace='public'::regnamespace AND collowner=current_user::regrole
      AND collicurules IS NULL'''
C_LOCALE = '''SELECT datlocprovider='c' AND datcollate='C' AND datctype='C'
        AND encoding=pg_char_to_encoding('UTF8') AND daticulocale IS NULL
        AND NOT EXISTS (SELECT FROM pg_collation WHERE collnamespace='public'::regnamespace)
    FROM pg_database WHERE datname=current_database()'''

NOTICES = {
    SKIPPED_INDEX: 'index "mvtest_drop_idx" does not exist, skipping',
    "3bb7ffcb43dacb6321259f3ab9e18e7ccc33aa2bb23aa6dd00b371717b2d8f14":
        "sqlstate: 42883, message: function zero_divide() does not exist",
    "b0a98f5645f6e8d747919257994aae4412559b68b191beb54b83d75196a27066":
        "message: function raise_test() does not exist",
}
MATERIALIZED = "1be4e3839a99a8aab2fda7609bc953562a656e7ebbec3b861417517c25b7d7d3"
IO_SETTING = "d8a29baffe32c6fca9a4b09c74440cb2bfcb2956b5296585afa60367788e81e5"


VALIDATED_CHECK = """SELECT count(*)=1 AND bool_and(convalidated)
    FROM pg_constraint WHERE conrelid='pg_temp.temptest'::regclass AND contype='c'"""


def check_warnings(messages, expected):
    require(len(messages) == expected["warnings"] and
            sha(json.dumps(messages, ensure_ascii=False)) == expected["warningsSha256"], messages)


def is_inline(row):
    record = ALL.get(sha(row["sql"]))
    return bool(record and record[1] is None and row["nativeNodeOrState"] == "DoStmt")


def inline_receipt(key, state, message):
    if key in WITNESSES:
        detail = dict(WITNESSES[key][-1])
        if "temporaryCheck" in detail:
            detail["validated"] = True
        if state != "00000":
            detail["primary"] = message
        return {"compileSqlstate": "00000", "executionSqlstate": state, **detail}
    if key in COLLATIONS:
        return {"compileSqlstate": "00000", "executionSqlstate": state, "collation": message}
    if key == DIVISION_LOOP:
        return {"compileSqlstate": "00000", "executionSqlstate": state, "handled": "22012", "notices": 10}
    if state == "00000":
        return {"compileSqlstate": "00000", "executionSqlstate": state, "effective_io_concurrency": message}
    return {"compileSqlstate": "00000", "executionSqlstate": state, "primary": message}


def probe(conn, text, contract, expected):
    """Check the precise missing object or confirmed setting on each spelling."""
    import psycopg
    k = sha(text)
    printed = sha(text[:-1]) if text.endswith(";") else None
    matches = [(key, v) for key, v in ALL.items() if (k == key or printed == v[0]) and v[1] is None]
    require(len(matches) == 1, "unreviewed PL/pgSQL command")
    key, (_, _, state, primary) = matches[0]
    require(expected == state and (contract["status"] == "valid" if state == "00000" else
            contract["diagnostic"]["code"] == "postgresql." + state), contract)
    require(conn.info.server_version == 160015 and conn.autocommit and
            conn.execute(CLEAN, prepare=False).fetchone() == (True,), "unexpected native environment")
    previous = conn.execute("SHOW effective_io_concurrency").fetchone()
    if key in COLLATIONS:
        require(conn.execute(C_LOCALE).fetchone() == (True,), "unexpected database locale or public collations")
    notices = []

    detail = WITNESSES[key][-1] if key in WITNESSES else {}

    def capture(diag):
        if "warnings" in detail:
            notices.append((diag.severity_nonlocalized, diag.sqlstate, diag.message_primary))
        else:
            notices.append((diag.sqlstate, diag.message_primary))

    conn.add_notice_handler(capture)
    try:
        with conn.transaction(force_rollback=True):
            conn.execute("SET LOCAL statement_timeout = '3s'")
            conn.execute(text, prepare=True)
            require(state == "00000", ("unexpected DO completion", k))
            if key in COLLATIONS:
                name, provider, _, _, *_ = primary.split("|")
                expected_row = ((name, "i", True, -1, None, None, "C", True) if provider == "i"
                                else (name, "c", True, 6, "C", "C", None, True))
                require(conn.execute(COLLATION_ROWS).fetchall() == [expected_row], ("wrong collation", k))
            elif key == DIVISION_LOOP:
                require(notices == [("00000", "caught division by zero")] * 10, notices)
            elif "warnings" in detail:
                check_warnings(notices, detail)
            elif "temporaryCheck" in detail:
                require(conn.execute(VALIDATED_CHECK).fetchone() == (True,), ("missing CHECK", k))
            elif "serverEncoding" in detail:
                require(conn.execute("SHOW server_encoding").fetchone() == (detail["serverEncoding"],),
                        ("unexpected encoding", k))
            else:
                require(key == IO_SETTING and conn.execute("SHOW effective_io_concurrency").fetchone() == (primary,),
                        ("unexpected setting", k))
    except psycopg.Error as exc:
        if detail.get("withoutDetail"):
            require(exc.diag.message_detail is None, ("unexpected DETAIL", k))
        require((exc.sqlstate, exc.diag.message_primary) == (state, primary),
                (k, exc.sqlstate, exc.diag.message_primary, state, primary))
    finally:
        conn.remove_notice_handler(capture)
    if key in COLLATIONS:
        require(conn.execute(C_LOCALE).fetchone() == (True,), "collation survived rollback")
    require(conn.execute("SHOW effective_io_concurrency").fetchone() == previous, "leaked SET")
    return {"initialInline": inline_receipt(key, state, primary)}


def validate(receipt, row):
    rendered, invocation, state, primary = ALL[sha(row["sql"])]
    require(is_inline(row) and invocation is None and row["canonical"].endswith(";") and
            sha(row["canonical"][:-1]) == rendered and
            receipt["sourceSqlstate"] == receipt["canonicalSqlstate"] == state and
            receipt.get("initialInline") == inline_receipt(sha(row["sql"]), state, primary), "changed DO execution comparison")


CLEAN = """SELECT current_database()='postgres' AND current_setting('port')='5432'
    AND current_user='sqlean_test' AND current_setting('is_superuser')='on'
    AND current_setting('check_function_bodies')='on'
    AND current_setting('standard_conforming_strings')='on'
    AND current_setting('server_version_num')='160015'
    AND NOT EXISTS (SELECT FROM pg_foreign_data_wrapper)
    AND NOT EXISTS (SELECT FROM pg_foreign_server)
    AND NOT EXISTS (SELECT FROM pg_roles WHERE rolname='regress_priv_group2')
    AND NOT EXISTS (SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)
    AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)"""


def descriptor(columns):
    return ", ".join(f'"{name}" {kind}' for name, kind in columns)


def witness_details(key):
    detail = dict(WITNESSES[key][-1])
    operation = detail.pop("operation", None)
    if operation == "table_rewrite":
        detail.update(firing=operation, condition="A table_rewrite event trigger t fires on ALTER TABLE "
                      "public.probe ALTER COLUMN i TYPE bigint for an ordinary integer column.")
    elif operation in ("ddl_command_end", "sql_drop", "BEFORE TRUNCATE FOR EACH STATEMENT"):
        detail["firing"] = operation
    elif operation:
        require(operation in ("INSERT", "UPDATE", "DELETE"), operation)
        columns = detail["columns"]
        detail["firing"] = "BEFORE " + operation + " FOR EACH ROW"
        if operation == "UPDATE":
            values = "Each OLD field is 1 and each NEW field is 2."
        elif operation == "DELETE":
            values = "Each OLD field is 1."
        else:
            values = "Each NEW field is " + {"integer": "2", "text": "'bb'", "date": "DATE '2006-02-10'"}[columns[0][1]] + "."
        detail["condition"] = ("Trigger t " + detail["firing"] + " on a fresh public.probe(" + descriptor(columns)
                               + "), without trigger arguments, other triggers or transition tables. " + values)
        if detail.get("outsideCopy"):
            detail["condition"] += " The top-level statement is INSERT, with no active COPY."
    if "warnings" not in detail:
        detail.setdefault("messages", [])
    return detail


def witness_commands(expected):
    invocation = expected["invocation"]
    if "firing" not in expected:
        commands = ["SELECT " + invocation]
        if expected.get("composite"):
            commands.insert(0, "CREATE TYPE public.probe_pair AS (a integer,b integer)")
        if expected.get("settings"):
            commands.extend(["SHOW enable_seqscan", "SHOW enable_bitmapscan"])
        if "dropTable" in expected:
            commands.append("SELECT to_regclass('pg_temp.t1') IS NULL")
        if "addColumn" in expected:
            commands.insert(0, "CREATE TABLE public.probe(i integer)")
            commands.append("SELECT count(j) FROM probe")
        if "createdTable" in expected:
            commands.extend(["SELECT count(*) FROM probe",
                             "SELECT string_agg(attname||':'||atttypid::regtype,',' ORDER BY attnum) "
                             "FROM pg_attribute WHERE attrelid='probe'::regclass AND attnum>0"])
        if "tempView" in expected:
            commands.append("SELECT * FROM vv ORDER BY f1")
        return commands
    kind, name = invocation.split(":")
    if kind == "table_rewrite":
        return ["CREATE TABLE public.probe(i integer)",
                f"CREATE EVENT TRIGGER t ON table_rewrite EXECUTE FUNCTION {name}()",
                "SELECT 'firing'", "ALTER TABLE probe ALTER COLUMN i TYPE bigint"]
    if kind in ("ddl_command_end", "sql_drop"):
        setup = ["CREATE TABLE public.probe(i integer)"] if kind == "sql_drop" else []
        return setup + [f"CREATE EVENT TRIGGER t ON {kind} EXECUTE FUNCTION {name}()", "SELECT 'firing'",
                        "DROP TABLE public.probe" if kind == "sql_drop" else "CREATE TABLE public.probe(i integer)"]
    if kind == "BEFORE TRUNCATE FOR EACH STATEMENT":
        return ["CREATE TABLE public.probe(i integer)",
                f"CREATE TRIGGER t BEFORE TRUNCATE ON probe FOR EACH STATEMENT EXECUTE FUNCTION {name}()",
                "SELECT 'firing'", "TRUNCATE public.probe"]
    columns = expected["columns"]
    event = expected["firing"].split()[1]
    commands = [f"CREATE TABLE public.probe({descriptor(columns)})"]
    if event != "INSERT":
        commands.append("INSERT INTO probe VALUES(" + ",".join("1" for _ in columns) + ")")
    inputs = {"integer": "2", "text": "'bb'", "date": "DATE '2006-02-10'"}
    commands.extend([f"CREATE TRIGGER t BEFORE {event} ON probe FOR EACH ROW EXECUTE FUNCTION {name}()",
                     "SELECT 'firing'",
                     {"UPDATE": "UPDATE probe SET " + ",".join(f'"{n}"=2' for n, _ in columns),
                      "DELETE": "DELETE FROM probe",
                      "INSERT": "INSERT INTO probe VALUES(" + ",".join(inputs[t] for _, t in columns) + ")"}[event],
                     "SELECT count(*) FROM probe", "SELECT * FROM probe"])
    return commands


def expected_receipt(key):
    rendered, invocation, state, value = ALL[key]
    report = {"sourceSqlstate": state, "canonicalSqlstate": state, "invocation": invocation,
              "canonicalSha256": rendered}
    if state == "00000":
        report["rows"] = value.split("\n")
        if key == DIVISION_LOOP:
            report.update(rows=[], handled="22012", notices=10)
        if key == DIVISION_PARAMETER:
            report["zeroArgumentSqlstate"] = "22012"
        if key in NOTICES:
            report["noticePrefix"] = NOTICES[key]
    else:
        report["primary"] = value
    if key in WITNESSES:
        report.update(witness_details(key))
        if report.get("firing") == "table_rewrite" or (not invocation and state == "00000" and not value):
            report["rows"] = []
        if "dropTable" in report:
            report["rows"].append("t")
        return report
    if invocation and invocation.startswith("trigger:"):
        report["firing"] = "BEFORE INSERT FOR EACH ROW"
    if key in FIRINGS:
        kind, _ = invocation.split(":")
        cols, inputs, notices = FIRINGS[key][4:]
        report.update(columns=cols, notices=notices)
        if kind == "trigger":
            report["insertValues"] = inputs
        else:
            report.update(firing=kind, rows=[])
    return report


def compare_polymorphic(pg, text, expected):
    """Register each specialization independently and check rows and OUT descriptors."""
    for call in expected["calls"]:
        setup = "CREATE TYPE public.probe_metal AS ENUM ('silver','gold');" if ENUM in call["types"] else ""
        invocation = call["invocation"]
        sql = f"""BEGIN; SET LOCAL statement_timeout='3s'; {text};
            SELECT 'created'; {setup} SELECT {invocation};
            CREATE TEMP VIEW observed AS SELECT * FROM {invocation};
            SELECT attname, format_type(atttypid, atttypmod) FROM pg_attribute
              WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum;
            ROLLBACK;"""
        result = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                                input=sql, capture_output=True, text=True, timeout=10)
        messages = re.findall(r"^(NOTICE|WARNING|INFO):  (\w+): (.*)$", result.stderr, re.M)
        fields = ["|".join(col) for col in call["fields"]]
        require(result.returncode == 0 and result.stdout.splitlines() == ["created", *expected["rows"], *fields]
                and [list(m) for m in messages] == expected["messages"], (call, result.stdout, result.stderr))


def compare_pair(pg, source, canonical):
    """Guard both spellings before executing either. Check the stage at failure."""
    key = sha(source)
    rendered, invocation, state, primary = ALL[key]
    require(canonical.endswith(";") and sha(canonical[:-1]) == rendered, ("changed rendering", key))
    expected = expected_receipt(key)
    if key in COLLATIONS:
        require(native(pg, C_LOCALE) == "t", "unexpected database locale or public collations")
    if key in WORK_MEM:
        require(native(pg, "SHOW work_mem") == "4MB", "unexpected initial work_mem")
    if "walLevel" in expected:
        require(native(pg, "SHOW wal_level") == expected["walLevel"], "unexpected WAL level")
    if "strictOid" in expected:
        identity = int(expected["strictOid"])
        check = f"SELECT proisstrict AND proname='pg_terminate_backend' FROM pg_proc WHERE oid={identity}"
        require(native(pg, check) == "t", "unexpected backend function")
    if "serverEncoding" in expected:
        require(native(pg, "SHOW server_encoding") == expected["serverEncoding"], "wrong server encoding")
    for text in (source, canonical):
        if key in POLYMORPHIC:
            compare_polymorphic(pg, text, expected)
            continue
        commands = ["BEGIN", "SET LOCAL statement_timeout = '3s'", text]
        if "temporaryCheck" in expected:
            commands.append(VALIDATED_CHECK)
        markers = []
        if "tempNamespace" in expected:
            commands.append("SELECT pg_my_temp_schema()=0")
            markers.append("t")
        if invocation:
            commands.append("SELECT 'created'")
            markers.append("created")
            if key in WITNESSES:
                commands.extend(witness_commands(expected))
                if "firing" in expected:
                    markers.append("firing")
            elif "firing" in expected:
                kind, name = invocation.split(":")
                if kind == "trigger":
                    fields = descriptor(expected.get("columns", [["i", "integer"]]))
                    values = ",".join(expected.get("insertValues", ["1"]))
                    commands.extend([f"CREATE TABLE public.probe({fields})",
                                     f"CREATE TRIGGER t BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION {name}()",
                                     "SELECT 'firing'", f"INSERT INTO probe VALUES({values})",
                                     "SELECT count(*) FROM probe", "SELECT * FROM probe"])
                else:
                    require(kind in ("sql_drop", "ddl_command_end"), kind)
                    if kind == "sql_drop":
                        commands.append("CREATE TABLE probe(i integer)")
                    commands.extend([f"CREATE EVENT TRIGGER t ON {kind} EXECUTE FUNCTION {name}()",
                                     "SELECT 'firing'",
                                     "DROP TABLE probe" if kind == "sql_drop" else "CREATE TABLE probe(i integer)"])
                markers.append("firing")
            else:
                commands.append("SELECT " + invocation)
        if key in COLLATIONS:
            commands.append(COLLATION_ROWS)
        if key in WORK_MEM:
            commands.append("SHOW work_mem")
        if key == SELF_COMMENT:
            commands.append("SELECT obj_description('unreserved_test()'::regprocedure, 'pg_proc')")
        if key == IO_SETTING:
            commands.append("SHOW effective_io_concurrency")
        if key == MATERIALIZED:
            commands.append("SELECT relname,relispopulated FROM pg_class "
                            "WHERE relname IN ('mvtest1','mvtest2') ORDER BY relname")
        commands.append("ROLLBACK")
        options = ["-P", "null=<NULL>"] if key in FIRINGS or key in WITNESSES else []
        result = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose", *options],
                                input=";\n".join(commands) + ";\n", capture_output=True, text=True, timeout=10)
        match = re.search(r"^ERROR:  (\w+): (.*)$", result.stderr, re.M)
        if key in WITNESSES:
            messages = re.findall(r"^(NOTICE|WARNING|INFO):  (\w+): (.*)$", result.stderr, re.M)
            if "warnings" in expected:
                check_warnings(messages, expected)
            else:
                require([list(m) for m in messages] == expected["messages"], (key, messages, expected))
            if expected.get("withoutDetail"):
                require(not re.search(r"^DETAIL:", result.stderr, re.M), (key, result.stderr))
        if key in FIRINGS:
            notices = re.findall(r"^NOTICE:  00000: (.*)$", result.stderr, re.M)
            require(notices == expected["notices"], (key, notices, expected))
        if state == "00000":
            require(result.returncode == 0 and not match and result.stdout.splitlines() == markers + expected["rows"],
                    (key, result.stdout, result.stderr))
            if key == DIVISION_LOOP:
                notices = re.findall(r"^NOTICE:  00000: (.*)$", result.stderr, re.M)
                require(notices == ["caught division by zero"] * 10, notices)
            if key == DIVISION_PARAMETER:
                native(pg, "BEGIN; " + text + "; SELECT myfunc(0); ROLLBACK", expected["zeroArgumentSqlstate"])
            if key in NOTICES:
                notices = re.findall(r"^NOTICE:  00000: (.*)$", result.stderr, re.M)
                require(len(notices) == 1 and notices[0].startswith(NOTICES[key]), (key, notices))
        else:
            require(result.returncode and match and match.groups() == (state, primary) and
                    result.stdout.splitlines() == markers, (key, result.stdout, result.stderr))
    return expected


def check_body(result, record):
    _, invocation, state, _ = record
    key = next((k for k, v in FIRINGS.items() if v[:4] == record), None)
    require(result.get("externalConditions"), result)
    if state == "00000":
        require(result["status"] == "valid" and result["evidence"] == "declarative-derivation", result)
    else:
        require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + state, result)
    witness = next((k for k, v in WITNESSES.items() if v[:4] == record), None)
    if witness is not None and invocation:
        require(result["externalConditions"][1:2] == [witness_details(witness)["condition"]], (witness, result))
    elif invocation and invocation.startswith("trigger:"):
        require(any("BEFORE INSERT row trigger" in condition and "public.probe" in condition
                    and "no transition tables" in condition for condition in result["externalConditions"]), result)
    if key in FIRINGS:
        firing = expected_receipt(key)
        if invocation.startswith("trigger:") and state == "00000":
            expected = "BEFORE INSERT FOR EACH ROW on public.probe with exactly these nullable columns (" + descriptor(firing["columns"]) + ")."
            require(result["externalConditions"][-1].startswith(expected), (key, result))
        elif state == "00000":
            require(firing["firing"] in result["externalConditions"][-1], (key, result))
    if invocation:
        require(result["stage"] == "plpgsql-body" and result["creationAssurance"]["status"] == "valid", result)


# The wrapper query now has a static tuple descriptor even without the
# initial backend assumptions. Reading the slot still has the independently
# pinned first-use outcome 55000 under wal_level=replica.
SLOT_WRAPPER = "e7c078e596aa243733275505a85f5b2a2c7d7fd0bb6e4b1e96917464141f6c2a"


# The selected division handler returns. The empty catalog proves the
# body, while the separate native invocation must still return its message.
CAUGHT_DIVISION = "5784f2f2f74527d08978a86f880f17e51c2f3235335af6fdd9be55547bbde264"


# Pin each explicit-snapshot decision to the reviewed bytes, including
# controls where missing event metadata must still defer the firing.
ENTRY_FACTS = {
    IO_SETTING: ("00000", {"closedEntry": {"stage": "inline-entry", "action": "prefetch-setting",
                                          "requested": 50, "caughtIfRejected": "22023", "sqlstate": None}}),
    ENTRY_PINS["arrays", 454]: ("54000", {"arrayLowerBound": -2147483648, "arrayTarget": 2147483647,
                                         "requiredElements": 4294967296}),
    ENTRY_PINS["create_index", 511]: ("00000", {"readOnlySpiFunctionOid": 2943, "returnedBoolean": True,
                                               "functionVolatility": "immutable"}),
    ENTRY_PINS["object_address", 67]: ("00000", {"addressCallCount": 6, "addressHandling": "22023"}),
    ENTRY_PINS["object_address", 89]: ("00000", {"addressCallCount": 204, "addressHandling": "ordinary-errors"}),
    ENTRY_PINS["plpgsql", 3640]: ("00000", {"caughtSqlstate": "22004", "returnedInteger": 1}),
    ENTRY_PINS["plpgsql", 3820]: ("00000", {"caughtSqlstate": "22012", "noticeExecutions": 10}),
    ENTRY_PINS["plpgsql", 4270]: ("00000", {"resultSource": "PG_ROUTINE_OID", "resultTypeOid": 2202}),
}
EVENT_FACTS = {
    ENTRY_PINS["test_ddl_deparse", 3]: ("event-lookup", "ddl_command_end"),
    ENTRY_PINS["event_trigger", 241]: ("event-lookup", "sql_drop"),
    ENTRY_PINS["event_trigger", 289]: ("event-trigger", "sql_drop"),
    ENTRY_PINS["event_trigger", 308]: ("event-trigger", "ddl_command_end"),
    ENTRY_PINS["event_trigger", 354]: ("event-trigger", "sql_drop"),
    ENTRY_PINS["event_trigger", 421]: ("event-trigger", "table_rewrite"),
}


SETTING_STACK = {
    "02d9feffbc73d2dfad2e2865480b726db5965e8bea9ed1c4c25d64a126abce96": (True, False),
    "2eb754e1223a9b6d2a0183e9ef4e67b54773c572d99955f764db36d1b6cb8cac": (False, False),
    "ae4dcbf39fe0a554c334bbe2cd88e1694138f2f9ecd1c3b4a9424035f39ebeab": (False, True),
}


def check_trigger_fallthrough(result, *, compact=False):
    require(result["stage"] == "plpgsql-body" and result["status"] == "invalid" and
            result["profile"] == "sqlean-pg16-routine-body-v0.1" and result["evidence"] == "none" and
            result["diagnostic"]["code"] == "postgresql.2F005" and "staticContract" not in result, result)
    if not compact:
        require(result["triggerFallthrough"] == dict(stage="trigger-firing", scope="every-entry",
                sqlstate="2F005", control=[], frameUnchanged=True) and result["externalConditions"] and
                "triggerInvocationChecked" not in result, result)


# Compact server commands have wrappers and any ALTER target installed.
# The fresh instance has neither. Retain separate results for the two contexts.
INLINE_CATALOG = {
    "40ba7195aa58658e1ba2940e3f7e14a54066d44384c48cf444fdee9f940550a9": None,
    "7524cf781862e8cfe4577e6df3ec81599f42fdb7f9a10480a537f4f08d794aa5": None,
    "34aa19805f40f199856b3d997b7f714780c09019646714afe645555975a4d250": None,
    "8046deca2a51eab5c16030691c8a39f4f67a679873754beeaf20b7754421af86": None,
    "608d0e510a6b17b9cd7dcb76de9e2500cadf9658bfe3c1720d70718f7a7affcc": None,
    "4f4e1f1e2be32b9aaa9957ada2db7848fa8524578080aa6abec71637c1ca30ba": None,
    "829823b1365c6abfa7f762ceffc8067e78d71b55a9c99809c453d858911fc2f6": None,
    "5570154e97e1729c163430bc11c82a66633ab49382991c5e3ac64cec4727931b": None,
    "ce15033ce41385493032efa5cc8bec4013c1c5b4bae85537c2e9f8f10c1a3159": "42704",
    "cdd03790743153ae6ca804f0fc2310195e70bf565a3ccbcc66c17f680368eca4": "42P01",
    "f1c7de64a40604dd497ddedaa7ec7548b45d198b9b46e140ea71653471318e70": None,
}


INLINE_LOOKUPS = {
    "e04cdab3a402a5ec3cad418276a9d5964d8aa7fb52524726c1cb5a3cea737f15": ("cast-target", "42704"),
    "72c04dadc0f18624d283585dfc1fec57c450d801ab843f57a164a04c760fb9bb": ("cast-target", "42704"),
    "a6a7c1dbda7ac0075f590b188c6f32ebc2e7bb0dcc2baf5590ca16a343cc4599": ("range-argument", "42883"),
    "5b9bb1fc6f2ed35ff9b6db099106cc6d0df4f0c3430eef6f2b66da27d1fa778f": ("named-argument", "42883"),
}


def check_explicit_body(key, result, *, compact=False):
    from plpgsql_body_context import symbolic_body
    result = symbolic_body(result)
    if key in INLINE_LOOKUPS:
        rule, state = INLINE_LOOKUPS[key]
        lookup = result["bodyLookup"]
        require(lookup["stage"] == "plpgsql-first-use" and lookup["rule"] == rule
                and result["status"] == "invalid" and ALL[key][2] == state
                and result["diagnostic"]["code"] == "postgresql." + state, (key, result))
        return
    if key == "d7947da87544abe3ae6c3897bb62ed2a35426d5d31669b969218210cbc59053f":
        require(result["status"] == "valid" and result["evidence"] == "declarative-derivation" and
                result.get("diagnostic") is None and ALL[key][2] == "00000", (key, result))
        if not compact:
            action = result["inlineType"]
            require(action["entryObservation"]["xpathEvaluated"] and result["externalConditions"], action)
        return
    if key in INLINE_CATALOG:
        issue = INLINE_CATALOG[key]
        require(result["status"] == ("invalid" if issue else "valid") and
                result["evidence"] == ("none" if issue else "declarative-derivation") and
                (result.get("diagnostic") or {}).get("code") == ("postgresql." + issue if issue else None),
                (key, result))
        if not compact:
            require(result["inlineTransition"]["sqlstate"] == issue and result["externalConditions"], result)
        return
    # All named entries here succeeded under the bootstrap role. Only
    # the LEAKPROOF declaration still needs elevated creation privileges.
    if ALL[key][1]:
        from check_plpgsql_creation_actions_cli import inspect_creation
        created = result["creationAssurance"]
        if key == "77d7dde133b1148ce1e62a5be4f3a0eb58409576b7619657e4a3e639098e2935":
            from check_plpgsql_signature_actions_cli import inspect_action
            require(inspect_action(created, 4215) == "postgresql.42501", (key, created))
        else:
            require(created["status"] == "valid" and inspect_creation(created), (key, created))
    if key in ANONYMOUS:
        require(result["stage"] == "plpgsql-body" and result["status"] == "valid" and
                result["evidence"] == "declarative-derivation" and result.get("diagnostic") is None and
                result["profile"] == "sqlean-pg16-routine-body-v0.1" and
                result["recordAlternatives"] == ANONYMOUS[key] and "staticContract" not in result and
                (compact or result["externalConditions"]), (key, result))
        return
    if key in UNIVERSAL:
        require(key in POLYMORPHIC, result)
        check_return(key, result, compact=compact)
        return
    if key == "da9bbf476bba975f6848b1378235d02a0b290cb23d54413c26ab86dc3c24102d":
        # In the initial database the reviewed matrix supplies the rank.
        # The explicit declaration alone has three possible first errors.
        require(ALL[key][2] == "42804" and result["stage"] == "plpgsql-body" and
                result["profile"] == "sqlean-pg16-routine-body-v0.1" and
                result["status"] == "invalid" and result["evidence"] == "none" and
                result["diagnostic"]["code"] == "plpgsql_foreach_rejection" and
                "staticContract" not in result, (key, result))
        if not compact:
            require(result["externalConditions"] and "foreachInvocation" not in result and
                    result["foreachRejection"] == dict(target="integer", slice=1,
                        scope="every-array", stage="function-invocation", iterations=0,
                        notices=[], possibleSqlstates=["22004", "2202E", "42804"]), result)
        return
    if ALL[key][2] == "2F005" and (ALL[key][1] or "").startswith("trigger:"):
        check_trigger_fallthrough(result, compact=compact)
        return
    if key in SETTING_STACK and not compact:
        local, divide = SETTING_STACK[key]
        settings = result["routineSettings"]
        require(settings["scope"] == "function-body" and settings["entry"] == "1MB"
                and settings["result"] == "2MB" and settings["division"] == divide
                and settings["restoredOnReturn"] == local and not settings["argumentSupplied"]
                and settings["onCommit"] == ({"caller": "onCommit"} if local else {"value": "2MB"})
                and settings["onRollback"] == {"caller": "onRollback"}, (key, settings))
    if key in ENTRY_FACTS or key in EVENT_FACTS:
        routine = bool(ALL[key][1])
        require(result.get("stage") == ("plpgsql-body" if routine else None) and
                result["profile"] == ("sqlean-pg16-routine-body-v0.1" if routine else "sqlean-pg16-plpgsql-block-v0.1"),
                (key, result))
        if key in EVENT_FACTS:
            kind, event = EVENT_FACTS[key]
            reason = "function_signature" if event == "table_rewrite" else "table_function_descriptor"
            require(result["status"] == "unsupported" and result["diagnostic"]["code"] == reason and
                    result["evidence"] == "none", (key, result))
            if not compact:
                fact = result["staticContract"]
                require(fact["kind"] == kind and fact["eventTriggerInvocation"]["event"] == event and
                        fact["stage"] == "trigger-firing" and fact["conditions"] and fact["obligations"], (key, fact))
            return
        state, facts = ENTRY_FACTS[key]
        require(ALL[key][2] == state, (key, state))
        if state == "00000":
            require(result["status"] == "valid" and result.get("diagnostic") is None and
                    result["evidence"] == "declarative-derivation", (key, result))
        else:
            require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + state and
                    result["evidence"] == "none", (key, result))
        if not compact:
            require(all(result[k] == v for k, v in facts.items()) and result["externalConditions"], (key, result))
        return
    if key in (SLOT_WRAPPER, CAUGHT_DIVISION) or key in SETTING_STACK:
        expected = "55000" if key == SLOT_WRAPPER else "00000"
        require(result["status"] == "valid" and result["stage"] == "plpgsql-body" and
                result["profile"] == "sqlean-pg16-routine-body-v0.1" and
                result.get("diagnostic") is None and result["evidence"] == "declarative-derivation" and
                ALL[key][2] == expected,
                (key, result))
    else:
        require(result["status"] == "unsupported", (key, result))


# These inline blocks need an application type to compile. The
# fresh database cannot install it. Recheck the two contexts separately.
INLINE_LOCAL_TYPES = {
    "686596d912b6796b6acafab3cbd8a338377e8f774dd946cc5f61e976b9105443": None,
    "60392a413ebcd9181e3274ee25b7d1491972ac3fb5e1c3e7903fb4e3aa37e0aa": "42804",
    "ac7489b9e9cdd7886568fa43d1469c49e84f88220e5b432278f8cb8ff16f7350": "42804",
    "b0043a6c4b94bff03ee92fbac67ccf058820ee7555ac7300e58d184df1f4f1a1": None,
    "a207b44da9803b8a6761ec89c1e32b6e6bd0ab8942cfc02e304ad13132356923": "23514",
    "6a8a75289923f7883f756ff0d3d64a0411ed71e72d34f5582417bf9c73f3826b": None,
    "ac7e029f61c768877a8de8d062db45794232cdfe0732f625572d476c5758d7f5": "23514",
}


SIGNATURE_SITES = {("src/test/regress/sql/expressions.sql", line) for line in (155, 228, 265)}


def signature_entries(rows, *, required=False):
    """Count supplied-domain certificates separately from stock first use."""
    entries = []
    seen = set()
    for row in rows:
        pair = row["initialBodyContract"]
        if not any("signatureEntry" in body for body in pair.values()):
            continue
        key = row["source"], row["line"]
        native = row["nativeDefinition"]
        require(key in SIGNATURE_SITES and key not in seen and "initialBodyReplay" not in row
                and native["stage"] == "create" and native["sourceSqlstate"] == native["canonicalSqlstate"] == "42704"
                and pair["source"] == pair["canonical"], ("unexpected supplied-domain entry", key))
        for body in pair.values():
            caller = signature_caller(body, compact=True)
            require(body["status"] == "valid" and caller["status"] == "unsupported"
                    and caller["diagnostic"]["code"] == "routine_signature"
                    and body["creationAssurance"] == {"stage": "plpgsql-creation", "status": "invalid"},
                    ("changed signature prerequisites", key))
        entries.append(dict(source=row["source"], line=row["line"], sqlSha256=row["sqlSha256"],
                            canonicalSha256=native["canonicalSha256"], initialCreationSqlstate="42704",
                            signatureEntry=pair["source"]["signatureEntry"]))
        seen.add(key)
    # Historical reports predate this field. New runs must contain the full cohort.
    require(seen == SIGNATURE_SITES or (not required and not seen), ("incomplete signature entries", seen))
    return entries


def stock_caller(body, *, compact=False):
    """Recover the unresolved stock call after validating any supplied context."""
    if "installedBody" in body:
        return installed_caller(body, compact=compact)
    if "argumentEntry" in body:
        return argument_caller(body, compact=compact)
    if "compositeReturn" in body:
        require("signatureEntry" not in body, "conflicting PL entry contexts")
        return composite_caller(body, compact=compact)
    return signature_caller(body, compact=compact)


COMPOSITE_SITES = {
    ("src/test/regress/sql/create_view.sql", 576),
    *((delayed.PL, n) for n in (1490, 1502, 2876, 3054, 3086, 3098, 3110, 3119,
                                3128, 3162, 3178, 3187, 3881, 3893, 3906)),
    ("src/test/regress/sql/rangefuncs.sql", 185),
    ("src/test/regress/sql/rangefuncs.sql", 237),
}


def composite_entries(rows, *, required=False):
    """Cross-check a separate public composite installation against the independent call."""
    entries, seen = [], set()
    for row in rows:
        pair = row["initialBodyContract"]
        if not any("compositeReturn" in body for body in pair.values()):
            continue
        key = row["source"], row["line"]
        native = row["nativeDefinition"]
        context = row["emptyCatalogContract"]["bodyContext"]
        require(key in COMPOSITE_SITES and key not in seen and "initialBodyReplay" not in row
                and native["stage"] == "create" and native["sourceSqlstate"] == native["canonicalSqlstate"] == "42704"
                and context["site"] == "row" and context["kind"] == "row-result"
                and same(pair["source"], pair["canonical"]), ("unexpected composite entry", key))
        for body in pair.values():
            prior = stock_caller(body, compact=True)
            require(prior["status"] == "unsupported" and prior["diagnostic"] == context["priorDiagnostic"]
                    and body["creationAssurance"] == {"stage": "plpgsql-creation", "status": "invalid"}
                    and same(context["facts"], body["compositeReturn"])
                    and body["status"] == row["emptyCatalogContract"]["status"],
                    ("changed composite caller or result", key))
        entries.append(dict(source=row["source"], line=row["line"], sqlSha256=row["sqlSha256"],
                            canonicalSha256=native["canonicalSha256"], initialCreationSqlstate="42704",
                            compositeReturn=pair["source"]["compositeReturn"]))
        seen.add(key)
    require(seen == COMPOSITE_SITES or (not required and not seen), ("incomplete composite returns", seen))
    return entries


ARGUMENT_SITES = {
    ("src/test/modules/test_custom_types/sql/test_custom_types.sql", 26),
    *((f"src/test/regress/sql/{file}.sql", line)
      for file, lines in (("aggregates", [1010, 1032, 1043]), ("case", [206, 226, 233]),
                          ("copy2", [384]), ("domain", [564, 572, 580, 728, 748]),
                          ("enum", [238]), ("expressions", [165]), ("plpgsql", [4099]))
      for line in lines),
}


def argument_entries(rows, *, required=False):
    """Match each installation to the independent call over evaluated inputs."""
    entries, seen = [], set()
    for row in rows:
        pair = row["initialBodyContract"]
        if not any("argumentEntry" in body for body in pair.values()):
            continue
        key = row["source"], row["line"]
        native = row["nativeDefinition"]
        context = row["emptyCatalogContract"]["bodyContext"]
        require(key in ARGUMENT_SITES and key not in seen and "initialBodyReplay" not in row
                and native["stage"] == "create" and native["sourceSqlstate"] == native["canonicalSqlstate"] == "42704"
                and context["site"] == "argument" and set(pair) == {"source", "canonical"}
                and same(pair["source"], pair["canonical"]), ("unexpected argument entry", key))
        facts = context["facts"]
        kind = "domain" if "binding" in facts else "composite" if "fields" in facts else "scalar"
        for body in pair.values():
            prior = argument_caller(body, compact=True)
            require(prior["status"] == "unsupported" and prior["diagnostic"] == context["priorDiagnostic"]
                    and body["creationAssurance"] == {"stage": "plpgsql-creation", "status": "invalid"}
                    and context["kind"] == kind + "-input" and same(facts, body["argumentEntry"])
                    and body["status"] == row["emptyCatalogContract"]["status"] == "valid",
                    ("changed argument caller or result", key))
        entries.append(dict(source=row["source"], line=row["line"], sqlSha256=row["sqlSha256"],
                            canonicalSha256=native["canonicalSha256"], initialCreationSqlstate="42704",
                            argumentEntry=facts))
        seen.add(key)
    require(seen == ARGUMENT_SITES or (not required and not seen), ("incomplete argument entries", seen))
    return entries


def check_replay(rows, *, require_signatures=False, require_composites=False, require_arguments=False,
                 require_installed=False):
    """Bind the additional body comparisons to both SQL forms and entry outcomes."""
    from plpgsql_body_context import symbolic_body
    # This gate compares the pre-specialization obligation with the initial
    # first use. The independent body-context gate checks the selected answers.
    composite_entries(rows, required=require_composites)
    argument_entries(rows, required=require_arguments)
    installed_entries(rows, required=require_installed)
    rows = [dict(r, emptyCatalogContract=symbolic_body(r["emptyCatalogContract"])) for r in rows]
    pl_stock.validate(rows)
    signature_entries(rows, required=require_signatures)
    pinned = set(ENTRY_PINS.values()) | {IO_SETTING}
    require(ENTRY_FACTS.keys() | EVENT_FACTS.keys() == pinned and pinned <= ALL.keys(),
            "unmatched explicit PL/pgSQL checks")
    seen = Counter()
    counts = Counter()
    for row in rows:
        key = row["sqlSha256"]
        old = row["emptyCatalogContract"]["status"]
        reports = row["initialBodyContract"]
        fields = ("stage", "profile", "status", "diagnostic", "evidence")
        require(set(reports) == {"source", "canonical"} and
                all(reports["source"].get(k) == reports["canonical"].get(k) for k in fields),
                ("body changed on rendering", key, reports))
        for form in ("source", "canonical"):
            counts[form + "/" + reports[form]["status"]] += 1
        origin = row["source"], row["line"]
        if origin in delayed.CASES:
            require(key not in ALL and key not in pl_stock.REVIEWED and old == "unsupported", key)
            delayed.verify_row(origin, row)
            continue
        if key in pl_stock.REVIEWED:
            require(key not in ALL, ("static binding counted as first use", key))
            continue
        if "installedBody" in reports["source"]:
            reports = {k: installed_caller(v, compact=True) for k, v in reports.items()}
        if origin == ("src/test/regress/sql/object_address.sql", 36):
            # The initial catalog cannot install the definition. The explicit
            # schema judges the body independently for all possible entries.
            check_trigger_fallthrough(row["emptyCatalogContract"], compact=True)
            require(key not in ALL and "initialBodyReplay" not in row and all(
                r["status"] == "unsupported" and r["diagnostic"]["code"] == "routine_plpgsql_fallthrough" and
                r["independentBody"]["sqlstate"] == "2F005" and r["creationAssurance"]["status"] == "invalid"
                for r in reports.values()), (key, reports))
            continue
        if key in INLINE_LOCAL_TYPES:
            code = INLINE_LOCAL_TYPES[key]
            require(key not in ALL and "initialBodyReplay" not in row and
                    old == ("invalid" if code else "valid") and
                    (row["emptyCatalogContract"].get("diagnostic") or {}).get("code") ==
                    ("postgresql." + code if code else None), (key, row))
            entry = row["nativeDefinition"]
            require(entry["sourceSqlstate"] == entry["canonicalSqlstate"] == "42704" and
                    all(r["status"] == "unsupported" and r["diagnostic"]["code"] == "plpgsql_local_type"
                        for r in reports.values()), (key, entry, reports))
            continue
        if key not in ALL:
            # An installation discharges the body while leaving the original
            # stock caller and the explicit empty-schema prerequisites open.
            caller = stock_caller(reports["source"], compact=True)
            require("initialBodyReplay" not in row and all(
                row["emptyCatalogContract"].get(k) == caller.get(k) for k in fields),
                ("unexpected body change", key, old, reports))
            continue
        if key in WITNESSES:
            require(reports["source"].get("externalConditions") == reports["canonical"].get("externalConditions"),
                    ("first-use conditions changed on rendering", key))
        seen[key] += 1
        rendered, invocation, state, primary = ALL[key]
        native_entry = row["nativeDefinition"]
        require(native_entry["canonicalSha256"] == rendered and
                native_entry["sourceSqlstate"] == native_entry["canonicalSqlstate"] == "00000" and
                native_entry["stage"] == ("create" if invocation else "compileInline"),
                (key, old, native_entry))
        check_explicit_body(key, row["emptyCatalogContract"], compact=True)
        require(row["initialBodyReplay"] == expected_receipt(key),
                ("wrong invocation", key))
        for form in ("source", "canonical"):
            check_body(reports[form], ALL[key])
    require(seen.keys() == ALL.keys() and sum(seen[k] for k in REVIEWED) == 21 and
            all(seen[k] == 1 for k in (*ADDITIONS, *EXTENDED, *FIRINGS, *WITNESSES)), seen)
    return counts


def command(binary, sql, options):
    p = subprocess.run([binary, *options], input=sql, capture_output=True, text=True, timeout=30)
    value = json.loads(p.stdout)
    if "--postgres-typed" in options:
        require(p.returncode == 0, (p.stderr, value))
        statement, = value["statements"]
        return statement["static"]
    require(p.returncode == EXIT_CODES[value["status"]], (value, p.stderr))
    return value


def check_controls(pg, binary):
    cases = [
        ("BEGIN IF false THEN PERFORM missing(1); END IF; RETURN 1; END", "1"),
        ("BEGIN PERFORM missing(1); RETURN 0; EXCEPTION WHEN undefined_function THEN RETURN 2; END", "2"),
        ("BEGIN RETURN 3; PERFORM missing(1); END", "3"),
        ("BEGIN PERFORM 1/0; RETURN missing(1); END", "22012"),
        ("BEGIN RETURN missing(no_such_var); END", "42703"),
        ("BEGIN FOR i IN 1..0 LOOP PERFORM missing(i); END LOOP; RETURN 4; END", "4"),
        ("BEGIN RETURN missing(1); END", "42883"),
        ("BEGIN RETURN ('a' || 'b')::no_such_type; END", "42704"),
    ]
    for body, expected in cases:
        source = f"CREATE FUNCTION test_first() RETURNS int LANGUAGE plpgsql AS $$ {body} $$"
        for sql in (source, canon(binary, source)):
            result = command(binary, sql, ["--assurance", "contract"])
            code = (result.get("diagnostic") or {}).get("code")
            if "EXCEPTION WHEN" in body:
                require(result["status"] == "valid" and
                        result["creationAssurance"]["status"] == "valid", result)
            elif expected in ("42883", "42704"):
                require(code == "postgresql." + expected, result)
            else:
                require(code not in ("postgresql.42883", "postgresql.42704"), result)
            native_result = native(pg, f"BEGIN; {sql}; SELECT test_first(); ROLLBACK;",
                                   expected if len(expected) == 5 else None)
            if len(expected) != 5:
                require(native_result == expected, native_result)
    # Compilation traverses even unreachable statements before invoking SPI.
    for statement, state in (("RETURN 1", "42804"), ("x := 1", "42601"), ("EXIT", "42601")):
        source = f"DO $$BEGIN PERFORM missing(1); {statement}; END$$"
        for sql in (source, canon(binary, source)):
            static = command(binary, sql, ["--postgres-typed"])
            require(static["inlineCompilation"]["diagnostic"]["code"] == "postgresql." + state, static)
            require(static.get("diagnostic", {}).get("code") != "postgresql.42883", static)
            native(pg, sql, state)
    return len(cases) + 3


def handler_cases():
    # Protected PERFORM raises 42883. An error in the selected handler
    # escapes instead of being offered to its siblings.
    start = "BEGIN PERFORM missing(1); RETURN 0; EXCEPTION WHEN "
    for arm, value in [
        ("undefined_function THEN RETURN 7; WHEN others THEN RETURN 8", "7"),
        ("others THEN RETURN 5; WHEN undefined_function THEN RETURN 8", "5"),
        ("SQLSTATE '42000' THEN RETURN 6", "6"),
        ("others THEN RETURN 4; WHEN undefined_function THEN RETURN 1/0", "4"),
    ]:
        yield start + arm + "; END", value, None, "valid"
    for arm in [
        "division_by_zero THEN RETURN 9",
        "no_data_found THEN RETURN 2; WHEN division_by_zero THEN RETURN 3",
        "others THEN RAISE",
        "division_by_zero THEN RETURN 3; WHEN SQLSTATE '42883' THEN RAISE; WHEN others THEN RETURN 4",
        "SQLSTATE '42000' THEN RAISE; WHEN undefined_function THEN RETURN 4",
    ]:
        yield start + arm + "; END", None, "42883", "invalid"
    for arm in [
        "others THEN RETURN 1/0",
        "undefined_function THEN RETURN 1/0; WHEN division_by_zero THEN RETURN 4",
        "others THEN RETURN 0/0; WHEN division_by_zero THEN RETURN 4",
        "undefined_function OR division_by_zero THEN RETURN 3/0; WHEN others THEN RETURN 5",
        "SQLSTATE '22000' THEN RETURN 5; WHEN SQLSTATE '42000' THEN RETURN 1/0",
        "others THEN PERFORM 1/0; RETURN 7",
    ]:
        yield start + arm + "; END", None, "22012", "invalid"

    for arm, value, state in [
        ("RETURN 1/1", "1", None),
        ("RETURN missing_again(2)", None, "42883"),
        ("RAISE EXCEPTION 'failed'", None, "P0001"),
        ("RAISE NOTICE 'here'; RAISE", None, "42883"),
        ("RETURN 2147483648/0", None, "22012"),
        ("RETURN 1/(length(sqlstate)-5)", None, "22012"),
        ("BEGIN RETURN 1/0; EXCEPTION WHEN division_by_zero THEN RETURN 6; END", "6", None),
    ]:
        yield start + "others THEN " + arm + "; END", value, state, "invalid" if state else "valid"
    for body, value, state in [
        ("BEGIN BEGIN PERFORM missing(1); RETURN 0; EXCEPTION WHEN others THEN RAISE; END; "
         "EXCEPTION WHEN others THEN RETURN 3; END", "3", None),
        ("BEGIN PERFORM 1/0; PERFORM missing(1); RETURN 0; EXCEPTION WHEN undefined_function THEN RAISE; END",
         None, "22012"),
        ("BEGIN RETURN 8; PERFORM missing(1); EXCEPTION WHEN others THEN RAISE; END", "8", None),
        ("BEGIN PERFORM missing(1/0); RETURN 0; EXCEPTION WHEN others THEN RAISE; END", None, "42883"),
        ("BEGIN PERFORM public.missing(1); RETURN 0; EXCEPTION WHEN others THEN RAISE; END", None, "42883"),
    ]:
        yield body, value, state, "invalid" if state else "valid"


def boundary_controls(pg, binary, inputs):
    """Change one binding or side condition of a reviewed invocation."""
    cases = [
        ("b8e38d7dbdba413825f935dffc101108f881c876546df0a42313efdcc50d09a6",
         '2147483647] := 42', '-2147483647] := 42', None),
        ("829823b1365c6abfa7f762ceffc8067e78d71b55a9c99809c453d858911fc2f6",
         'datname = current_database()', 'false', '22004'),
        ("69e669cbc987ec9cdb9b9e92d463514708d53efde71b5b25d60b942a2ed2d81e",
         'when division_by_zero', 'when invalid_parameter_value', '22012'),
        ("69e669cbc987ec9cdb9b9e92d463514708d53efde71b5b25d60b942a2ed2d81e",
         'x int = 0', 'x int = 1', None),
        ("d6f05d537dae56406cbb55954b78258ee23648cf166245a6ac53551fe949ac6e",
         'mvtest_drop_idx', 'pg_class', '42809'),
        ("b79633d616f3495f159be60bc33aa2386206c07233b47aa4b456d35fc58fb7bb",
         'txid_current()', 'txid_current(1)', '42883'),
        ("47b351ac710036b0bb37d642ae08e8672d97878db1ad44abd8395c28c7425071",
         'on function unreserved_test()', 'on function no_such_routine()', '42883'),
        ("02d9feffbc73d2dfad2e2865480b726db5965e8bea9ed1c4c25d64a126abce96",
         '2MB', '32kB', '22023'),
        ("31ad2f18df0c06be238f038afd9a0fe63ec98cd80736eec849ae7e007e7f23c9",
         'invert(0.0)', 'abs(0.0)', None),
    ]
    pairs = []
    for key, before, after, _ in cases:
        require(inputs[key].count(before) == 1, ("changed boundary control", key))
        sql = inputs[key].replace(before, after)
        pairs.append([sql, canon(binary, sql)])
    require(sha(json.dumps(pairs)) == "8f552cab1ec467ed99a42bbee0f5fd89b2a1bcc74af66b5ea311a22c0ef18c07",
            "unreviewed PL/pgSQL boundary controls")
    for (key, _, _, state), pair in zip(cases, pairs, strict=True):
        invocation = EXTENDED[key][1]
        call = f"SELECT {invocation};" if invocation else ""
        for sql in pair:
            body = command(binary, sql, ["--assurance", "contract"])
            require(body["status"] == "unsupported", body)
            native(pg, f"BEGIN; {sql}; {call} ROLLBACK", state)
    return len(pairs)


def firing_controls(pg, binary, folder, inputs):
    """Supply the exact row, then remove its fields. Neither snapshot can
    inherit the fresh-cluster fallback. The native error must be at firing."""
    schema = folder / "firing.json"
    site = {"schema": "public", "table": "probe", "operation": "insert", "timing": "before", "rowLevel": True}
    count = 0
    for key, (_, invocation, state, _, cols, _, _) in FIRINGS.items():
        if state != "00000" or not invocation.startswith("trigger:"):
            continue
        source = inputs[key]
        printed = canon(binary, source)
        require(sha(printed) == ALL[key][0], "unreviewed negative control")
        name = invocation.removeprefix("trigger:")
        for columns, valid in ((cols, True), ([["missing", "integer"]], False)):
            table = {"schema": "public", "name": "probe", "exposeUnqualified": True,
                     "columns": [{"name": n, "type": t, "nullable": True} for n, t in columns]}
            schema.write_text(json.dumps({"tables": [table], "triggerInvocation": site}))
            for sql in (source, printed):
                for tier in ("contract", "checked"):
                    body = command(binary, sql, ["--assurance", tier, "--schema", schema])
                    if valid:
                        require(body["status"] == ("valid" if tier == "contract" else "checked")
                                and body["triggerInvocationChecked"], body)
                    else:
                        require(body["status"] == ("invalid" if tier == "contract" else "rejected")
                                and body["diagnostic"]["code"] == "postgresql.42703", body)
                if not valid:
                    result = native(pg, f"BEGIN; {sql}; CREATE TABLE public.probe(missing integer); "
                                    "CREATE TRIGGER t BEFORE INSERT ON probe FOR EACH ROW "
                                    f"EXECUTE FUNCTION {name}(); SELECT 'firing'; INSERT INTO probe VALUES (1); "
                                    "ROLLBACK;", "42703")
                    require(result == "firing", result)
            count += 1
    require(count == 54, count)
    return count


def witness_controls(pg, binary, inputs):
    """Change only the call (or trigger binding) of a reviewed pair. These
    alternate outcomes are controls and never count as body decisions."""
    def find(name):
        key, = [k for k in WITNESSES if name in inputs[k]]
        return key

    room = find("tg_room_au")
    depth = find("depth_c_tf")
    slice_two = find("slice 2 in array")
    execute = find("FUNCTION exec(text)")
    create = find("create_relfilenode_part")
    compare = find("compare_relfilenode_part")
    update = ("CREATE TABLE probe(roomno integer); INSERT INTO probe VALUES (1); "
              "CREATE TRIGGER t BEFORE UPDATE ON probe FOR EACH ROW EXECUTE FUNCTION tg_room_au(); "
              "SELECT 'firing'; UPDATE probe SET roomno=1 RETURNING roomno")
    cases = [
        (room, update, None, "firing\n1"),
        (room, update.replace("roomno", "missing"), "42703", "firing"),
        (depth, "CREATE TABLE probe(id integer); CREATE TRIGGER t BEFORE INSERT ON probe FOR EACH ROW "
                "EXECUTE FUNCTION depth_c_tf(); SELECT 'firing'; INSERT INTO probe VALUES (1)", "U9999", "firing"),
        (execute, "SELECT exec('SELECT * FROM public.missing')", "42P01", ""),
        (slice_two, "SELECT foreach_test(ARRAY[1,2])", "2202E", ""),
        (find("cast_invoker"), "SELECT cast_invoker(0)", "22008", ""),
        (find("make_record"), "SELECT make_record(1)", None, "(1)"),
        (create, "SELECT create_relfilenode_part('probe','missing')", "42P01", ""),
        (compare, "SELECT * FROM compare_relfilenode_part('pg_attribute')", "42703", ""),
    ]
    for key, invocation, state, rows in cases:
        source = inputs[key]
        printed = canon(binary, source)
        require(sha(source) == key and sha(printed) == ALL[key][0], "unreviewed control")
        for sql in (source, printed):
            result = native(pg, "BEGIN; SET LOCAL statement_timeout='3s'; " + sql +
                            "; SELECT 'created'; " + invocation + "; ROLLBACK;", state)
            require(result == ("created\n" + rows).strip(), (key, result))

    # Changed definitions are checked statically only. A recognized prefix
    # must not certify a different branch, target, descriptor or SQL command.
    mutations = [
        (room, "!=", "="), (room, "update WSlot", "update probe"),
        (depth, "new.id = 1", "new.id = 2"),
        (slice_two, "slice 2", "slice 3"),
        (execute, "EXECUTE $1;", "EXECUTE $1 || ' ORDER BY 1';"),
        (create, "pg_class", "pg_not_there"),
        (compare, "b.relkind,", "b.relkind::int,"),
        (find("notice_after_tab_progress_reporting"), "pg_backend_pid()", "pg_backend_pid()+1"),
    ]
    for key, old, new in mutations:
        require(inputs[key].count(old) == 1, key)
        changed = inputs[key].replace(old, new)
        for sql in (changed, canon(binary, changed)):
            for tier in ("contract", "checked"):
                result = command(binary, sql, ["--assurance", tier])
                require(result["status"] == "unsupported", (key, result))
    return len(cases) + len(mutations)


def metadata_cases():
    # Extra declarations, executed statements, first native SQLSTATE, and
    # the diagnostic for any intentionally unproved case. All CREATEs succeed.
    bad = "a:=array_append(a,new);"
    good = "a:=array_append(a,old::text);"
    for value in ("new", "old", "tg_relid", "tg_relid::regclass", "tg_relid::pg_catalog.regclass"):
        yield "", f"a:=array_append(a,{value});", "42883", None
    for value in ("new::text", "old::text", "new::pg_catalog.text", "tg_relid::regclass::text",
                  "tg_relid::pg_catalog.regclass::pg_catalog.text", "format('%s',new)",
                  "pg_catalog.format('%s',old)", "format('%s',tg_relid::pg_catalog.regclass)"):
        yield "", f"a:=array_append(a,{value});", None, None
    yield "", "a:=pg_catalog.array_append(a,new);", "42883", None
    yield "", "a:=pg_catalog.array_append(a,tg_relid::pg_catalog.regclass);", "42883", None
    yield "", "a:=pg_catalog.array_append(a,pg_catalog.format('%s',new));", None, None

    # Only the arm reached on the specified firing participates. Early
    # return and the first failure both prevent reaching the continuation.
    yield "", f"IF tg_op='INSERT' THEN {bad} END IF;", "42883", None
    yield "", f"IF tg_op='DELETE' THEN RETURN NEW; ELSE {bad} END IF;", "42883", None
    yield "", f"IF tg_op='INSERT' THEN {good} END IF; {bad}", "42883", None
    yield "", f"IF tg_op='DELETE' THEN {bad} END IF;", None, None
    yield "", f"IF false THEN {bad} END IF;", None, None
    yield "", f"IF tg_op='INSERT' THEN {good} ELSE {bad} END IF;", None, None
    yield "", f"IF tg_op='INSERT' THEN RETURN NEW; END IF; {bad}", None, None
    yield "", f"RETURN NEW; {bad}", None, None
    yield "", f"FOR j IN 0..tg_nargs-1 LOOP {bad} END LOOP;", None, None
    yield "", f"{bad} PERFORM 1/0;", "42883", None

    yield "", f"PERFORM 1/0; {bad}", "22012", None
    yield "", f"IF tg_op='INSERT' THEN PERFORM 1/0; END IF; {bad}", "22012", None

    # The first INSERT supplies NEW.i = 2. A declared tg_op starts NULL
    # and shadows the implicit trigger variable.
    yield "", f"IF new.i=1 THEN {bad} END IF;", None, None
    yield " tg_op text;", f"IF tg_op='INSERT' THEN {bad} END IF;", None, None
    yield " tg_relid text;", "a:=array_append(a,tg_relid::regclass);", "42883", None
    yield "", "a:=public.array_append(a,new);", "42883", None
    yield "", "a:=other.array_append(a,old);", "3F000", None
    yield "", "a:=array_append(a,public.format('%s',new));", "42883", None
    yield "", "a:=array_append(a,tg_relid::public.regclass);", "42704", None
    yield "", "a:=array_append(a,new::public.text);", "42704", None
    yield "", "a:=array_append(a,new.no_such_field);", "42703", None
    # The incompatible source expression fails before either assignment.
    yield " b text[];", "a:=array_append(b,new);", "42883", None
    yield " b text;", "b:=array_append(a,new);", "42883", None


# Indices in the 27 protected-call and 42 firing controls. The archived
# report fixes both SQL spellings, registration, native results and bodies.
ORIGINAL_CONTROLS = ROOT / "docs/corpus/typed-coverage-v0.37/2027-01-02-routine-bodies/pl-controls.json"
ORIGINAL_SHA = "63464e1c989d3dc6c41d4269ed78aa370cffffc12918fcda25d47c09475882d3"
PREVIOUS_FIRST_USES = {15: "00000", 16: "42883", 17: "P0001", 18: "42883", 23: "22012", 24: "00000",
                       56: "22012", 57: "22012", 67: "42883", 68: "42883"}
CONTROL_ARCHIVE = ROOT / "docs/corpus/typed-coverage-v0.37/2027-01-02-body-failures/pl-controls.json"
CONTROL_ARCHIVE_SHA = "2470f70b3cbf0ed539fd2ddfacac93b30a13d46afab20b0af952af182ab2425f"
NEW_FIRST_USES = {19: "22012", 20: "22012", 21: "00000", 22: "00000", 25: "42883", 26: "42883",
                  58: "00000", 59: "00000", 60: "42883", 61: "42883", 62: "3F000", 63: "42883",
                  64: "42704", 65: "42704", 66: "42703"}


def control_cases():
    for body, value, state, status in handler_cases():
        source = f"CREATE FUNCTION test_first() RETURNS int LANGUAGE plpgsql AS $$ {body} $$"
        yield "handlers", source, value, state, status, "function_signature" if status == "unsupported" else None
    # The first three cases have scalar typing without a firing witness.
    # A local named OLD hides the implicit record.
    scalar = [("", "a:=array_append(a,tg_name);", None, None),
              ("", "a:=array_append(a,tg_nargs);", "42883", None),
              (" old text;", "a:=array_append(a,old);", None, None)]
    for extra, steps, state, gap in scalar + list(metadata_cases()):
        source = ("CREATE FUNCTION tr() RETURNS trigger LANGUAGE plpgsql AS $$"
                  f"DECLARE a text[];{extra} BEGIN {steps} RETURN NEW; END;$$")
        yield "triggers", source, "2", state, "unsupported" if gap else "invalid" if state else "valid", gap


def as_checked(report):
    result = dict(report, assurance="executable")
    if report["status"] == "valid":
        result.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    elif report["status"] == "invalid":
        result["status"] = "rejected"
    return result


def first_use_pair(binary, forms):
    registrations, bodies = [], []
    for sql in forms:
        body = command(binary, sql, ["--assurance", "contract"])
        creation = body.pop("creationAssurance")
        require(creation["stage"] == "plpgsql-creation" and creation["status"] == "valid"
                and body["stage"] == "plpgsql-body", (sql, creation, body))
        require(command(binary, sql, ["--postgres-typed"]) == dict(creation, bodyAssurance=body), sql)
        checked = command(binary, sql, ["--assurance", "checked"])
        require(checked == dict(as_checked(body), creationAssurance=as_checked(creation)), (sql, checked))
        registrations.append(creation)
        bodies.append(body)
    require(bodies[0] == bodies[1], ("inconsistent body analysis", forms, bodies))
    body = bodies[0]
    return body, dict(registration=fingerprint(registrations), body=fingerprint(body),
                      status=body["status"], code=body.get("diagnostic", {}).get("code"))


def first_use_native(pg, section, forms, value, state, name="test_first"):
    for sql in forms:
        if section == "handlers":
            invocation = f"SELECT 'created'; SELECT {name}();"
            marker = "created"
        else:
            invocation = ("CREATE TABLE probe(i integer); "
                          "CREATE TRIGGER t BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION tr(); "
                          "SELECT 'firing'; INSERT INTO probe VALUES(2) RETURNING i;")
            marker = "firing"
        observed = native(pg, f"BEGIN; {sql}; {invocation} ROLLBACK;", state)
        require(observed == (marker if state else marker + "\n" + value), (sql, observed))


def first_use_guards(pg, binary, prior, cases, archive):
    # Preserve the four earlier controls before adding integer, handler,
    # argument-analysis, shadowing and trigger-field boundaries.
    changes = [
        (16, "test_first()", "missing_again()", None, "42883"),
        (67, "array_append(b,new)", "array_append(b,new::text)", "2", None),
        (23, "PERFORM 1/0", "PERFORM 2/1", None, "42883"),
        (56, "PERFORM 1/0", "PERFORM 2/1", None, "42883"),
        (19, "2147483648", "9223372036854775808", None, "22012"),
        (20, "sqlstate)-5", "sqlstate)-4", "1", None),
        (21, "WHEN division_by_zero", "WHEN undefined_function", None, "22012"),
        (22, "WHEN others THEN RETURN 3", "WHEN division_by_zero THEN RETURN 3", None, "42883"),
        (25, "missing(1/0)", "missing(1/'x'::int)", None, "22P02"),
        (26, "public.missing", "other.missing", None, "3F000"),
        (59, " tg_op text;", " tg_op text := 'INSERT';", None, "42883"),
        (60, " tg_relid text;", " tg_relid text := 'not_there';", None, "42883"),
        (66, "new.no_such_field", "new.i", None, "42883"),
        (66, "a:=array_append(a,new.no_such_field);",
         "IF new.i=1 THEN a:=array_append(a,new.no_such_field); END IF;", "2", None),
        (66, "a:=array_append(a,new.no_such_field);", "RETURN NEW; a:=array_append(a,new.no_such_field);", "2", None),
        (58, "new.i=1", "new.i=2", None, "42883"),
        (58, "new.i=1", "new.i<>1", None, "42883"),
        (58, "new.i=1", "new.i<>2", "2", None),
        (58, "new.i=1", "new.i=2147483648", "2", None),
    ]
    results, history, probes = [], [], []
    for i, before, after, value, state in changes:
        section, sql, *_ = cases[i]
        require(sql.count(before) == 1, ("changed guard", i, before))
        source = sql.replace(before, after)
        forms = source, canon(binary, source)
        _, row = first_use_pair(binary, forms)
        previous = row
        # The fresh INSERT supplies i=2. Both selected returns and
        # failures must reproduce the earlier path-specific evidence.
        if (i == 58 and after in {"new.i=2", "new.i<>1", "new.i<>2"}) or (i == 66 and after.startswith("IF ")):
            expected = archive["cases"][30 if state else 49]
            keys = ("body", "status", "code")
            require(all(row[k] == expected[k] for k in keys), (i, after, row))
            previous = dict(row, **{k: archive["cases"][58][k] for k in keys})
        elif i == 25:
            # A malformed constant cast fails before function lookup.
            require(row["status"] == "invalid" and row["code"] == "postgresql.22P02", (i, row))
        elif i == 66 and after.startswith("RETURN"):
            require(row["status"] == "valid", (i, row))
        else:
            require(row["status"] == "unsupported", ("guard", i, row))
        if prior:
            require(canon(prior, source) == forms[1] and first_use_pair(prior, forms)[1] == previous, (i, row))
        identity = dict(index=i, source=sha(source), canonical=sha(forms[1]), native=state or "00000")
        history.append(dict(previous, **identity))
        results.append(dict(row, **identity))
        probes.append((i, section, forms, value, state))
    require(fingerprint(history[:4]) == "81fb39b89c3474c3507245375777bb8fa2046bf31bdd4b1052b41470f115c99c",
            ("changed guard evidence", fingerprint(history[:4])))
    require(fingerprint(history[4:15]) == "37c69ddeb522dde7427a62b62587a216cbb2f7ce65edfcee082ea6467592234a",
            ("changed boundary evidence", fingerprint(history[4:15])))
    require(fingerprint(history[15:]) == "27c204ff104c768ad504744145d5015af48bf837365b3dcf815fefb20004adb2",
            ("changed comparison evidence", fingerprint(history[15:])))
    for i, section, forms, value, state in probes:
        first_use_native(pg, section, forms, value, state, "missing_again" if i == 16 else "test_first")
    return results


def control_history(cases):
    require(digest(ORIGINAL_CONTROLS) == ORIGINAL_SHA and digest(CONTROL_ARCHIVE) == CONTROL_ARCHIVE_SHA,
            "changed first-use evidence")
    original = json.loads(ORIGINAL_CONTROLS.read_bytes())
    archive = json.loads(CONTROL_ARCHIVE.read_bytes())
    require(archive["archiveSha256"] == ORIGINAL_SHA and archive["changed"] == sorted(PREVIOUS_FIRST_USES)
            and len(cases) == len(archive["cases"]) == len(original["cases"]) == 69, "changed control history")
    # Recover the population as first published, including all previously
    # deferred sites. Compare each intermediate decision independently.
    inputs = [(section, sql, state, "unsupported" if i in PREVIOUS_FIRST_USES or i in NEW_FIRST_USES else status)
              for i, (section, sql, _, state, status, _) in enumerate(cases)]
    require(fingerprint(inputs) == original["inputsSha256"] == archive["inputsSha256"],
            "changed first-use population")
    for i, (first, old) in enumerate(zip(original["cases"], archive["cases"], strict=True)):
        require(all(old[k] == first[k] for k in ("section", "source", "canonical", "registration", "native"))
                and old["prior"] == {k: first[k] for k in ("body", "status", "code")}, ("changed history", i))
        if i in PREVIOUS_FIRST_USES:
            state = PREVIOUS_FIRST_USES[i]
            require(first["status"] == "unsupported" and old["native"] == state and
                    old["status"] == ("valid" if state == "00000" else "invalid") and
                    old["code"] == (None if state == "00000" else "postgresql." + state), ("changed prior", i))
        else:
            require(all(old[k] == first[k] for k in ("body", "status", "code", "expected")), (i, first, old))
    return archive


def first_use_controls(pg, binary, prior=None):
    cases = list(control_cases())
    archive = control_history(cases)
    rows, changed = [], []
    for i, (case, old) in enumerate(zip(cases, archive["cases"], strict=True)):
        section, source, value, state, status, gap = case
        forms = source, canon(binary, source)
        require(old["section"] == section and old["source"] == sha(source) and old["canonical"] == sha(forms[1])
                and old["native"] == (state or "00000") and old["expected"] == old["status"], (i, old))
        saved = {k: old[k] for k in ("registration", "body", "status", "code")}
        if prior:
            require(canon(prior, source) == forms[1] and first_use_pair(prior, forms)[1] == saved,
                    ("prior binary differs from the archive", i))
        body, row = first_use_pair(binary, forms)
        code = gap or ("postgresql." + state if state else None)
        require(row["registration"] == old["registration"] and row["status"] == status and row["code"] == code,
                (i, forms, old, row, body))
        if i in NEW_FIRST_USES:
            require(old["status"] == "unsupported" and NEW_FIRST_USES[i] == old["native"]
                    and status == ("invalid" if state else "valid") and body["externalConditions"], (i, row))
            if state:
                require(body["evidence"] == "none" and body["diagnostic"]["message"], body)
            else:
                require(body["evidence"] == "declarative-derivation" and body["typePrecision"] == "exact"
                        and body["outputColumns"] == body["outputCollations"] == [], body)
            changed.append(i)
        else:
            require(row == saved, ("unexpected first-use change", i, saved, row))
        if section == "triggers" and i >= 30 and not gap:
            require(any('Trigger t BEFORE INSERT FOR EACH ROW on a fresh public.probe("i" integer)' in line
                        and "Each NEW field is 2." in line for line in body["externalConditions"]), (i, body))
        first_use_native(pg, section, forms, value, state)
        rows.append(dict(row, section=section, source=old["source"], canonical=old["canonical"],
                         expected=status, native=old["native"], prior={k: old[k] for k in ("body", "status", "code")}))
    require(changed == sorted(NEW_FIRST_USES), changed)
    guards = first_use_guards(pg, binary, prior, cases, archive)
    require(guards[:4] == archive["guards"], "changed prior guards")
    return dict(inputsSha256=archive["inputsSha256"], archiveSha256=CONTROL_ARCHIVE_SHA, guards=guards,
                archivedParserSha256=archive["parserSha256"], changed=changed, cases=rows)


def specialization_controls(pg, binary, inputs, folder):
    """Check the caller-supplied contracts separately from the default witnesses."""
    schema = folder / "specialization.json"
    count = 0
    for key in POLYMORPHIC:
        for call in expected_receipt(key)["calls"]:
            context = {"tables": [], "routineInvocationTypes": call["types"]}
            if ENUM in call["types"]:
                context["typeCatalog"] = {"searchPath": ["pg_catalog", "public"], "relations": [],
                    "enums": [{"schema": "public", "name": "probe_metal", "labels": ["silver", "gold"]}]}
            schema.write_text(json.dumps(context))
            outputs = call["fields"] if len(call["fields"]) > 1 else []
            for sql in (inputs[key], canon(binary, inputs[key])):
                for tier, status in (("contract", "valid"), ("checked", "checked")):
                    body = command(binary, sql, ["--assurance", tier, "--schema", schema])
                    fields = [[col["name"], col["type"]] for col in body.get("routineOutputColumns", [])]
                    require(body["status"] == status and fields == outputs and body["creationAssurance"]["status"] == "unsupported",
                            (key, call, body))
            count += 1
    require(count == 35, count)

    # Each of these is a different call of the same registered function.
    def select(fragment):
        key, = [k for k in WITNESSES if k in inputs and fragment in inputs[k]]
        return key

    arithmetic = select("return x + 1;")
    calls = [
        (arithmetic, ["text"], "f1('a'::text)", "postgresql.42883"),
        (select("z anycompatible"), ["int4range", "bigint", "bigint"],
         "f1(int4range(1,2),3::bigint,4::bigint)", "postgresql.42883"),
        (select("echo_me(anyenum)"), ["integer"], "echo_me(7)", "postgresql.42883"),
    ]
    for key, types, invocation, code in calls:
        schema.write_text(json.dumps({"tables": [], "routineInvocationTypes": types}))
        source = inputs[key]
        printed = canon(binary, source)
        require(sha(source) == key and sha(printed) == ALL[key][0], "unreviewed polymorphic control")
        for sql in (source, printed):
            for tier, negative in (("contract", "invalid"), ("checked", "rejected")):
                body = command(binary, sql, ["--assurance", tier, "--schema", schema])
                require(body["status"] == negative and body["diagnostic"]["code"] == code, (key, body))
                if key == arithmetic:
                    require(body["controlStage"] == "body-operator", (key, body))
            result = native(pg, f"BEGIN; {sql}; SELECT 'created'; SELECT {invocation}; ROLLBACK;", "42883")
            require(result == "created", (key, result))

    # Changed definitions are static checks only. A valid substitution
    # alone does not ensure execution of a new command or handler.
    mutations = [
        (arithmetic, "x + 1", "x / 0"),
        (select("rwagg_finalfunc"), "ARRAY[4]", "ARRAY[-1]"),
        (select("k := array[j,j]"), "array[j,j]", "array[i,j,1/0]"),
        (select("snooped value"), "RETURN true", "RETURN (1/0 = 0)"),
        (select("syntax error in service file%"), "syntax error in service file%", "%"),
        (select("'toast table'"), "'toast table'", "'table'"),
        (select("'{eins}'"), "'{eins}'", "'{eins'"),
        (select("col < %L"), "col < %L", "col < %s"),
        (select("xml_declaration text"), r"\xc2b0", r"\xc2"),
        (select("matching_nodes jsonb"), "'Node Type'", "'Name'"),
        (select("terminate_nothrow"), "$1", "NULL"),
    ]
    for key, old, new in mutations:
        require(inputs[key].count(old) == 1, key)
        changed = inputs[key].replace(old, new)
        for sql in (changed, canon(binary, changed)):
            for tier in ("contract", "checked"):
                body = command(binary, sql, ["--assurance", tier])
                require(body["status"] == "unsupported", (key, body))
    # An unrecognized catalog or resource override cannot inherit the
    # default stock type namespace used to compile the XML local.
    schema.write_text('{"tables":[],"unrelated":[]}')
    xml = inputs[select("xml_declaration text")]
    overrides = (["--schema", schema], ["--max-depth", "1024"])
    for options in overrides:
        for sql in (xml, canon(binary, xml)):
            body = command(binary, sql, ["--postgres-typed", *options])
            inline = body["inlineCompilation"]
            require(body["status"] == inline["status"] == "unsupported" and
                    body["diagnostic"]["code"] == "plpgsql_local_type" and
                    inline["diagnostic"]["code"] == "plpgsql.definition", body)
    return count + len(calls) + len(mutations) + len(overrides)


def main():
    from check_plpgsql_source_bodies import complete_definitions
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binaries = [args.binary] + ([args.prior_binary] if args.prior_binary else [])
    before = [digest(p) for p in binaries]
    _, _, selected = complete_definitions([])
    inputs = {sha(item[-1]): item[-1] for item, *_ in selected if sha(item[-1]) in ALL}
    require(inputs.keys() == ALL.keys(), "changed PL/pgSQL source population")
    with connection(args) as pg, TemporaryDirectory() as folder:
        require(native(pg, CLEAN) == "t", "unexpected native environment")
        schema = Path(folder) / "empty.json"
        schema.write_text('{"tables":[]}')
        for key, source in inputs.items():
            canonical = canon(args.binary, source) + ";"
            compare_pair(pg, source, canonical)
            for sql in (source, canonical):
                result = command(args.binary, sql, ["--assurance", "contract"])
                check_body(result, ALL[key])
                checked = command(args.binary, sql, ["--assurance", "checked"])
                require(checked["status"] == ("checked" if result["status"] == "valid" else "rejected") and
                        checked.get("diagnostic") == result.get("diagnostic") and
                        checked.get("externalConditions") == result.get("externalConditions"), checked)
                static = command(args.binary, sql, ["--postgres-typed"])
                creation = result.pop("creationAssurance", None)
                if creation is None:
                    require(static.pop("inlineCompilation")["status"] == "valid", static)
                else:
                    require(checked["creationAssurance"]["status"] == "checked", checked)
                require(static == ({**creation, "bodyAssurance": result} if creation else result), (key, static, result))
                explicit = command(args.binary, sql, ["--assurance", "contract", "--schema", schema])
                check_explicit_body(key, explicit)
        controls = check_controls(pg, args.binary) + boundary_controls(pg, args.binary, inputs)
        controls += firing_controls(pg, args.binary, Path(folder), inputs)
        controls += witness_controls(pg, args.binary, inputs)
        first_use = first_use_controls(pg, args.binary, args.prior_binary)
        controls += len(first_use["cases"]) + len(first_use["guards"])
        controls += specialization_controls(pg, args.binary, inputs, Path(folder))
    require(before == [digest(p) for p in binaries], "changed parser binary")
    if args.report_json:
        first_use.update(parserSha256=before[0], driverSha256=digest(Path(__file__)),
                         postgresSha256=digest(args.local_bin / "postgres"))
        if args.prior_binary:
            first_use["priorBinarySha256"] = before[1]
        args.report_json.write_text(json.dumps(first_use, sort_keys=True, indent=2) + "\n")
    print(f"PostgreSQL 16.15 matched {len(inputs)} reviewed first uses and {controls} controls on both spellings.")


if __name__ == "__main__":
    main()
