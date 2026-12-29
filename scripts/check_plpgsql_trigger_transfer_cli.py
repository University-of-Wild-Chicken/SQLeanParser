#!/usr/bin/env python3
"""Check signed row changes, trigger returns and path-specific failures against PostgreSQL 16.15."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING, trigger_output
from check_postgresql_cli import connection, sql_literal
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources
from plpgsql_body_context import symbolic_body

# Vendored SQL and its independently pinned PostgreSQL rendering. Every
# firing uses a simple ordinary relation in an isolated transaction.
PINS = {
    ("plpgsql", 277): (
        "16ec82569febd597850b32961889a2882fe7b7d5fa9eff0121b9c5cecd658b81",
        "34ff05a05a90b654db33052f944a6b1fb4f5589439d5c670961180eb99d41de4"),
    ("plpgsql", 650): (
        "2d0ce5dbfcf4fc5478df427e887c548372ecad924323f951475a4a100c08d966",
        "ab8a401eb1313beaf94fc3c36e0b40b855a87682ed2009ea715637eafc999709"),
    ("plpgsql", 802): (
        "e9cb78dfb53c183e9df356e6284ef2b7c30415b55649d3e711c082e7d1809166",
        "6f8872e7d1c4e301b23d0b66c845dcfefa82259f08cf786fecd250f33207753e"),
    ("triggers", 892): (
        "b594612b3385ecaef31b829c7a7c38ac36dbb533af67e8d8389e5c4d59367d7c",
        "83f1daa6aa402c3f8d49f946148e254e56be661fb199505d2d10f6b722e06ebb"),
    ("triggers", 933): (
        "f521b3a01e76f42e22e22e93e155006b052b947aac22914775559108d29b0261",
        "717e3adfd2f69f8df563ddc81d05bb935665126d190d5dd9c998da30b3855780"),
    ("triggers", 1075): (
        "b7992fda1d4f6ff6eedb20f9d40f1079c4cbbdcfed3c0a553226e3eaddd412f6",
        "31b5756b72a8fdfb8d2460a706a93c174d6034799cc00b01893f26a2e3296f42"),
    ("plpgsql", 130): (
        "99910f3ef00841939b29e7a38caaef242e05dfad931cb0bdfce240f9f16c3c53",
        "953364ac0e1372df8d3fe05fe800d4cc365876308a770645d1b9d4074a867997"),
    ("plpgsql", 179): (
        "def6108bcb862502f0bc1dbcd75dbf21d41ff2b74237fefc1857748257ea361d",
        "3825ab687c4762f00fcc4706a25d7690c31ebba0ec6a29692e789a8c3a13a631"),
    ("plpgsql", 232): (
        "64457681939767375e11efc81a2f9560a12e149d769fb6d09270bd8f67500a7b",
        "688b6d482ba99a4aff14ca455be3ffcb1958677e8d17c41c69636dad8023f875"),
    ("plpgsql", 478): (
        "cce12f16c0e39398cc0767347c5a4d588e856736559aaf450269d04ad54a38df",
        "a4295823768b116d58fac4f81cfa513f73fe89db6ff6b40e188d769b868d6a1f"),
    ("plpgsql", 507): (
        "d68fc5bd5ad3ca51d3710ebb249f313b03382a5becaa6a94f3539d8b548de718",
        "817a2e2b5b8a4668469a97901462976a74ef49e8dc6a374e0fee835810a22a97"),
    ("plpgsql", 536): (
        "89dce362c1ad0c74275ad39377631077cbf7b6318342b462a124a6b0b61115e5",
        "79f6535eadcbc9f5141f3d0d39b4d500b2427d789e779e4754e8bb33fc723634"),
    ("plpgsql", 565): (
        "84e78fafcf5a57c95417f8586e03cefcee2916d396a6349c4b2ccd612ef5b4de",
        "ca2618257ac56b3ced3bab28827caf01df738ceee5a0064148b8f6b702d34c76"),
    ("plpgsql", 594): (
        "59042b983a997540a10914e494e38157a2ea83304302b6729c9e0e87c41047bf",
        "a665c435c83f0553909e718cf4d8c386377d273efa15b836d0346433b1446459"),
    ("plpgsql", 623): (
        "f44b947f310554889a1046c1324bfa97337d953edacf886c0ac0d51524ca98fc",
        "4ed3883753861026d448268352d721630c3160f118c84c79078fcc6b9b6b4be0"),
    ("triggers", 1137): (
        "e13f378e77e0a08266e8e1a9cbed17714fdc2ddcab6ce5225df1028dd7749313",
        "e3bf484f42029db8f159c094f58e83a677b57ae5d75a2e936eb7929735e699e2"),
    ("triggers", 1233): (
        "a575b4493e6becc091d4f504793fd154485c8bebbd06e71c379dd14b4fcdbc51",
        "099ba5e516769a3744822ca05bb90860bf4044a8ba4c7440d78b3686b346ef38"),
    ("triggers", 1247): (
        "5bc908cf59883cf95fa34a4e3a0a7d966803ad56290cba18347abc2f520bf23a",
        "cc5d8da00d7d42356b75362eeb9100722213c80acde7fd9232c7f90edd6868c7"),
    ("postgres_fdw", 1788): (
        "1cfe3dc17e9be06646ba6fc3fda2cc04ad5e9d6fb9da94efc9945a7c781e659e",
        "969a1dabf0bbb7bf198217165170e337b4b3a13e13fdf2d4c1d1a473f0b69876"),
    ("triggers", 534): (
        "da78e5c0accc4d542a718a172cc2773715b060eebaa9f7eb406f9a7010f3e1c3",
        "4df3dfaad68ebfce15ad23d79acc5591530f04711f0e127847b86db52ac707e8"),
    ("triggers", 607): (
        "a49f0cd953216f04a1b54fcf99a7456510339a4b6e391fa77202fca42d8eb2f2",
        "833dbaa30f245cff81991bb8c3444c593231de36594c40baf8cf92cc4b05891f"),
    ("triggers", 630): (
        "b84e4ac5b1b1e2a0228cd7682b6e5603df88a13f007310980b170f827485a0c3",
        "7bf7bb2941ade7548a3865de916cadbac18f783f0b58492c18ece3992219015c"),
    ("triggers", 1343): (
        "2e792cd250c3527286bd34a843229c399e3acb25f3942b1ed09195d69e72da7f",
        "534a8bf4671ed1f279a743b490539a25d8b2804445a3f69d58929261aaf71f3e"),
    ("triggers", 1364): (
        "affe053a41e4fe51b7cc755dc8e18ce8956d32e7fd1c25e4130f55cd96373a98",
        "c4dbbc8bfe6e414cf4cb4166d080d9ad29700ec7cb7502a050a1654916129ac5"),
    ("postgres_fdw", 1462): (
        "afa66966a1514ba1895a0cd3dc00c2b0e82d6714a71bbc1dc605943167f3b707",
        "956e0b58053d64c0c50391b417413eaacf08c9e36806c3f962e3f95c42415990"),
    ("postgres_fdw", 1588): (
        "d07ff8295a4a46b605289c42965b3257eb29ed4a5fad5e9262bb39ff499dee2a",
        "0f9873ba16c97d7c8e2788397978b035dd451386e03a8d1414c928f5d9580c3b"),
    ("postgres_fdw", 1915): (
        "ebd8d655723706f515dbf12429dfb4b12d4444868f9879679845a17b5ed77147",
        "9cec631f59b0bd56fc7e650f276101531d317dc1cf43a47c90f3d32c51810242"),
    ("postgres_fdw", 2444): (
        "1e052d6e774e8f4184ed8770eb1f4a0a12540546808a48c7294363d09aa0317c",
        "b2620246f0594295f96bdcf6a7d2d789770967c079d4bd7353d71ad31d02de30"),
    ("copy2", 9): (
        "94c7f5f1eee83b10f2e4bd966a7ba2107e7221a4471ee41ed63c4cca72802ae9",
        "b0d10238e200dc017755402ecb47fe0c0882340da572a9ffaefcd41215f68dd6"),
    ("copydml", 74): (
        "c6cf3baf500200b46fcf2f53f149d1dc0457a5074435a2ea6b268bd2491ffeb4",
        "ad57f96a31b2b0c1190ad220bef423ef4c7165d28839454dbfd4a4e0829d7ac0"),
    ("generated", 626): (
        "155d7c8fde6da45ef65deaaa6bf8922f9c9a2f63f483742e887bbb10bcddf749",
        "e0b8bd304cca85a8563cdabd3372a8600cca62eb544444f080ec02c37bfa1247"),
    ("insert", 402): (
        "fcd752fb2fbd12afe546b4eb23d0e3c0dea5fd53cb057823ab736ae06aa60177",
        "191ce926c64051651ed75a254f58f9872825b849009fa311a70e8e19778d59f6"),
    ("insert", 453): (
        "60662fab16bcadc136ef355e1a09fdfc11462cd8e9793b8f793364759689c810",
        "cb2d59f96d8c472d0889d117db548ff3f646c0806fd5155499247a6eb1893102"),
    ("insert", 592): (
        "d0453ac39a610730fe7f1f8c68c1f2d085b94bdca34a197e904e2a23dc07b3ac",
        "1c24203164d060804b9defe9949b01252cf625d37a730a33792d31f73573362e"),
    ("insert", 622): (
        "09ab5b482d4deac7c40f565b0c89e12589e8037b5f321cef94038817f3d4ece0",
        "6424cb2327d9ccaaae5d7c214feb05f0656755e49daacbb3c60864bc8d398016"),
    ("merge", 580): (
        "0013edf0991939ecc7898493cfa4051bc24b6c7d554377564fe1d811552dfc9f",
        "9df068c7b03430f3cc0f583f73f7753daf65f538386baa1057d1d7b1875d8d78"),
    ("merge", 1418): (
        "808e7586a98be26eb4204fce9b038acf78fd18efaf2e3c5391692a5ddc6f3ba7",
        "304c5f2acce08bb6f21a4eb93d1ee1306ef1069b714128c21da812df5ab963f2"),
    ("object_address", 36): (
        "2b78d77592d5e6a6ecab304de138e15cf29fa1749d1f6de3d3398a9cc0333390",
        "ac528510a5470eac1fd5ffe3b9ff68ff8114bb5101de0ac12c15582aa7e65727"),
    ("plpgsql", 397): (
        "33087f075e1029b8f435dbaf1826176266db3a761fd14cc52dbe3baa8f88755d",
        "e6563c51773c7a0cade12ad3d42911adff68840bbc831e986c998288fee76018"),
    ("plpgsql", 426): (
        "84a26ca20be000e7a1caac24a2daf0da80c09e19e5c440e74a826e636f271c2f",
        "aed1846dd0b54240793f8be86b1079a0154bf0f902f7a82ec329f0ce4db907db"),
    ("plpgsql", 455): (
        "6cc172378b419a19e3c025c3e7075aae3b1b963382e5f3e8427f4028f496f575",
        "3dd82fcd6a6cf3c292a1e3cb9d540e3d4b3adaa73cb29ee459f2591252009b53"),
    ("rangefuncs", 492): (
        "379ed5bfcef6dfb410f818b4d92c3447b6d01c62d20af085602d6e33a2ce99b6",
        "35cde56039e80edb58b55e172b3d9efa7f3c25f6f3254e4894213b9751ffe517"),
    ("triggers", 154): (
        "8d7d03c1f81c36f656ed21cfbf0bd04258fef48ff7d3a1b02631407b96394abe",
        "0233534e0237b27e651bb8f747131ab74dfbcac60fa38ab9eab9306957da40d7"),
    ("triggers", 650): (
        "25db29713181526bd04da27186b533bcd8b441698914af0d35499117b37428f7",
        "debdf22bdbf6bc2c661f675c13d41c8738dc2d73bcdeb3107c798c636544d247"),
    ("triggers", 1095): (
        "6f348db14e839c1c5ad0772bc911c66564ad7c3e9236305ac6c75780a8aae74a",
        "3f64d756bcf4b2d4ef13f457e65fa73c2d5725f229a03fda8b64f99811cee33e"),
    ("triggers", 1402): (
        "9d8f7948e87dfa791f28f402c6711c19481da571d8b4e02b9abd175be4958703",
        "1f47ef83a3e827b0aa6be0762f4b262cba8f3b0bc6509ed1c9bcc0c1a52a37dc"),
    ("triggers", 1413): (
        "ac79f8e1b40d2ef7c7de40c18f672794bcbea7c0dc46c833430f78ec341e924c",
        "08b0305899c4c3ee81bc839a84d10d3465db4969c349cbff47e3f24449cbc6cc"),
    ("triggers", 1629): (
        "5caad126b54e70416a9acbe8b26e7f793fb567dfc1df2491ee1829e676fcf284",
        "e10ccee8aa425da24d32267dfdd3baba02d4c38b156039e6fc50851d51e4ca9d"),
    ("triggers", 1653): (
        "a28c672ece1e58b708e42dd8a666fb1481df55d875e8ea4a5e97d8a16c4ff4cf",
        "3d84820ddb4f818f795af460f09b60b0f39f0f548cbf32c7de88262bc695c3c8"),
    ("triggers", 1693): (
        "53c0b49e39ae6441d8ea2f596a6273520f8e0dcb217bcb13d6e21308f001155c",
        "cd6b5e14b154097892fa351ed3417af900606448f18535ee8effc7777c104f40"),
    ("triggers", 1704): (
        "76064c5015c8a22eb68a4c203e896445d34f9f9417484e79b950c12e40bf9076",
        "907ebcd4ec1d8acf8daa535d2ed74188219793fdb7e0984cb181e9dd0886cd66"),
    ("triggers", 1712): (
        "691560d00caa3e718ece64f42e3e0261c027eb05fe92154f86e4a123a0d9d48c",
        "a7eeeff5b52c90c0a2c72da8139cb6dff4902c04cf4499f22967a793957debbe"),
    ("triggers", 1730): (
        "2d7d46991337931fc2bb6958268907f580d925b72eff60c961f91dfc832fae09",
        "c02c557e74375ede2e0aa4c3defac0a0ef95a7f0ad6ff3d6163a38a2ffa9bcac"),
    ("triggers", 1750): (
        "bb1b6ccb809dffd891235b51b0993e84ea414f7e6d2e30cc5f706834f832cab3",
        "64101cde45481b9e73fb59cfc70e46c01dc66a1639b1e68bbaf06a8e74401db2"),
    ("triggers", 2166): (
        "3d5ae1a9874ba14018e0130002bd8716a7073bbdc257f6e60e39cb06c50bb0b1",
        "b79e0336028b3911d606a139706600e53bd1e5493ea927daa5b849ba81181a93"),
    ("triggers", 2751): (
        "64e0e7e7e06800089aec9835b1381bc4618a8c0438d0a3c6f58960b6fc65502a",
        "74dad980d1eeaa6f4fb3d1c46c41ac994fb21f0fe90f73923fb354bb158a4d16"),
    ("updatable_views", 1089): (
        "0fb044b425a19495207a767ccce86ec87db5f16d77a7f7e388ddb479c02345fa",
        "99430867c7ecc9ba47e7ed9ef821bf6f664e7dbecb07bd1d2a7989dae1df959e"),
    ("update", 307): (
        "214577f00fc63887aab5fefaaca22b70c5cf32e8b2e7de4dc8e2ff06414e8ad0",
        "4448dfcbf9b23cea72639ae7a85d930e2b152b33e3a0071a2dda2335ecfe04cb"),
    ("update", 355): (
        "45ea319c0ea19b422e4e1bb2c0af84012c2368828822ebd4c5233a56949eb015",
        "f245b17365ca7c550e9c6efa4bfaee94c0c7aead4d88d8736b2be7e773e1cb60"),
    ("update", 594): (
        "29a55850e14b757a0c3e8c78b0ce69b78336595489cf3828ce4e6ef70b1ace2d",
        "de5743af1460ac2b9b5cb398607610ecd582704b1e53c75b6f45b166809c0ad6"),
    ("with", 1560): (
        "80852f73d984491a068b03f278ae4b3af7c8fe1e9772ff4ec4b6a70532eabaa9",
        "f8a53b90cf8383b27c20ae19cc9343ef8a882dc334a50ab1b0ab317ffe22c381"),
}


def sources():
    found = {}
    for source, path, _ in vendored_sources():
        stem = path.stem
        if not any(k[0] == stem for k in PINS):
            continue
        text = path.read_text()
        for kind, a, b in source_spans(text):
            if kind != "sql":
                continue
            k = (stem, text.count("\n", 0, a) + 1)
            if k not in PINS or hashlib.sha256(text[a:b].encode()).hexdigest() != PINS[k][0]:
                continue
            assert k not in found
            found[k] = text[a:b]
    assert found.keys() == PINS.keys(), PINS.keys() - found.keys()
    return found


# name, type, supplied NEW datum and expected replacement
WRITES = {
    ("postgres_fdw", 1462): ("c3", "text", "abc", "abc_trig_update"),
    ("postgres_fdw", 1588): ("a", "int", -10, 0),
    ("postgres_fdw", 1915): ("f2", "text", "yes", "yes triggered !"),
    ("postgres_fdw", 2444): ("b", "text", "abc", "abc triggered !"),
    ("copy2", 9): ("e", "text", None, "before trigger fired"),
    ("insert", 402): ("b", "int", 9, 4),
    ("insert", 453): ("c", "text", "", "b"),
    ("insert", 592): ("a", "int", None, 2),
    ("plpgsql", 426): ("slotlink", "text", None, ""),
    ("plpgsql", 455): ("backlink", "text", "AB", "AB"),
    ("triggers", 154): ("f1", "int", -7, -70),
    ("triggers", 650): ("description", "text", "old", "updated in trigger"),
    ("triggers", 1693): ("a", "int", 2, 3),
    ("triggers", 1704): ("b", "int", 4, 5),
    ("triggers", 1712): ("c", "text", "c", "c did INSERT"),
    ("triggers", 1730): ("a", "int", 12, 13),
    ("triggers", 2166): ("b", "int", -30, 970),
    ("updatable_views", 1089): ("b", "int", None, 10),
    ("update", 307): ("b", "int", 0, 1),
    ("update", 355): ("c", "int", 2, 3),
    ("update", 594): ("b", "int", 5, 2),
}


def firing(fields, new, old=None, *, timing="before", image="new", state=None,
           changed=None, args=(), absent=(), nested=False, target=None, callee=None):
    return dict(columns=[tuple(pair.split()) for pair in fields.split(",")], new=new, old=old,
                timing=timing, image=image, state=state, changed=changed,
                args=list(args), absent=list(absent), nested=nested, target=target, callee=callee)



# Mutation targets are separate from the table whose trigger fires.
# A source table's partitioning, foreign access and unrelated policies
# are outside the ordinary-row contract.
LOOKUPS = {
    130: ("roomno", "wslot", "roomno"),
    179: ("name", "pslot", "pfname"),
    232: ("name", "iface", "sysname"),
}
REPLACE = {
    478: ("pslot", "slotname text,pfname text,slotlink text,backlink text"),
    507: ("wslot", "slotname text,roomno int,slotlink text,backlink text"),
    536: ("pline", "slotname text,phonenumber text,comment text,backlink text"),
    565: ("iface", "slotname text,sysname text,ifname text,slotlink text"),
    594: ("hslot", "slotname text,hubname text,slotno int,slotlink text"),
    623: ("phone", "slotname text,comment text,slotlink text"),
}


def destination(name, fields, rows, counts):
    return dict(name=name, columns=[tuple(pair.split()) for pair in fields.split(",")],
                rows=rows, counts=counts)


def target_cases(key):
    name, line = key
    if name == "plpgsql" and line in LOOKUPS:
        attr, table, col = LOOKUPS[line]
        rows = [["from", 1], ["stay", 2], [None, 3], ["from", 4]]
        for val, counts in [("to", [2]), ("from", []), (None, [])]:
            yield firing(f"{attr} text", [val], ["from"],
                         target=destination(table, f"{col} text,n int", rows, counts))
    elif name == "plpgsql" and line in REPLACE:
        table, fields = REPLACE[line]
        sample = [3 if spec.endswith("int") else f"f{i}" for i, spec in enumerate(fields.split(","))]
        old = ["before", *sample[1:]]
        new = ["after", *sample[1:]]
        other = ["other", *sample[1:]]
        rows = [old, other, old]
        yield firing(fields, new, old, image=None, target=destination(table, fields, rows, [2, 1]))
        yield firing(fields, new, old, image=None, target=destination(table, fields, [], [0, 1]))
        yield firing(fields, old, old, target=destination(table, fields, rows, []))
        if line == 594:
            moved = ["before", "changed", 3, None]
            yield firing(fields, moved, old, image=None, target=destination(table, fields, rows, [2, 1]))
    elif key == ("triggers", 1137):
        rows = [[5, 8], [5, 8], [None, 8], [5, None], [6, 8], [5, 7]]
        for v, counts in [(8, [2]), (None, [])]:
            after = [5, 8, 8] if v == 8 else [5, None, 2]
            yield firing("aid int,val1 int,val2 int", [5, v, 2], [5, 7, 2], changed=after,
                         target=destination("child", "aid int,val1 int", rows, counts))
    elif name == "triggers" and line in (1233, 1247):
        fields = "id int,parent int,nchildren int"
        inserting = line == 1233
        for parent, state in [(4, None), (None, None), (7, "22003")]:
            record = [2, parent, 0]
            rows = [[4, 1, 9], [4, None, None], [7, 1, 2147483647 if inserting else -2147483648]]
            yield firing(fields, record if inserting else None, None if inserting else record,
                         image="new" if inserting else "old", state=state,
                         target=destination("self_ref_trigger", fields, rows, [2] if parent == 4 else []))


def dump(name):
    return f"SELECT COALESCE(json_agg(row_to_json(r) ORDER BY r.ctid), '[]') FROM {name} r;"


def catalog_row(name):
    return f"""SELECT json_agg(json_build_array(a.attname,a.atttypid::int,NOT a.attnotnull,
              a.attgenerated='',a.attidentity='',NOT a.attisdropped) ORDER BY a.attnum)
      FROM pg_attribute a WHERE attnum>0 AND a.attrelid='public.{name}'::regclass;"""


TYPE_OIDS = {"int": 23, "text": 25, "date": 1082}


def catalog_columns(raw, expected):
    columns = json.loads(raw)
    assert columns == [[n, TYPE_OIDS[t], True, True, True, True] for n, t in expected]
    return [dict(name=n, type=t, nullable=True) for n, t in expected]


def sorted_rows(rows):
    return sorted(rows, key=lambda r: json.dumps(r, sort_keys=True))


def cases(key):
    name, line = key
    if ((name == "plpgsql" and line in LOOKUPS.keys() | REPLACE.keys()) or
            (name == "triggers" and line in (1137, 1233, 1247))):
        yield from target_cases(key)
    elif key in WRITES:
        field, ty, x, y = WRITES[key]
        fields = f"keep int,{field} {ty}"
        yield firing(fields, [12, x], changed=[12, y])
        if key in {("triggers", 154), ("triggers", 1693), ("postgres_fdw", 1588)}:
            yield firing(fields, [12, 2147483647], state="22003")
        if key == ("triggers", 1712):
            yield firing(fields, [12, "ok"], [12, None], changed=[12, "ok did UPDATE"])
            yield firing(fields, [12, None])
        if key == ("triggers", 1704):
            yield firing(fields, [12, 9], [12, 4], timing="after", changed=[12, 10])
    elif key == ("generated", 626):
        yield firing("a int,b int", [2, 6], changed=[10, 300])
    elif key == ("triggers", 1750):
        yield firing("b int,a int", [None, 6], [2, 3], changed=[None, None])
        yield firing("b int,a int", [9, -6], [2, 3], changed=[9, 3])
        yield firing("b int,a int", [-1, -2147483648], state="22003")
    elif key == ("copydml", 74):
        yield firing("id int", [8])
        yield firing("id int", [None], [7])
        yield firing("id int", None, [9], image="old")
    elif key == ("insert", 622):
        yield firing("b int", [None], image=None)
        yield firing("b int", [4], timing="after", image=None)
    elif key == ("rangefuncs", 492):
        yield firing("f1 int,data text", [3, "foo"], image=None)
    elif key == ("with", 1560):
        yield firing("a int", [-7])
    elif key == ("triggers", 1653):
        yield firing("a int,b text", [3, "x"])
        yield firing("a int,b text", [None, ""], [0, "a"])
    elif name == "triggers" and line in (607, 630):
        for left, right in [([3, 2, "red"], [3, 2, "red"]), ([3, 2, "red"], [3, 2, "blue"]),
                            ([3, 2, None], [3, 2, None]), ([None, 1, None], [None, 2, None])]:
            yield firing("f1 int,key int,color text", right, left)
    elif name == "triggers" and line in (1343, 1364):
        fields = "f1 int,key int,color text"
        if line == 1343:
            yield firing(fields, [3, 4, "red"], changed=[3, 5, "red trig modified"])
            yield firing(fields, [3, -4, None], changed=[3, -3, None])
            yield firing(fields, [3, None, "blue"])
            yield firing(fields, [3, 4, "blue"], [3, 2, "red"])
        else:
            yield firing(fields, [3, 4, "blue"], [3, 2, "red"], timing="after", image=None)
            yield firing(fields, [3, 5, "red"], timing="after", image=None)
    elif key in {("triggers", 534), ("postgres_fdw", 1788)}:
        fields = "f1 int,color text"
        yield firing(fields, [1, "a"])
        yield firing(fields, [2, ""], [1, "b"], args=["one", "two"])
        yield firing(fields, None, [9, None], image="old", args=["single"])
    elif key == ("triggers", 1075):
        for n, counts in [(1, [1, 1]), (-12, [1]), (0, [1])]:
            yield firing("id int", [n], target=destination("depth_c", "id int", [[8]], counts))
        yield firing("id int", [5], absent=["depth_c"], state="42P01")
        yield firing("id int", [None], state="22004")
    elif name == "triggers" and line in (892, 933):
        fields = "country_name text,continent text,city_id int,city_name text,population int"
        old = None if line == 892 else ["old", "past", 11, "town", 12]
        for country, rows, city, state in [
            ("here", [["here", 5, "east"]], 10, "42P01"),
            ("here", [["here", 5, "east"]], None, "42P01"),
            ("here", [["there", 3, "west"]], 10, "P0001"),
            ("here", [], 10, "P0001"),
        ]:
            lookup = destination("country_table", "country_name text,country_id int,continent text", rows, [])
            yield firing(fields, [country, None, city, "town", 9], old,
                         target=lookup, absent=["city_table"], state=state)
        yield firing(fields, ["here", None, 10, "town", 9], old, absent=["country_table"], state="42P01")
        if line == 892:
            yield firing(fields, [None, "east", 3, "new", 2], absent=["city_table"], state="42P01")
    elif key == ("plpgsql", 277):
        for new, old in [(["hub", 2], None), (None, ["hub", 2]), (["hub", 3], ["hub", 2])]:
            yield firing("name text,nslots int", new, old, state="42883", callee="tg_hub_adjustslots")
        yield firing("name text,nslots int", ["a", 4], ["b", 1], absent=["hslot"], state="42P01")
    elif name == "plpgsql" and line in (650, 802):
        link = "backlink" if line == 650 else "slotlink"
        fields = link + " text,slotname text"
        yield firing(fields, ["link", "name"], state="42883", callee=f"tg_{link}_set")
        yield firing(fields, None, ["link", "name"], state="42883", callee=f"tg_{link}_unset")
        yield firing(fields, ["", "name"])
        yield firing(fields, [None, "name"])
        yield firing(fields, ["link", "name"], ["link", "name"])
    elif key == ("triggers", 1095):
        for n in [None, 1, 5]:
            yield firing("id int", [n], state="U9999" if n == 1 else None)
        yield firing("id int", [5], nested=True)
    elif key == ("triggers", 1629):
        for arg, state in [("11", None), (None, None), ("bad", "22P02"), ("2147483648", "22003")]:
            args = ["note"] if arg is None else ["note", arg]
            yield firing("v int", [3], image=None, args=args, state=state)
    elif key == ("plpgsql", 397):
        for s in ["AA01", None, "B"]:
            yield firing("slotname text", [s], args=["AA"], state="P0001" if s == "B" else None)
    elif key == ("merge", 580):
        fields = "i int,txt text"
        yield firing(fields, [1, "a,b"])
        yield firing(fields, [None, 'A"B'], [1, ""])
        yield firing(fields, None, [3, None], image="old")
        yield firing(fields, [2, "two words"], timing="after", image=None)
    elif key == ("merge", 1418):
        fields = "city_id int,logdate date,peaktemp int,unitsales int"
        targets = ["measurement_y2006m02", "measurement_y2006m03", "measurement_y2007m01"]
        for day, target in [
            ("2006-02-01", 0), ("2006-02-28", 0), ("2006-03-01", 1),
            ("2006-04-01", None), ("2007-01-17", 2), ("2007-02-01", None), (None, None),
        ]:
            # Only the reached target needs absence evidence.
            yield firing(fields, [3, day, 0, 2], absent=[] if target is None else [targets[target]],
                         state="P0001" if target is None else "42P01")
        for day, dest in [("2006-02-03", targets[0]), ("2006-03-28", targets[1]), ("2007-01-02", targets[2])]:
            yield firing(fields, [12, day, 3, None], image=None,
                         target=destination(dest, fields, [[8, "2007-01-01", 1, 2]], [1]))
    else:
        assert (name, line) in {("object_address", 36), ("triggers", 1402), ("triggers", 1413), ("triggers", 2751)}
        yield firing("id int", [1], state="2F005")


def literal(v):
    return "NULL" if v is None else sql_literal(v) if isinstance(v, str) else str(v)


def values(row):
    return ",".join(map(literal, row))


def observe(pg, sql, case):
    cols = case["columns"]
    old, new = case["old"], case["new"]
    event = "insert" if old is None else "delete" if new is None else "update"
    timing = case["timing"]
    decl = ",".join(n + " " + t for n, t in cols)
    fn = re.match(r"(?i)CREATE\s+(?:OR\s+REPLACE\s+)?FUNCTION\s+([^()]+)\(", sql)[1].strip()
    setup = ('BEGIN; SET LOCAL search_path TO public, pg_catalog; SET LOCAL datestyle = ISO; '
             'CREATE SCHEMA "S 1"; CREATE SCHEMA addr_nsp; '
             f'CREATE TABLE probe({decl}); {sql.rstrip(";")};')
    dest = case["target"]
    before, after = "", ""
    if dest is not None:
        name = dest["name"]
        fields = ",".join(f"{n} {t}" for n, t in dest["columns"])
        setup += f"CREATE TABLE {name}({fields});"
        for data in dest["rows"]:
            setup += f"INSERT INTO {name} VALUES({values(data)});"
        before, after = catalog_row(name) + dump(name), dump(name)
    if old is not None:
        setup += f"INSERT INTO probe VALUES({values(old)});"
    setup += (f"CREATE TRIGGER tg {timing} {event} ON probe FOR EACH ROW "
              f"EXECUTE FUNCTION {fn}({values(case['args'])});")
    if case["nested"]:
        setup += """CREATE TABLE outer_table(id int);
        CREATE FUNCTION outer_handler() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN INSERT INTO probe VALUES(NEW.id); RETURN NEW; END$$;
        CREATE TRIGGER outer_trigger BEFORE INSERT ON outer_table FOR EACH ROW EXECUTE FUNCTION outer_handler();
        """
        run = f"INSERT INTO outer_table VALUES({values(new)}); SELECT row_to_json(probe) FROM probe"
    elif event == "insert":
        run = f"INSERT INTO probe VALUES({values(new)}) RETURNING row_to_json(probe)"
    elif event == "delete":
        run = "DELETE FROM probe RETURNING row_to_json(probe)"
    else:
        patch = ",".join(f"{n}={literal(v)}" for (n, _), v in zip(cols, new, strict=True))
        run = f"UPDATE probe SET {patch} RETURNING row_to_json(probe)"
    output, stderr = trigger_output(pg, setup + " SET LOCAL search_path TO pg_catalog, public; " +
                                     TRIGGER_BINDING + catalog_row("probe") + before + run + ";" + after + "ROLLBACK", case["state"])
    binding = dict(json.loads(output[0]), arguments=case["args"])
    warnings = re.findall(r"(?m)^WARNING:  01000: (.*)$", stderr)
    notices = re.findall(r"(?m)^NOTICE:  00000: (.*)$", stderr)
    if case["state"] == "42883":
        assert f'function {case["callee"]}(' in stderr, stderr
    if case["state"] == "42P01":
        assert f'relation "{case["absent"][0]}" does not exist' in stderr, stderr
    site = dict(schema="public", table="probe", rowLevel=True, operation=event, timing=timing)
    table = dict(schema="public", name="probe", exposeUnqualified=True,
                 columns=catalog_columns(output.pop(1), cols))
    schema = dict(tables=[table], triggerBinding=binding, triggerInvocation=site,
                  triggerImages=dict(old=old, new=new, absentTargets=case["absent"]),
                  triggerDepth=2 if case["nested"] else 1)
    if case["callee"]:
        callee = case["callee"]
        assert re.fullmatch("[a-z_]+", callee)
        assert native(pg, f"SELECT NOT EXISTS (SELECT FROM pg_proc WHERE proname='{callee}')"
                          f" AND NOT EXISTS (SELECT FROM pg_type WHERE typname='{callee}')") == "t"
        definition = re.sub(r"(?i)(function\s+)", r"\1public.", sql, count=1)
        assert definition != sql
        schema.update(routineRegistry=dict(searchPath=["pg_catalog", "public"], definitions=[definition]),
                      plpgsqlRoutineAbsence=dict(name=callee, complete=True, visibleType=False, publicUsage=True))
    if dest is not None:
        attrs = catalog_columns(output.pop(1), dest["columns"])
        initial = json.loads(output.pop(1))
        supplied = [[row[n] for n, _ in dest["columns"]] for row in initial]
        assert supplied == dest["rows"]
        schema["tables"].append(dict(schema="public", name=name, exposeUnqualified=True, columns=attrs))
        schema["triggerRelation"] = dict(schema="public", name=name, rows=supplied, complete=True)
    report = dict(stage="trigger-firing", triggerOid=binding["triggerOid"], depth=schema["triggerDepth"],
                  sqlstate=case["state"] or "00000", notices=notices, warnings=warnings)
    if case["state"]:
        assert len(output) == 1, output
    else:
        if dest is not None:
            rows = json.loads(output.pop())
            report["outputRelation"] = dict(schema="public", name=name, counts=dest["counts"],
                                            rows=sorted_rows(rows))
        image = case["image"]
        returned = {"new": case["changed"] or new, "old": old, None: None}[image]
        original = old if new is None else new
        effect = original if timing == "after" else returned

        def row(v):
            return None if v is None else dict(zip((n for n, _ in cols), v, strict=True))

        assert [json.loads(line) for line in output[1:]] == ([] if effect is None else [row(effect)]), (
            sql, case, output, stderr)
        report.update(returnedImage=image, returnedRow=row(returned), effectiveRow=row(effect))
    return schema, report


def malformed(key, schema):
    if key == ("plpgsql", 478):
        for name, value in [("complete", False), ("schema", "other"), ("name", "probe"),
                            ("rows", [[1]]), ("rows", [[1, 2, 3, 4]])]:
            bad = deepcopy(schema)
            bad["triggerRelation"][name] = value
            yield bad
        bad = deepcopy(schema)
        bad["tables"][1]["columns"][0]["nullable"] = False
        yield bad
        bad = deepcopy(schema)
        bad["tables"][1]["exposeUnqualified"] = False
        yield bad
        bad = deepcopy(schema)
        bad["triggerImages"]["absentTargets"] = ["pslot"]
        yield bad
        yield {k: v for k, v in schema.items() if k != "triggerRelation"}
    if key == ("triggers", 1075):
        # The dynamic INSERT is bounded by the actual signed-int4 datum.
        bad = deepcopy(schema)
        bad["triggerImages"]["new"] = ["one"]
        yield bad
        bad = deepcopy(schema)
        bad["triggerRelation"]["name"] = "elsewhere"
        yield bad
    if key == ("plpgsql", 277):
        for k, v in [("name", "other"), ("visibleType", True), ("complete", False)]:
            bad = deepcopy(schema)
            bad["plpgsqlRoutineAbsence"][k] = v
            yield bad
        yield {k: v for k, v in schema.items() if k not in {"plpgsqlRoutineAbsence", "routineRegistry"}}
    if key == ("triggers", 892):
        bad = deepcopy(schema)
        bad["triggerRelation"]["rows"] *= 2
        yield bad
    if key == ("triggers", 1693):
        for field in ["typeBits", "functionName", "table", "triggerOid"]:
            bad = deepcopy(schema)
            bad["triggerBinding"][field] = 0 if field in ("typeBits", "triggerOid") else "mismatch"
            yield bad
        for old, new in [(None, [12]), (None, [12, 2147483648]), ([12, 2], [12, 3]), (None, [12, "5"])]:
            bad = deepcopy(schema)
            bad["triggerImages"].update(old=old, new=new)
            yield bad
        yield {**schema, "triggerDepth": 0}
        yield {**schema, "triggerDepth": 129}
    if key == ("triggers", 1629):
        bad = deepcopy(schema)
        bad["triggerBinding"]["bytes"] = []
        yield bad
    if key == ("merge", 1418):
        bad = deepcopy(schema)
        bad["triggerImages"]["absentTargets"] = ["other"]
        yield bad
        bad = deepcopy(schema)
        bad["triggerImages"]["new"][1] = "2023-02-29"
        yield bad


def descriptor_outcome(key, schema):
    if key == ("merge", 1418) and schema.get("triggerRelation", {}).get("name") == "measurement_y2006m02":
        return "unsupported", "pg_scalar_operands"
    if key in {("merge", 1418), ("triggers", 892), ("triggers", 933)}:
        return "invalid", "relation_binding"
    if key in {("object_address", 36), ("triggers", 1402), ("triggers", 1413), ("triggers", 2751)}:
        return "unsupported", "routine_plpgsql_fallthrough"
    if key in {("plpgsql", 277), ("plpgsql", 650), ("plpgsql", 802)}:
        return "unsupported", "function_signature"
    if key == ("triggers", 1075):
        return "unsupported", "plpgsql_dynamic_sql"
    if key == ("triggers", 1629):
        return "unsupported", "plpgsql_assignment_cast"
    return "valid", None


def verify(path, key, sql, schema, kind, expected, *, expected_descriptor=None):
    from check_plpgsql_creation_actions_cli import check_registration

    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        proc = invoke(["--assurance", tier, *flags], stdin=sql)
        model = json.loads(proc.stdout)
        assert proc.returncode == EXIT_CODES[model["status"]]
        install = model.pop("creationAssurance")
        check_registration(EXE, schema, sql, install)
        assert model["stage"] == "plpgsql-body"
        if kind == "firing":
            ok = expected["sqlstate"] == "00000"
            assert model["status"] == (good if ok else bad), (key, schema, model)
            assert model["triggerInvocationChecked"] and model["externalConditions"]
            if not ok:
                assert model["diagnostic"]["code"] == "postgresql." + expected["sqlstate"]
            report = model["triggerTransfer"].copy()
            descriptor = report.pop("descriptorStatus")
            code = report.pop("descriptorDiagnostic")
            assert (descriptor, code) == (expected_descriptor or descriptor_outcome(key, schema)), (key, model)
            if "outputRelation" in report:
                report = deepcopy(report)
                rel = report["outputRelation"]
                rel["rows"] = sorted_rows(rel["rows"])
            assert report == expected, (key, report, expected)
        elif kind == "open" and descriptor_outcome(key, schema)[1] == "routine_plpgsql_fallthrough":
            assert model["status"] == bad and model["diagnostic"]["code"] == "postgresql.2F005"
            assert model["externalConditions"] and "triggerInvocationChecked" not in model
            assert "staticContract" not in model and "triggerTransfer" not in model
            assert model["triggerFallthrough"] == dict(stage="trigger-firing", scope="every-entry",
                                                       sqlstate="2F005", control=[], frameUnchanged=True)
        elif kind == "descriptor":
            assert model["status"] == good and model["triggerInvocationChecked"]
            assert "triggerTransfer" not in model
        elif kind == "guard":
            assert model["status"] == "unsupported" and "triggerTransfer" not in model, (key, model)
            assert model["diagnostic"]["code"] == "plpgsql_trigger_transfer"
            assert "bodyContext" not in model
        else:
            assert kind == "open" and "triggerTransfer" not in model
            assert model["bodyContext"]["site"] == ("descriptor" if key == ("postgres_fdw", 1462) else "trigger")
            prior = symbolic_body(model)
            assert prior["status"] == "unsupported"
            fact = prior["staticContract"]
            if key in WRITES or key in {("generated", 626), ("triggers", 1750)}:
                assert fact["kind"] == "trigger-fields"
            else:
                assert fact["kind"] == "trigger-transfer" and fact["stage"] == "trigger-firing"
                assert fact["conditions"] and fact["obligations"]
                assert fact["control"] and "conditionalSqlstate" not in fact
        if tier == "contract":
            body, registration = model, install
        else:
            assert model.get("triggerTransfer") == body.get("triggerTransfer")
            assert model.get("staticContract") == body.get("staticContract")
            assert model.get("bodyContext") == body.get("bodyContext")
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    statement, = json.loads(typed.stdout)["statements"]
    assert statement["static"] == {**registration, "bodyAssurance": body}


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    total = guards = 0
    for key, raw in sources().items():
        printed = canonical(raw)
        assert hashlib.sha256(printed.encode()).hexdigest() == PINS[key][1], key
        for sql in (raw, printed):
            verify(path, key, sql, {"tables": []}, "open", None)
            guards += 1
            for i, case in enumerate(cases(key)):
                schema, report = observe(pg, sql, case)
                verify(path, key, sql, schema, "firing", report)
                total += 1
                if i == 0:
                    if key == ("triggers", 1693):
                        # An ordinary descriptor check is still available if
                        # no complete firing has been supplied.
                        for missing in ("triggerDepth", "triggerBinding", "triggerImages"):
                            partial = {k: v for k, v in schema.items() if k != missing}
                            verify(path, key, sql, partial, "descriptor", None)
                            guards += 1
                    for bad in malformed(key, schema):
                        verify(path, key, sql, bad, "guard", None)
                        guards += 1
    return total, guards


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        total, guards = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked {len(PINS)} row trigger declarations, {total} native firings and {guards} open, descriptor-only or excluded inputs.")


if __name__ == "__main__":
    main()
