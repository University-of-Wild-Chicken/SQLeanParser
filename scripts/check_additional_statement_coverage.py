#!/usr/bin/env python3
"""Check separately frozen SQL literals found after the first diagnostic.

The PostgreSQL backend receives raw parser inputs only. Verify that the two
previously untyped scripts now have real typed nodes and that every decision
already made at this baseline survives, including nested diagnostics.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check_literal_statement_coverage as replay
from check_assurance_cli import EXE
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_production_coverage import digest
from check_typed_production_incidence_cli import native_observations

INDEX = replay.INDEX.parent.parent / "2026-12-16-utilities/additional-literals.tsv"
CHECKSUM = "632e675867f142506f4ef326eef0db4230dbd27c84df20ee9c24334e37d581d1"
PRIOR = "08413ee242c15bc53f282a33fc59b707c5c3a4cfc8a47400cc3c335094873eb6"
UNTYPED = {
    "cfa5836db586078db4b07b5d17c9528be12f663d1a8d69c2cea5578ae0de530a": "routine",
    "30fc660da823a0f69b0969c8fd8762cab797a32f11fd314648da2bae5d63dcf2": "query",
}


def nested(binary, row, current):
    """An unresolved invocation needs a contract in both spellings."""
    contracts = []
    for i, (_, _, body) in enumerate(current["statements"]):
        if not body or body[0] != "unsupported":
            continue
        def parse(text):
            data = subprocess.check_output([binary, "--postgres-typed"], input=text, text=True, timeout=60)
            return json.loads(data)["statements"]
        first = parse(row["sql"])[i]
        second, = parse(first["canonical"])
        a, b = [item["static"]["bodyAssurance"] for item in (first, second)]
        proof = a["staticContract"]
        require(a["diagnostic"] == b["diagnostic"] and proof == b["staticContract"]
                and replay.decision(a) == replay.decision(b) == body
                and proof["stage"] and proof["obligations"] and proof["conditions"], (row["id"], i))
        contracts.append(dict(sqlSha256=row["id"], ordinal=i, contract=proof))
    return contracts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path, default=ROOT / ".lake/additional-statement-coverage.json")
    args = parser.parse_args()
    start = digest(args.binary)
    rows = replay.inputs(INDEX, CHECKSUM, 1029)
    earlier = {line.split("\t")[0] for line in replay.INDEX.read_text().splitlines()[1:]}
    require(digest(replay.INDEX) == replay.INDEX_SHA256 and
            earlier.isdisjoint(row["id"] for row in rows), "diagnostic inputs overlap")
    with TemporaryDirectory() as tmp:
        raw, version = native_observations(args.local_bin.resolve(), rows, Path(tmp))
    require(raw == {row["id"]: row["raw"] for row in rows}, "additional raw outcomes changed")
    accepted = [row for row in rows if row["raw"].startswith("00000|")]
    require(len(accepted) == 869 and {r["id"] for r in accepted if not r["previous"]} == UNTYPED.keys(),
            "changed typed baseline")
    for row in accepted:
        if not row["previous"]:
            row["previous"] = [[UNTYPED[row["id"]], None, None]]
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda row: replay.observe(args.binary, row), accepted))
    obligations = replay.preserve(accepted, results, "2026-12-16-obligations",
                                  "6f15f61ae387526590a15f0d0c5eea7ebc002b32304f45120e736cba59d916e9",
                                  filename="additional-statement-coverage.json")
    require(obligations["statements"]["before"] == {"valid": 449, "invalid": 450, "unsupported": 41}
            and "unsupported" not in obligations["statements"]["after"], obligations)
    entries = replay.preserve(accepted, results, "2026-12-16-entries",
                              "ce20fbf76677f94b0701ed55702947624cad843b2ba922e4fa8a468de4030353",
                              filename="additional-statement-coverage.json")
    fixtures = replay.preserve(accepted, results, "2026-12-16-fixtures",
                               "2eaf8133a3bb9dfa78eedf7ab19707d0b812495931435d6280a7eda456d02e42",
                               filename="additional-statement-coverage.json")
    batches = replay.preserve(accepted, results, "2026-12-16-batches",
                               "340934de3753528ce2f756ddf1c16154faa10a265bb680ae5dc24a348ea16a80",
                               filename="additional-statement-coverage.json")
    calls = replay.preserve(accepted, results, "2026-12-16-calls",
                               "d44eb88f2dc666aeb27c566dbec21200a3ab7356e6e722cf3e25e27e643d1233",
                               filename="additional-statement-coverage.json")
    actuals = replay.preserve(accepted, results, "2026-12-16-actuals",
                               "a801a4640548d9f2c94ce92c868ed6b0c896bc3794cc63e9f7ca72e4c34cbfb9",
                               filename="additional-statement-coverage.json")
    sessionsql = replay.preserve(accepted, results, "2026-12-16-sessionsql",
                               "521bbb57d4aa3d63414797830aec370e4e1862d579151a863cdcb96409d0352d",
                               filename="additional-statement-coverage.json")
    triggers = replay.preserve(accepted, results, "2026-12-16-triggers",
                               "b72731379220efd20d0f92674209aa6c4ff077f6e0a81b5ccfd3ce931d8d3f65",
                               filename="additional-statement-coverage.json")
    overloads = replay.preserve(accepted, results, "2026-12-16-overloads",
                               "d70cf22cf9e83f45cfda2686c501372069e074da8844fc68b020d835907d219e",
                               filename="additional-statement-coverage.json")
    lookups = replay.preserve(accepted, results, "2026-12-16-lookups",
                               "4096e1043c5fa668a03cb19a2d5ac170f21191ece30a4595bbc3f5d5a72222ca",
                               filename="additional-statement-coverage.json")
    contexts = replay.preserve(accepted, results, "2026-12-16-contexts",
                               "182f26b7255c2c39f4e03cf090266135d9f53cfaac3603bc179f45d3611daefd",
                               filename="additional-statement-coverage.json")
    namespaces = replay.preserve(accepted, results, "2026-12-16-namespaces",
                               "770408234633c6f3e93c6af78a416370c37a960d2e61fa9f34128cb4b40b2e7d",
                               filename="additional-statement-coverage.json")
    domains = replay.preserve(accepted, results, "2026-12-19-domains",
                               "d1dc050ae8d58c0381a36ce0b31d2edc118ea4081ab28c3f1397bb545a185789",
                               filename="additional-statement-coverage.json")
    named_rows = replay.preserve(accepted, results, "2026-12-19-rows",
                               "59db3dc6432d1054c729043b22f620f2f9ed18b7343886f98a21afe3ba17bca9",
                               filename="additional-statement-coverage.json")
    local_types = replay.preserve(accepted, results, "2026-12-19-locals",
                               "da1e6830bd16cc1da27d65b4d117ce2a4fd22df48852ef2ab51043f292ed95b3",
                               filename="additional-statement-coverage.json")
    type_lookups = replay.preserve(accepted, results, "2026-12-19-types",
                               "552d799d5cab477ff55479ef5d86407b32bee83bb7c8511d236470027356d264",
                               filename="additional-statement-coverage.json")
    setting_replay = replay.preserve(accepted, results, "2026-12-19-settings",
                               "4323f43ad69c16b4f2cdc48258f7f3ff69fb48d0ca996bf6755c10343f931b5a",
                               filename="additional-statement-coverage.json")
    rename_replay = replay.preserve(accepted, results, "2026-12-19-renames",
                               "f4305b4b8b63e84943b2bb50650995b2e1f68a9d0890bf2a7fafb196bf7ea75e",
                               filename="additional-statement-coverage.json")
    privilege_replay = replay.preserve(accepted, results, "2026-12-19-privileges",
                               "a622ceca9117ee0249a2689efdb345508b74084d680c90eb8ab7fcbd06d79642",
                               filename="additional-statement-coverage.json")
    lookup_replay = replay.preserve(accepted, results, "2026-12-19-lookups",
                               "cf6167d8e9cc8073334339a60b49fe332a83a7488abb8f168b3404dceb58a0f1",
                               filename="additional-statement-coverage.json")
    registration_replay = replay.preserve(accepted, results, "2026-12-19-registrations",
                               "913c95bbd3029c57a5d8c811afedb0d248adff4e00cf4dd38b140e27a7827e8a",
                               filename="additional-statement-coverage.json")
    routine_inputs_replay = replay.preserve(accepted, results, "2026-12-21-routine-inputs",
                               "c0b3861c122923d3cce9f72d058bc26346aca438f89cf603998e1365081de9c5",
                               filename="additional-statement-coverage.json")
    bindings_replay = replay.preserve(accepted, results, "2026-12-21-bindings",
                               "1cc6d58953faec5de5c1c27c8757c85c1d99ec0a7f7d111ebfb8930c370407f8",
                               filename="additional-statement-coverage.json")
    transitions_replay = replay.preserve(accepted, results, "2026-12-21-transitions",
                               "5722e644c268edaabf5104485cc350fbc441dcebb28a5f633572a7d2fa90132e",
                               filename="additional-statement-coverage.json")
    identities_replay = replay.preserve(accepted, results, "2026-12-21-identities",
                               "65640ef9c7dcfed3cc36b66353c81e2cccf433b8a5c761e744f5870666c2fcf3",
                               filename="additional-statement-coverage.json")
    resolutions_replay = replay.preserve(accepted, results, "2026-12-21-resolutions",
                               "9a1270853b53ad88313608c69d4679334b60f512b60ff03053c724e84ac43a55",
                               filename="additional-statement-coverage.json")
    attributes_replay = replay.preserve(accepted, results, "2026-12-21-attributes",
                               "1af18248ab433140f67b5484134d2138a0171b1bf51ec18d134d0ad8b8587519",
                               filename="additional-statement-coverage.json")
    portals_replay = replay.preserve(accepted, results, "2026-12-21-portals",
                               "a16c4de4321b4d6b4ad2610ce5f38a784cd0c068aeb088a09f7331614d17cd95",
                               filename="additional-statement-coverage.json")
    compilation_replay = replay.preserve(accepted, results, "2026-12-21-compilation",
                               "dd1dd62c923879c38670927831859be99aeb56b692e1682b92f7f6f13bda8a94",
                               filename="additional-statement-coverage.json")
    literals_replay = replay.preserve(accepted, results, "2026-12-21-literals",
                               "93d75cf15270f9fffc905561563c58eee1d4eaa30e13cec5dbd0993ab2ed3c3e",
                               filename="additional-statement-coverage.json")
    destinations_replay = replay.preserve(accepted, results, "2026-12-21-destinations",
                               "5b7c51f4137d974d1275957c99530b20217039e97843314eeb8b23b696ee5656",
                               filename="additional-statement-coverage.json")
    destination_registrations_replay = replay.preserve(accepted, results, "2026-12-21-registrations",
                               "cc8a6c69131fea0daa47e4689caed5cb69c9734fd0548adbbf4ce44770bb4b92",
                               filename="additional-statement-coverage.json")
    execution_replay = replay.preserve(accepted, results, "2026-12-21-execution",
                               "1e4bcfe06c06966e7eb192e2e42e577ac696fc4dc03a06a4a0ac2e3de33b2be4",
                               filename="additional-statement-coverage.json")
    type_paths_replay = replay.preserve(accepted, results, "2026-12-21-type-paths",
                               "bbbd5fc23d64b976082cddadcefe485394a82377b8860459b9b2a25d4bfc9667",
                               filename="additional-statement-coverage.json")
    object_paths_replay = replay.preserve(accepted, results, "2026-12-21-object-paths",
                               "ec0c6d23854b2ff543f28ac54572600b1ab1bf9f88da833cf0f50ebad85cf18a",
                               filename="additional-statement-coverage.json")
    dependencies_replay = replay.preserve(accepted, results, "2026-12-21-dependencies",
                               "517acff63ddeaeba94b2d42cc3c33ef5a2c4c9dde948ddff9194b613ec4da82a",
                               filename="additional-statement-coverage.json")
    relocations_replay = replay.preserve(accepted, results, "2026-12-21-relocations",
                               "2bec8d6608f95c6374f36ff6b7936138d24c30bc17e5ffc93cb26af6f6e98667",
                               filename="additional-statement-coverage.json")
    routine_lookup_replay = replay.preserve(accepted, results, "2026-12-21-routine-lookup",
                               "26b4e01fa8bdb97651b363338e4b3142062b28f4452eed7f66dbf5f4b66b9cee",
                               filename="additional-statement-coverage.json")
    session_actions_replay = replay.preserve(accepted, results, "2026-12-21-session-actions",
                               "63343e6d3f825eb8a2256b78b9db468c3f20e1d339b1c0a0015f0713392bca33",
                               filename="additional-statement-coverage.json")
    stock_settings_replay = replay.preserve(accepted, results, "2026-12-21-stock-settings",
                               "77e394e6bc4caf20de81828de275582cb55dc66f10dc5eecb853f4de755aea13",
                               filename="additional-statement-coverage.json")
    stock_values_replay = replay.preserve(accepted, results, "2026-12-22-stock-values",
                               "0168cd8dc34c39312ce6f79dafcdcc5269378c870989005c88310d1f152d43e8",
                               filename="additional-statement-coverage.json")
    transaction_modes_replay = replay.preserve(accepted, results, "2026-12-22-transaction-modes",
                               "ebe1be242c9ecafdd1e481d3afef47fe380e025f5296c08a80f0a111aaf6e674",
                               filename="additional-statement-coverage.json")
    identity_actions_replay = replay.preserve(accepted, results, "2026-12-22-identity-actions",
                               "8f4a479def3f0705bba3a9f8c99f771486d3f0ef6c0cc205978f93117f716046",
                               filename="additional-statement-coverage.json")
    transaction_control_replay = replay.preserve(accepted, results, "2026-12-22-transaction-control",
                               "25116d3813d8f39ab2c1970c45f4f1d9355671f1acec1a68167aefc298fa023c",
                               filename="additional-statement-coverage.json")
    cursor_sessions_replay = replay.preserve(accepted, results, "2026-12-22-cursor-sessions",
                               "9cbdd96ecf4a065d65967af10898ceab19c995b7154bbc037c4897d36569bbd7",
                               filename="additional-statement-coverage.json")
    system_types_replay = replay.preserve(accepted, results, "2026-12-22-system-types",
                               "f428c138268b656ea8afd9a5f438a901a29fe4cffed43cb4f3c52b51ebef2bdf",
                               filename="additional-statement-coverage.json")
    role_booleans_replay = replay.preserve(accepted, results, "2026-12-22-role-booleans",
                               "836a2a48dc03605fe809a79b4f463149bb7bd5739d92c0475dffcd5fee3b03dc",
                               filename="additional-statement-coverage.json")
    cursor_cardinality_replay = replay.preserve(accepted, results, "2026-12-22-cursor-cardinality",
                               "ef8171e3fb8bca8e85e28528769f495bd97a15d3c486091ce86d604de59afcd7",
                               filename="additional-statement-coverage.json")
    fixed_settings_replay = replay.preserve(accepted, results, "2026-12-22-fixed-settings",
                               "581a7ae4e0c639dc2f717603ad70c9769bef1d2d90f3518daad3416b98906e91",
                               filename="additional-statement-coverage.json")
    role_enums_replay = replay.preserve(accepted, results, "2026-12-22-role-enums",
                               "53d30ec54cf009bacc170234ca15cf7625f42857942368ef7f4ecb21bf2931b4",
                               filename="additional-statement-coverage.json")
    client_encoding_replay = replay.preserve(accepted, results, "2026-12-22-client-encoding",
                               "1e397b1bfd1c5e7808216469593ff98595357b550a37f0a12c4d3d31c5236c4f",
                               filename="additional-statement-coverage.json")
    role_numbers_replay = replay.preserve(accepted, results, "2026-12-22-role-numbers",
                               "7260b53256243986dc65756ec22ac99798682d1b0554fc7a36296c180ae8c9ca",
                               filename="additional-statement-coverage.json")
    membership_identities_replay = replay.preserve(accepted, results, "2026-12-22-membership-identities",
                               "10c77392c01639374a7a0bf0f223433eec3dd10cb52b32239362adc7adc26360",
                               filename="additional-statement-coverage.json")
    time_zone_offsets_replay = replay.preserve(accepted, results, "2026-12-22-time-zone-offsets",
                               "6ff944c8c52df45b7ac7711964f02237347afc9ddb5ff6d2e17aea0f7ac7cffe",
                               filename="additional-statement-coverage.json")
    running_modes_replay = replay.preserve(accepted, results, "2026-12-22-running-modes",
                               "b0e49fdd3a3174132a3cf0e80e8279df3dde7f3f2476c40cac4d17330949abdc",
                               filename="additional-statement-coverage.json")
    setting_hooks_replay = replay.preserve(accepted, results, "2026-12-22-setting-hooks",
                               "8f71d7c82aa568b1f3a706a571e1e19ba73ee2f74b71dd54a245a66a5f03830b",
                               filename="additional-statement-coverage.json")
    statements = replay.summary(results, accepted, 1)
    bodies = replay.summary(results, accepted, 2)
    contracts = [entry for row, current in zip(accepted, results, strict=True)
                 for entry in nested(args.binary, row, current)]
    require(statements["before"] == {"valid": 395, "invalid": 386, "unsupported": 157}
            and sum(statements["after"].values()) == 940 and "unsupported" not in statements["added"], statements)
    require(bodies["before"] == {"unsupported": 3}
            and len(contracts) == bodies["after"].get("unsupported", 0), bodies)
    require(start == digest(args.binary) and digest(INDEX) == CHECKSUM, "inputs changed during replay")
    report = dict(parserSha256=start, referenceParserSha256=PRIOR, indexSha256=CHECKSUM,
                  serverVersion=version, rawInputs=len(rows), rawAccepted=len(results),
                  newlyTyped=sorted(UNTYPED), statements=statements, bodies=bodies, sinceObligations=obligations, sinceEntries=entries, sinceFixtures=fixtures, sinceBatches=batches, sinceCalls=calls, sinceActuals=actuals, sinceSessionsql=sessionsql, sinceTriggers=triggers, sinceOverloads=overloads, sinceLookups=lookups, sinceContexts=contexts, sinceNamespaces=namespaces, sinceDomains=domains, sinceRows=named_rows, sinceLocals=local_types, sinceTypes=type_lookups, sinceSettings=setting_replay, sinceRenames=rename_replay, sincePrivileges=privilege_replay, sinceCatalogLookups=lookup_replay, sinceRegistrations=registration_replay, sinceRoutineInputs=routine_inputs_replay, sinceBindings=bindings_replay, sinceTransitions=transitions_replay, sinceIdentities=identities_replay, sinceResolutions=resolutions_replay, sinceAttributes=attributes_replay, sincePortals=portals_replay, sinceCompilation=compilation_replay, sinceLiterals=literals_replay, sinceDestinations=destinations_replay, sinceDestinationRegistrations=destination_registrations_replay, sinceExecution=execution_replay, sinceTypePaths=type_paths_replay, sinceObjectPaths=object_paths_replay, sinceDependencies=dependencies_replay, sinceRelocations=relocations_replay, sinceRoutineLookup=routine_lookup_replay, sinceSessionActions=session_actions_replay, sinceStockSettings=stock_settings_replay, sinceStockValues=stock_values_replay, sinceTransactionModes=transaction_modes_replay, sinceIdentityActions=identity_actions_replay, sinceTransactionControl=transaction_control_replay, sinceCursorSessions=cursor_sessions_replay, sinceSystemTypes=system_types_replay, sinceRoleBooleans=role_booleans_replay, sinceCursorCardinality=cursor_cardinality_replay, sinceFixedSettings=fixed_settings_replay, sinceRoleEnums=role_enums_replay, sinceClientEncoding=client_encoding_replay, sinceRoleNumbers=role_numbers_replay, sinceMembershipIdentities=membership_identities_replay, sinceTimeZoneOffsets=time_zone_offsets_replay, sinceRunningModes=running_modes_replay, sinceSettingHooks=setting_hooks_replay)
    args.report_json.write_text(json.dumps(dict(**report, rows=results, conditionalBodies=contracts),
                                           sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
