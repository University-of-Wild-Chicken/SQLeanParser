#!/usr/bin/env python3
"""Replay a frozen cohort of SQL string literals in the Python CLI checks.

PostgreSQL raw-parses every literal and analyzes the six reviewed signature
errors in both spellings. Each accepted script is passed separately to
SQLean, preserving statement order and the distinction between an outer
declaration and a nested body. No input SQL is executed.
"""
import argparse
import ast
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_production_coverage import digest
from check_session_parameters_cli import observe as describe
from check_typed_production_incidence_cli import native_observations
from summarize_literal_bodies import body_evidence

INDEX = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-16-execution/literal-statements.tsv"
INDEX_SHA256 = "1a9635625dbe992c4981e1aacee1abc03a4a1210171312bd24dce1a3f1abfd66"
PRIOR = "5612a662fc2b60bb594df40166080cc5fd9da688398c4f4ba5fc420acfb93263"
# Only these six outer SELECT statements replace the generic diagnostic.
# Bind the rendered SQL to the reviewed source hashes before Parse/Describe.
STOCK_SIGNATURE_ERRORS = {
    "f7429af844636c5431cc1b4fcc555dd93639247295c5bbf953323facb03f9ed7",  # lower(1)
    "9bb4834d08df91dac1fa99d8c944d16eb5ec8634e070fb751b1ee4c088992564",  # abs(true)
    "20f7eaab56f8f46528d51015a257ae6e2baee3710f79507a0b7c7c86d6589f85",  # substr('a')
    "dda94ca9393f61446cf24f77831feac2c68803cb2575814e2a4d993582f53bea",  # SUBSTRING()
    "17593d1db35146c9de5c18af2d2117aa62cdde4db05460f76f77fc7c9a4a8810",  # SUBSTRING('abc')
    "538f95d695288db8ec8f820809de2b2a770f384099edff4cb43441ac18923dbb",  # substr('abc','b'::TEXT)
}
STOCK_SIGNATURE_PAIRS = "97154b1263e3d9ef413694ec80767677c91e3a327975da558318033112635d48"

# Exact SQL hashes pin the only parameter_binding corrections accepted
# during historical replay. Each value is a Parse/Describe result containing
# the SQLSTATE, parameter OIDs and output (name, type OID) pairs.
# check_exact_builtins_cli checks current_setting. check_local_fixture_coverage
# verifies the other inputs against a live PostgreSQL instance.
INFERRED_BINDINGS = {
    "13d6af6081ec0432781ad2a08e75f881d80a76d7343484d077d47f83d7654dbd": ("00000", [25, 16], [("v", 25)]),
    "23b602fb6a79699e3e5239b40a8911fd855b5b71a3e118e1a49def4779c513f0": ("00000", [16], [("v", 1003)]),
    "9130d9902c065e59cf7c833febffe84e9ad04a145bcc100f6781eb7a84f44705": ("00000", [16], [("v", 16)]),
    "718175df30132fb5e26466625cb8a99d9bece63181cae25d7803e275d051724a": ("00000", [16], [("v", 1003)]),
    "1306acf665ed6cffaf5d90d03a67a7ea60a5a76db34c5d78c01b3c9047b96515": ("00000", [25], [("v", 1009)]),  # t5160
    "6a9519a60c7e7e5ec71892daa7c175a0e59a26fa32fd27bac1a7a9eed109ab57": ("00000", [25, 25], [("v", 1009)]),  # t5163
    "269231f224d9fd3d653e45ed99af6549a4f025a23dd7d1ceefa22b9b49399d22": ("00000", [23], [("v", 1007)]),  # t5164
    "a2694beb49169cc0e3ba24f7ccbe0f24083b56aae7df2622ae50ef75820a9fa1": ("00000", [25, 25], [("v", 1009)]),  # t5165
    "7fbbd80e7cef915ab716a41096e001e69120b91a9b4eb00a88b412a55306778e": ("42725", [], []),  # t5191
    "d2f6f0d59089e79269e3018ca58646569b83ac4fa5c8912f8131ec68fc615988": ("00000", [1007], [("v", 16)]),  # t5192
    "e65372b63d14eeae55fb4f0abcbdb1660465fdeacebef3291be15d46cab3a95d": ("00000", [1007], [("v", 16)]),  # t5193
    "06d2c0642195db6788e4afcf957f7ebaa9c0138c4c4ecd0730eede02e066d5d2": ("42725", [], []),  # t5216
    "a89d082954c65a70ccb5919625503f555a5d4ee06dcf43c49b1e6549fb97e560": ("00000", [1007], [("v", 16)]),  # t5217
    "9a53462fabd6cdb599df6cb8844051c86859257bd5c0342a8539d5114a725026": ("00000", [1007], [("v", 16)]),  # t5218
    "690ca1666bb7a37bef3b51cdb95c2e427e01d2a2cfd175f5030732123f4866f5": ("42725", [], []),  # t5242
    "da3b5a78bfe7839ddb8aaec485c124924ad96794d7b92c2a56415c7f428f8fd7": ("00000", [1007], [("v", 16)]),  # t5243
    "6f53fc3069435016a917231d83b496d8c344394c5d9c9a986c3d6a8f2a827d8b": ("00000", [1007], [("v", 16)]),  # t5244
    "b7dd01527b94af4980cb1de49641ebc605bf4a2afdb76f618f9b3bb1d7b0b82a": ("00000", [25, 25], [("v", 16)]),  # t5316
    "fed87ae35e658c7108a0963375cb785ece09e6fcc048d712ef4d252490f0acfb": ("00000", [25, 1009], [("v", 16)]),  # t5317
    "b3d8a6235877e67da6db4b16d085cb1ceb4b7b99b6e6390889b367ab5fe83315": ("00000", [25, 1009], [("v", 16)]),  # t5318
    "f932b963f17de8848c19c9ae7ba1479b7d0f20a6f1495d2a5c9da4752caa4dc8": ("00000", [1009, 25, 1009], [("v", 16)]),  # t5319
    "49886c42ee3d3ec1038c7f30e969a3e56b51b4233056b8fd982a8114a702f865": ("00000", [25], [("v", 25)]),  # t5455
    "22f5dc96ed9da50a110d9c546ce3e6b9f7c7f87d5975fb0d235c934d5ede0fcc": ("42P18", [], []),  # t5458
    "89e96d8d3606be14dfc71d81d27604eeb2c8f3b0d155a5a54a0632e1e6c30b81": ("00000", [25], [("v", 25)]),  # t5460
    "2ddacac693b97f8ceb0252fe86cd8838b377d982ea3a04390b8ed84ad952f967": ("42P18", [], []),  # t5463
    "627e1c091e69d85f694e4c7ef4f8a3ddf28272676b53fff34802fe487d0148f9": ("00000", [25], [("v", 25)]),  # t5475
    "64b47e44aaad66ea11ea6497ab708c86050abba2905e6e5c215d25ef702d2f83": ("42P18", [], []),  # t5478
    "4bc3e6d25644723b36fa9d5dcf09ac5b8b32b2be70d3c42ea10d0487e2150e00": ("00000", [25], [("v", 25)]),  # t5480
    "1e9ecbc8b3b696a819eeb3897b9aaca16428076ad1166fd7fc2da8debe4d8ad1": ("42P18", [], []),  # t5483
    "b0e50bbbde4825dd79bf7f80418cf852f48535b79bd9057af7c13968b1705888": ("00000", [1009], [("text", 1009)]),  # t8518
}


def binding_decision(key):
    state, _, _ = INFERRED_BINDINGS[key]
    return ["valid", None] if state == "00000" else ["invalid", "postgresql." + state]


def literals(tree):
    if isinstance(tree, (ast.JoinedStr, ast.FormattedValue)):
        return
    if isinstance(tree, ast.Constant) and isinstance(tree.value, str):
        yield tree.value.strip()
    for child in ast.iter_child_nodes(tree):
        yield from literals(child)


def inputs(index=INDEX, expected_digest=INDEX_SHA256, count=9067):
    require(digest(index) == expected_digest, "literal SQL baseline drift")
    header, *lines = index.read_text().splitlines()
    require(header.split("\t") == ["sqlSha256", "rawResult", "statements"], header)
    expected = {}
    for line in lines:
        key, native, statements = line.split("\t")
        require(key not in expected, key)
        expected[key] = (native, json.loads(statements))
    require(len(expected) == count, len(expected))
    found = {}
    for path in sorted((ROOT / "scripts").glob("check_*.py")):
        for sql in literals(ast.parse(path.read_text())):
            key = hashlib.sha256(sql.encode()).hexdigest()
            if key in expected:
                found[key] = sql
    require(found.keys() == expected.keys(), ("missing SQL literals", expected.keys() - found.keys()))
    return [dict(id=k, sql=found[k], mode="default", raw=n, previous=p) for k, (n, p) in expected.items()]


def decision(report):
    status = report["status"]
    require(status in ("valid", "invalid", "unsupported"), status)
    diagnostic = report.get("diagnostic", {}).get("code")
    require((diagnostic is None) == (status == "valid"), (status, diagnostic))
    return [status, diagnostic]


def check_stock_signatures(binary, bins, rows):
    selected = {r["id"]: r for r in rows if r["id"] in STOCK_SIGNATURE_ERRORS}
    keys = sorted(STOCK_SIGNATURE_ERRORS)
    require(selected.keys() == STOCK_SIGNATURE_ERRORS and all(
        selected[k]["previous"] == [["query", ["invalid", "function_signature"], None]] for k in keys),
        "stock signature baseline changed")
    sources = [selected[k]["sql"] for k in keys]
    left = typed(binary, None, sources, None)
    rendered = [r["canonical"] for r in left]
    require(fingerprint(list(zip(keys, rendered, strict=True))) == STOCK_SIGNATURE_PAIRS,
            "stock signature rendering changed")
    right = typed(binary, None, rendered, None)
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        for sql, a, b in zip(sources, left, right, strict=True):
            require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                    and decision(a["static"]) == decision(b["static"]) == ["invalid", "postgresql.42883"], sql)
            for spelling in (sql, a["canonical"]):
                require(describe(db, spelling) == ("42883", [], []), spelling)


def compare(previous, current, location):
    if previous is None:
        return
    require(current is not None, (location, "lost judgment"))
    if (location[0] in STOCK_SIGNATURE_ERRORS and location[1] == 0 and location[2] in ("outer", "prior outer")
            and previous == ["invalid", "function_signature"]):
        require(current == ["invalid", "postgresql.42883"], (location, previous, current))
        return
    # PostgreSQL rejects incompatible policy clauses before opening the
    # target. check_policy_production_pairs_cli checks these exact texts.
    if (location[1] == 0 and location[2] in ("outer", "prior outer") and
            location[0] in POLICY_CLAUSES and previous == ["invalid", "postgresql.42P01"]):
        require(current == ["invalid", "postgresql.42601"], (location, previous, current))
        return
    if (location[0] in INFERRED_BINDINGS and location[1] == 0 and location[2] in ("outer", "prior outer") and
            previous == ["invalid", "parameter_binding"]):
        require(current == binding_decision(location[0]), (location, previous, current))
        return
    if previous[0] != "unsupported":
        require(previous == current, (location, previous, current))


POLICY_CLAUSES = {
    "986cdb2e49378232ed80d2582fb4e2770af979814ab5d7cae60084f0b824553f",
    "1431426d139551f702bfa526c990f839e034cfacdc9874a2ead28293f4c605b7",
    "9390e3be6886f86659148f2afe62c7c59fd2d4591e688d06aef3caa7f1bfa618",
}


def observe(binary, row, compare_outer=compare):
    key, raw, previous = row["id"], row["raw"], row["previous"]
    report = subprocess.run([binary, "--postgres-typed"], input=row["sql"], text=True,
                            capture_output=True, timeout=60, check=True)
    script = json.loads(report.stdout)
    require(script["status"] == "typed" and len(script["statements"]) == int(raw.split("|")[1]), key)
    items = []
    for i, (stmt, (old_kind, old_outer, old_body)) in enumerate(zip(script["statements"], previous, strict=True)):
        kind, = stmt["ast"]
        require(kind == old_kind, (key, i, old_kind, kind))
        static = stmt["static"]
        if key in INFERRED_BINDINGS and i == 0:
            _, params, fields = INFERRED_BINDINGS[key]
            require(decision(static) == binding_decision(key) and static.get("sessionParameters") == {
                "suppliedOids": [], "parameterOids": params,
                "fields": [{"name": name, "typeOid": oid} for name, oid in fields]
            }, (key, static))
        outer = decision(static)
        body = decision(static["bodyAssurance"]) if "bodyAssurance" in static else None
        compare_outer(old_outer, outer, (key, i, "outer"))
        compare(old_body, body, (key, i, "body"))
        items.append([kind, outer, body])
    return {"sqlSha256": key, "statements": items}


def summary(observations, accepted, column):
    before, after, resolved, added = Counter(), Counter(), Counter(), Counter()
    for result, row in zip(observations, accepted, strict=True):
        require(result["sqlSha256"] == row["id"], row["id"])
        for old, new in zip(row["previous"], result["statements"], strict=True):
            a, b = old[column], new[column]
            if a:
                before[a[0]] += 1
            if b:
                after[b[0]] += 1
                if not a:
                    added[b[0]] += 1
                elif a[0] == "unsupported" and b[0] != "unsupported":
                    resolved[b[0]] += 1
    return dict(before=before, after=after, resolved=resolved, added=added)


def preserve(accepted, results, phase, expected_digest, filename="literal-statement-coverage.json", compare_outer=compare):
    """Keep decided outcomes, checking recorded diagnostic corrections separately."""
    prior = INDEX.parent.parent / phase / filename
    checksum = digest(prior)
    require(checksum == expected_digest, ("prior literal report drift", phase))
    old = json.loads(prior.read_bytes())
    previous = []
    for row, before, after in zip(accepted, old["rows"], results, strict=True):
        key = row["id"]
        require(before["sqlSha256"] == after["sqlSha256"] == key, key)
        previous.append(dict(id=key, previous=before["statements"]))
        for i, (a, b) in enumerate(zip(before["statements"], after["statements"], strict=True)):
            require(a[0] == b[0], (key, i))
            compare_outer(a[1], b[1], (key, i, "prior outer"))
            compare(a[2], b[2], (key, i, "prior body"))
    return dict(reportSha256=checksum, parserSha256=old["parserSha256"] if "parserSha256" in old else old["sha256"]["binary"],
                statements=summary(results, previous, 1), bodies=summary(results, previous, 2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path, default=ROOT / ".lake/literal-statement-coverage.json")
    args = parser.parse_args()
    start = digest(args.binary)
    rows = inputs()
    with TemporaryDirectory() as tmp:
        raw, version = native_observations(args.local_bin.resolve(), rows, Path(tmp))
    for row in rows:
        require(raw[row["id"]] == row["raw"], (row["id"], raw[row["id"]], row["raw"]))
    accepted = [r for r in rows if r["raw"].startswith("00000|")]
    require(len(accepted) == 7828, len(accepted))
    check_stock_signatures(args.binary, args.local_bin.resolve(), accepted)
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda row: observe(args.binary, row), accepted))
    statements = summary(results, accepted, 1)
    bodies = summary(results, accepted, 2)
    require(statements["before"] == {"valid": 2945, "invalid": 5493, "unsupported": 515}, statements)
    require(bodies["before"] == {"valid": 75, "invalid": 36, "unsupported": 51}, bodies)
    sessions = preserve(accepted, results, "2026-12-16-sessions",
                        "6af266dd336072cd8548f7f8ba41e067feb18937bccd0117545da4482320f8c8")
    scope = preserve(accepted, results, "2026-12-16-scope",
                     "29f53a43033b990e9e3eaf75772237b3bd84b10bed0dfde0c63bbe5f6fe12f79")
    utilities = preserve(accepted, results, "2026-12-16-utilities",
                         "def3122817f53cec17c9a77e415e21509b115c2a4a97bd41c4df956c7cc43ccb")
    obligations = preserve(accepted, results, "2026-12-16-obligations",
                           "e3bd59bbd916fe7cac3058509ee79927d2e36b271f8be79bdf4366584635a770")
    entries = preserve(accepted, results, "2026-12-16-entries",
                       "93f2887c2dee4ec2f83a83b0b1072e195bcddf81eaddadeb7ce7ad1373eb693d")
    fixtures = preserve(accepted, results, "2026-12-16-fixtures",
                        "4b5f902719f9c8eeb6303b95f4021ff7de640f980f35064368e5b29a17398560")
    batches = preserve(accepted, results, "2026-12-16-batches",
                        "1384f842357a58fbe78b0c2434bc8d50601571d90a39f380529781f08abaa492")
    calls = preserve(accepted, results, "2026-12-16-calls",
                        "af42ab7aa5ad1390f288c9150b52e579375ae58fddcbb709354f238e1e2c79ae")
    actuals = preserve(accepted, results, "2026-12-16-actuals",
                        "d3410206b40c93173ee9b11548eadb09dfa65e37b7384a7f22f391eb72ab49d2")
    sessionsql = preserve(accepted, results, "2026-12-16-sessionsql",
                        "c6829d5a816baaf9ebaf89c70bf926ce21590e77d26c896b2cadb22e56be493c")
    triggers = preserve(accepted, results, "2026-12-16-triggers",
                        "8db5f3edd85e219d5ec014bf915688e8108ba1a596312f597c81863483fa6b12")
    overloads = preserve(accepted, results, "2026-12-16-overloads",
                        "996b1316b4f50bb216acf33782cc47f0aa028c35271be049da9b25594bd77c40")
    lookups = preserve(accepted, results, "2026-12-16-lookups",
                        "c276952fe556bd9b02ff09310c92f6c2f1782c3ea1e4404546bbbe54923fbcf6")
    contexts = preserve(accepted, results, "2026-12-16-contexts",
                        "f43f1baf576875649aab69555950c3dc59f4eacb4fe465bb752ee5e130dcd739")
    namespaces = preserve(accepted, results, "2026-12-16-namespaces",
                        "dd89868f5e9fd3382f50335128f8de9b125369f91ec8af80f6be463cc6cb1b86")
    domains = preserve(accepted, results, "2026-12-19-domains",
                        "765ae8802e11bedd5078edcef6fe9eaa1dce7cb55fb7fcd8aad16c604797f178")
    named_rows = preserve(accepted, results, "2026-12-19-rows",
                        "13034072b15b2c0a6fb9fa1222c39e6e672fc5a7b1c2c3f6bc86651cde608e6a")
    local_types = preserve(accepted, results, "2026-12-19-locals",
                        "54dc43c1867655e0eda4656dd1830abacc16d7bdf17fde7db8e2281af81d3893")
    type_lookups = preserve(accepted, results, "2026-12-19-types",
                        "80d750f373b35faf37ecf9096037d2218cd1fd2a002eea037e2672f9c51016b6")
    setting_replay = preserve(accepted, results, "2026-12-19-settings",
                        "ce76497d8aa1d6fa1fee60b2db1998f339fb3e54ef3bf712913b90e45a097ce3")
    rename_replay = preserve(accepted, results, "2026-12-19-renames",
                        "a1deffdab83b2b1bf78d69b102180f5e5ca06d9889123d6cc247695b34a572a0")
    privilege_replay = preserve(accepted, results, "2026-12-19-privileges",
                        "2dbb24c2e3a4ac0d63fc18551fdbc31f2d3a7413d8ffd1bcd014ecf59e87c76c")
    lookup_replay = preserve(accepted, results, "2026-12-19-lookups",
                        "8f8dbe033188871f0d7d8e096999b8c7928e1ab63294c80b09286a49b95e009c")
    registration_replay = preserve(accepted, results, "2026-12-19-registrations",
                        "865b53b4df30bf4d509675c7f885c3f7ee9dac9b20b6780f00af6995dab09fa1")
    routine_inputs_replay = preserve(accepted, results, "2026-12-21-routine-inputs",
                        "3a5d73c729b3855f05c81cf25cf6953b3006bc0954fa781f0a4bfac2fc36d863")
    bindings_replay = preserve(accepted, results, "2026-12-21-bindings",
                        "4c46bec781267f49292336d311208db7ded6ae680750d159c64bbc6de17dda56")
    transitions_replay = preserve(accepted, results, "2026-12-21-transitions",
                        "3f3bd8976cde192294d3a0feb0708533f12de98cdda56a188de5744e9b4c6604")
    identities_replay = preserve(accepted, results, "2026-12-21-identities",
                        "fd88adc847feeb8ee29d0260f27eb7af347a8bcbd2237d9a8187142567bbde73")
    resolutions_replay = preserve(accepted, results, "2026-12-21-resolutions",
                        "3a017a0c25b5e15df15757ae89900a24112ae57eee7a40342cf48f7227dd1079")
    attributes_replay = preserve(accepted, results, "2026-12-21-attributes",
                        "8e46ecf752deddeb9812401a0ea654db434e266123dc8f6387f8aae5374827ab")
    portals_replay = preserve(accepted, results, "2026-12-21-portals",
                        "995db92524d50bd008b04b3d1f2c48f3daa26b118369b6f87a942c43de4c3ebd")
    compilation_replay = preserve(accepted, results, "2026-12-21-compilation",
                        "c81a7e8968e4707154055317434e7e002f8bd25840a5d796e43cddb9a5039392")
    literals_replay = preserve(accepted, results, "2026-12-21-literals",
                        "1af2dc079b884d1597280ea4000ddd06a02ad609f8eb6560e8e2b4e53c5d64e6")
    destinations_replay = preserve(accepted, results, "2026-12-21-destinations",
                        "81c0d8a8f7ca40d0567e4af8ffeb3e2d27ddd9312cf5866a49ec305b2a9953ad")
    destination_registrations_replay = preserve(accepted, results, "2026-12-21-registrations",
                        "bace1aceb2cfb71bcb46a46943cd707b999b665c9563279042488805fd3c467e")
    execution_replay = preserve(accepted, results, "2026-12-21-execution",
                        "fdfa1df097bfe8bb2a16cf0b39867588d7d6c01907a392367fe24b1a2e62e21f")
    type_paths_replay = preserve(accepted, results, "2026-12-21-type-paths",
                        "731dba75b6d23700f971ac04aecde6091943c7b79e8d55181df08ed990dc44eb")
    object_paths_replay = preserve(accepted, results, "2026-12-21-object-paths",
                        "cc68c6de528afeaa84878f8300086bcdc6ae1a26a2afbe645d668b955fb53b70")
    dependencies_replay = preserve(accepted, results, "2026-12-21-dependencies",
                        "80ba63b431b6bcf7e7d6f68f0b3f3992a95078d3d1daff447d7e9368f4d1eaf9")
    relocations_replay = preserve(accepted, results, "2026-12-21-relocations",
                        "599a0263cab4ace24ec3f53ebd777477951f7186ce2ff5709d312ffe062b4e9a")
    routine_lookup_replay = preserve(accepted, results, "2026-12-21-routine-lookup",
                        "db8cd0fcda00f34798e5235663f0f9b187711a1aac8090cd620922cf119f3a26")
    session_actions_replay = preserve(accepted, results, "2026-12-21-session-actions",
                        "a75614e30c41f040993ad4e0802a7d8670c373a3bc40e686f06ce0d85513bd83")
    stock_settings_replay = preserve(accepted, results, "2026-12-21-stock-settings",
                        "5b899b51792bec9fe71ea6e9bc5662514a378fdbcefdc291e79c35acf489bc02")
    stock_values_replay = preserve(accepted, results, "2026-12-22-stock-values",
                        "abb105b1b325b68cd0a62a988c2acf6da87d3ab5937d87966e60055d26598652")
    transaction_modes_replay = preserve(accepted, results, "2026-12-22-transaction-modes",
                        "c618d23acffde22fdb5d291a0d3008116790739e6751a5dc840a5afae22f5499")
    identity_actions_replay = preserve(accepted, results, "2026-12-22-identity-actions",
                        "6a49377d3f04fdffdcaae0c48c33c94bc7e36fc7ae12bc304225209ac74aad8c")
    transaction_control_replay = preserve(accepted, results, "2026-12-22-transaction-control",
                        "784694d5fe25f6f6321de1f19d69a34c02528e0b6d2929347e6ff1dccbce70fd")
    cursor_sessions_replay = preserve(accepted, results, "2026-12-22-cursor-sessions",
                        "ba2175f83ce3dde10c2cee7e01bd74fcabaee5e2bdbc8d7ef57303b450870c9a")
    system_types_replay = preserve(accepted, results, "2026-12-22-system-types",
                        "80819942414bf1d5de707732ee0c63967429609b2b06f3dfa3cdd86574d3ef60")
    role_booleans_replay = preserve(accepted, results, "2026-12-22-role-booleans",
                        "a5fa1ed420e59bb322392a464660a8f8bd888982d27d847e53576dded9b401a9")
    cursor_cardinality_replay = preserve(accepted, results, "2026-12-22-cursor-cardinality",
                        "118370d78d6211b53fd18dd02d97187e7e30e4ed6a9052fc3b3842a7ace7a93d")
    fixed_settings_replay = preserve(accepted, results, "2026-12-22-fixed-settings",
                        "abb6f914fe520691e84ff06a1b50abbbe736fab7de5741b2246b3db6ae510c88")
    role_enums_replay = preserve(accepted, results, "2026-12-22-role-enums",
                        "9a6c532f7e5fd12ff0fc64109b4de267956c942d930c31d4a63807ca2cf82f02")
    client_encoding_replay = preserve(accepted, results, "2026-12-22-client-encoding",
                        "8bde289e7e00e1da333d3bb417c2b405a1810aa001c1557e36d5c30b14f60a2b")
    role_numbers_replay = preserve(accepted, results, "2026-12-22-role-numbers",
                        "e70767a0316da9a7f5a8468292c219bfe75ab72e9ab461de2e23032fa83b185e")
    membership_identities_replay = preserve(accepted, results, "2026-12-22-membership-identities",
                        "74dbae23981a094a24f75ec175b2db245dc6cf29515709a852ce688672bef9de")
    time_zone_offsets_replay = preserve(accepted, results, "2026-12-22-time-zone-offsets",
                        "982c8d0fb8dba0b278ea0264fba459b3c35a7da0ffed3bc6e27099f794852fdf")
    running_modes_replay = preserve(accepted, results, "2026-12-22-running-modes",
                        "a36eb57ed7635914436c8175db76e4c7c1c41107feddb50dfb4b98e60f49d16c")
    setting_hooks_replay = preserve(accepted, results, "2026-12-22-setting-hooks",
                        "45c1f3c413fe6fc9868a0638635cfdf9b193731b23569734ba1ba5e549cf2c5e")
    evidence = body_evidence(args.binary, accepted)
    require(start == digest(args.binary) and digest(INDEX) == INDEX_SHA256, "inputs changed during replay")
    report = dict(parserSha256=start, referenceParserSha256=PRIOR, indexSha256=INDEX_SHA256,
                  serverVersion=version, rawInputs=len(rows), rawAccepted=len(results),
                  statements=statements, bodies=bodies, sinceSessions=sessions, sinceScope=scope,
                  sinceUtilities=utilities, sinceObligations=obligations, sinceEntries=entries, sinceFixtures=fixtures, sinceBatches=batches, sinceCalls=calls, sinceActuals=actuals, sinceSessionsql=sessionsql, sinceTriggers=triggers, sinceOverloads=overloads, sinceLookups=lookups, sinceContexts=contexts, sinceNamespaces=namespaces, sinceDomains=domains, sinceRows=named_rows, sinceLocals=local_types, sinceTypes=type_lookups, sinceSettings=setting_replay, sinceRenames=rename_replay, sincePrivileges=privilege_replay, sinceCatalogLookups=lookup_replay, sinceRegistrations=registration_replay, sinceRoutineInputs=routine_inputs_replay, sinceBindings=bindings_replay, sinceTransitions=transitions_replay, sinceIdentities=identities_replay, sinceResolutions=resolutions_replay, sinceAttributes=attributes_replay, sincePortals=portals_replay, sinceCompilation=compilation_replay, sinceLiterals=literals_replay, sinceDestinations=destinations_replay, sinceDestinationRegistrations=destination_registrations_replay, sinceExecution=execution_replay, sinceTypePaths=type_paths_replay, sinceObjectPaths=object_paths_replay, sinceDependencies=dependencies_replay, sinceRelocations=relocations_replay, sinceRoutineLookup=routine_lookup_replay, sinceSessionActions=session_actions_replay, sinceStockSettings=stock_settings_replay, sinceStockValues=stock_values_replay, sinceTransactionModes=transaction_modes_replay, sinceIdentityActions=identity_actions_replay, sinceTransactionControl=transaction_control_replay, sinceCursorSessions=cursor_sessions_replay, sinceSystemTypes=system_types_replay, sinceRoleBooleans=role_booleans_replay, sinceCursorCardinality=cursor_cardinality_replay, sinceFixedSettings=fixed_settings_replay, sinceRoleEnums=role_enums_replay, sinceClientEncoding=client_encoding_replay, sinceRoleNumbers=role_numbers_replay, sinceMembershipIdentities=membership_identities_replay, sinceTimeZoneOffsets=time_zone_offsets_replay, sinceRunningModes=running_modes_replay, sinceSettingHooks=setting_hooks_replay)
    args.report_json.write_text(json.dumps(dict(**report, rows=results, conditionalBodies=evidence), sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
