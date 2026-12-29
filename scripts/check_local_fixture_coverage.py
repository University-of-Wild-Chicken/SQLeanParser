#!/usr/bin/env python3
"""Replay a separate frozen set of local fixture fragments as PostgreSQL.

The source index pins JSON and JSONL value paths and unmodified SQL file
spans. It includes cross-dialect inputs, including SQLite controls. A raw
acceptance means only that PostgreSQL parsed those bytes as PostgreSQL.
PostgreSQL sees every input as bound text for raw_parser. Twenty-nine pinned
parameter queries also go through Parse and Describe without execution.
SQLean analyzes each accepted input as a fresh script,
without schema, parameters, prelude, prior statements or dialect conversion.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_additional_statement_coverage as additional
import check_literal_statement_coverage as literals
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_raw_actions_cli import BRIDGE, compile_oracle, digest

ARCHIVE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-16-obligations"
SOURCE_SHA256 = "7ed2a5adeb564665d65d2d4f6e25830168a99a282d0ec9cafc0a5f7c5c4dbe57"
INDEX_SHA256 = "48734f5541e1af4814ae7d241db4596a272af08e8d71bc728f393802c84b1beb"
PRIOR = "6dcfafc1d9646f56b40be46cc2cf7b5abbd88573519a70641d4df1ae605ec972"
VENDORED_SQL_SHA256 = "f349f77e54a537594d8cebea40707cf7dac84c3599e123f4c267300cb218ec56"
FIRST_INSTANT = "SELECT '4714-11-23 16:00:00-08 BC'::timestamptz;"
FIRST_HASH = hashlib.sha256(FIRST_INSTANT.encode()).hexdigest()


def compare_before_utc_fix(previous, current, location):
    # The local calendar date precedes the epoch. The instant after UTC
    # conversion is exactly the lower bound. check_temporal_boundaries_cli
    # verifies this correction and both neighbors against PostgreSQL.
    if location[:2] == (FIRST_HASH, 0):
        require(previous == ["invalid", "postgresql.22008"] and current == ["valid", None],
                (location, previous, current))
    else:
        literals.compare(previous, current, location)


def normalized(text):
    """Only for duplicate detection. The two parsers get the original text."""
    return text.strip().removesuffix(";").rstrip()


def previous_sql(vendored):
    earlier = literals.inputs() + literals.inputs(additional.INDEX, additional.CHECKSUM, 1029)
    excluded = {normalized(r["sql"]) for r in earlier}
    upstream = json.loads(vendored.read_bytes())["rows"]
    ordered = sorted(row["sql"] for row in upstream)
    key = hashlib.sha256(json.dumps(ordered, separators=(",", ":")).encode()).hexdigest()
    require(len(ordered) == 37807 and key == VENDORED_SQL_SHA256, "vendored SQL drift")
    excluded.update(normalized(text) for text in ordered)
    excluded.update(normalized(r["canonical"]) for r in upstream if r.get("canonical"))
    return excluded


def sources():
    path = ARCHIVE / "local-fixture-files.tsv"
    require(digest(path) == SOURCE_SHA256, "local fixture manifest drift")
    header, *lines = path.read_text().splitlines()
    require(header == "sourceSha256\trelativePath" and len(lines) == 411, header)
    files = []
    for line in lines:
        checksum, name = line.split("\t")
        raw = (ROOT / name).read_bytes()
        if name == "fixtures/functions/signatures.json":
            # Preserve the frozen file and all indexed paths. The current
            # catalog adds two trunc overloads and moves left/right.
            require(hashlib.sha256(raw).hexdigest() ==
                    "514287d8ecf5c1e1e0b39ba27648b64710de0537448cf0c528231553da1d7287",
                    ("scalar signature drift", name))
            current = json.loads(raw)
            original = [r for r in current if r["name"] not in {"left", "right"}
                        and r["output"] not in {'"pg_catalog"."macaddr"', '"pg_catalog"."macaddr8"'}]
            original.extend(r for r in current if r["name"] in {"left", "right"})
            raw = (json.dumps(original, indent=2, sort_keys=True) + "\n").encode()
        require(hashlib.sha256(raw).hexdigest() == checksum, ("fixture drift", name))
        if name.endswith(".jsonl"):
            data = [json.loads(x) if x.strip() else None for x in raw.splitlines()]
        elif name.endswith(".json"):
            data = json.loads(raw)
        else:
            require(name.endswith(".sql"), name)
            data = raw
        files.append((name, data))
    return files


def read_site(files, site):
    # Zero-based file index, then half-open UTF8 byte offsets for SQL.
    # For JSONL the second field is a 1-based line, for JSON it is null.
    # All subsequent fields are object keys or zero-based array indices.
    index, line, *keys = site
    name, data = files[index]
    if name.endswith(".sql"):
        end, = keys
        require(0 <= line < end <= len(data), site)
        return data[line:end].decode()
    if name.endswith(".jsonl"):
        require(1 <= line <= len(data), site)
        data = data[line - 1]
    else:
        require(line is None, site)
    for key in keys:
        data = data[key]
    require(isinstance(data, str), site)
    return data


def inputs(vendored):
    index = ARCHIVE / "local-fixture-statements.tsv"
    require(digest(index) == INDEX_SHA256, "local fixture selection drift")
    header, *lines = index.read_text().splitlines()
    require(header == "case\tsqlSha256\trawResult\tstatements\tlocations", header)
    files, excluded = sources(), previous_sql(vendored)
    seen, keys, rows = set(), set(), []
    for line in lines:
        case, key, raw, outcomes, locations = line.split("\t")
        sites = json.loads(locations)
        text = read_site(files, sites[0])
        spelling = normalized(text)
        require(hashlib.sha256(text.encode()).hexdigest() == key and spelling, case)
        require(case not in keys and spelling not in seen and spelling not in excluded,
                ("duplicated case", case))
        require(all(normalized(read_site(files, s)) == spelling for s in sites[1:]),
                ("inconsistent location", case))
        seen.add(spelling)
        keys.add(case)
        previous = json.loads(outcomes)
        require((raw == "42601" and not previous) or (raw == "00000|1" and len(previous) == 1), case)
        name = files[sites[0][0]][0]
        rows.append(dict(id=key, sql=text, case=case, previous=previous, raw=raw,
                         family=name.split("/")[1], occurrences=len(sites)))
    require(Counter(r["case"][0] for r in rows) == {"t": 6043, "s": 3347}, "fixture cohort drift")
    require(sum(r["occurrences"] for r in rows) == 11942, "fixture location drift")
    return rows


def native(bins, rows):
    from psycopg import sql
    from check_session_parameters_cli import observe as describe
    with TemporaryDirectory() as tmp, local_cluster(bins) as conn:
        lib = compile_oracle(bins, Path(tmp))
        version = conn.info.server_version
        require(version == 160015, version)
        inferred = [row for row in rows if row["id"] in literals.INFERRED_BINDINGS]
        expected = """
            t5160 t5163 t5164 t5165 t5191 t5192 t5193 t5216 t5217 t5218
            t5242 t5243 t5244 t5316 t5317 t5318 t5319 t5455 t5458 t5460
            t5463 t5475 t5478 t5480 t5483 t5687 t5689 t5690 t8518""".split()
        require([row["case"] for row in inferred] == expected, "binding fixture drift")
        for row in inferred:
            require(describe(conn, row["sql"]) == literals.INFERRED_BINDINGS[row["id"]], row["case"])
        conn.execute(sql.SQL(
            "CREATE FUNCTION pg_temp.raw_count(text) RETURNS int AS {}, "
            "'sqlean_raw_statement_count' LANGUAGE C STRICT").format(sql.Literal(str(lib))))
        conn.execute("""CREATE FUNCTION pg_temp.observe(s text) RETURNS text LANGUAGE plpgsql AS $$
            BEGIN RETURN '00000|' || pg_temp.raw_count(s);
            EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;""")
        counts = Counter()
        for row in rows:
            actual, = conn.execute("SELECT pg_temp.observe(%s)", (row["sql"],)).fetchone()
            require(actual == row["raw"], (row["case"], actual, row["raw"]))
            counts[actual] += 1
        require(counts == {"00000|1": 8967, "42601": 423}, counts)
        return version, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, default=ROOT / ".lake/postgresql-vendored-statements.json")
    parser.add_argument("--output", type=Path, default=ROOT / ".lake/postgresql-local-fixture-coverage.json")
    args = parser.parse_args()
    start = digest(args.binary)
    bin_dir = args.local_bin.resolve()
    rows = inputs(args.vendored_report)
    version, raw = native(bin_dir, rows)
    accepted = [row for row in rows if row["raw"] == "00000|1"]
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda r: literals.observe(args.binary, r, compare_before_utc_fix), accepted))
    statements = literals.summary(results, accepted, 1)
    bodies = literals.summary(results, accepted, 2)
    require(statements["before"] == {"valid": 4212, "invalid": 4374, "unsupported": 381},
            statements["before"])
    require(sum(statements["after"].values()) == raw["00000|1"], "missing static decisions")
    entries = literals.preserve(accepted, results, "2026-12-16-entries",
                                "0e4d0ff915a19cd6df88e0f6ad0d5acadab7afd3f8710fa0b16bfdddc3d2f06d",
                                filename="postgresql-local-fixture-coverage.json", compare_outer=compare_before_utc_fix)
    require(entries["statements"]["before"] == {"valid": 4276, "invalid": 4568, "unsupported": 123},
            entries["statements"])
    require("unsupported" not in entries["statements"]["after"], entries["statements"])
    require([r["case"] for r in accepted if r["id"] == FIRST_HASH] == ["s3723"], FIRST_HASH)
    entries["corrected"] = [dict(case="s3723", sqlSha256=FIRST_HASH,
                                 before=["invalid", "postgresql.22008"], after=["valid", None])]
    entries["corrected"].extend(
        dict(case=r["case"], sqlSha256=r["id"], before=["invalid", "parameter_binding"],
             after=literals.binding_decision(r["id"]))
        for r in accepted if r["id"] in literals.INFERRED_BINDINGS)
    fixtures = literals.preserve(accepted, results, "2026-12-16-fixtures",
                                 "c1036837cba07e8f27be069c8ce5ebc3965d80ce72d4d838835a3695312cfab2",
                                 filename="postgresql-local-fixture-coverage.json")
    require(fixtures["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            fixtures["statements"])
    batches = literals.preserve(accepted, results, "2026-12-16-batches",
                                 "30dc23df193882a9662bc26d6ece1991c316fdd7026a0152c4bbbbfc7d0b9645",
                                 filename="postgresql-local-fixture-coverage.json")
    require(batches["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            batches["statements"])
    calls = literals.preserve(accepted, results, "2026-12-16-calls",
                                 "a82fc925af6422129f92189b6d502f671c8fb4963d04f0ed3bf6170485ae7f75",
                                 filename="postgresql-local-fixture-coverage.json")
    require(calls["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            calls["statements"])
    actuals = literals.preserve(accepted, results, "2026-12-16-actuals",
                                 "b92333a0eb21c4d8c9dad112620a678862be2aef4218aaf391efe66646177eee",
                                 filename="postgresql-local-fixture-coverage.json")
    require(actuals["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            actuals["statements"])
    sessionsql = literals.preserve(accepted, results, "2026-12-16-sessionsql",
                                 "b155b1ccc4753fa71b53b22dd4fa576580db01bc910b26af937f2c2a5734ef21",
                                 filename="postgresql-local-fixture-coverage.json")
    require(sessionsql["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            sessionsql["statements"])
    triggers = literals.preserve(accepted, results, "2026-12-16-triggers",
                                 "e33a7e881f9fe2e4e26f43953ad994f2c8eb2a66a47cc3264580aa2fde599126",
                                 filename="postgresql-local-fixture-coverage.json")
    require(triggers["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            triggers["statements"])
    overloads = literals.preserve(accepted, results, "2026-12-16-overloads",
                                 "90f6d34413bb540ef457d6025126c565c28b68f38de50c676f10803715fa9da7",
                                 filename="postgresql-local-fixture-coverage.json")
    require(overloads["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            overloads["statements"])
    lookups = literals.preserve(accepted, results, "2026-12-16-lookups",
                                 "1231d103fef75c78ad5596d0db226f8979db90546ad06fc5d52c82cb6b16bf5d",
                                 filename="postgresql-local-fixture-coverage.json")
    require(lookups["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            lookups["statements"])
    contexts = literals.preserve(accepted, results, "2026-12-16-contexts",
                                 "9b90f648aca23aba34f4ed1ec849ef3fbe20cebdcd11c3ebdf1d16833b9461ea",
                                 filename="postgresql-local-fixture-coverage.json")
    require(contexts["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            contexts["statements"])
    namespaces = literals.preserve(accepted, results, "2026-12-16-namespaces",
                                 "067f38b714d6945aa8882d4b9c193fcaf87feabd61e08194d197a547d176b3cf",
                                 filename="postgresql-local-fixture-coverage.json")
    require(namespaces["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            namespaces["statements"])
    domains = literals.preserve(accepted, results, "2026-12-19-domains",
                                 "85084cc45df34d2e05c67c10245b36dcfe6c481449223918afed4273bdb6f438",
                                 filename="postgresql-local-fixture-coverage.json")
    require(domains["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            domains["statements"])
    named_rows = literals.preserve(accepted, results, "2026-12-19-rows",
                                 "649d2fe40660bd53b08eec83c73762e37bc5941f0bbb64e9811cbba79e41febf",
                                 filename="postgresql-local-fixture-coverage.json")
    require(named_rows["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            named_rows["statements"])
    local_types = literals.preserve(accepted, results, "2026-12-19-locals",
                                 "a5be866d28ce650197020104d3e1401af2f6283f2ccbfaa3654fb8f02f007319",
                                 filename="postgresql-local-fixture-coverage.json")
    require(local_types["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            local_types["statements"])
    type_lookups = literals.preserve(accepted, results, "2026-12-19-types",
                                 "c1ed36b33d67cf3484399509f750de30c5b589075c21ca78cc6022b923d6e959",
                                 filename="postgresql-local-fixture-coverage.json")
    require(type_lookups["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            type_lookups["statements"])
    setting_replay = literals.preserve(accepted, results, "2026-12-19-settings",
                                 "021294e8036402fef37e0ee1ca3b4ab23b2886fe43b187bc72ff2105264f2128",
                                 filename="postgresql-local-fixture-coverage.json")
    require(setting_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            setting_replay["statements"])
    rename_replay = literals.preserve(accepted, results, "2026-12-19-renames",
                                 "da65b0798e1ccf3c6ff63ca79d02807f22b0c01cc3f2b96092be8d655578d07c",
                                 filename="postgresql-local-fixture-coverage.json")
    require(rename_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            rename_replay["statements"])
    privilege_replay = literals.preserve(accepted, results, "2026-12-19-privileges",
                                 "40a398abb627d4848020a3890f70d6f9ace1cc6604948bd9e52a2a4edb73cb29",
                                 filename="postgresql-local-fixture-coverage.json")
    require(privilege_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            privilege_replay["statements"])
    lookup_replay = literals.preserve(accepted, results, "2026-12-19-lookups",
                                 "6d69e986715faed1e4649d5a45eb0073f48353284bd0ccd9dcd793613503b86c",
                                 filename="postgresql-local-fixture-coverage.json")
    require(lookup_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            lookup_replay["statements"])
    registration_replay = literals.preserve(accepted, results, "2026-12-19-registrations",
                                 "16cd0baba0604f4c5fd4a253cec3b69575b0c540e152819f8ca28a80caf73742",
                                 filename="postgresql-local-fixture-coverage.json")
    require(registration_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            registration_replay["statements"])
    routine_inputs_replay = literals.preserve(accepted, results, "2026-12-21-routine-inputs",
                                 "003d0cc560a24265e4afe3349f990d69ee7ecc2a80908b14558c069c3d29235e",
                                 filename="postgresql-local-fixture-coverage.json")
    require(routine_inputs_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            routine_inputs_replay["statements"])
    bindings_replay = literals.preserve(accepted, results, "2026-12-21-bindings",
                                 "ef22e5eb864010b3dba5d8d6264a97c79ceaa4fbbbbbd6feeced95fec61c93e5",
                                 filename="postgresql-local-fixture-coverage.json")
    require(bindings_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            bindings_replay["statements"])
    transitions_replay = literals.preserve(accepted, results, "2026-12-21-transitions",
                                 "df8032d5d0bb971881004a36b644fd0a9ff179c431e6bed486bd2b061ca02385",
                                 filename="postgresql-local-fixture-coverage.json")
    require(transitions_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            transitions_replay["statements"])
    identities_replay = literals.preserve(accepted, results, "2026-12-21-identities",
                                 "886cf9d33775e4013896b575ad4093fb2439509864dc9d8535cd2433b64e5c3d",
                                 filename="postgresql-local-fixture-coverage.json")
    require(identities_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            identities_replay["statements"])
    resolutions_replay = literals.preserve(accepted, results, "2026-12-21-resolutions",
                                 "40ac4a05c1ed3400556b0b3b675473d65caf87e479e56f3b08b1017afa0445ac",
                                 filename="postgresql-local-fixture-coverage.json")
    require(resolutions_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            resolutions_replay["statements"])
    attributes_replay = literals.preserve(accepted, results, "2026-12-21-attributes",
                                 "fa88da067bdc149e018009eb8efd6aa6217d2b5936e761dc66e3af50b0c9e14e",
                                 filename="postgresql-local-fixture-coverage.json")
    require(attributes_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            attributes_replay["statements"])
    portals_replay = literals.preserve(accepted, results, "2026-12-21-portals",
                                 "533b611b6266c6f65feab478b4bd62bdf3b454547bc0a47c7fc6786f5c95674d",
                                 filename="postgresql-local-fixture-coverage.json")
    require(portals_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            portals_replay["statements"])
    compilation_replay = literals.preserve(accepted, results, "2026-12-21-compilation",
                                 "9e4c2d542292b81046853924bf32e16610747f5b73bb592aa599dee940d02a25",
                                 filename="postgresql-local-fixture-coverage.json")
    require(compilation_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            compilation_replay["statements"])
    literals_replay = literals.preserve(accepted, results, "2026-12-21-literals",
                                 "67c39442dec8a3970669b26339f903c98b379f553bbb787e0ba84a748a240150",
                                 filename="postgresql-local-fixture-coverage.json")
    require(literals_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            literals_replay["statements"])
    destinations_replay = literals.preserve(accepted, results, "2026-12-21-destinations",
                                 "ad17ba055f5698edd495118feb21344383f269fa557a8c007cc5cbe1bf3b0d17",
                                 filename="postgresql-local-fixture-coverage.json")
    require(destinations_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            destinations_replay["statements"])
    destination_registrations_replay = literals.preserve(accepted, results, "2026-12-21-registrations",
                                 "0175046b9ffce0d908384c24464e90f977f7e5d0bab9bbdc197b412f01c0672a",
                                 filename="postgresql-local-fixture-coverage.json")
    require(destination_registrations_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            destination_registrations_replay["statements"])
    execution_replay = literals.preserve(accepted, results, "2026-12-21-execution",
                                 "8ca4e016bfb9ae810ef8d885e2d882a570503e2c9b15dbf913e03a636da764cf",
                                 filename="postgresql-local-fixture-coverage.json")
    require(execution_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            execution_replay["statements"])
    type_paths_replay = literals.preserve(accepted, results, "2026-12-21-type-paths",
                                 "0441fdb2d2f9d494911d060cf9878cd6537899428d2826d9692500196c9727e8",
                                 filename="postgresql-local-fixture-coverage.json")
    require(type_paths_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            type_paths_replay["statements"])
    object_paths_replay = literals.preserve(accepted, results, "2026-12-21-object-paths",
                                 "1e0d1bb30756f2d617800cca64f1090f42b565aa85ad03e770f9b559703ca08a",
                                 filename="postgresql-local-fixture-coverage.json")
    require(object_paths_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            object_paths_replay["statements"])
    dependencies_replay = literals.preserve(accepted, results, "2026-12-21-dependencies",
                                 "5adfd6ec8935daaea8e6bce75aa3ed7f3e84af2cf66dd0cbb54c252240749599",
                                 filename="postgresql-local-fixture-coverage.json")
    require(dependencies_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            dependencies_replay["statements"])
    relocations_replay = literals.preserve(accepted, results, "2026-12-21-relocations",
                                 "3035d11c3014518edd095689e631c986b036d46e606ee7f9626aee2a125c3675",
                                 filename="postgresql-local-fixture-coverage.json")
    require(relocations_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            relocations_replay["statements"])
    routine_lookup_replay = literals.preserve(accepted, results, "2026-12-21-routine-lookup",
                                 "cddca508e6f0832c9134cd1d9cc535f6172926dccf0907c92002764948b58ea2",
                                 filename="postgresql-local-fixture-coverage.json")
    require(routine_lookup_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            routine_lookup_replay["statements"])
    session_actions_replay = literals.preserve(accepted, results, "2026-12-21-session-actions",
                                 "e6bedd36d5455be09f5ed51d1a1227aa9448754a8c096ab307788cd6f5bff4db",
                                 filename="postgresql-local-fixture-coverage.json")
    require(session_actions_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            session_actions_replay["statements"])
    stock_settings_replay = literals.preserve(accepted, results, "2026-12-21-stock-settings",
                                 "f3ebd982a183ce2ea075fcec4d6d6b661f3b77ed096ee2f96ca2a2a3c3bf051d",
                                 filename="postgresql-local-fixture-coverage.json")
    require(stock_settings_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            stock_settings_replay["statements"])
    stock_values_replay = literals.preserve(accepted, results, "2026-12-22-stock-values",
                                 "cd21824eeb567c89423608a63c79b42dc0ce1736227698f7349c77d5c8897dda",
                                 filename="postgresql-local-fixture-coverage.json")
    require(stock_values_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            stock_values_replay["statements"])
    transaction_modes_replay = literals.preserve(accepted, results, "2026-12-22-transaction-modes",
                                 "4837196c93164dd54d8c9ce8d28adb04058b86373afa4ad846ff5a86265719d4",
                                 filename="postgresql-local-fixture-coverage.json")
    require(transaction_modes_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            transaction_modes_replay["statements"])
    identity_actions_replay = literals.preserve(accepted, results, "2026-12-22-identity-actions",
                                 "66fcc0148d3db42f6b2d23e3d47353da51ee56414cbfb10c399bda8db0286d30",
                                 filename="postgresql-local-fixture-coverage.json")
    require(identity_actions_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            identity_actions_replay["statements"])
    transaction_control_replay = literals.preserve(accepted, results, "2026-12-22-transaction-control",
                                 "299bb5789a14791c939da1ab811a0f9548b5b0b89109fb2305a9aa112e4d005a",
                                 filename="postgresql-local-fixture-coverage.json")
    require(transaction_control_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            transaction_control_replay["statements"])
    cursor_sessions_replay = literals.preserve(accepted, results, "2026-12-22-cursor-sessions",
                                 "833d01cd3487ad3280281fceac6e083d1c2140b6fb18c2805551a39c04864de1",
                                 filename="postgresql-local-fixture-coverage.json")
    require(cursor_sessions_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            cursor_sessions_replay["statements"])
    system_types_replay = literals.preserve(accepted, results, "2026-12-22-system-types",
                                 "f95f0e346028decb2e9513057e6e660a18ccae7d19c349668bfba492d1261754",
                                 filename="postgresql-local-fixture-coverage.json")
    require(system_types_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            system_types_replay["statements"])
    role_booleans_replay = literals.preserve(accepted, results, "2026-12-22-role-booleans",
                                 "1178467119832c860382a3bd995e5463861dda76005e5a14b4442d58c9506c9a",
                                 filename="postgresql-local-fixture-coverage.json")
    require(role_booleans_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            role_booleans_replay["statements"])
    cursor_cardinality_replay = literals.preserve(accepted, results, "2026-12-22-cursor-cardinality",
                                 "9938b342b4cd6f9e1a65800bdc906565c6e4d92261c8283c2fc62abb46a8b24f",
                                 filename="postgresql-local-fixture-coverage.json")
    require(cursor_cardinality_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            cursor_cardinality_replay["statements"])
    fixed_settings_replay = literals.preserve(accepted, results, "2026-12-22-fixed-settings",
                                 "28a139f66ae34b36e5dfee0c79b61e89e25d672104e00fa973c7dbb2baa439c8",
                                 filename="postgresql-local-fixture-coverage.json")
    require(fixed_settings_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            fixed_settings_replay["statements"])
    role_enums_replay = literals.preserve(accepted, results, "2026-12-22-role-enums",
                                 "8c638bbde9fbcf538e0724423af89fc68514b441428a8844eebe99efd83236fa",
                                 filename="postgresql-local-fixture-coverage.json")
    require(role_enums_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            role_enums_replay["statements"])
    client_encoding_replay = literals.preserve(accepted, results, "2026-12-22-client-encoding",
                                 "66695f379ebd24f5d7c73a010f54f1ab2118979c6abd47c0610842d51110a142",
                                 filename="postgresql-local-fixture-coverage.json")
    require(client_encoding_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            client_encoding_replay["statements"])
    role_numbers_replay = literals.preserve(accepted, results, "2026-12-22-role-numbers",
                                 "c3637c2a477a10bf0ec2f3afee8b9e8851cc09e88d3f45a1c2a8caeefb6ee1b0",
                                 filename="postgresql-local-fixture-coverage.json")
    require(role_numbers_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            role_numbers_replay["statements"])
    membership_identities_replay = literals.preserve(accepted, results, "2026-12-22-membership-identities",
                                 "839f2fa98a92b58b6ebc146604c19c6039062d42f711b252fe4b12435fb89bd2",
                                 filename="postgresql-local-fixture-coverage.json")
    require(membership_identities_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            membership_identities_replay["statements"])
    time_zone_offsets_replay = literals.preserve(accepted, results, "2026-12-22-time-zone-offsets",
                                 "ec09419268d4bcfb312fbff7c662fd9117f793cd98ef0a9a227546dfb87a22da",
                                 filename="postgresql-local-fixture-coverage.json")
    require(time_zone_offsets_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            time_zone_offsets_replay["statements"])
    running_modes_replay = literals.preserve(accepted, results, "2026-12-22-running-modes",
                                 "f15c1a6e75c2ee5fb3b880dfc87d2dd316da0e936eeab370875996aa3871919e",
                                 filename="postgresql-local-fixture-coverage.json")
    require(running_modes_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            running_modes_replay["statements"])
    setting_hooks_replay = literals.preserve(accepted, results, "2026-12-22-setting-hooks",
                                 "30d09c50a7add0bb4547fd435f5fef286ffd3a73a5d8e95441aed7622675b1c5",
                                 filename="postgresql-local-fixture-coverage.json")
    require(setting_hooks_replay["statements"]["before"] == {"valid": 4371, "invalid": 4596},
            setting_hooks_replay["statements"])
    opened = Counter()
    families = Counter()
    for result, row in zip(results, accepted, strict=True):
        result["case"] = row["case"]
        (_, (status, code), _), = result["statements"]
        if status == "unsupported":
            opened[code] += 1
            families[row["family"]] += 1
    require(digest(args.binary) == start, "binary changed during local fixture replay")
    report = dict(nativeVersion=version, rawResults=raw, typed=len(results),
                  sourceFiles=411, distinct=len(rows), locations=sum(r["occurrences"] for r in rows),
                  assumptions="Fresh PostgreSQL script, no supplied schema or preceding SQL",
                  sha256=dict(binary=start, prior=PRIOR, index=INDEX_SHA256, files=SOURCE_SHA256,
                              bridge=digest(BRIDGE), postgres=digest(bin_dir / "postgres"),
                              vendoredSql=VENDORED_SQL_SHA256, vendoredReport=digest(args.vendored_report),
                              literalIndex=literals.INDEX_SHA256, additionalIndex=additional.CHECKSUM),
                  statements=statements, bodies=bodies, sinceEntries=entries, sinceFixtures=fixtures, sinceBatches=batches, sinceCalls=calls, sinceActuals=actuals, sinceSessionsql=sessionsql, sinceTriggers=triggers, sinceOverloads=overloads, sinceLookups=lookups, sinceContexts=contexts, sinceNamespaces=namespaces, sinceDomains=domains, sinceRows=named_rows, sinceLocals=local_types, sinceTypes=type_lookups, sinceSettings=setting_replay, sinceRenames=rename_replay, sincePrivileges=privilege_replay, sinceCatalogLookups=lookup_replay, sinceRegistrations=registration_replay, sinceRoutineInputs=routine_inputs_replay, sinceBindings=bindings_replay, sinceTransitions=transitions_replay, sinceIdentities=identities_replay, sinceResolutions=resolutions_replay, sinceAttributes=attributes_replay, sincePortals=portals_replay, sinceCompilation=compilation_replay, sinceLiterals=literals_replay, sinceDestinations=destinations_replay, sinceDestinationRegistrations=destination_registrations_replay, sinceExecution=execution_replay, sinceTypePaths=type_paths_replay, sinceObjectPaths=object_paths_replay, sinceDependencies=dependencies_replay, sinceRelocations=relocations_replay, sinceRoutineLookup=routine_lookup_replay, sinceSessionActions=session_actions_replay, sinceStockSettings=stock_settings_replay, sinceStockValues=stock_values_replay, sinceTransactionModes=transaction_modes_replay, sinceIdentityActions=identity_actions_replay, sinceTransactionControl=transaction_control_replay, sinceCursorSessions=cursor_sessions_replay, sinceSystemTypes=system_types_replay, sinceRoleBooleans=role_booleans_replay, sinceCursorCardinality=cursor_cardinality_replay, sinceFixedSettings=fixed_settings_replay, sinceRoleEnums=role_enums_replay, sinceClientEncoding=client_encoding_replay, sinceRoleNumbers=role_numbers_replay, sinceMembershipIdentities=membership_identities_replay, sinceTimeZoneOffsets=time_zone_offsets_replay, sinceRunningModes=running_modes_replay, sinceSettingHooks=setting_hooks_replay, unsupportedDiagnostics=opened,
                  unsupportedFamilies=families, rows=results)
    args.output.write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
    print(f"Local fixtures: {len(results)}/{len(rows)} raw accepted and typed, "
          f"static {dict(statements['after'])}, resolved {dict(statements['resolved'])}")


if __name__ == "__main__":
    main()
