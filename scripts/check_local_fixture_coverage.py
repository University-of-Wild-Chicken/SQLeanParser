#!/usr/bin/env python3
"""Replay a separate frozen set of local fixture fragments as PostgreSQL.

The source index pins JSON and JSONL value paths and unmodified SQL file
spans. It includes cross-dialect inputs, including SQLite controls. A raw
acceptance means only that PostgreSQL parsed those bytes as PostgreSQL.
PostgreSQL sees every input as bound text for raw_parser. It never runs
the fixture SQL. SQLean analyzes each accepted input as a fresh script,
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
    with TemporaryDirectory() as tmp, local_cluster(bins) as conn:
        lib = compile_oracle(bins, Path(tmp))
        version = conn.info.server_version
        require(version == 160015, version)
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
                  statements=statements, bodies=bodies, sinceEntries=entries, sinceFixtures=fixtures, sinceBatches=batches, sinceCalls=calls, sinceActuals=actuals, sinceSessionsql=sessionsql, sinceTriggers=triggers, sinceOverloads=overloads, sinceLookups=lookups, sinceContexts=contexts, unsupportedDiagnostics=opened,
                  unsupportedFamilies=families, rows=results)
    args.output.write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
    print(f"Local fixtures: {len(results)}/{len(rows)} raw accepted and typed, "
          f"static {dict(statements['after'])}, resolved {dict(statements['resolved'])}")


if __name__ == "__main__":
    main()
