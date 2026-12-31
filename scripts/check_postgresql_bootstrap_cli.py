#!/usr/bin/env python3
"""Check standalone SQL from the five PostgreSQL 16.15 bootstrap files.

A fresh database has already run initdb. Both the default profile and
{"tables":[]} check each command independently, without prior SET or DDL
effects. The private postmaster only parses the inputs as data. In particular
this driver never executes bootstrap SQL or loads its declared libraries.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, require, strict_json
from check_postgresql_raw_actions_cli import BRIDGE, compile_oracle, digest
from check_vendored_postgresql_cli import TAG, compare_trees, observations, source_spans
from extract_statement_corpus import statement_spans


SNOWBALL = "snowball_create.sql"
FILES = {
    "information_schema.sql": (197, "6680d96b4619788df3ca4ad5b4b0c5e946ecb68ea1e80e3782b4f0e1f3c0c5b2"),
    SNOWBALL: (201, "82299ac2cdf8ca19ed6a82c9b51a7572aecb44c616c6d6bcd34b73cae2740af4"),
    "system_constraints.sql": (110, "09407a5554a7b4310fc1aa7570c010e151e0f89ad4fb6d659dd6acc870725a01"),
    "system_functions.sql": (143, "56b935b41d653a9dd7282b7d0871b37a4ecccd72bbfe03e79a89e05e0131347c"),
    "system_views.sql": (102, "1c47b3f1172e7ff8a0736d6747cd4487a3e970cc8f437705b1484baf2aae29e0"),
}
MODES = ("default", "explicit")
FORMS = ("source", "canonical")
# The paired texts, typed trees, native root tags and equal() results are
# independent of static coverage. Freeze the remaining contracts separately.
# The earlier binaries represented comma-separated FROM items as CROSS JOIN.
LEGACY_SYNTAX = "3fd53a85be415b8d58d0d3234fb48361edf3df55bcb55a2abab2165791c9974a"
SYNTAX = "0086c114723425a43ae8cd813f93d73429aba4dc727c19857d2ee76871afd909"
OTHER_CONTRACTS = "2fd2d2c7f46a17459d8e8144a403a41b12d411521521aa7da398d794a1ad4137"
BEFORE = "a5cabc58a0fd03617f39c616ea289e6d86bed4f4a23d29d0cc6df5de4de570a9"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def fingerprint(value):
    return sha(json.dumps(value, sort_keys=True, separators=(",", ":")))


def sources(binaries):
    """Preserve the terminating semicolon, one-based line and exact character span."""
    root = Path(binaries).resolve().parents[3] / "share/postgresql/16"
    rows = []
    for name, (count, expected) in FILES.items():
        raw = (root / name).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == expected, ("changed bootstrap source", name))
        text = raw.decode()
        spans = statement_spans(text)
        require(len(spans) == count and list(source_spans(text)) == [("sql", i, j) for i, j in spans],
                ("bootstrap SQL boundaries", name))
        for ordinal, (i, j) in enumerate(spans, 1):
            sql = text[i:j]
            rows.append(dict(source=name, ordinal=ordinal, line=text.count("\n", 0, i) + 1,
                             startChar=i, endChar=j, sqlSha256=sha(sql), sql=sql))
    require(len(rows) == len({x["sqlSha256"] for x in rows}) == 753, "bootstrap cohort changed")
    return rows


def typed(binary, sql, schema):
    command = [binary, "--postgres-typed"]
    if schema is not None:
        command += ["--schema", schema]
    proc = subprocess.run(command, input=sql, text=True, capture_output=True, timeout=60)
    require(proc.returncode == 0 and not proc.stderr, (sql, proc.stderr, proc.stdout[:500]))
    doc = strict_json(proc.stdout)
    require(doc["status"] == "typed" and len(doc["statements"]) == 1, (sql, doc))
    item, = doc["statements"]
    require(item["ast"] and item["canonical"].endswith(";") and item["startByte"] == 0
            and sql.encode()[:item["endByte"]].decode() == item["source"], (sql, item))
    return item


def contract(result):
    status = result["status"]
    code = (result.get("diagnostic") or {}).get("code")
    require(result["assurance"] == "declarative" and result["profile"]
            and status in ("valid", "invalid", "unsupported")
            and result["evidence"] == ("declarative-derivation" if status == "valid" else "none")
            and (code is None if status == "valid" else bool(code)), result)
    receipt = dict(status=status, profile=result["profile"], code=code, staticSha256=fingerprint(result))
    if "stage" in result:
        receipt["stage"] = result["stage"]
    if "bodyAssurance" in result:
        receipt["bodyAssurance"] = contract(result["bodyAssurance"])
    names = {key: [col["name"] for col in result[key]]
             for key in ("outputColumns", "viewColumns", "routineOutputColumns") if result.get(key)}
    if "outputRoutine" in result:
        routine = result["outputRoutine"]
        names["routine"] = [routine["schema"], routine["name"]]
        names["arguments"] = routine.get("argumentNames")
        if isinstance(routine.get("source"), str):
            receipt["storedSourceSha256"] = sha(routine["source"])
    if names:
        receipt["names"] = names
    return receipt


def inspect(binary, schema, entry):
    originals = [typed(binary, entry["sql"], path) for path in (None, schema)]
    first, other = originals
    canonical = first["canonical"]
    require(other["canonical"] == canonical and fingerprint(first["ast"]) == fingerprint(other["ast"]),
            ("catalog changed typed syntax", entry))
    row = dict(entry, canonicalSha256=sha(canonical), astSha256=fingerprint(first["ast"]))
    if "searchDefinition" in first["ast"]:
        row["searchKind"] = first["ast"]["searchDefinition"]["command"]["kind"]
    rendered = [typed(binary, canonical, path) for path in (None, schema)]
    row["canonicalAstSha256"] = fingerprint(rendered[0]["ast"])
    require(all(item["canonical"] == canonical and fingerprint(item["ast"]) == row["canonicalAstSha256"]
                for item in rendered), ("unstable canonical SQL", entry))
    for mode, left, right in zip(MODES, originals, rendered, strict=True):
        row[mode] = dict(source=contract(left["static"]), canonical=contract(right["static"]))
    return row, canonical


def native(args, directory, pairs):
    """One raw statement per spelling. PostgreSQL compares the raw trees independently."""
    bins = args.local_bin.resolve()
    headers = bins.parents[3] / "include/postgresql/16/server"
    if not (headers / "postgres.h").is_file():
        headers = Path(subprocess.check_output([bins / "pg_config", "--includedir-server"], text=True).strip())
    tag_path = headers / "nodes/nodetags.h"
    tags = {int(n): tag for tag, n in TAG.findall(tag_path.read_text())}
    library = compile_oracle(bins, directory)
    with connection(args) as pg:
        version, original = observations(pg, library, [row["sql"] for row, _ in pairs], tags)
        again, rendered = observations(pg, library, [text for _, text in pairs], tags)
        require(version == again and version.startswith("160015|"), (version, again))
        for row, text in pairs:
            sql = row["sql"]
            require(original[sql][0] == "accepted" and original[sql] == rendered[text],
                    ("bootstrap raw parser disagreement", row, original[sql], rendered[text]))
            row["nativeNode"] = original[sql][1]
        equal = compare_trees(pg, library, [(row["sql"], text) for row, text in pairs])
    for row, _ in pairs:
        row["nativeRawTreeEqual"] = equal[row.pop("sql")]
    return version, digest(tag_path)


def key(row):
    return f"{row['source']}:{row['line']}"


def summarize(rows):
    """Keep occurrence and form counts distinct, including unresolved callers."""
    def counts(group):
        return {mode: {form: Counter(r[mode][form]["status"] for r in group) for form in FORMS}
                for mode in MODES}

    differences = {}
    for mode in MODES:
        changes = {}
        for field in ("status", "code", "profile", "names", "storedSourceSha256", "staticSha256"):
            changes[field] = [key(r) for r in rows
                              if r[mode]["source"].get(field) != r[mode]["canonical"].get(field)]
        differences[mode] = changes
    unresolved = {mode: [key(r) for r in rows if any(r[mode][f]["status"] == "unsupported" for f in FORMS)]
                  for mode in MODES}
    bodies = {mode: [key(r) for r in rows if any(
        r[mode][f].get("bodyAssurance", {}).get("status") == "unsupported" for f in FORMS)] for mode in MODES}
    return dict(counts=counts(rows), byFile={name: counts([r for r in rows if r["source"] == name]) for name in FILES},
                unsupported=unresolved, unresolvedBodies=bodies, differences=differences,
                nativeRawTreeDifferences=[key(r) for r in rows if not r["nativeRawTreeEqual"]],
                typedAstDifferences=[key(r) for r in rows if r["astSha256"] != r["canonicalAstSha256"]])


def hashes(rows):
    return dict(syntax=fingerprint([{k: v for k, v in row.items() if k not in MODES} for row in rows]),
                other=fingerprint([row for row in rows if row["source"] != SNOWBALL]),
                snowball=fingerprint([row for row in rows if row["source"] == SNOWBALL]))


# Freeze every previous judgment outside the newly decided profiles.
# These line numbers describe the pinned corpus only. They never select
# a parser rule or supply information to the checker.
PRIOR_SNOWBALL = "f4c829b0441244ea768df0422ccc41811606b273f3713f8ec89552908670cb28"
INTERNAL = {69, 386, 391, 397, 402, 408, 413, 417, 425, 433, 441, 449, 458, 468,
            477, 485, 494, 501, 509, 517, 525, 533, 541, 549, 557, 565, 573, 581, 590, 597}
VIEW_ROUTINES = {605, 611, 617, 629, 636, 637, 644, 645}
UNCHANGED = "c269784092d34b697a4ba1a71299452e47f6580a18bbfc8e962d2a25b59a488a"


def resolved(row, mode):
    file, line = row["source"], row["line"]
    if file == "information_schema.sql" and row["nativeNode"] == "CreateDomainStmt":
        return "type_definition.catalog" if line == 207 else "domain.catalog" if line in (226, 234) else None
    if file == "system_views.sql" and row["nativeNode"] == "RuleStmt":
        return "rule.catalog"
    if file == "system_functions.sql":
        if line in INTERNAL:
            return "language_routine.catalog"
        if row["nativeNode"] == "GrantStmt" and line != 717 and mode == "default":
            return "extended_privilege.catalog"
    if file == "system_views.sql" and row["nativeNode"] == "GrantStmt":
        if line not in VIEW_ROUTINES:
            return "acl.state"
        if mode == "default":
            return "extended_privilege.catalog"
    return None


def stable(rows):
    return fingerprint([[key(r), m, r[m]] for r in rows for m in MODES if not resolved(r, m)])


def check_installation(rows, before, current=False):
    if not current:
        require(stable(rows) == UNCHANGED, ("unrelated installation change", stable(rows)))
    counts = Counter()
    for r in rows:
        for m in MODES:
            reason = resolved(r, m)
            if not reason:
                continue
            counts[m, reason] += 1
            for form in FORMS:
                result = r[m][form]
                expected = ("unsupported", reason) if before else ("valid", None)
                if not before and reason == "rule.catalog":
                    expected = ("invalid", "postgresql.42710")
                require((result["status"], result["code"]) == expected, (key(r), m, form, result))
    require(counts == {("default", "acl.state"): 16, ("explicit", "acl.state"): 16,
                       ("default", "extended_privilege.catalog"): 71,
                       ("default", "language_routine.catalog"): 30,
                       ("explicit", "language_routine.catalog"): 30,
                       ("default", "rule.catalog"): 2, ("explicit", "rule.catalog"): 2,
                       ("default", "type_definition.catalog"): 1, ("explicit", "type_definition.catalog"): 1,
                       ("default", "domain.catalog"): 2, ("explicit", "domain.catalog"): 2}, counts)


# In the previous checkpoint the default registration of _pg_expandarray
# already succeeded. Only the nested body changed in that profile.
STABLE_OTHER = "618465384b763177c8e91cd820b9ca841cb9622a9a1720aca70fa90c475707db"
RECORD_VIEWS = {380, 400, 407, 844, 872, 911, 961, 974, 984, 1157, 1178, 1196, 1223, 1258, 1275, 1318}
INLINE_SQL = {"information_schema.sql": {54, 63, 70, 79, 94, 109, 129, 140, 155, 170},
              "system_functions.sql": {100, 253, 259, 265, 285, 291, 303, 314, 322, 331, 372}}


def view_or_function(row, mode):
    file, line = row["source"], row["line"]
    if file == "system_views.sql":
        if line in RECORD_VIEWS:
            return "table_function_descriptor"
        if line in (649, 684):
            return "system_catalog_snapshot"
    if key(row) == "information_schema.sql:43":
        return "routine_polymorphic_invocation"
    if mode == "explicit" and line in INLINE_SQL.get(file, ()):
        return "operator_signature" if file == "system_functions.sql" and line in (100, 253) else "routine_signature"
    return None


def check_views_and_functions(rows, before):
    rest, changes = [], Counter()
    for row in rows:
        for mode in MODES:
            reason = view_or_function(row, mode)
            if not reason:
                rest.append([key(row), mode, row[mode]])
                continue
            changes[mode, reason] += 1
            for form in FORMS:
                result = row[mode][form]
                if mode == "default" and reason == "routine_polymorphic_invocation":
                    require(result["status"] == "valid" and result["stage"] == "sql-creation", result)
                    result = result["bodyAssurance"]
                expected = ("unsupported", reason) if before else ("valid", None)
                require((result["status"], result["code"]) == expected, (key(row), mode, form, result))
    require(changes == {(m, "table_function_descriptor"): 16 for m in MODES} |
            {(m, "system_catalog_snapshot"): 2 for m in MODES} |
            {(m, "routine_polymorphic_invocation"): 1 for m in MODES} |
            {("explicit", "routine_signature"): 19, ("explicit", "operator_signature"): 2}, changes)
    require(len(rest) == 1447 and fingerprint(rest) == STABLE_OTHER,
            ("other installation judgments changed", len(rest), fingerprint(rest)))


def validate(rows, baseline, before_privileges=False, before_views=False):
    require(len(rows) == len(set(map(key, rows))) == 753, "duplicate or missing source location")
    stamps = hashes(rows)
    syntax = LEGACY_SYNTAX if baseline or before_privileges or before_views else SYNTAX
    require(stamps["syntax"] == syntax, ("bootstrap syntax changed", stamps))
    if baseline or before_privileges:
        require(stamps["other"] == OTHER_CONTRACTS, ("non-Snowball contract changed", stamps))
    if not baseline:
        require(stamps["snowball"] == PRIOR_SNOWBALL, ("Snowball contract changed", stamps))
        check_installation(rows, before_privileges, current=not before_privileges and not before_views)
        if not before_privileges:
            check_views_and_functions(rows, before_views)
    if baseline:
        require(stamps["snowball"] == BEFORE, ("prior Snowball contract changed", stamps))
    for row in rows:
        if row["source"] != SNOWBALL:
            continue
        # In isolation, ADD MAPPING encounters existing catalog rows. All
        # other bootstrap commands have successful standalone outcomes.
        mapping = row["nativeNode"] == "AlterTSConfigurationStmt"
        if baseline:
            old_success = row["nativeNode"] == "VariableSetStmt" or row.get("searchKind") == "configuration"
            expected = "valid" if old_success else "unsupported"
        else:
            expected = "invalid" if mapping else "valid"
        for mode in MODES:
            for form in FORMS:
                receipt = row[mode][form]
                require(receipt["status"] == expected and (expected != "invalid"
                        or receipt["code"] == "postgresql.23505"), (key(row), mode, form, receipt))
    result = summarize(rows)
    expected = dict(valid=29, unsupported=172) if baseline else dict(valid=117, invalid=84)
    for mode in MODES:
        for form in FORMS:
            require(result["byFile"][SNOWBALL][mode][form] == expected, (mode, form, expected))
    return dict(result, fingerprints=stamps)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--workers", type=int, default=3)
    stages = parser.add_mutually_exclusive_group()
    stages.add_argument("--baseline", action="store_true", help="pre-Snowball parser")
    stages.add_argument("--before-privileges", action="store_true", help="parser at the Snowball checkpoint")
    stages.add_argument("--before-views", action="store_true", help="parser at the privileges checkpoint")
    args = parser.parse_args()
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    inputs = sources(bins)
    binary_hash = digest(binary)
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        schema = directory / "empty.json"
        schema.write_text('{"tables":[]}')
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            pairs = list(pool.map(lambda entry: inspect(binary, schema, entry), inputs))
        version, tags = native(args, directory, pairs)
    require(binary_hash == digest(binary), "parser binary changed during execution")
    rows = [row for row, _ in pairs]
    summary = validate(rows, args.baseline, args.before_privileges, args.before_views)
    report = dict(baseline=args.baseline, beforePrivileges=args.before_privileges, beforeViews=args.before_views,
                  serverVersion=160015, version=version, postgresCommit=COMMIT,
                  postgresSha256=digest(bins / "postgres"), binarySha256=binary_hash, nodeTagsSha256=tags,
                  bridgeSha256=digest(BRIDGE), driverSha256=digest(Path(__file__)), files=FILES,
                  inputs=len(rows), explicitSchema={"tables": []}, rows=rows, **summary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"PostgreSQL {version} accepted {len(rows)} bootstrap pairs, with "
          f"{len(report['nativeRawTreeDifferences'])} raw and {len(report['typedAstDifferences'])} typed tree changes.")
    print(json.dumps(report["counts"], sort_keys=True))


if __name__ == "__main__":
    main()
