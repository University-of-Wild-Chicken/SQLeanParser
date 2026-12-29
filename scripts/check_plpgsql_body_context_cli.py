#!/usr/bin/env python3
"""Check the 181 open PL/pgSQL obligations against independently selected body contexts."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_create_schema_cli import native
from check_domain_production_pairs_cli import typed
from check_plpgsql_source_bodies import checked_statement
from check_vendored_postgresql_cli import vendored_sources
from check_postgresql_cli import connection
from check_sql_polymorphic_families_cli import assurance
from plpgsql_body_context import symbolic_body


PENDING = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-27-raw-catalog/remaining-plpgsql.tsv"
PIN = "aabc76b3c10ea0352d5ceb93328761dc62d2afa99e6b1bfed0cef01639b7c5bc"
# These bind the full population, including the 404 previously decided
# bodies and every ordinary-role registration, to the preceding checkpoint.
BEFORE = "d341575cdf00d7132d1b43dec48b55ca40ed4970a21860d8ed883577420632c7"
SPELLINGS = "b0d343199e9198366ca97a40c7906a37f435d996bf75c66035cc7f587ad11f1a"
STOCK = {"call", "trigger", "event"}
# Full script reports for the same 181 definitions before the additional
# stock declaration check. Both richer contexts share the second digest.
RAW_BEFORE = "c70a9c2fefb0354a411f0b84f292da8e4a37b36a4034aac33b14da71f60d184a"
SUPPLIED_BEFORE = "be349f380bfae0c474782136f5cf9d7db17d432e863a4e7a01e6c92bd189d2d4"
SLOT_TRIGGER = "4cde35a8d641c13c64d63d76a4125cc419455644d45a54b60720076fa8de5e4b"


def digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def reviewed(report):
    assert sha256(PENDING.read_bytes()).hexdigest() == PIN
    with PENDING.open() as stream:
        prior = list(csv.DictReader(stream, delimiter="\t"))
    rows = report["definitions"]
    assert report["staticInput"] == {"tables": []} and len(rows) == 585
    assert digest([r["nativeDefinition"]["canonicalSha256"] for r in rows]) == SPELLINGS
    assert digest([symbolic_body(r["emptyCatalogContract"]) for r in rows]) == BEFORE
    assert Counter(r["emptyCatalogContract"]["status"] for r in rows) == {"valid": 340, "invalid": 245}
    chosen = [r for r in rows if "bodyContext" in r["emptyCatalogContract"]]
    def key(r):
        return r["source"], int(r["startChar"]), int(r["endChar"]), r["sqlSha256"]
    pins = {key(r): r for r in prior}
    assert len(chosen) == len(pins) == len(prior) == 181 and {key(r) for r in chosen} == pins.keys()
    for row in chosen:
        p = pins[key(row)]
        ctx = row["emptyCatalogContract"]["bodyContext"]
        assert ctx["kind"] == p["prerequisite"] and ctx["priorDiagnostic"]["code"] == p["firstDiagnostic"]
        assert row["line"] == int(p["line"])
    return chosen


def state(body):
    if body["status"] in ("valid", "checked"):
        return "00000"
    assert body["status"] in ("invalid", "rejected")
    code = body["diagnostic"]["code"]
    assert code.startswith("postgresql.") and len(code) == 16
    return code.split(".")[1]


def compare(row, body):
    obj = row["emptyCatalogContract"]
    context = body["bodyContext"]
    assert context == obj["bodyContext"] and body["staticContract"] == obj["prerequisites"]
    assert body["externalConditions"] == obj["externalConditions"] and state(body) == state(obj)
    assert body["stage"] == "plpgsql-body" and body["profile"] == obj["profile"]
    site, facts = context["site"], context["facts"]
    create = row["nativeDefinition"]
    assert create["sourceSqlstate"] == create["canonicalSqlstate"]
    assert row["initialBodyContract"].keys() == {"source", "canonical"}
    if site in STOCK:
        assert create["sourceSqlstate"] == "00000"
        assert facts["installation"] == "stock" and facts["routine"] == obj["name"]
        replay = row["initialBodyReplay"]
        firing = replay.get("firing")
        assert site == ("call" if not firing else "trigger" if firing.startswith("BEFORE ") else "event")
        assert replay["sourceSqlstate"] == replay["canonicalSqlstate"] == state(body)
        for initial in row["initialBodyContract"].values():
            assert initial["creationAssurance"]["status"] == "valid"
            assert initial["externalConditions"] == body["externalConditions"] and state(initial) == state(body)
    else:
        assert "initialBodyReplay" not in row and create["sourceSqlstate"] != "00000"
        if site == "compilation":
            assert create["sourceSqlstate"] == state(body)
            for initial in row["initialBodyContract"].values():
                assert facts == initial["compileFailure"] and state(initial) == state(body)
                assert facts["deferredRegistration"] == "valid" and facts["stage"] == "compilation"
        else:
            assert create["sourceSqlstate"] == ("3F000" if site in ("descriptor", "extension") else "42704")
            if site in ("row", "argument", "composite-target"):
                assert facts["sqlstate"] == state(body)
            elif site == "descriptor":
                assert state(body) == "00000"
            else:
                assert site == "extension" and state(body) == "42710"


def check_pair(binary, schema, files, row):
    source = files[row["source"]].read_bytes().decode()[row["startChar"]:row["endChar"]]
    assert sha256(source.encode()).hexdigest() == row["sqlSha256"]
    parsed = checked_statement(binary, schema, source)
    rendered = parsed["canonical"]
    assert sha256(rendered.rstrip(";").encode()).hexdigest() == row["nativeDefinition"]["canonicalSha256"]
    second = checked_statement(binary, schema, rendered)
    assert all(second[k] == parsed[k] for k in ("ast", "canonical", "static")), row["sqlSha256"]
    creation = row["emptyCatalogContract"]["creationAssurance"]
    first = parsed["static"]["bodyAssurance"]
    assert parsed["static"] == dict(creation, bodyAssurance=first)
    for sql in source, rendered:
        for tier in "contract", "checked":
            body = assurance(binary, sql, tier, schema)
            registration = body.pop("creationAssurance")
            assert state(registration) == state(creation) and registration["stage"] == "plpgsql-creation"
            if tier == "contract":
                assert body == first and registration == creation
            else:
                assert body["status"] == {"valid": "checked", "invalid": "rejected"}[first["status"]]
            assert symbolic_body(body)["diagnostic"] == first["bodyContext"]["priorDiagnostic"]
            compare(row, body)
    return source, rendered


def specialized_controls(args, schema, cases):
    # All SQL sent to the isolated backend has already passed both pins.
    with connection(args) as pg:
        assert native(pg, "SHOW server_version_num") == "160015"
        for site, (row, pair) in cases.items():
            expected = row["emptyCatalogContract"]
            schema.write_text(json.dumps(expected["bodyContext"]["facts"]["environment"]))
            for text in pair:
                explicit = assurance(args.binary, text, "contract", schema)
                assert "bodyContext" not in explicit and state(explicit) == state(expected)
                if site == "extension":
                    # The first CREATE inside the body, not the outer CREATE.
                    assert any("writable" in s for s in expected["externalConditions"])
                    setup = "CREATE SCHEMA regress_seg_schema; CREATE EXTENSION seg; " + text
                    native(pg, "BEGIN; " + setup + "; SELECT regress_seg_schema.exfun(1); ROLLBACK", "42710")
                    native(pg, setup)
                    native(pg, "BEGIN READ ONLY; SELECT regress_seg_schema.exfun(1); ROLLBACK", "25006")
                    native(pg, "DROP EXTENSION seg; DROP SCHEMA regress_seg_schema CASCADE")
                else:
                    native(pg, "BEGIN; CREATE TYPE wslot AS (i integer); " + text + "; ROLLBACK", "42601")
                    native(pg, "BEGIN; CREATE DOMAIN wslot AS integer; " + text + "; ROLLBACK")


def slot_compilation(binary, path, pair, row, script):
    # The missing %TYPE anchor blocks compilation before a trigger can fire.
    # Check both the ordinary CREATE and the independent stock compilation.
    expected = row["emptyCatalogContract"]
    ctx = expected["bodyContext"]
    assert expected["name"] == "tg_hslot_biu" and ctx["site"] == "compilation"
    assert ctx["facts"]["firstCompilation"] == ctx["facts"]["validator"] == "postgresql.42601"
    assert ctx["facts"]["deferredRegistration"] == "valid"
    assert row["nativeDefinition"]["sourceSqlstate"] == row["nativeDefinition"]["canonicalSqlstate"] == "42601"
    assert script["stage"] == "plpgsql-creation" and state(script) == "42601"
    body = script["bodyAssurance"]
    assert body["profile"] == "sqlean-pg16-routine-analysis-v0.1" and state(body) == "42601"
    assert body["status"] == "invalid" and body["stage"] == "plpgsql-compilation"
    assert body["priorDiagnostic"] == ctx["priorDiagnostic"] and body["staticContract"] == expected["prerequisites"]
    assert body["priorDiagnostic"]["code"] == "plpgsql_type_reference"
    assert body["routineAnalysis"] == dict(
        rule="local-declaration", stage="plpgsql-compilation", sqlstate="42601",
        facts=dict(stage="compilation", sqlstate="42601", position=2, variable="xname",
                   lookup=dict(schema=None, relation="hslot", column="slotname")))
    conditions = " ".join(body["externalConditions"])
    assert all(term in conditions for term in ("bootstrap owner", "check_function_bodies on",
                                               "default settings and search path", "empty public schema"))
    for sql in pair:
        for tier in ("contract", "checked"):
            direct = assurance(binary, sql, tier, path)
            creation = direct.pop("creationAssurance")
            assert creation["stage"] == "plpgsql-creation" and state(creation) == "42601"
            assert direct == (body if tier == "contract" else dict(body, status="rejected", assurance="executable"))
    prior = dict(assurance="declarative", evidence="none", status="unsupported", stage="plpgsql-body",
                 profile=expected["profile"], diagnostic=body["priorDiagnostic"], staticContract=body["staticContract"])
    return dict(script, bodyAssurance=prior)


def supplied_contexts(binary, path, pairs, rows):
    # An empty variable list permits a conditional stock compilation. A
    # supplied variable or namespace retains every earlier deferral.
    for extra in (dict(rawModeVariables=[]), dict(rawModeVariables=["v"]), dict(typeNamespaces=["public"])):
        compact = extra == dict(rawModeVariables=[])
        schema = dict(tables=[], **extra)
        source = typed(binary, path, [sql for sql, _ in pairs], schema)
        canonical = typed(binary, path, [form for _, form in pairs], schema)
        prior = []
        for row, pair, item, rendered in zip(rows, pairs, source, canonical, strict=True):
            assert item["canonical"] == pair[1]
            assert all(item[k] == rendered[k] for k in ("canonical", "ast", "static")), row["sqlSha256"]
            script = item["static"]
            body = script["bodyAssurance"]
            assert "bodyContext" not in body
            if compact and row["sqlSha256"] == SLOT_TRIGGER:
                prior.append(slot_compilation(binary, path, pair, row, script))
            else:
                assert body["status"] == "unsupported", (pair[1], extra, body)
                prior.append(script)
        counts = Counter(item["static"]["bodyAssurance"]["status"] for item in source)
        assert counts == ({"invalid": 1, "unsupported": 180} if compact else {"unsupported": 181}), counts
        assert digest(prior) == (RAW_BEFORE if compact else SUPPLIED_BEFORE), extra


def observation(row):
    body = row["emptyCatalogContract"]
    return dict(source=row["source"], line=row["line"], sqlSha256=row["sqlSha256"],
                canonicalSha256=row["nativeDefinition"]["canonicalSha256"],
                stockCreate=row["nativeDefinition"]["sourceSqlstate"],
                ordinaryCreate=state(body["creationAssurance"]), body=state(body),
                context=body["bodyContext"], externalConditions=body["externalConditions"],
                stockUse=row.get("initialBodyReplay"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--plpgsql-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report = json.loads(args.plpgsql_report.read_bytes())
    binary = sha256(args.binary.read_bytes()).hexdigest()
    assert report["binarySha256"] == binary
    rows = reviewed(report)
    files = {name: path for name, path, _ in vendored_sources()}
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=4) as pool:
        schema = Path(tmp) / "empty.json"
        schema.write_text('{"tables":[]}')
        pairs = list(pool.map(lambda row: check_pair(args.binary, schema, files, row), rows))
        cases = {r["emptyCatalogContract"]["bodyContext"]["site"]: (r, pair)
                 for r, pair in zip(rows, pairs, strict=True)
                 if r["emptyCatalogContract"]["bodyContext"]["site"] in ("extension", "composite-target")}
        assert cases.keys() == {"extension", "composite-target"}
        supplied_contexts(args.binary, schema, pairs, rows)
        specialized_controls(args, schema, cases)
    sites = Counter(r["emptyCatalogContract"]["bodyContext"]["site"] for r in rows)
    assert sites == {"call": 61, "trigger": 66, "event": 6, "compilation": 8, "row": 18,
                     "argument": 19, "extension": 1, "composite-target": 1, "descriptor": 1}
    assert sha256(args.binary.read_bytes()).hexdigest() == binary
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(binarySha256=binary, populationSha256=PIN,
            previousContractsSha256=BEFORE, canonicalSha256=SPELLINGS, sites=sites,
            decisions=[observation(r) for r in rows]), indent=2) + "\n")
    print("PL/pgSQL body contexts on both spellings and assurance tiers", dict(sites))


if __name__ == "__main__":
    main()
