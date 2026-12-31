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
# The renderer preserves comma-separated FROM items in six bodies outside
# the 181 selected sites (brin, brin_bloom, brin_multi, fast_default twice,
# plpgsql). Both spellings register successfully. BEFORE is unchanged.
SPELLINGS = "58d5045942528adc253897c555eff0a6c815eeaf73681fdced4725b1e8ae02ed"
STOCK = {"call", "trigger", "event"}
# Full script reports for the same 181 definitions before the additional
# stock declaration check. Both richer contexts share the second digest.
RAW_BEFORE = "c70a9c2fefb0354a411f0b84f292da8e4a37b36a4034aac33b14da71f60d184a"
SUPPLIED_BEFORE = "be349f380bfae0c474782136f5cf9d7db17d432e863a4e7a01e6c92bd189d2d4"
SLOT_TRIGGER = "4cde35a8d641c13c64d63d76a4125cc419455644d45a54b60720076fa8de5e4b"

# Both spellings of all 585 occurrences on the preceding executable.
RAW = dict(tables=[], rawModeVariables=[])
PREDECESSOR = "8ddc54704e278345ebf40581a67bf82507cafea6c783632e052c82def5fa5130"
PRIOR_RAW = ["798490857901b27033f69fd37dd824202b5765e2eb210792703591b4c615379a",
             "417515abc1df10c45d840e6b4ebfe4b10581026688dc5e5c90772fcdfc8bd6e3"]
RETAINED = ["c3192a51792e0592cd17cf2969e525edd78f603c7e815d58284adde53308fcfd",
            "2dfefad1542c87b6f21212eed5faad8cb64ad10306e4cc98a5a9c8b99e56e983"]
RAW_SYNTAX = "aa476188910ab526be1681ad1745e39419fb524088521ee0a6b2ccc2402ee437"
RAW_INDICES = "b2fa429cf324c4a0b80ba1e3ca67885effd79e58b0f9c3044cf7da8f5eee12fe"
EMPTY_DIRECT = "3c51d9d08ec02b1da71d379b812eb40709568bfd57a5546010690fb535fea807"
# Earlier raw-variable reports omitted the static plan for these families.
NO_RAW_PLAN = {"domain-input", "row-result", "scalar-input", "local-type", "foreach-array",
               "cursor-consumer", "plpgsql-polymorphic", "compile-binding", "composite-input"}
# 17 additional first uses outside the original 181 body contexts.
ADDITIONAL = {115, 157, 158, 159, 191, 239, 242, 243, 245, 246, 247, 249, 257, 258, 416, 487, 573}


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


def raw_controls(binary, path, texts, forms):
    # Supplying other metadata must never turn an empty variable list into
    # permission to discard that metadata. Include a competing f1 signature.
    chosen = [3, 115, 157, 239, 242, 416, 487]
    inputs = [items[i] for items in (texts, forms) for i in chosen]
    definitions = ["CREATE FUNCTION public.f1(i int) RETURNS int LANGUAGE SQL AS 'SELECT i'"]
    observed = []
    for extra in (dict(rawModeVariables=["v"]), dict(typeNamespaces=["public"]),
                  dict(routineRegistry=dict(searchPath=["public"], definitions=[])),
                  dict(routineRegistry=dict(searchPath=["public"], definitions=definitions)),
                  dict(tables=[dict(name="occupied", columns=[dict(name="x", type="int")])])):
        schema = dict(RAW, **extra)
        reports = [r["static"] for r in typed(binary, path, inputs, schema)]
        assert reports[:len(chosen)] == reports[len(chosen):]
        assert all(r["bodyAssurance"]["status"] == "unsupported" and
                   "bodyContext" not in r["bodyAssurance"] for r in reports)
        observed.append([schema, reports[:len(chosen)]])
    assert digest(observed) == "8f16da9ef5cb761482102b3c8e5d458cd590b5b18ac4624ea951c8b6369f8023"
    return len(chosen) * len(observed)


def raw_replay(args, path, rows, files, pool):
    # Index by occurrence. Two source texts occur twice in this population.
    texts = [files[r["source"]].read_bytes().decode()[r["startChar"]:r["endChar"]] for r in rows]
    assert all(sha256(s.encode()).hexdigest() == r["sqlSha256"] for s, r in zip(texts, rows, strict=True))
    source = typed(args.binary, path, texts, RAW)
    forms = [s["canonical"] for s in source]
    assert digest([[s["ast"], s["canonical"]] for s in source]) == RAW_SYNTAX
    printed = typed(args.binary, path, forms, RAW)
    changed = [i for i, row in enumerate(rows) if i in ADDITIONAL or
               ("bodyContext" in row["emptyCatalogContract"] and row["sqlSha256"] != SLOT_TRIGGER)]
    assert digest(changed) == RAW_INDICES and len(changed) == 197
    distinct = len({rows[i]["sqlSha256"] for i in changed})
    assert distinct == 195
    prior, current = [], []
    for j, (items, inputs) in enumerate(((source, texts), (printed, forms))):
        reports = [s["static"] for s in items]
        retained = [[i, r] for i, r in enumerate(reports) if i not in changed]
        assert len(retained) == 388 and digest(retained) == RETAINED[j]
        if args.prior_binary:
            before = [s["static"] for s in typed(args.prior_binary, path, inputs, RAW)]
            assert digest(before) == PRIOR_RAW[j]
            assert [i for i, r in enumerate(before) if r.get("bodyAssurance", r)["status"] == "unsupported"] == changed
            assert [[i, r] for i, r in enumerate(before) if i not in changed] == retained
            for i in changed:
                assert dict(before[i], bodyAssurance=reports[i]["bodyAssurance"]) == reports[i], i
        counts = Counter(r.get("bodyAssurance", r)["status"] for r in reports)
        assert counts == {"valid": 340, "invalid": 245}, counts
        current.append(digest(reports))

    for i, (row, orig, back) in enumerate(zip(rows, source, printed, strict=True)):
        assert orig["ast"] == back["ast"] and orig["canonical"] == back["canonical"], i
        if "inlineCompilation" in orig["static"]:
            # The inline compiler records the actual source bytes. The
            # retained digests above check each spelling independently.
            assert dict(orig["static"], inlineCompilation=back["static"]["inlineCompilation"]) == back["static"]
        else:
            assert orig["static"] == back["static"], i
        if "bodyContext" not in row["emptyCatalogContract"]:
            continue
        script = orig["static"]
        if row["sqlSha256"] == SLOT_TRIGGER:
            prior.append(slot_compilation(args.binary, path, (texts[i], forms[i]), row, script))
        else:
            body = script["bodyAssurance"]
            compare(row, body)
            pending = symbolic_body(body)
            if body["bodyContext"]["kind"] in NO_RAW_PLAN:
                del pending["staticContract"]
            prior.append(dict(script, bodyAssurance=pending))
    assert digest(prior) == RAW_BEFORE

    def direct(i):
        script = source[i]["static"]
        expected = rows[i]["emptyCatalogContract"]
        body = script["bodyAssurance"]
        assert script == dict(expected["creationAssurance"], bodyAssurance=body)
        assert body["status"] == expected["status"] and body["stage"] == "plpgsql-body"
        answers = []
        for sql in (texts[i], forms[i]):
            left, right = [assurance(args.binary, sql, tier, path) for tier in ("contract", "checked")]
            assert left == dict(body, creationAssurance=expected["creationAssurance"])
            assert right["status"] == {"valid": "checked", "invalid": "rejected"}[left["status"]]
            assert right.get("diagnostic") == left.get("diagnostic")
            assert right["creationAssurance"]["stage"] == "plpgsql-creation"
            answers.append([left, right])
        assert answers[0] == answers[1], i
        return [i, answers[0]]

    answers = list(pool.map(direct, changed))
    # This digest includes both registration objects, both body derivations,
    # and all displayed conditions from the prior empty-table profile.
    assert digest(answers) == EMPTY_DIRECT
    resolved = Counter(pair[0]["status"] for _, pair in answers)
    assert resolved == {"valid": 124, "invalid": 73}
    controls = raw_controls(args.binary, path, texts, forms)
    return dict(schema=RAW, occurrences=len(rows), resolved=resolved, counts=counts,
                resolvedIndices=changed, resolvedDistinct=distinct, retained=388,
                priorBinarySha256=PREDECESSOR, priorStaticSha256=PRIOR_RAW,
                staticSha256=current, retainedSha256=RETAINED, syntaxSha256=RAW_SYNTAX,
                directSha256=EMPTY_DIRECT, directChecks=4 * len(answers), richerControls=controls)


def supplied_contexts(binary, path, pairs, rows):
    for extra in (dict(rawModeVariables=["v"]), dict(typeNamespaces=["public"])):
        schema = dict(tables=[], **extra)
        source = typed(binary, path, [sql for sql, _ in pairs], schema)
        canonical = typed(binary, path, [form for _, form in pairs], schema)
        for row, pair, item, rendered in zip(rows, pairs, source, canonical, strict=True):
            assert item["canonical"] == pair[1]
            assert all(item[k] == rendered[k] for k in ("canonical", "ast", "static")), row["sqlSha256"]
            body = item["static"]["bodyAssurance"]
            assert "bodyContext" not in body and body["status"] == "unsupported", (pair[1], extra, body)
        assert digest([item["static"] for item in source]) == SUPPLIED_BEFORE, extra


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
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--plpgsql-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report = json.loads(args.plpgsql_report.read_bytes())
    binary = sha256(args.binary.read_bytes()).hexdigest()
    assert report["binarySha256"] == binary
    if args.prior_binary:
        assert sha256(args.prior_binary.read_bytes()).hexdigest() == PREDECESSOR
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
        variables = raw_replay(args, schema, report["definitions"], files, pool)
        specialized_controls(args, schema, cases)
    sites = Counter(r["emptyCatalogContract"]["bodyContext"]["site"] for r in rows)
    assert sites == {"call": 61, "trigger": 66, "event": 6, "compilation": 8, "row": 18,
                     "argument": 19, "extension": 1, "composite-target": 1, "descriptor": 1}
    assert sha256(args.binary.read_bytes()).hexdigest() == binary
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(binarySha256=binary, populationSha256=PIN,
            previousContractsSha256=BEFORE, canonicalSha256=SPELLINGS, sites=sites,
            emptyVariables=variables, decisions=[observation(r) for r in rows]), indent=2) + "\n")
    print("Empty raw variable list", variables["counts"], "resolved", variables["resolved"])
    print("PL/pgSQL body contexts on both spellings and assurance tiers", dict(sites))


if __name__ == "__main__":
    main()
