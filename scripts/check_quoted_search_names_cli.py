#!/usr/bin/env python3
"""Compare stock search registry inputs using PostgreSQL Parse and Describe."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance


LANGUAGES = """arabic armenian basque catalan danish dutch english finnish french german greek hindi hungarian
               indonesian irish italian lithuanian nepali norwegian portuguese romanian russian serbian spanish
               swedish tamil turkish yiddish""".split()
RICH = dict(tables=[], rawModeVariables=["v"])
PROFILES = {"fresh": None, "explicit": {"tables": []}}
LABELS = {25: "text", 1009: "text[]", 3614: "tsvector", 3615: "tsquery", 3734: "regconfig", 3769: "regdictionary"}


def names():
    return [
        '"simple"', '"Simple"', '"no_dict"', '"no_cfg"', '"english"', '"english_stem"',
        '"pg_catalog"."simple"', '"pg_catalog".SIMPLE', 'pg_catalog."simple"', 'pg_catalog."Simple"',
        '"PG_CATALOG".simple', '"pg_catalog.simple"', 'pg_catalog. "simple"', ' PG_CATALOG . simple  ',
        'invalid.simple', 'information_schema.simple', '"public".simple', 'pg_temp.simple', 'pg_toast.simple',
        'postgres.pg_catalog.simple', 'POSTGRES.pg_catalog."simple"', 'otherdb.pg_catalog.simple',
        'a.b.c.d', 'a.b.c.d.', '""."simple"', '"a""x"', '""', '"', 'a."', 'abc"', '"a"tail', '"a""',
        'a.', 'a..b', '.a', '-', '0', '00', '-2', '08', '4294967296', '0xff', '-1', '+25',
        ' 0 ', '12_345', '1a', '', ' ', 'no dict', ' x ', 'i@x', ' العربية', 'n' * 70,
        '037777777777', '040000000000', ' "simple" ', 'pg_catalog.\t"simple"', '""."".x',
    ]


def queries():
    for name in names():
        for ty in ("regconfig", "regdictionary"):
            yield f"SELECT '{name}'::{ty} AS v"
            yield f"SELECT CAST('{name}' AS pg_catalog.{ty})"
        for fn in ("ts_lexize", "to_tsquery", "to_tsvector", "plainto_tsquery", "phraseto_tsquery",
                   "websearch_to_tsquery"):
            yield f"SELECT {fn}('{name}', 'word') AS v"
    for lang in LANGUAGES:
        yield f"""SELECT pg_catalog.ts_lexize('"pg_catalog"."{lang}_stem"', 'word')"""
        yield f"""SELECT pg_catalog.to_tsquery('"pg_catalog"."{lang}"', 'word')"""
    for outer in ('"simple"', '"no_cfg"', '"broken'):
        for inner in ('"english"', '"no_cfg"', 'other.pg_catalog.simple'):
            yield f"""SELECT ts_headline('{outer}', 'word', to_tsquery('{inner}', 'word')) AS v"""
    for name in ('"simple"', '"no_dict"', 'public."simple"', 'other.pg_catalog.simple'):
        yield f"SELECT ts_lexize('{name}'::regdictionary,'word'::text)"
        yield f"SELECT to_tsquery('{name}'::regconfig, 'word'::text)"
        yield f"SELECT '{name}'::regdictionary, '{name}'::regconfig"
        yield f"SELECT '{name}'::text::regconfig"


PRIOR = "92f36fa02b991f092fbcf2c6f5fb1bf575e1cab3d378ea68ff0c33aa9c900da9"
BEFORE = "865f186b46ee3a001d26de9c5b72f9d01d2c8d34a5014ac67953da61dda2a601"
PAIRS = "05997a3e6019f9cf644b69f5b88f823586a227a81abe0a05c82e34142664abb8"
NATIVE = "5879d53fc8fe004f320c2f2ef456114b96dacb5480f33372aed23e0cc33cb99d"


def observe(bins, pairs):
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        for table, field, suffix in (("pg_ts_dict", "dict", "_stem"), ("pg_ts_config", "cfg", "")):
            rows = db.execute(f"SELECT {field}name FROM {table} WHERE {field}namespace='pg_catalog'::regnamespace")
            require({n for n, in rows} == {"simple"} | {lang + suffix for lang in LANGUAGES}, table)
        results = [describe(db, sql) for pair in pairs for sql in pair]
    native = results[::2]
    require(native == results[1::2] and fingerprint(native) == NATIVE, "native search descriptor drift")
    return native


def check(report, native, sql):
    state, fields = native
    require(report["profile"] == "sqlean-pg16-stock-query-analysis-v0.1" and report["externalConditions"]
            and report["assurance"] == "declarative" and report["queryAnalysis"] == dict(
                rule="registry-input", sqlstate=None if state == "00000" else state,
                fields=[dict(name=n, typeOid=t) for n, t in fields]), (sql, report, native))
    if state == "00000":
        require(report["status"] == "valid" and report["catalogUnchanged"] and report["typePrecision"] == "exact"
                and report["evidence"] == "declarative-derivation"
                and [(c["name"], c["type"]) for c in report["outputColumns"]] ==
                [(n, LABELS[t]) for n, t in fields], (sql, report, native))
    else:
        require(report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + state
                and report["evidence"] == "none" and "outputColumns" not in report, (sql, report, native))


def run(args, path):
    binary = args.binary.resolve()
    start = digest(binary)
    texts = list(queries())
    require(len(texts) == len(set(texts)) == 671, "search input population drift")
    prior = [r["static"] for r in typed(binary, path, texts, RICH)]
    require(fingerprint(prior) == BEFORE and all(r["status"] == "unsupported" for r in prior),
            "an open schema cannot assume stock names")
    rows = typed(binary, path, texts, None)
    pairs = [(q, r["canonical"]) for q, r in zip(texts, rows, strict=True)]
    require(fingerprint(pairs) == PAIRS, "search input spelling drift")
    native = observe(args.local_bin.resolve(), pairs)
    profiles = {}
    for mode, schema in PROFILES.items():
        reports, samples = [], set()
        source = rows if schema is None else typed(binary, path, texts, schema)
        rendered = typed(binary, path, [b for _, b in pairs], schema)
        for (sql, form), a, b, old, obs in zip(pairs, source, rendered, prior, native, strict=True):
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == form and
                    a["static"] == b["static"], ("search round trip", sql))
            doc = a["static"]
            require(doc.get("priorDiagnostic") == old["diagnostic"], (sql, doc, old))
            check(doc, obs, sql)
            reports.append(doc)
            signature = (old["diagnostic"]["code"], obs[0], tuple(t for _, t in obs[1]))
            if signature in samples:
                continue
            samples.add(signature)
            checked = dict(doc, assurance="executable", status="rejected")
            if doc["status"] == "valid":
                checked.update(status="checked", typePrecision="family", evidence="checker-acceptance")
            for spelling in (sql, form):
                for tier, expected in (("contract", doc), ("checked", checked)):
                    actual = assurance(binary, spelling, tier, path if schema else None)
                    require(actual == expected, (mode, spelling, tier, actual, expected))
        profiles[mode] = dict(reportsSha256=fingerprint(reports), assuranceChecks=4 * len(samples))
    require(digest(binary) == start, "binary changed")
    return dict(binarySha256=start, postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)), pairs=len(pairs), pairsSha256=PAIRS,
                nativeSha256=NATIVE, nativeParseAttempts=2 * len(pairs), states=Counter(s for s, _ in native),
                priorDiagnostics=Counter(r["diagnostic"]["code"] for r in prior), priorReportsSha256=BEFORE,
                profiles=profiles, richerReports=len(prior), assuranceChecks=sum(p["assuranceChecks"]
                                                                            for p in profiles.values()))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "search registry query pairs,", report["assuranceChecks"], "direct checks")
