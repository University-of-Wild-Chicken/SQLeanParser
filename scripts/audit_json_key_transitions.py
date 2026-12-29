#!/usr/bin/env python3
"""Compare both executables on the distinct array and JSON programs."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_json_utilities as utilities
import check_array_promotion_cli as promotion
import check_fixed_variadic_cli as fixed
import check_json_delete_bodies_cli as deletion
import check_json_extract_bodies_cli as extraction
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR = "32ae5e0166adc32e94c724b2de42935919a929ea04b1394485ff7d846a28b1b0"
SOURCES = "ecb39bf1750079d6e0c0beed803d516790a5cbfd7f7008eaad0f1ba3cda706f7"
SYNTAX = "7ae5fd627592813cd956d8d6c81dfe8c05b14e1595e9fdc269d0ce12a33f77c4"
PENDING = {
    "fresh": (3436, "7526eb24472b4aa6bfcbae62422080d7750e6e36986038fa70db2b5b94655a79"),
    "explicit": (3434, "7ca7385eda208496c17a82039e93c48b20dc33edfee2eee2ef7f808fb8157a46"),
}
BEFORE = {
    "fresh": {
        "source": "009f9792e06d40aa6dd34799642672d004071f0211f3c61ab732cd9a13cff018",
        "canonical": "c8ffef8fe2e241b4131552535b7c1a615dd71d39b51ea00a7ac6c6128b79aaaa",
    },
    "explicit": {
        "source": "ecf7b0ff7353ed1bc4d3e39b6cae8cad799a4792c0a905818ed414e45043791d",
        "canonical": "43d42b2ac6bb27af164516592dcea872b32d919b197ca5c6ca494c13f4674c8a",
    },
}

# PostgreSQL keeps the first element type in these mutually coercible pairs.
# Only the output type may change in the two old, non-variadic projections.
TYPE_CHANGES = {
    "SELECT array_prepend('b'::text,ARRAY['a'::varchar]) AS v": ("varchar[]", "text[]"),
    "SELECT array_prepend('b'::varchar,ARRAY['a'::text]) AS v": ("text[]", "varchar[]"),
}


def population():
    kinds, sizes, overlap = {}, {}, {}
    for key, module in (("utilities", utilities), ("delete", deletion), ("extract", extraction),
                        ("fixed", fixed), ("promotion", promotion)):
        rows = list(module.cases())
        current = {sql: kind for *_, kind, sql in rows}
        require(len(rows) == len(current), ("duplicate case", key))
        shared = current.keys() & kinds.keys()
        require(all(current[t] == kinds[t] for t in shared), ("context mismatch", key))
        sizes[key], overlap[key] = len(current), len(shared)
        kinds.update(current)
    require(sizes == dict(utilities=552, delete=808, extract=1728, fixed=2080, promotion=512) and
            overlap == dict(utilities=0, delete=40, extract=96, fixed=0, promotion=0), (sizes, overlap))
    require(len(kinds) == 5544 and fingerprint(sorted(kinds)) == SOURCES, "changed source union")
    return kinds, sizes, overlap


def judgment(kind, sql, old, new):
    if kind.startswith("plpgsql"):
        require(old["status"] == new["status"] == "valid" and
                {k: v for k, v in old.items() if k != "bodyAssurance"} ==
                {k: v for k, v in new.items() if k != "bodyAssurance"}, ("changed registration", sql))
        old, new = old["bodyAssurance"], new["bodyAssurance"]
    if kind == "do":
        require(old["inlineCompilation"] == new["inlineCompilation"], ("changed inline check", sql))
    status = new["status"]
    code = new.get("diagnostic", {}).get("code")
    require((status == "valid" and code is None) or
            (status == "invalid" and code and code.startswith("postgresql.")), (sql, new))
    if old["status"] == "unsupported":
        stage = "body" if kind.startswith("plpgsql") else "statement"
        reason = old["diagnostic"]["code"]
        require(reason in ("function_signature", "pg_scalar_operands"), (sql, reason))
        return stage, reason, status, code or "00000"
    if sql in TYPE_CHANGES:
        previous, current = TYPE_CHANGES[sql]
        require(kind == "select" and old["status"] == "valid" and
                old["outputColumns"] == [dict(name="v", nullable=False, type=previous)] and
                new == dict(old, outputColumns=[dict(name="v", nullable=False, type=current)]),
                ("unexpected array descriptor correction", sql, old, new))
        return "typeCorrection", "", status, "00000"
    if old != new and sql in ("SELECT array_append(ARRAY[1],NULL) AS v",
                              "SELECT array_append(ARRAY['a'],'b') AS v"):
        require(old["status"] == status == "valid" and old.get("externalConditions") and
                old["outputColumns"][0]["nullable"] and
                new["outputColumns"] == [dict(old["outputColumns"][0], nullable=False)],
                ("changed compact projection", sql, old, new))
        return "nullability", "", status, "00000"
    require(old["status"] == status and old.get("diagnostic", {}).get("code") == code and
            old.get("outputColumns") == new.get("outputColumns"), ("changed decision", sql, old, new))
    if old != new:
        require(kind == "select" and old.get("externalConditions"), ("changed prior report", sql, old, new))
    return "evidence" if old != new else "unchanged", "", status, code or "00000"


def run(binary, prior, path):
    start = digest(binary)
    require(digest(prior) == PRIOR, "wrong prior executable")
    kinds, sizes, overlap = population()
    texts = sorted(kinds)
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        profiles[mode] = {}
        forms = texts
        first = None
        for spelling in ("source", "canonical"):
            before, after = [typed(exe, path, forms, schema) for exe in (prior, binary)]
            for rows in (before, after):
                require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, (mode, spelling))
            old = [r["static"] for r in before]
            new = [r["static"] for r in after]
            require(fingerprint(old) == BEFORE[mode][spelling], ("prior reports changed", mode, spelling))
            outcomes = [judgment(kinds[q], q, a, b) for q, a, b in zip(texts, old, new, strict=True)]
            pending = [q for q, (_, reason, _, _) in zip(texts, outcomes, strict=True) if reason]
            require((len(pending), fingerprint(pending)) == PENDING[mode], "prior deferrals changed")
            require(sum(s == "typeCorrection" for s, *_ in outcomes) == 2, "missing array corrections")
            require(first is None or outcomes == first, ("spelling changed outcomes", mode))
            first = outcomes
            profiles[mode][spelling] = dict(
                transitions=Counter("/".join((s, r, v)) if r else s for s, r, v, _ in outcomes),
                newDecisions=Counter(code for _, r, _, code in outcomes if r),
                priorReportsSha256=fingerprint(old), reportsSha256=fingerprint(new), outcomesSha256=fingerprint(outcomes))
            forms = [r["canonical"] for r in before]
    require(digest(prior) == PRIOR and digest(binary) == start, "executable changed during replay")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                programs=sizes, sharedWithEarlierSuites=overlap, uniqueSources=len(texts), sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, priorPendingSha256=PENDING, profiles=profiles,
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (utilities, deletion, extraction, fixed, promotion)})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.prior_binary, Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    for profile, data in result["profiles"].items():
        print(profile, result["uniqueSources"], data["source"]["transitions"])
