#!/usr/bin/env python3
"""Compare both executables on the distinct fixed-arity scalar programs."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_fixed_scalar_calls as screen
import check_fixed_text_variadic_cli as text
import check_fixed_numeric_variadic_cli as numeric
import check_catalog_variadic_cli as catalog
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR = "9d5e3461028d3794171e59ad1da6e62289a3cf0b456451b40e7bd1859a9c5335"
SOURCES = "c3a044fe007166450997d8a0f129fc48df4c4847d20744fe421cff588706ac4b"
SYNTAX = "57056df1c029ec22bf9944d89ce77f45d1694c19f5ad11c45875284a13ee7ba8"
PENDING = (11693, "b49c1862dddabe24cac6fe50f07e909d81fc0bd76b3254e0478a4f9e014b24ff")
OUTCOMES = "60075751c43bc5a10c15ac11668c6ec411adab3094f9a9eadedb9422ca36e526"
BEFORE = {
    "fresh": {
        "source": "25e49b2018db1788a92fd04cd60b88827d3d04c4ea89002caa973c7414dbd8ca",
        "canonical": "a2999cc9438f33dd63f7db2bbf0fb62e0ee8e5290dcb7540c14ff15e930bf6c7",
    },
    "explicit": {
        "source": "f846bad170d170ae2b01ebdb41cc64afa84ef8cd7a6b4243d6fd6bd3ab828b34",
        "canonical": "46a0a74da09872ee5a65f188ee18fe5f1a79950d221cb5afd4e960ca67ec65ba",
    },
}


def population():
    kinds, sizes, overlap = {}, {}, {}
    for key, module in (("screen", screen), ("text", text), ("numeric", numeric), ("catalog", catalog)):
        rows = list(module.cases())
        current = {sql: kind for *_, kind, sql in rows}
        require(len(rows) == len(current), ("duplicate case", key))
        shared = current.keys() & kinds.keys()
        require(all(current[t] == kinds[t] for t in shared), ("context mismatch", key))
        sizes[key], overlap[key] = len(current), len(shared)
        kinds.update(current)
    require(sizes == dict(screen=384, text=2480, numeric=1920, catalog=9471) and
            overlap == dict(screen=0, text=288, numeric=0, catalog=0), (sizes, overlap))
    require(len(kinds) == 13967 and fingerprint(sorted(kinds)) == SOURCES, "changed source union")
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
    before = old.get("diagnostic", {}).get("code")
    if old == new:
        return "unchanged", "", status, code or "00000"
    if (old["status"], before) == (status, code):
        require(kind == "select" and old.get("externalConditions") and
                all(old.get(k) == new.get(k) for k in ("outputColumns", "outputCollations", "typePrecision")),
                ("unexpected evidence change", sql, old, new))
        category = "evidence"
    elif old["status"] == "valid":
        require(("trunc(NULL)" in sql or "trunc('1')" in sql) and
                code == "postgresql.42725", ("new rejection", sql))
        category = "ambiguousTrunc"
    elif status == "valid":
        require("trunc(NULL::macaddr" in sql and before == "function_signature",
                ("new acceptance", sql))
        category = "networkTrunc"
    elif before == "postgresql.22P02":
        require("trunc('bad')" in sql and code == "postgresql.42725", ("error precedence", sql))
        category = "ambiguityBeforeConversion"
    else:
        require(before == "function_signature" and code in {"postgresql.42883", "postgresql.42725"},
                ("unexpected rejection", sql, old, new))
        category = "diagnostic/" + code
    return category, "", status, code or "00000"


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
            require((len(pending), fingerprint(pending)) == PENDING, "prior deferrals changed")
            require(fingerprint(outcomes) == OUTCOMES, ("changed decision or diagnostic", mode, spelling))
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
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (screen, text, numeric, catalog)})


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
