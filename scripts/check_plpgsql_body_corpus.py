#!/usr/bin/env python3
"""Replay the fixed PL/pgSQL routine and DO statements in upstream plpgsql.sql."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_assurance_cli import EXE, ROOT
from extract_extended_type_corpus import sql_code
from extract_statement_corpus import statement_spans

SOURCE = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/plpgsql.sql"
SOURCE_SHA256 = "6a581a1cd323dc61ed52799313e3723b9ed6a5eeed458436f5b4a97568d5f4f5"
# Every accepted statement from pre-RAISE executable a787f825bc59.
PREVIOUS = {
    46, 48, 54, 60, 76, 82, 92, 283, 289, 291, 293, 295, 298, 301, 305, 308, 312,
    316, 317, 320, 323, 327, 328, 331, 337, 338, 341, 345, 348, 352, 355, 359, 385,
    388, 396, 402, 404, 406, 407, 408, 409, 410, 412, 414, 416, 417, 418, 424, 425,
    426, 428, 434, 438, 440, 442, 444, 450, 453, 461, 463, 466, 468, 470, 472, 474,
    476, 480, 484, 486, 488, 490, 492, 504, 508, 511, 513, 515, 518, 522, 531, 533,
    537, 538, 539, 543, 545, 566, 582, 583, 584, 589, 600, 602, 604, 606, 608, 611,
    613, 616, 619, 621, 624, 626, 652, 654, 658, 660, 689, 693, 697, 698, 706, 709,
    713, 725, 741, 742, 744, 749, 754, 759, 760, 761, 763, 764, 765, 766, 768, 775,
    777, 783, 786, 789, 792, 797, 803, 831, 832, 833, 834, 840, 841, 842, 848, 851,
    852, 853, 854, 856, 858, 859, 862, 863, 866, 867, 910, 921, 935,
}
RAISE = {420, 630, 632, 634, 636, 638, 640, 642, 644, 646, 648, 650, 655, 664, 667}
MUTATIONS = {22, 24, 28, 30, 34, 38, 40, 64, 66, 68, 70, 72, 74, 80, 286, 364, 365, 374, 457, 459, 896}
ALIASES_AND_DIRECTIVES = {32, 81, 88, 89, 494, 497, 770, 772}
UNBOUND_REFCURSORS = {387, 398, 400, 547, 549, 551, 569}
SERIES_SOURCES = {525,527,553,555,561,569,572}
FUNCTION_ATTRIBUTES = {370, 680, 684, 686, 822, 823, 860, 864}
ARRAY_STORES = {703, 809, 815}
PL_QUERY_VALUES = {26, 91}
TYPE_REFERENCES = {44}
GROUPED_CTE_BODY = {882}
POSITIONED_WRITES = {575, 578}
ROUTINE_TYPE_REFERENCES = {931, 933}
TABLE_CREATING_RETURN = {691}
ROUTINE_COMMENTS = {779}
COMPOSITE_FOREACH = {800}
VARIADIC_BODIES = {670, 675}
RELATIONAL_PERFORM = {880, 884}
LABELED_BLOCKS = {90, 558}
TEXT_LITERALS = {36, 482, 656, 751, 756, 762, 869, 874}


def statements(text):
    for index, (start, end) in enumerate(statement_spans(text), 1):
        sql = text[start:end]
        code = sql_code(sql)
        routine = re.match(r"(?is)^\s*CREATE\s+(?:OR\s+REPLACE\s+)?(?:FUNCTION|PROCEDURE)\b", code)
        if re.match(r"(?is)^\s*DO\b", code) or (
                routine and re.search(r"""(?i)\blanguage\s+['"]?plpgsql\b""", sql)):
            yield index, 1 + text.count("\n", 0, start), sql


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary_hash = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    source = SOURCE.read_bytes()
    assert hashlib.sha256(source).hexdigest() == SOURCE_SHA256
    def check(item):
        index, line, sql = item
        result = subprocess.run([str(args.binary), "--postgres"], input=sql, capture_output=True, text=True, timeout=20)
        row = {"index": index, "line": line, "sqlSha256": hashlib.sha256(sql.encode()).hexdigest(),
               "parsed": result.returncode == 0}
        if result.returncode:
            row["parseError"] = result.stderr.strip()
        if row["parsed"]:
            out = subprocess.run([str(args.binary), "--assurance", "contract"], input=sql, capture_output=True, text=True, timeout=20)
            doc = json.loads(out.stdout)
            row["contract"] = doc["status"]
            assert doc["status"] in {"invalid","unsupported","valid","inconclusive"}, (index,doc)
            if doc.get("diagnostic"):
                row["diagnostic"] = doc["diagnostic"]["code"]
            if index in SERIES_SOURCES or index in FUNCTION_ATTRIBUTES - {370} or index == 703 or index in VARIADIC_BODIES:
                assert doc["status"] == "valid", row
            if index in (648, 650):
                assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "plpgsql_raise_conflict", row
            elif index in RAISE:
                assert doc["status"] == "valid", row
        return row
    with ThreadPoolExecutor(max_workers=6) as pool:
        rows = list(pool.map(check, statements(source.decode())))
    parsed = {r["index"] for r in rows if r["parsed"]}
    assert len(rows) == 254 and len(PREVIOUS) == 158
    retained = PREVIOUS | RAISE | MUTATIONS | TEXT_LITERALS | ALIASES_AND_DIRECTIVES | UNBOUND_REFCURSORS | LABELED_BLOCKS | SERIES_SOURCES | {564} | FUNCTION_ATTRIBUTES | ARRAY_STORES | RELATIONAL_PERFORM | VARIADIC_BODIES | PL_QUERY_VALUES | TYPE_REFERENCES | GROUPED_CTE_BODY | POSITIONED_WRITES | ROUTINE_TYPE_REFERENCES | TABLE_CREATING_RETURN | ROUTINE_COMMENTS | COMPOSITE_FOREACH
    retained |= {422, 423}  # Outer routines with grammar-certified embedded SQL errors.
    assert retained <= parsed, sorted(retained - parsed)
    assert len(parsed) == len(rows)
    assert hashlib.sha256(args.binary.read_bytes()).hexdigest() == binary_hash
    outcomes = dict(sorted(Counter(r.get("contract","syntax_rejected") for r in rows).items()))
    assert sum(outcomes.values()) == 254
    if args.report_json:
        args.report_json.write_text(json.dumps({"sourceSha256": SOURCE_SHA256, "binarySha256": binary_hash,
                                                "parsed": len(parsed), "emptyCatalogOutcomes": outcomes, "statements": rows}, indent=2) + "\n")
    print(f"Empty application catalog and default caller context: {outcomes}")
    print(f"Parsed {len(parsed)}/254 pinned PL/pgSQL definitions and DO statements. "
          f"Retained all {len(retained)} registered syntax witnesses, including the 158 baseline matches.")


if __name__ == "__main__":
    main()
