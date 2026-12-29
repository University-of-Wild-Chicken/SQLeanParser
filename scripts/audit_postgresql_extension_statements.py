#!/usr/bin/env python3
"""Locate syntax and static gaps in the SQL shipped with PostgreSQL 16.15 extensions.

Pass SQL as data to the raw parser. Do not install extensions or execute
their scripts. Both CLI contexts see independent commands, so an object
created in a preceding command is absent unless already in the snapshot.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, require, strict_json
from check_postgresql_raw_actions_cli import BRIDGE, compile_oracle, digest
from check_vendored_postgresql_cli import EXIT_CODES, TAG, compare_trees, observations, source_spans
from extract_statement_corpus import statement_spans

FILES = "92b402765069dbb8833a6aa158d450052d6fedfe1b60eb8e96423df06e797182"
CUBE = "@extschema:cube@"


def inventory(bins):
    root = bins.parents[3] / "share/postgresql/16/extension"
    rows, files = [], {}
    for path in sorted(root.glob("*.sql")):
        control = path.with_name(path.name.split("--", 1)[0] + ".control")
        module = re.findall(r"(?m)^module_pathname\s*=\s*'([^']+)'", control.read_text())
        require(len(module) <= 1, control.name)
        text = path.read_text()
        raw = re.sub(r"(?m)^\\echo[^\n]*", lambda m: " " * len(m.group()), text)
        # The colon in a schema placeholder is not a psql variable.
        masked = raw.replace(CUBE, "public".ljust(len(CUBE)))
        spans = statement_spans(raw)
        require(list(source_spans(masked)) == [("sql", a, b) for a, b in spans], path.name)
        files[path.name] = [digest(path), len(spans), control.name, digest(control)]
        for index, (a, b) in enumerate(spans, 1):
            raw_sql = raw[a:b]
            sql = raw_sql.replace("@extowner@", "sqlean_test").replace(CUBE, "public")
            if module:
                sql = sql.replace("MODULE_PATHNAME", module[0])
            require("MODULE_PATHNAME" not in sql and not re.search(r"@ext\w+[:\w]*@", sql), path.name)
            rows.append(dict(source=path.name, ordinal=index, line=text.count("\n", 0, a) + 1,
                             startChar=a, endChar=b, rawSha256=sha(raw_sql), sqlSha256=sha(sql), sql=sql))
    require(len(files) == 161 and len(rows) == 3121 and fingerprint(files) == FILES,
            ("unexpected PostgreSQL extension distribution", len(files), len(rows), fingerprint(files)))
    require(len({r["sql"] for r in rows}) == 3053, "extension distinct SQL population changed")
    return files, rows


def batch(binary, args, inputs):
    """Split a failing batch until the individual parser outcome is known."""
    sql = ";\n".join(q.removesuffix(";") for q in inputs)
    result = subprocess.run([binary, "--postgres-typed", *args], input=sql, capture_output=True,
                            text=True, timeout=120)
    require(not result.stderr, result.stderr[:200])
    doc = strict_json(result.stdout)
    require(result.returncode == EXIT_CODES[doc["status"]], (result.returncode, doc["status"]))
    if doc["status"] != "typed":
        if len(inputs) == 1:
            return [dict(syntax=doc["status"], diagnostic=doc.get("diagnostic"))]
        n = len(inputs) // 2
        return batch(binary, args, inputs[:n]) + batch(binary, args, inputs[n:])
    require(doc["staticValidity"] == "per-statement" and doc["contextMode"] == "shared-snapshot",
            doc.keys())
    rows = []
    for src, item in zip(inputs, doc["statements"], strict=True):
        require(sql.encode()[item["startByte"]:item["endByte"]].decode() == item["source"]
                and item["source"] == src.removesuffix(";").rstrip(), (src, item["source"]))
        check = item["static"]
        require(check["status"] in {"valid", "invalid", "unsupported", "inconclusive"}, check)
        declaration = item["ast"].get("routineDeclaration", {}).get("definition", {})
        language = [x["language"]["name"] for x in declaration.get("clauses", []) if "language" in x]
        rows.append(dict(syntax="typed", language=",".join(language), astSha256=fingerprint(item["ast"]), canonical=item["canonical"],
                         status=check["status"], reason=check.get("diagnostic", {}).get("code", ""),
                         body=check.get("bodyAssurance", {}).get("status", ""),
                         staticSha256=fingerprint(check)))
    return rows


def analyze(binary, schema, texts):
    args = ["--schema", schema] if schema else []
    result = {}
    for i in range(0, len(texts), 48):
        part = texts[i:i+48]
        result.update(zip(part, batch(binary, args, part), strict=True))
    return result


def evaluate(args, tmp, rows):
    binary, bins = args.binary, args.local_bin
    schema = tmp / "empty.json"
    schema.write_text('{"tables":[]}')
    texts = list(dict.fromkeys(r["sql"] for r in rows))
    first = analyze(binary, None, texts)
    rendered = {q: item["canonical"] for q, item in first.items() if item["syntax"] == "typed"}
    again = list(dict.fromkeys(rendered.values()))
    second = analyze(binary, None, again)
    supplied = analyze(binary, schema, list(dict.fromkeys(texts + again)))
    headers = bins.parents[3] / "include/postgresql/16/server"
    if not (headers / "postgres.h").is_file():
        headers = Path(subprocess.check_output([bins / "pg_config", "--includedir-server"], text=True).strip())
    tag_path = headers / "nodes/nodetags.h"
    tags = {int(n): tag for tag, n in TAG.findall(tag_path.read_text())}
    library = compile_oracle(bins, tmp)
    with connection(args) as pg:
        version, native = observations(pg, library, list(dict.fromkeys(texts + again)), tags)
        require(version.startswith("160015|"), version)
        comparable = [(q, c) for q, c in rendered.items() if native[q][0] == native[c][0] == "accepted"]
        equal = compare_trees(pg, library, comparable)
    judgments = {}
    for sql in texts:
        a, b = first[sql], supplied[sql]
        fields = ("syntax", "astSha256", "canonical")
        require(all(a.get(k) == b.get(k) for k in fields), ("context affected syntax", sql))
        result = dict(native=native[sql][0], nodeOrState=native[sql][1], syntax=a["syntax"],
                      declarationLanguage=a.get("language", ""))
        if sql in rendered:
            c = rendered[sql]
            result.update(astSha256=a["astSha256"], canonicalSha256=sha(c),
                          canonicalSyntax=second[c]["syntax"], nativeCanonical=native[c][0],
                          canonicalNodeOrState=native[c][1], sameRawTree=equal.get(sql),
                          sameAst=a["astSha256"] == second[c].get("astSha256"), fixedPoint=c == second[c].get("canonical"))
            require(all(second[c].get(k) == supplied[c].get(k) for k in fields), sql)
        for label, old, new in [("default", a, second.get(rendered.get(sql), {})),
                                ("explicit", b, supplied.get(rendered.get(sql), {}))]:
            for field in ("status", "reason", "body", "staticSha256"):
                suffix = "" if field == "status" else field[0].upper() + field[1:]
                result[label + suffix] = old.get(field, "")
                result[label + "Rendered" + suffix] = new.get(field, "")
        judgments[sql] = result
    for row in rows:
        row.update(judgments[row.pop("sql")])
    return version, digest(tag_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path, required=True)
    parser.add_argument("--index", type=Path, help="Also write a compact TSV occurrence index")
    parser.add_argument("--summary-only", action="store_true", help="Omit the full rows from JSON")
    args = parser.parse_args()
    args.local_bin = args.local_bin.resolve()
    files, rows = inventory(args.local_bin)
    inputs = [args.binary, args.local_bin / "postgres", Path(__file__), BRIDGE]
    hashes = list(map(digest, inputs))
    with TemporaryDirectory() as tmp:
        version, tags = evaluate(args, Path(tmp), rows)
    require(hashes == list(map(digest, inputs)), "input changed")
    require(inventory(args.local_bin)[0] == files, "extension inputs changed")
    accepted = [r for r in rows if r["native"] == "accepted"]
    summary = {k: Counter(r.get(k, "") for r in accepted) for k in
               ["syntax", "canonicalSyntax", "nativeCanonical", "sameAst", "sameRawTree", "fixedPoint",
                "default", "explicit", "defaultBody", "explicitBody"]}
    gaps = {}
    for mode in ("default", "explicit"):
        pending = [r for r in accepted if r[mode] == "unsupported"]
        groups = Counter((r["nodeOrState"], r["declarationLanguage"], r[mode + "Reason"]) for r in pending)
        gaps[mode] = dict(occurrences=len(pending), distinct=len({r["sqlSha256"] for r in pending}),
                          groups=[dict(node=key[0], language=key[1], diagnostic=key[2], inputs=count)
                                  for key, count in groups.most_common()])
    differences = {mode: {key or "status": sum(r[mode + key] != r[mode + "Rendered" + key] for r in accepted)
                          for key in ("", "Reason", "Body", "StaticSha256")}
                   for mode in ("default", "explicit")}
    print("PG16.15 parsed", len(accepted), "of", len(rows), "extension inputs.")
    print(json.dumps(summary))
    report = dict(postgresCommit=COMMIT, version=version, nodeTagsSha256=tags, binarySha256=hashes[0],
                  postgresSha256=hashes[1], driverSha256=hashes[2], bridgeSha256=hashes[3],
                  files=files, inventorySha256=FILES, rowsSha256=fingerprint(rows), rowsTotal=len(rows),
                  distinct=len({r["sqlSha256"] for r in rows}), accepted=len(accepted),
                  substituted=sum(r["rawSha256"] != r["sqlSha256"] for r in rows),
                  nativeTagDifferences=sum(r["nodeOrState"] != r.get("canonicalNodeOrState") for r in accepted),
                  summary=summary, differences=differences, unsupported=gaps)
    if not args.summary_only:
        report["rows"] = rows
    if args.index:
        columns = ["source", "ordinal", "line", "startChar", "endChar", "sqlSha256", "canonicalSha256",
                   "native", "nodeOrState", "syntax", "sameAst", "sameRawTree", "declarationLanguage",
                   "default", "defaultReason", "explicit", "explicitReason"]
        with args.index.open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=columns, delimiter="\t", lineterminator="\n",
                                    extrasaction="ignore")
            writer.writeheader()
            writer.writerows(rows)
        report["indexSha256"] = digest(args.index)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
