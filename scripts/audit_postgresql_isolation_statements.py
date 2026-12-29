#!/usr/bin/env python3
"""Audit all PostgreSQL 16.15 isolation spec SQL via --postgres-typed and raw_parser.

Count each source statement once, independent of how often steps appear
in permutations. Do not run the tests, execute SQL, or propagate session
state between statements. Compare default and explicit {"tables":[]} checks.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_postgresql_extension_statements as replay
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import MODES, fingerprint, sha
from check_postgresql_grammar_cli import COMMIT, ROOT, require
from check_postgresql_raw_actions_cli import BRIDGE, digest
from check_vendored_postgresql_cli import source_spans
from extract_statement_corpus import statement_spans

FIXTURES = ROOT / "fixtures/postgresql-isolation-16.15"
SCHEDULE = "99cce7d6688b40c7b318502e0f9ee42fc98491af148263df13adaa9438409562"
FILES = "8df45d375cd6758b70e817255ca48c85661ded08016498a45234303800df0347"

# src/test/isolation/specscanner.l: # comments and quoted names are only
# active outside SQL. Even in SQL strings the first right brace ends a block.
TOKEN = re.compile(
    r'(?P<skip>[ \t\r\f\n]+|\#[^\r\n]*)|(?P<quoted>"(?:[^"\n]|"")*")'
    r'|(?P<word>[A-Za-z_\x80-\U0010ffff][A-Za-z_0-9$\x80-\U0010ffff]*)'
    r'|(?P<sql>\{[ \t\r\f]*(?P<body>[^}]*?)[ \t\r\f]*\})|(?P<other>[0-9]+|[,()*])')
KEYWORDS = {"setup", "teardown", "session", "step", "permutation", "notices"}


def tokens(text):
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        require(m, ("unexpected isolation token", pos, text[pos:pos+60]))
        pos = m.end()
        if m.lastgroup == "sql":
            yield "sql", m["body"], m.start("body")
        elif m.lastgroup == "word":
            yield m[0] if m[0] in KEYWORDS else "name", m[0], m.start()
        elif m.lastgroup == "quoted":
            yield "name", m[0][1:-1].replace('""', '"'), m.start()
        elif m.lastgroup == "other":
            yield "other", m[0], m.start()


def blocks(text):
    """Read specparse.y's setup/teardown and session sections in file order."""
    stream = iter(tokens(text))
    current = next(stream, None)

    def take(kind):
        nonlocal current
        require(current and current[0] == kind, ("expected", kind, current))
        _, value, at = current
        current = next(stream, None)
        return value, at

    def read(kind, session=None):
        take(kind)
        step = take("name")[0] if kind == "step" else None
        sql, offset = take("sql")
        return dict(kind=kind, session=session, step=step), offset, sql

    while current and current[0] == "setup":
        yield read("setup")
    if current and current[0] == "teardown":
        yield read("teardown")
    while True:
        take("session")
        session, _ = take("name")
        if current and current[0] == "setup":
            yield read("setup", session)
        yield read("step", session)
        while current and current[0] == "step":
            yield read("step", session)
        if current and current[0] == "teardown":
            yield read("teardown", session)
        if not current or current[0] != "session":
            break
    # Permutations reference names only. Scan to EOF to rule out skipped SQL.
    if current:
        take("permutation")
        while current:
            require(current[0] in {"name", "permutation", "other", "notices"}, current)
            current = next(stream, None)


def extract(name, text):
    rows, empty = [], []
    for number, (meta, offset, block) in enumerate(blocks(text), 1):
        meta.update(source=name, block=number)
        # Some steps omit the final semicolon. Append one on a new line
        # for the terminator-based scanner only, never in the input SQL.
        spans = [(a, min(b, len(block))) for a, b in statement_spans(block + "\n;")]
        require(list(source_spans(block)) == [("sql", a, b) for a, b in spans],
                ("isolation SQL boundaries", meta))
        if not spans:
            empty.append(dict(meta, line=text.count("\n", 0, offset)+1,
                              startChar=offset, endChar=offset+len(block)))
        for index, (a, b) in enumerate(spans, 1):
            sql = text[offset+a:offset+b]
            rows.append(dict(meta, ordinal=len(rows)+1, statementInBlock=index,
                             line=text.count("\n", 0, offset+a)+1, startChar=offset+a,
                             endChar=offset+b, sqlSha256=sha(sql), sql=sql))
    return number, rows, empty


def inventory():
    schedule = FIXTURES / "isolation_schedule"
    require(digest(schedule) == SCHEDULE, "isolation schedule changed")
    scheduled = {line.removeprefix("test: ") + ".spec" for line in schedule.read_text().splitlines()}
    files, rows, empty = {}, [], []
    for path in sorted((FIXTURES / "specs").glob("*.spec")):
        text = path.read_bytes().decode()
        count, found, skipped = extract(path.name, text)
        files[path.name] = [sha(text), count, len(found)]
        rows.extend(found)
        empty.extend(skipped)
    extra = {"prepared-transactions.spec", "prepared-transactions-cic.spec"}
    require(len(scheduled) == 122 and files.keys() == scheduled | extra, "isolation schedule mismatch")
    require(len(files) == 124 and fingerprint(files) == FILES, ("isolation specs changed", fingerprint(files)))
    require(len(rows) == 2339 and len(empty) == 4 and len({r["sql"] for r in rows}) == 1401,
            "isolation population changed")
    return files, rows, empty


def summary(rows):
    return {k: Counter(r[k] for r in rows if k in r) for k in
            ("syntax", "canonicalSyntax", "nativeCanonical", "sameAst", "sameRawTree", "fixedPoint",
             "default", "explicit", "defaultBody", "explicitBody")}


def unsupported(rows, mode):
    pending = [r for r in rows if r[mode] == "unsupported"]
    groups = Counter((r["nodeOrState"], r["declarationLanguage"], r[mode+"Reason"]) for r in pending)
    return dict(occurrences=len(pending), distinct=len({r["sqlSha256"] for r in pending}),
                groups=[dict(node=node, language=lang, diagnostic=reason, inputs=count)
                        for (node, lang, reason), count in groups.most_common()])


def require_decisions(rows):
    """Check both renderings and both snapshots, including any body contracts."""
    for row in rows:
        key = (row["source"], row["line"], row["ordinal"])
        require(row["native"] == "accepted" and row["syntax"] == "typed"
                and row["canonicalSyntax"] == "typed" and row["nativeCanonical"] == "accepted"
                and row["nodeOrState"] == row["canonicalNodeOrState"]
                and row["sameAst"] and row["fixedPoint"], ("isolation syntax", key))
        for mode in MODES:
            require(row[mode] in ("valid", "invalid") and row[mode+"Body"] in ("", "valid", "invalid")
                    and all(row[mode+k] == row[mode+"Rendered"+k] for k in ("", "Reason", "Body")),
                    ("isolation decision", key, mode, row[mode], row[mode+"Reason"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path, required=True)
    parser.add_argument("--index", type=Path, help="Also write a TSV statement occurrence index")
    parser.add_argument("--summary-only", action="store_true", help="Omit the full rows from JSON")
    parser.add_argument("--require-decisions", action="store_true",
                        help="Require typed parsing and stable static decisions in both contexts")
    args = parser.parse_args()
    args.local_bin = args.local_bin.resolve()
    files, rows, empty = inventory()
    inputs = [args.binary, args.local_bin / "postgres", Path(__file__), BRIDGE, Path(replay.__file__)]
    hashes = list(map(digest, inputs))
    with TemporaryDirectory() as tmp:
        version, tags = replay.evaluate(args, Path(tmp), rows)
    require(hashes == list(map(digest, inputs)), "input changed")
    require(inventory()[0] == files, "isolation inputs changed")
    accepted = [r for r in rows if r["native"] == "accepted"]
    distinct = {r["sqlSha256"]: r for r in accepted}
    rendered = [r for r in accepted if "canonicalSha256" in r]
    differences = {mode: {key or "status": sum(r[mode+key] != r[mode+"Rendered"+key] for r in rendered)
                          for key in ("", "Reason", "Body", "StaticSha256")}
                   for mode in MODES}
    report = dict(postgresCommit=COMMIT, version=version, nodeTagsSha256=tags, binarySha256=hashes[0],
                  postgresSha256=hashes[1], driverSha256=hashes[2], bridgeSha256=hashes[3],
                  replaySha256=hashes[4], files=files, inventorySha256=FILES, scheduleSha256=SCHEDULE,
                  blocksTotal=sum(x[1] for x in files.values()), emptyBlocks=empty,
                  rowsSha256=fingerprint(rows), rowsTotal=len(rows), distinct=len({r["sqlSha256"] for r in rows}),
                  accepted=len(accepted), acceptedDistinct=len(distinct),
                  nativeTagDifferences=sum(r["nodeOrState"] != r["canonicalNodeOrState"] for r in rendered),
                  summary=summary(accepted), summaryDistinct=summary(distinct.values()), differences=differences,
                  unsupported={m: unsupported(accepted, m) for m in MODES})
    if not args.summary_only:
        report["rows"] = rows
    if args.index:
        columns = ["source", "ordinal", "line", "startChar", "endChar", "block", "statementInBlock",
                   "kind", "session", "step", "sqlSha256", "canonicalSha256", "native", "nodeOrState",
                   "syntax", "sameAst", "sameRawTree", "declarationLanguage", "default", "defaultReason",
                   "defaultBody", "explicit", "explicitReason", "explicitBody"]
        with args.index.open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=columns, delimiter="\t", lineterminator="\n",
                                    extrasaction="ignore")
            writer.writeheader()
            writer.writerows(rows)
        report["indexSha256"] = digest(args.index)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PG16.15 parsed", len(accepted), "of", len(rows), "isolation statements.")
    print(json.dumps(report["summary"]))
    if args.require_decisions:
        require_decisions(rows)


if __name__ == "__main__":
    main()
