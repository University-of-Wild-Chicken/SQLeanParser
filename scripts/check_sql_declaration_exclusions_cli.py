#!/usr/bin/env python3
"""Check SQL declaration failures that no completion of an empty table list repairs."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_sql_polymorphic_projection_cli import check_body, SUPPORTED_BODIES
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_search_path_cli import reports
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import UNNEST2_COMMA, UNNEST2_CROSS, UNNEST2_SOURCE, assurance
from check_vendored_postgresql_cli import vendored_sources

PRIOR = BASE.parent / "2026-12-19-settings" / "explicit-sql-replay.json"
ARCHIVE = "1056577c15811165eb3e315b2ae0b46454e33cca3c807049cab4b199d8b5ac12"
INPUTS = "cd4c49e670955e7bcd5abcfb2d5f82a0d3cb7482751847cbe2eb12fd5bd76075"
NATIVE_PAIRS = "cb1f8a34f008350d0bced6bf70d650ec22e83e623924949bf8d9f62c0ac2c163"
OBSERVATIONS = "5d7f33233fcc393ae5a707052c71d081d363f190f34ad471ac43db9820123eba"

# Zero-based positions in the original 434-row replay.
TARGETS = {94: "conflicting-bodies", 149: "procedure-option"}
# Only these two quoted bodies in the pinned population now preserve the
# source FROM commas. Retain the source and former CROSS JOIN hashes too.
COMMA_BODIES = {
    46: (UNNEST2_SOURCE, UNNEST2_CROSS, UNNEST2_COMMA),
    334: ("b09d79cfb33ef73dcfcb1fd2095e600323ace81fa27a8e63a74a63dffd7ba322",
          "e671e558fbbd617ac387157fb557f0e0ba3b62be5a97622e46d7c29cfdee7f94",
          "86aa2438a50e25bc7ab13db94b203305f3f2326194dc574edfb56ff1a4a6599d"),
}
CODES = {"procedure-option": ("42P13", "invalid attribute in procedure definition"),
         "duplicate-option": ("42601", "conflicting or redundant options"),
         "conflicting-bodies": ("42P13", "duplicate function body specified")}


def corpus():
    report = json.loads(BASE.read_bytes())
    archive = PRIOR.read_bytes()
    require(digest(archive) == ARCHIVE, "prior explicit-schema replay changed")
    prior = json.loads(archive)
    require(prior["snapshot"] == {"tables": []} and len(prior["rows"]) == 434, PRIOR)
    paths = {name: path for name, path, _ in vendored_sources()}
    client = {r["serverSqlSha256"]: r["serverSql"] for r in report["clientExpansions"]}
    result = []
    for i, (row, ref) in enumerate(zip(report["definitions"], prior["rows"], strict=True)):
        if row.get("psqlInput"):
            sql = client[row["sqlSha256"]]
        else:
            text = paths[row["source"]].read_text()
            start, end = row["startChar"], row["endChar"]
            require(0 <= start < end <= len(text) and
                    row["line"] == 1 + text.count("\n", 0, start), (i, row["source"]))
            sql = text[start:end]
        require(ref[0] == i + 1 and digest(sql.encode()) == row["sqlSha256"] == ref[1], i)
        result.append((sql, row["canonicalSha256"], ref[5:]))
    return result


def batch(binary, path, forms):
    items = []
    for i in range(0, len(forms), 16):
        block = forms[i:i+16]
        proc = subprocess.run([binary, "--postgres-typed", "--schema", path],
                              input="\n".join(block), capture_output=True, text=True, timeout=120)
        require(proc.returncode == 0 and not proc.stderr, (i, proc.stderr))
        rows = json.loads(proc.stdout)["statements"]
        require(len(rows) == len(block), (i, len(rows)))
        items.extend(rows)
    return items


def disposition(doc):
    body = doc.get("bodyAssurance", doc)
    return [body["status"], body.get("diagnostic", {}).get("code"),
            body.get("staticContract", {}).get("kind")]


def check_population(args, path, source):
    from check_sql_signature_obligations_cli import BODY_LOOKUPS, NOMINAL, body_request as standalone, nominal_request
    path.write_text('{"tables":[]}')
    before = [item[2] for item in source]
    require(Counter(r[0] for r in before) == {"valid": 160, "invalid": 83, "unsupported": 191}, PRIOR)
    original = batch(args.binary, path, [s[0] for s in source])
    if not args.baseline:
        require(Counter(disposition(doc["static"])[0] for doc in original) ==
                {"valid": 291, "invalid": 143}, "SQL declaration population")
    printed = batch(args.binary, path, [x["canonical"] for x in original])
    changes = {}
    pairs = {}
    for i, (left, right) in enumerate(zip(original, printed, strict=True)):
        expected = source[i][1]
        if i in COMMA_BODIES and not args.baseline:
            raw, archived, expected = COMMA_BODIES[i]
            command, = left["ast"]["routine"]["definition"]["body"]["quoted"]["commands"]
            body = command["query"]["value"]["body"]
            join = body[body["constructor"]]["source"]
            require(digest(source[i][0].encode()) == raw and source[i][1] == archived
                    and join["condition"] == {"constructor": "comma"} and left["static"] == right["static"],
                    ("changed comma body", i))
            pairs[i] = (source[i][0], left["canonical"])
        require(left["ast"] == right["ast"] and left["canonical"] == right["canonical"] and
                digest(left["canonical"].encode()) == expected, ("round trip", i))
        for item in (left, right):
            doc = item["static"]
            current = disposition(doc)
            if i in BODY_LOOKUPS and not args.baseline:
                pending = standalone(i, doc)
                require(disposition(pending) == before[i] and doc == left["static"], (i, before[i], doc))
            elif i in NOMINAL and not args.baseline:
                pending = nominal_request(i, doc)
                require(disposition(pending) == before[i] and doc == left["static"], (i, before[i], doc))
            elif i in {134, 136} and not args.baseline:
                from check_procedure_transitions_cli import body_request
                pending = body_request(i, doc)
                require(disposition(pending) == before[i] and doc == left["static"], (i, before[i], doc))
            elif i == 418 and not args.baseline:
                from check_sql_signature_obligations_cli import table_request
                pending = table_request(doc)
                require(disposition(pending) == before[i] and doc == left["static"], (i, before[i], doc))
            elif i == 417 and not args.baseline:
                from check_catalog_maintenance_cli import body_request
                pending = body_request(doc)
                require(disposition(pending) == before[i] and doc == left["static"], (i, before[i], doc))
            elif i in SUPPORTED_BODIES and not args.baseline:
                pending = check_body(doc, "contract", SUPPORTED_BODIES[i])
                require(disposition(pending) == before[i] and current == ["valid", None, None] and
                        "declarationExclusion" not in doc and doc == left["static"], (i, before[i], doc))
            elif i == 1 and not args.baseline:
                require(before[i] == ["unsupported", "routine_utility_execution", "sql-installation"] and
                        current == ["valid", None, None] and doc["stage"] == "sql-body" and
                        doc["sqlInstallation"]["rule"] == "set-search-path" and
                        doc["settingPlan"][0]["key"] == "search_path" and
                        "declarationExclusion" not in doc, (i, before[i], doc))
            elif i in TARGETS and not args.baseline:
                require(current == ["invalid", "postgresql.42P13", None] and
                        doc["declarationExclusion"]["rule"] == TARGETS[i], (i, current))
                changes[i] = TARGETS[i]
            else:
                require(before[i] == current and "declarationExclusion" not in doc, (i, before[i], current))
        if i in TARGETS or i in (109, 123, 411):
            pairs[i] = (source[i][0], left["canonical"])
    require(changes == ({} if args.baseline else TARGETS), changes)
    return pairs


def variations():
    for proc, head in [(False, "CREATE FUNCTION probe() RETURNS int "),
                       (True, "CREATE PROCEDURE probe() ")]:
        for options in ("LANGUAGE SQL LANGUAGE SQL AS 'SELECT 1'",
                        "LANGUAGE SQL AS 'SELECT 1' AS 'SELECT 2'"):
            yield "duplicate-option", head + options
        for options in ("LANGUAGE SQL AS 'SELECT 1' RETURN 2", "AS 'SELECT 1' RETURN 2",
                        "LANGUAGE SQL AS 'SELECT 1' BEGIN ATOMIC SELECT 2; END",
                        "LANGUAGE SQL AS 'a', 'b' RETURN 1"):
            yield "conflicting-bodies", head + options
        yield "procedure-option" if proc else "duplicate-option", head + "LANGUAGE SQL WINDOW WINDOW AS 'SELECT 1'"
        yield "procedure-option" if proc else "conflicting-bodies", (
            head + "LANGUAGE SQL WINDOW AS 'SELECT 1' RETURN 2")


def forms(binary, path, sql):
    x = typed(binary, sql, path)
    y = typed(binary, x["canonical"], path)
    require(x["ast"] == y["ast"] and x["canonical"] == y["canonical"], sql)
    return sql, x["canonical"]


def native(db, sql, setup):
    import psycopg
    with db.transaction(force_rollback=True):
        for stmt in setup:
            db.execute(stmt)
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.message_primary
        return "00000", None


def compare(args, db, path, pair, rule):
    docs = reports(args, pair, path, {"tables": []})
    code, message = CODES[rule]
    if args.baseline:
        require(all(d["status"] == "unsupported" and d["diagnostic"]["code"] == "language_routine.catalog"
                    and "declarationExclusion" not in d for d in docs), (pair, docs))
    else:
        require([d["status"] for d in docs] == ["invalid", "rejected"] * 2, (pair, docs))
        fact = docs[0]["declarationExclusion"]
        require(fact["rule"] == rule and fact["phase"] == (
                "body-selection" if rule == "conflicting-bodies" else "declaration-options"), fact)
        require(all(d["stage"] == "sql-creation" and d["externalConditions"] and
                    d["diagnostic"]["code"] == "postgresql." + code and
                    d["declarationExclusion"] == fact and "staticContract" not in d for d in docs),
                (pair, docs))
    observed = []
    for j, sql in enumerate(pair):
        item = typed(args.binary, sql, path)
        require(item["static"] == docs[2*j], ("typed and assurance disagree", sql))
        d = item["ast"]["routineDeclaration"]["definition"]
        if not args.baseline:
            require(fact["routine"] == d["name"] and fact["procedure"] == (d["result"] == "procedure")
                    and fact["asClauses"] == sum("source" in x for x in d["clauses"]), fact)
            if rule == "conflicting-bodies":
                require(fact["inlineBody"] and fact["asClauses"] == 1, fact)
        for setting in ("on", "off"):
            receipt = native(db, sql, ["SET LOCAL check_function_bodies = " + setting])
            require(receipt == (code, message), (sql, receipt))
            observed.append(receipt)
    return observed


def controls(args, db, path, pairs):
    # Exercise each rendering independently, including the specialization
    # of unnest2 at an actual two-dimensional array.
    if not args.baseline:
        for i, call, expected in [(46, "unnest2(ARRAY[[1,2],[3,4]])", [(1,), (2,), (3,), (4,)]),
                                  (334, "rngfunc(2)", [(1, 1), (1, 2), (2, 1), (2, 2)])]:
            docs = reports(args, pairs[i], path, {"tables": []})
            require(docs[:2] == docs[2:] and [d["status"] for d in docs[:2]] == ["valid", "checked"],
                    ("changed assurance", i, docs))
            for sql in pairs[i]:
                with db.transaction(force_rollback=True):
                    db.execute(sql)
                    result = db.execute(f"SELECT * FROM {call}").fetchall()
                    require(sorted(result) == expected, (i, sql, result))
    # Neither a completed catalog nor a role with fewer privileges is
    # part of the empty descriptor list. Earlier checks may win natively.
    modes = [[], ["CREATE TABLE cp_test(k integer, v text)"],
             ["ALTER LANGUAGE sql RENAME TO orig_sql"],
             ["CREATE ROLE only_usage", "SET LOCAL ROLE only_usage"]]
    receipts = []
    for i in TARGETS:
        expected = ["42P13", "42P13", "42704" if i == 94 else "42P13", "42501"]
        for sql in pairs[i]:
            observed = [native(db, sql, setup)[0] for setup in modes]
            require(observed == expected, (sql, observed))
            receipts.append(observed)
            for tier in ("contract", "checked"):
                initial = assurance(args.binary, sql, tier)
                require(initial["status"] == ("invalid" if tier == "contract" else "rejected") and
                        initial["diagnostic"]["code"] == "postgresql.42P13" and
                        "declarationExclusion" not in initial, ("initial", sql, initial))
        for env in (dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[])),
                    dict(tables=[dict(name="t", columns=[dict(name="k", type="integer")])])):
            docs = reports(args, pairs[i], path, env)
            require(all(d["status"] == "unsupported" and "declarationExclusion" not in d for d in docs),
                    ("richer catalog", i, docs))
    # A window function can be installed. SET transaction_read_only
    # depends on validator settings. Two strings are a single AS clause.
    for i, expected in [(109, ["00000", "00000"]), (123, ["42P13", "42P13"]), (411, ["0A000", "00000"])]:
        docs = reports(args, pairs[i], path, {"tables": []})
        if not args.baseline:
            from check_sql_signature_obligations_cli import body_request
            docs = [body_request(i, doc) for doc in docs]
        require(all(d["status"] == "unsupported" and d["staticContract"]["kind"] == "sql-installation"
                    and "declarationExclusion" not in d for d in docs), (i, docs))
        for sql in pairs[i]:
            observed = [native(db, sql, [f"SET LOCAL check_function_bodies = {mode}"])[0]
                        for mode in ("on", "off")]
            require(observed == expected, (sql, observed))
            receipts.append(observed)
    # LANGUAGE sql alone does not establish SQL's OID in an open catalog.
    # Only inspect the mapping. Do not register or load object files.
    with db.transaction(force_rollback=True):
        db.execute("ALTER LANGUAGE sql RENAME TO orig_sql")
        db.execute("ALTER LANGUAGE c RENAME TO sql")
        oid, = db.execute("SELECT oid FROM pg_language WHERE lanname='sql'").fetchone()
        require(oid == 13, oid)
        receipts.append(oid)
    return receipts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    source = corpus()
    probes = list(variations())
    inputs = digest(encoded([source, probes]))
    require(inputs == INPUTS, inputs)
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as pool:
        args.pool = pool
        path = Path(tmp) / "schema.json"
        pairs = check_population(args, path, source)
        cases = [(rule, pairs[i]) for i, rule in TARGETS.items()]
        cases += [(rule, forms(args.binary, path, sql)) for rule, sql in probes]
        require(digest(encoded(cases)) == NATIVE_PAIRS, "unreviewed native inputs")
        with local_cluster(args.local_bin) as db:
            observations = [compare(args, db, path, pair, rule) for rule, pair in cases]
            held = controls(args, db, path, pairs)
    output = digest(encoded([cases, observations, held]))
    print("SQL declaration exclusions", len(source), "source targets", sorted(TARGETS),
          "additional pairs", len(probes), "native conflicts", sum(map(len, observations)), inputs, output)
    require(output == OBSERVATIONS, output)


if __name__ == "__main__":
    main()
