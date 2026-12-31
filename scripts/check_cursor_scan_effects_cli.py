#!/usr/bin/env python3
"""Compare conditional named cursor effects with concrete PostgreSQL 16.15 transitions."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require


# Positions in the cursor cohort sorted by SQL. The two spellings and typed
# trees are independently pinned below before any upstream SQL is executed.
IDS = [*range(1, 31), *range(112, 227), *range(244, 283)]
PROFILE = "sqlean-pg16-named-cursor-v0.1"
EMPTY = {"tables": []}
OTHER = 'DECLARE "sibling" SCROLL CURSOR FOR SELECT 42 AS k'
ROWS = "SELECT i FROM (VALUES (1),(2),(3)) r(i)"


def changed():
    from check_cursor_dependencies_cli import corpus
    texts = corpus()[0]
    return {texts[i]: ("valid", None) for i in IDS}


def prior_report(doc):
    # The exact earlier obligation must be preserved even when an effect is
    # available. No descriptor or successor can be guessed from a name.
    plan, effect = doc["staticContract"], doc["cursorEffect"]
    command = plan["command"]
    require(doc["status"] == "valid" and doc["profile"] == PROFILE and
            doc["evidence"] == "declarative-derivation" and doc["catalogUnchanged"] and
            len(doc["externalConditions"]) == 2 and "outputCursorState" not in doc and
            "diagnostic" not in doc and plan["requiresLiveSession"] and
            effect["name"] == plan["requiresPortal"] and effect["command"] == command, doc)
    if command == "fetch":
        require(plan["returnsPortalColumns"] and
                not {"outputColumns", "outputCollations", "typePrecision"} & doc.keys(), doc)
    else:
        require(command in ("move", "close") and doc["outputColumns"] == doc["outputCollations"] == []
                and doc["typePrecision"] == "exact", doc)
    return dict(assurance="declarative",
                diagnostic=dict(code="cursor_environment",
                                message="Supply cursorState with transaction phase and cursor registry"),
                evidence="none", profile="sqlean-pg16-cursor-v0.1", staticContract=plan, status="unsupported")


def target(ast):
    command = ast["cursor"]["command"]
    if "close" in command:
        name = command["close"]["name"]
        operation = "close"
        args = {}
    else:
        fetch = command["fetch"]
        operation = "move" if fetch["move"] else "fetch"
        name = fetch["name"]
        (direction, value), = fetch["direction"].items()
        count, = value.values()
        args = dict(direction=direction, count=count, requiresScanPermission=True)
    require(name and name != "sibling", name)
    return dict(kind="conditional-named-cursor", command=operation, name=name,
                whenBound="remove" if operation == "close" else "advance", whenAbsent="excluded",
                descriptor="bound-portal" if operation == "fetch" else "none",
                otherPortals="preserve-order-and-revalidate", **args)


def direct(binary, path, source, row):
    for tier in ("contract", "checked"):
        expected = row
        if tier == "checked":
            expected = dict(row, assurance="executable")
            if row["status"] == "valid":
                expected.update(status="checked", evidence="checker-acceptance")
                if "outputColumns" in row:
                    expected["typePrecision"] = "family"
        result = subprocess.run([binary, "--assurance", tier, "--schema", path],
                                input=source, text=True, capture_output=True, timeout=30)
        require(result.returncode == EXIT_CODES[expected["status"]] and not result.stderr
                and json.loads(result.stdout) == expected, (source, result, expected))


def reviewed(args, path):
    from check_cursor_dependencies_cli import corpus, LEGACY_CURSOR_SQL, PINS
    texts = corpus()[0]
    left = typed(args.binary, path, texts, EMPTY)
    forms = [row["canonical"] for row in left]
    right = typed(args.binary, path, forms, EMPTY)
    spelling_pin = LEGACY_CURSOR_SQL if args.baseline else PINS[0][0]
    ast_pin = ("101c3a745c41b9a6281a057930d95c37ed3ee3216c0c53eec5c0d405c443f677" if args.baseline else
               "db6413b2af194f3843225653362ab4364ab61bb02d6db3be86885eb58c5a25ad")
    require(digest([(i, q, forms[i]) for i, q in enumerate(texts)]) == spelling_pin and
            digest([row["ast"] for row in left]) == ast_pin, "cursor spelling or AST drift")
    from check_cursor_declaration_cli import previous, spelling
    if not args.baseline:
        require(sum("cursorDeclaration" in a["static"] for a in left) == 13, "standalone portal overlap")
    before, cases = [], []
    for i, (a, b) in enumerate(zip(left, right, strict=True)):
        if not args.baseline and "cursorDeclaration" in a["static"]:
            require(spelling(a["static"], b["source"]) == b["static"], (i, a, b))
            a["static"], b["static"] = previous(a["static"]), previous(b["static"])
        require(all(a[k] == b[k] for k in ("canonical", "ast", "static")), (i, a, b))
        doc = a["static"]
        if i not in IDS:
            before.append(doc)
            continue
        effect = target(a["ast"])
        if args.baseline:
            require(doc["status"] == "unsupported" and "cursorEffect" not in doc, (i, doc))
            before.append(doc)
        else:
            require(doc["cursorEffect"] == effect, (i, doc, effect))
            before.append(prior_report(doc))
        direct(args.binary, path, texts[i], doc)
        direct(args.binary, path, forms[i], doc)
        cases.append((texts[i], forms[i], effect))
    require(digest(before) == "0f7d3877d54a158a5d394e4e75960405e2a92f1931c336e83c8b2f75bcbfe2b9",
            ("prior cursor reports changed", digest(before)))
    if not args.baseline:
        require(digest([row["static"] for row in left]) ==
                "e8fb2c5a244511733a4065f866199a5dc0e96eb00eda2325673488677dab0257", "cursor reports changed")
    require(Counter(effect["command"] for _, _, effect in cases) ==
            {"fetch": 142, "move": 12, "close": 30}, "cursor cohort")
    return cases


def batch(args, path, sql, states):
    results = []
    for start in range(0, len(sql), 24):
        env = dict(statementContexts=[dict(tables=[], cursorState=s) for s in states[start:start+24]])
        results.extend(a["static"] for a in typed(args.binary, path, sql[start:start+24], env))
    require(len(results) == len(states) == len(sql), "cursor context count")
    return results


def states_after(args, path, sql, states):
    return [row["outputCursorState"] for row in batch(args, path, sql, states)]


def quote(name):
    return '"' + name.replace('"', '""') + '"'


def invoke(db, source, setup, expected, name, mode):
    import psycopg
    with db.transaction(force_rollback=True):
        for text in setup:
            db.execute(text)
        try:
            result = db.execute(source)
        except psycopg.Error as exc:
            require(expected["status"] == "invalid" and
                    expected["diagnostic"]["code"] == {"34000": "cursor_missing", "55000": "cursor_no_scroll"}[exc.sqlstate],
                    (source, mode, exc.sqlstate, expected))
            return exc.sqlstate, [], []
        require(expected["status"] == "valid" and "cursorEffect" not in expected, (source, expected))
        columns = [(c.name, c.type_code) for c in result.description or []]
        actual = result.fetchall() if columns else []
        require(columns == [("i", 23) for c in expected["outputColumns"] if c["type"] == "int32" and c["name"] == "i"]
                and len(columns) == len(expected["outputColumns"]), (source, columns, expected))
        require(db.execute("SELECT name FROM pg_cursors WHERE name<>'' ORDER BY 1").fetchall() ==
                sorted([("sibling",)] + ([] if mode == "close" else [(name,)])), source)
        if mode != "close":
            entry = expected["outputCursorState"]["cursors"][0]
            rank = {"before": 0, "onRow": entry.get("rowNumber"), "after": 4}[entry["position"]]
            following = db.execute("FETCH NEXT FROM " + quote(name)).fetchall()
            require(following == ([(rank+1,)] if rank < 3 else []), (source, rank, following))
        require(db.execute("FETCH NEXT FROM sibling").fetchall() == [(42,)], "sibling moved")
        return "00000", columns, actual


def native(args, path, cases, db):
    initial = dict(transaction="active", readOnly=False, cursors=[])
    sibling, = states_after(args, path, [OTHER], [initial])
    commands = [sql for sql, _, _ in cases]
    forms = [form for _, form, _ in cases]
    names = [quote(effect["name"]) for _, _, effect in cases]
    outcomes = Counter()
    db.execute("CREATE ROLE effect_reader")
    db.execute("SET ROLE effect_reader")
    require(db.execute("SELECT NOT rolsuper FROM pg_roles WHERE rolname = current_user").fetchone() == (True,),
            "expected an ordinary role")
    for scroll, motion in [("", ""), ("SCROLL", ""), ("NO SCROLL", ""), ("NO SCROLL", "MOVE NEXT FROM "),
                           ("NO SCROLL", "MOVE ALL FROM ")]:
        states = [sibling] * len(names)
        setup = [[OTHER] for _ in names]
        if scroll:
            declarations = [f"DECLARE {name} {scroll} CURSOR FOR {ROWS}" for name in names]
            states = states_after(args, path, declarations, states)
            for steps, text in zip(setup, declarations, strict=True):
                steps.append(text)
        if motion:
            moves = [motion + name for name in names]
            states = states_after(args, path, moves, states)
            for steps, text in zip(setup, moves, strict=True):
                steps.append(text)
        reports = batch(args, path, commands, states)
        require(reports == batch(args, path, forms, states), "supplied canonical drift")
        for (sql, form, effect), steps, expected in zip(cases, setup, reports, strict=True):
            if expected["status"] == "valid":
                remaining = expected["outputCursorState"]["cursors"]
                require(remaining[-1:] == sibling["cursors"] and len(remaining) ==
                        (1 if effect["command"] == "close" else 2), (sql, remaining))
                require(len(expected["outputColumns"]) == int(effect["command"] == "fetch"), (sql, expected))
            first, second = [invoke(db, text, steps, expected, effect["name"], effect["command"]) for text in (sql, form)]
            require(first == second, (sql, form, first, second))
            if not scroll or scroll == "SCROLL":
                require(first[0] == ("00000" if scroll else "34000"), (sql, first))
            outcomes[first[0]] += 2
    require(db.execute("SELECT name FROM pg_cursors WHERE name<>''").fetchall() == [], "leaked cursor")
    return outcomes


def controls(args, path):
    queries = ['FETCH NEXT FROM "MiX.ed"', 'MOVE FORWARD -1 IN "MiX.ed"', 'CLOSE "MiX.ed"']
    active = dict(active=True, readOnly=False, cursors=[])
    present = dict(active, cursors=[dict(name="MiX.ed", scrollable=True)])
    for environment, status, code in (
            (None, "invalid", "postgresql.34000"),
            (dict(EMPTY, cursorPortals=active), "invalid", "postgresql.34000"),
            (dict(EMPTY, cursorPortals=present), "valid", None),
            (dict(EMPTY, cursorState=dict(transaction="failed", readOnly=False, cursors=[])),
             "invalid", "cursor_failed_transaction"),
            (dict(EMPTY, rawModeVariables=["x"]), "unsupported", "cursor_environment"),
            (dict(EMPTY, extra=True), "unsupported", "cursor_environment")):
        for row in typed(args.binary, path, queries, environment):
            doc = row["static"]
            require(doc["status"] == status and doc.get("diagnostic", {}).get("code") == code
                    and "cursorEffect" not in doc, (environment, doc))
    rows = typed(args.binary, path, queries, EMPTY)
    for row in rows:
        doc = row["static"]
        if args.baseline:
            require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "cursor_environment", doc)
        else:
            prior_report(doc)
            require(doc["cursorEffect"] == target(row["ast"]) and doc["cursorEffect"]["name"] == "MiX.ed", row)
    require(rows[1]["ast"]["cursor"]["command"]["fetch"]["direction"] == {"forward": {"count": -1}}, rows[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "environment.json"
        controls(args, path)
        cases = reviewed(args, path)
        with local_cluster(args.local_bin) as db:
            counts = native(args, path, cases, db)
    require(counts == {"00000": 1136, "34000": 368, "55000": 336}, counts)
    print("PostgreSQL 16.15 named cursor effects", len(cases), "prior" if args.baseline else "current", dict(counts))


if __name__ == "__main__":
    main()
