#!/usr/bin/env python3
"""Check the compact effects of PostgreSQL 16.15 SET and RESET on real backends."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus
from check_session_lookup_cli import changed as session_effects, previous as previous_session
from check_setting_prerequisites_cli import backend
from check_vendored_guc_contracts import PARAMETER_ACTIONS, QUOTED_LISTS, sha, snapshot, targets, with_hooks

# The prior compact guc_catalog population, in reviewed source order.
IDS = (24000, 24247, 24187, 24186, 24184, 24182, 24183, 24185, 23989, 23990, 23992, 24190, 14996, 24227,
       15000, 24226, 24170, 24041, 24237, 24245, 24243, 24246, 24244, 24241, 24238, 24240, 24239, 24242,
       24236, 24001, 24003, 24002, 24149, 23996, 24163, 23837, 24151, 24048, 24051, 23805, 37488, 37498,
       37497, 37500, 37501, 37294, 24169, 24276, 24027, 14955, 24026, 24275, 24025, 24274, 24230, 24283,
       24189, 24280, 37426, 23988, 23997, 23987, 37452, 32511, 37447, 37448, 37442, 37443, 37449, 37444,
       32509, 32510, 37451, 37446, 37450, 37445, 37453, 37441, 32508, 24152, 24153, 24229, 24248, 24235,
       24055, 23991, 23995, 24057, 24056)
DEFERRED = {*range(8, 11), 34, 36, 37, 38, 39, 46, 47, *range(51, 58), *range(83, 89)}
SOURCES = "6777dc2db2a13cf4ac8b7e6be4e2cff95785a2d2b0a01278486fcd50ff1395f0"
PAIRS = "6d4ad1d59d2acaf194b0da4a637c2f80a71f7695da15050924ed26c84989b5ac"
TREES = "48a5ee1e250e4dc75dcfb859e21f84b570faf9c15642401547dee272141d5c20"
PRIOR = "5b4e0772acbd09bf719fcea1afe23f104aa5031fcbefc7a98d244778d30c7907"
# Plain RESETs used guc_name. Keep them outside the historical 659-row cohort.
RESETS = (14948, 14992, 14949, 14984, 32516, 15001)
RESET_TREES = "0533e5c6d0fcc7971ad5c99373ad80d2be75f0dfbceee002f5b2996a0bf19598"
RESET_PRIOR = "a550fccf025118dbbb7262574d4fde08f952b9a7d2c1c985a719eca7f1738f3e"


CONTROLS = [
    ("SET session_replication_role TO 'disabled'", "22023"),
    ("SET plpgsql.check_asserts TO 'invalid'", "22023"),
    ("SET plpgsql.variable_conflict TO 'column'", "22023"),
    ("SET plpgsql.extra_warnings TO 'stricter'", None),
    ("SET custom.my_guc FROM CURRENT", None),
    ("SET custom.my_guc TO 1, 2", "22023"),
    ("SET TIME ZONE 'Invalid/City'", None),
    ("SET track_io_timing FROM CURRENT", None),
    ("SET plpgsql.extra_errors TO 'All'", "All"),
    ("SET LOCAL plpgsql.extra_warnings TO 'too_many_rows'", "too_many_rows"),
    ("SET output_plugin_libraries TO 'select'", '"select"'),
    ("SET LOCAL custom.my_guc TO 'new value'", "new value"),
]


def sources():
    texts = corpus()
    sql = [texts[i] for i in IDS]
    require(len(set(sql)) == len(IDS) == 89 and digest(sql) == SOURCES, "setting input drift")
    return sql


def changed():
    return {q: ("valid", None) for i, q in enumerate(sources()) if i not in DEFERRED}


def reset_sources():
    texts = corpus()
    return [texts[i] for i in RESETS]


def review_resets(args, path):
    queries = reset_sources()
    left = typed(args.binary, path, queries, {"tables": []})
    pairs = [(q, r["canonical"], r["ast"]) for q, r in zip(queries, left, strict=True)]
    require(digest(pairs) == RESET_TREES and len(set(queries)) == 6, "RESET source or tree drift")
    if args.baseline:
        require(digest(left) == RESET_PRIOR, "previous RESET receipts changed")
    right = typed(args.binary, path, [c for _, c, _ in pairs], {"tables": [], "rawModeVariables": []})
    rows = []
    for i, (q, c, _), a, b in zip(RESETS, pairs, left, right, strict=True):
        require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("RESET rendering", q))
        doc = a["static"]
        require("outputSessionSettings" not in doc, q)
        if args.baseline:
            require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "guc_name", (q, doc))
        else:
            key, = targets(q)
            plan = doc["staticContract"]
            require(doc["status"] == plan["status"] == "valid" and doc["commandTag"] == "RESET"
                    and plan["resolution"] == "stock-setting" and plan["key"] == key
                    and plan["action"] == dict(kind="restore") and doc["externalConditions"] == plan["conditions"]
                    and doc["evidence"] == "declarative-derivation", (q, doc))
        rows.append(dict(index=i, sql=q, canonical=c, static=doc))
    direct(args.binary, path, [(r["index"], r["sql"], r["canonical"]) for r in rows],
           [r["static"] for r in rows])
    return rows


def review(args, path):
    sql = sources()
    left = typed(args.binary, path, sql, {"tables": []})
    pairs = [(q, a["canonical"]) for q, a in zip(sql, left, strict=True)]
    require(digest(pairs) == PAIRS and digest([a["ast"] for a in left]) == TREES, "unreviewed statements")
    if args.baseline:
        require(digest(left) == PRIOR, "previous receipts changed")
    right = typed(args.binary, path, [c for _, c in pairs], {"tables": [], "rawModeVariables": []})
    lookup = session_effects() if not args.baseline else {}
    actions, rows = [], []
    for i, ((q, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
        require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("rendering", q))
        current = doc = a["static"]
        if not args.baseline and i in DEFERRED:
            # Session lookup discharges the original registration obligation.
            # Verify both layers and use the current report for direct replay.
            require((current["status"], current.get("diagnostic", {}).get("code")) == lookup[q]
                    and "sessionLookup" in current and "outputSessionSettings" not in current, (q, current))
            doc = previous_session(current)
        plan = doc["staticContract"]
        require(doc["status"] == plan["status"] and doc["profile"] == "sqlean-pg16-guc-v0.1"
                and plan["operation"] == q.split()[0].upper() and "outputSessionSettings" not in doc, (q, doc))
        if args.baseline or i in DEFERRED:
            require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "guc_catalog"
                    and plan["resolution"] == "registration" and plan["obligations"] and "action" not in plan, (q, doc))
        else:
            key, = targets(q)
            require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                    and plan["resolution"] == "stock-setting" and plan["settings"] == [key] and plan["key"] == key
                    and doc["commandTag"] == plan["operation"] and doc["resultRows"] == doc["outputColumns"] == []
                    and doc["externalConditions"] == plan["conditions"] and not plan["obligations"]
                    and plan["scope"] == ("localScope" if q.upper().startswith("SET LOCAL") else "implicit"), (q, doc))
            actions.append((sha(q), plan["action"]))
        rows.append(dict(index=IDS[i], sql=q, canonical=c, static=current))
    if not args.baseline:
        require(len(actions) == 66 and sha(json.dumps(sorted(actions), sort_keys=True, separators=(",", ":")))
                == PARAMETER_ACTIONS, "changed parameter effects")
    direct(args.binary, path, [(i, q, c) for i, (q, c) in enumerate(pairs)], [r["static"] for r in rows])
    return rows


def observe(ctl, text, key, setup=()):
    """Each spelling and terminal image starts in its own fresh backend."""
    import psycopg

    result = {}
    for ending in ("COMMIT", "ROLLBACK"):
        with backend(ctl, None) as db:
            db.execute("LOAD 'plpgsql'")
            db.execute("BEGIN")
            for command in setup:
                db.execute(command)
            def read():
                return db.execute("SELECT current_setting(%s, true)", (key,)).fetchone()[0]

            before = read()
            try:
                command = db.execute(text)
            except psycopg.Error as error:
                db.execute("ROLLBACK")
                return dict(sqlstate=error.sqlstate)
            require(command.description is None, (text, command.description))
            current = read()
            db.execute(ending)
            fixed = dict(sqlstate="00000", tag=command.statusmessage, before=before, current=current)
            require(all(result.get(k, v) == v for k, v in fixed.items()), ("inconsistent backend", text))
            result.update(fixed)
            result[ending.lower()] = read()
    return result


def catalog(args, db, rows):
    pg = [str(args.local_bin / "psql"), "-h", db.info.host, "-U", db.info.user, "-d", db.info.dbname]
    state = snapshot(pg, rows + [dict(sql="SET ROLE NONE")])
    state["phase"] = "active"
    return with_hooks(pg, state)


def check_native(args, path, db, state, rows):
    env = dict(tables=[], sessionSettings=state)
    source = typed(args.binary, path, [r["sql"] for r in rows], env)
    rendered = typed(args.binary, path, [r["canonical"] for r in rows], env)
    initial = {e["name"].lower(): e for e in state["entries"]}
    for row, a, b in zip(rows, source, rendered, strict=True):
        q, c = row["sql"], row["canonical"]
        key, = targets(q)
        require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("supplied rendering", q))
        result = observe(db, q, key)
        require(result == observe(db, c, key) and result["sqlstate"] == "00000", ("native", q, result))
        doc = a["static"]
        if args.baseline and q == "RESET output_plugin_libraries;":
            require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "guc.scope"
                    and "outputSessionSettings" not in doc, (q, doc))
            row["native"] = result
            continue
        require(doc["status"] == "valid" and doc["commandTag"] == result["tag"]
                and "staticContract" not in doc and not doc["resultRows"] and not doc["outputColumns"], (q, doc))
        entries = {e["name"].lower(): e for e in doc["outputSessionSettings"]["entries"]}
        target = entries.pop(key)
        require(entries == {n: e for n, e in initial.items() if n != key}, ("unrelated change", q))
        for name, image in (("current", "current"), ("onCommit", "commit"), ("onRollback", "rollback")):
            require(target[name]["display"] == result[image], (q, name, target, result))
        row["native"] = result
        if args.baseline:
            continue
        plan = row["static"]["staticContract"]
        action, conditions = plan["action"], " ".join(plan["conditions"])
        if key not in initial:
            require(key in state["closedNames"] and target["vartype"] == "placeholder"
                    and result["before"] is None and "unreserved custom placeholder" in conditions, (q, result))
        elif initial[key]["context"] == "superuser":
            require("SUSET" in conditions and "effective role" in conditions, (q, conditions))
        if key.startswith("plpgsql."):
            require("PL/pgSQL language module" in conditions, (q, conditions))
        if key == "timezone":
            require("stock time zone" in conditions, (q, conditions))
        if action["kind"] == "restore":
            expected = initial[key]["reset"]["display"] if key in initial else ""
        elif key in QUOTED_LISTS:
            require(action["kind"] == "identifier", (q, action))
            expected = db.execute("SELECT quote_ident(%s)", (action["name"],)).fetchone()[0]
        else:
            require(action["kind"] == "display", (q, action))
            expected = action["value"]
        require(expected == result["current"], (q, result, action))


def state_checks(args, path, db, state):
    # SET on one restricted parameter does not grant SET on another.
    # Neither the login's superuser status nor a reader grant is sufficient.
    checks = []
    for role, sql, expected in (
        ("settings_reader", "SET session_replication_role = replica", "42501"),
        ("settings_grantee", "SET session_replication_role = replica", "00000"),
        ("settings_grantee", "SET track_io_timing = on", "42501"),
        ("settings_reader", "SET compute_query_id = 'bad'", "42501"),
        ("settings_reader", "RESET plpgsql.variable_conflict", "42501"),
        ("settings_reader", "SET plpgsql.check_asserts = false", "00000"),
    ):
        setup = "SET LOCAL ROLE " + role
        first, = typed(args.binary, path, [setup], dict(tables=[], sessionSettings=state))
        session = first["static"]["outputSessionSettings"]
        item, = typed(args.binary, path, [sql], dict(tables=[], sessionSettings=session))
        doc = item["static"]
        name, = targets(sql)
        actual = observe(db, sql, name, [setup])
        require(actual["sqlstate"] == expected and "staticContract" not in doc, (role, sql, actual))
        if expected == "00000":
            target = next(e for e in doc["outputSessionSettings"]["entries"] if e["name"] == name)
            require(doc["status"] == "valid" and target["current"]["display"] == actual["current"], (sql, doc))
        else:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + expected
                    and "outputSessionSettings" not in doc, (sql, doc))
        checks.append((role, sql, actual))

    def check(sql, changed, expected):
        doc = typed(args.binary, path, [sql], dict(tables=[], sessionSettings=changed))[0]["static"]
        require("staticContract" not in doc and "outputSessionSettings" not in doc, (sql, doc))
        if expected == "unsupported":
            require(doc["status"] == expected, (sql, doc))
        else:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + expected, (sql, doc))
        checks.append((sql, expected))

    check("SET timezone = UTC", dict(state, timeZones=[]), "unsupported")
    check("SET custom.my_guc = 42", dict(state, closedNames=[]), "unsupported")
    check("SET custom.my_guc = 42", dict(state, reservedPrefixes=["plpgsql", "custom"]), "42602")
    missing = deepcopy(state)
    missing["hooks"]["locales"] = []
    check("SET lc_messages TO 'C'", missing, "unsupported")
    missing["hooks"]["locales"] = [dict(setting="lc_messages", spelling="C", installed=False)]
    check("SET lc_messages TO 'C'", missing, "22023")
    return checks


def compact_controls(args, path, db):
    queries = [q for q, _ in CONTROLS]
    left = typed(args.binary, path, queries, dict(tables=[]))
    pairs = [(q, a["canonical"]) for q, a in zip(queries, left, strict=True)]
    require(digest(pairs) == "30ddc0bd7299b7c720fa9916cc56a131e9ad23530ae34a922c9b1cbea6e39930",
            "unreviewed control rendering")
    right = typed(args.binary, path, [c for _, c in pairs], dict(tables=[]))
    checks = []
    for (q, expected), a, b in zip(CONTROLS, left, right, strict=True):
        key, = targets(q)
        require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("control rendering", q))
        actual = observe(db, q, key)
        require(actual == observe(db, a["canonical"], key), ("native control", q))
        checks.append((q, actual))
        doc = a["static"]
        plan = doc["staticContract"]
        if args.baseline:
            require(doc["status"] == "unsupported" and plan["resolution"] == "registration", (q, doc))
        elif expected is None:
            require(plan["resolution"] == "registration", (q, plan))
            if q.endswith(" FROM CURRENT"):
                require("sessionLookup" in doc, (q, doc))
                if key == "track_io_timing":
                    require(doc["status"] == "valid" and doc["commandTag"] == "SET" and
                            actual["sqlstate"] == "00000" and actual["current"] == actual["before"] ==
                            actual["commit"] == actual["rollback"], (q, doc, actual))
                else:
                    require(key == "custom.my_guc" and doc["status"] == "invalid" and
                            doc["diagnostic"]["code"] == "postgresql.42704" and actual["sqlstate"] == "42704",
                            (q, doc, actual))
            else:
                rule = {"plpgsql.extra_warnings": "unknown-plpgsql-check", "timezone": "time-zone"}[key.lower()]
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.22023" and
                        doc["priorDiagnostic"]["code"] == "guc_catalog" and doc["controlSetting"]["rule"] == rule
                        and actual["sqlstate"] == "22023", (q, doc, actual))
        elif expected == "22023":
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.22023"
                    and plan["action"] == dict(kind="refuse", sqlState=expected) and actual["sqlstate"] == expected,
                    (q, doc, actual))
        else:
            action = dict(kind="identifier", name="select") if key in QUOTED_LISTS else dict(kind="display", value=expected)
            require(doc["status"] == "valid" and plan["action"] == action and actual["current"] == expected
                    and actual["commit"] == (actual["rollback"] if "LOCAL" in q else expected), (q, doc, actual))
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        rows = review(args, path)
        resets = review_resets(args, path)
        selected = [r for i, r in enumerate(rows) if i not in DEFERRED]
        with local_cluster(args.local_bin) as db:
            state = catalog(args, db, selected + resets)
            check_native(args, path, db, state, selected + resets)
            controls = state_checks(args, path, db, state) + compact_controls(args, path, db)
    counts = Counter(r["static"]["status"] for r in rows)
    native = digest([r["native"] for r in selected])
    reset_native = digest([r["native"] for r in resets])
    require(reset_native == "78d77513cbf089ef2871b47acc7b774c4edf900580a52c8baf11370213704e21",
            ("plain RESET image drift", reset_native))
    require(native == "a006491dc1bf3b0f27c9954a10bcdcc152ecd604bad500649b43538593572ec0",
            ("parameter display or terminal image drift", native))
    require(len(controls) == 23 and digest(controls) ==
            "1a702031e5fa79861aa0c88c5e5a08e372f09f2a97d3568f7c0cd4723eb421b2",
            ("control result drift", digest(controls)))
    report = dict(parserSha256=hashlib.sha256(args.binary.read_bytes()).hexdigest(),
                  baseline=args.baseline, sourceSha256=SOURCES, pairSha256=PAIRS, treeSha256=TREES,
                  counts=counts, nativeSha256=native, controls=controls, rows=rows, plainResets=resets,
                  resetNativeSha256=reset_native)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Parameter effects", dict(counts), len(resets), "separate plain RESETs",
          len(selected) + len(resets), "native pairs", native, len(controls), digest(controls))


if __name__ == "__main__":
    main()
