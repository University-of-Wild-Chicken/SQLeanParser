#!/usr/bin/env python3
"""Recheck pending relation targets against a private PostgreSQL 16.15 server.

The reviewed commands and both spellings are pinned before any DDL. Each
statement starts from the same catalog and is rolled back independently.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-routine-analysis"
INDEX = "39dd6ed9f5932acc19bf82c0b7e87b6487c882f699d7b12cd738ca30586a0156"
INPUTS = "787a6b68f836142a5e916b599c86a6e744ef43693e3dfdff1bdeae54d6597aba"
PRIOR_BINARY = "35136b6f693f226e829e05ef208892e824b564957920719d8401c2f72142b675"
NATIVE = "45b274fbf838bfe8a9d28cf4f4b3e2b0c5bffd85a7dcf7392799357705183af5"
KINDS = "95a8f0bedf1a3a3a508dab249dfac999a5568085459b1ce7361e10147c73e47c"
PROFILE = "sqlean-pg16-stock-relation-analysis-v0.1"
MODES = {"fresh": None, "explicit": {"tables": []},
         "rich": {"tables": [dict(name="witness_1", columns=[dict(name="a", type="int")])]}}
REASONS = {"relationSettings": "relation_settings.catalog", "relationAlteration": "relation_alter.catalog",
           "sequenceDDL": "sequence.catalog", "createIndex": "index_environment"}
PRIOR = {
    "fresh": (5, "36df583a72834c2ca5ebf676f6365f667264fd8fd5983375f24445f7e3b233cc"),
    "explicit": (0, "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945"),
    "rich": (19, "a8b3875f948d0576a43cf40ecdc6fc50fdbae64fea13c0e25cb2a7ed133f3c84"),
}
OPEN = {
    "fresh": (14, "9df01c37030a3b3a6906575d087fac4176279c3a4427eedc307a203a25fb575f"),
    "explicit": (19, "ae6cea257e3e38a4d35a3a479c4e210c5c8362a19f9689ea602581cdb44e28bd"),
}


def key(r):
    return f"{r['sqlSha256']}:{r['ordinal']}"


def population():
    path = BASE / "open-statements.json"
    require(digest(path) == INDEX, "changed relation statement inventory")
    index = json.loads(path.read_bytes())
    rows = [r for r in index["records"] if r["kind"] in REASONS]
    pairs = [(key(r), r["source"], r["canonical"]) for r in rows]
    require(index["binarySha256"] == PRIOR_BINARY and len(rows) == 19 and fingerprint(pairs) == INPUTS,
            "unreviewed relation statements or prior parser")
    for r in rows:
        require(sha(r["source"]) == r["statementSha256"] and "explicit.outer" in r["open"]
                and r["open"].keys() <= {"fresh.outer", "explicit.outer"}
                and set(r["open"].values()) == {REASONS[r["kind"]]}, ("relation inventory drift", key(r)))
    return rows


def snapshot(db):
    require(db.execute("""SELECT current_database()='postgres' AND current_user='sqlean_test'
        AND current_schemas(true)=ARRAY['pg_catalog','public']::name[] AND pg_my_temp_schema()=0
        AND current_setting('allow_system_table_mods')='off' AND NOT EXISTS(SELECT FROM pg_event_trigger)
        AND NOT EXISTS(SELECT FROM pg_extension WHERE extname<>'plpgsql')
        AND NOT EXISTS(SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)
    """).fetchone() == (True,), "unexpected relation lookup environment")
    return db.execute("""SELECT relname, relkind, reloptions, relrowsecurity, relforcerowsecurity,
        relreplident, relpersistence, relhasrules, relnatts
        FROM pg_class WHERE relnamespace='pg_catalog'::regnamespace ORDER BY relname COLLATE "C" """).fetchall()


def observe(db, sql, before):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            cursor = db.execute(sql, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        require(snapshot(db) == before, ("unexpected successful catalog change", sha(sql)))
        return "00000", cursor.statusmessage


def native(bins, rows):
    observations = []
    with local_cluster(bins.resolve()) as db:
        before = snapshot(db)
        kinds = {r[0]: r[1] for r in before}
        require(Counter(kinds.values()) == {"r": 64, "i": 124, "v": 76}, "unexpected pg_class inventory")
        namespaces = {n for n, in db.execute("SELECT nspname FROM pg_namespace")}
        for r in rows:
            left, right = [observe(db, r[f], before) for f in ("source", "canonical")]
            require(left == right and snapshot(db) == before, ("relation replay disagreement", key(r)))
            observations.append(left)
    return observations, kinds, namespaces


def target(ast):
    """Read the requested object from the independently pinned AST."""
    kind, = ast
    if kind == "relationSettings":
        cmd = ast[kind]["cmd"]
        ref = cmd["relation"]
        path = ref["database"], ref["schema"], ref["name"]
        return "ALTER TABLE", cmd["ifExists"], path
    cmd = ast[kind]["command"]
    if kind == "relationAlteration":
        ref = cmd["target"]["relation"]
        path = ref["name"]["path"]
        label = {"table": "TABLE", "index": "INDEX", "view": "VIEW", "foreignTable": "FOREIGN TABLE"}
        return "ALTER " + label[cmd["kind"]], ref["guarded"], [None] * (3 - len(path)) + path
    if kind == "sequenceDDL":
        return "ALTER SEQUENCE", cmd["conditional"], (None, cmd["target"]["schema"], cmd["target"]["name"])
    require(kind == "createIndex", kind)
    return "CREATE INDEX", False, (None, cmd["schema"], cmd["table"])


def expected(ast, observed, kinds, namespaces):
    command, guarded, (database, schema, name) = target(ast)
    code, tag = observed
    relkind = None
    if database and database != "postgres":
        rule = "cross-database"
        require(code == "0A000", (name, code))
    elif schema is not None and schema not in namespaces:
        rule = "missing-schema"
        require(code == ("00000" if guarded else "3F000"), (name, code))
    elif schema == "public" or name not in kinds:
        rule = "missing-relation"
        require(code == ("00000" if guarded else "42P01"), (name, code))
    else:
        relkind = kinds[name]
        rule = {"r": "protected-heap", "i": "protected-index"}[relkind]
        require(code == "42501", (name, code))
    require(tag == (command if code == "00000" else None), (command, tag))
    return dict(command=command, database=database, schema=schema, name=name, ifExists=guarded, relkind=relkind,
                rule=rule, effect="skip" if code == "00000" else "reject", sqlstate=code)


def compare(doc, want, reason):
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative"
            and doc["relationAnalysis"] == want and doc["priorDiagnostic"]["code"] == reason,
            ("relation evidence", want, doc))
    conditions = " ".join(doc["externalConditions"])
    require(all(x in conditions for x in ("16.15", "sqlean_test", "no temporary namespace",
                                         "allow_system_table_mods off", "public schema is empty")),
            ("relation prerequisites", want))
    if want["effect"] == "skip":
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["catalogUnchanged"] and doc["outputColumns"] == doc["outputCollations"] == []
                and doc["typePrecision"] == "exact" and "diagnostic" not in doc,
                ("expected guarded skip", want))
    else:
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + want["sqlstate"]
                and not any(k.startswith("output") for k in doc), ("expected relation failure", want))


def stock_controls(binary, db, texts, docs, checks):
    """Check reviewed controls in the compact profile, returning their real nonempty-schema reports."""
    import psycopg
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        raw = typed(binary, path, texts, MODES["rich"])
        printed = typed(binary, path, [r["canonical"] for r in raw], MODES["rich"])
    kept = []
    for q, doc, a, b, (rule, state) in zip(texts, docs, raw, printed, checks, strict=True):
        old = a["static"]
        reason = REASONS[next(iter(a["ast"]))]
        require(a["ast"] == b["ast"] and old == b["static"] and old["status"] == "unsupported"
                and old["diagnostic"]["code"] == reason and old["diagnostic"] == doc["priorDiagnostic"]
                and old.get("staticContract") == doc.get("staticContract") and "relationAnalysis" not in old,
                ("nonempty relation control", q, old, doc))
        for text in (q, a["canonical"]):
            try:
                with db.transaction(force_rollback=True):
                    db.execute(text, prepare=True)
                observed = "00000"
            except psycopg.Error as exc:
                observed = exc.sqlstate
            require(observed == state, (text, observed, state))
        # These earlier passes take precedence for a few controls in the same tests.
        earlier = {"system-catalog": "controlQuery", "missing-target": "controlSequence",
                   "sequence": "standaloneDDL"}
        if rule in earlier:
            require(doc[earlier[rule]] == dict(rule=rule, sqlstate=None if state == "00000" else state)
                    and "relationAnalysis" not in doc and doc["externalConditions"]
                    and doc["assurance"] == "declarative", (q, doc))
            if state == "00000":
                require(doc["status"] == "valid" and doc["skipped"] and doc["catalogUnchanged"]
                        and "diagnostic" not in doc, (q, doc))
            else:
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state,
                        (q, doc))
        else:
            command, guarded, (database, schema, name) = target(a["ast"])
            relkind = {"protected-heap": "r", "protected-index": "i"}.get(rule)
            want = dict(command=command, database=database, schema=schema, name=name, ifExists=guarded,
                        relkind=relkind, rule=rule, effect="skip" if state == "00000" else "reject", sqlstate=state)
            compare(doc, want, reason)
        kept.append(old)
    return kept


def tiers(binary, path, r, doc):
    checked = dict(doc, assurance="executable", status="rejected")
    if doc["status"] == "valid":
        checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    for form in ("source", "canonical"):
        for tier, want in (("contract", doc), ("checked", checked)):
            got = assurance(binary, r[form], tier, path)
            require(got == want, ("assurance disagreement", r["source"], form, tier, got, want))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows = population()
    observations, kinds, namespaces = native(args.local_bin, rows)
    require(fingerprint(observations) == NATIVE and fingerprint(kinds) == KINDS,
            "changed stock relation lookup or pg_class kinds")
    profiles, decisions, resolved, direct = {}, [], set(), 0
    for mode, schema in MODES.items():
        left, right = [typed(binary, path, [r[f] for r in rows], schema) for f in ("source", "canonical")]
        retained, pending = [], []
        rules, states = Counter(), Counter()
        for r, obs, a, b in zip(rows, observations, left, right, strict=True):
            ident = key(r)
            require(a["source"] == r["source"] and a["canonical"] == b["canonical"] == r["canonical"]
                    and a["ast"] == b["ast"] and fingerprint(a["ast"]) == r["astSha256"]
                    and a["static"] == b["static"], ("statement drift", ident, mode))
            doc = a["static"]
            decisions.append([mode, ident, doc])
            if mode == "rich":
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == REASONS[r["kind"]]
                        and "relationAnalysis" not in doc, ("supplied inventory lost", ident))
                retained.append([ident, doc])
                continue
            want = expected(a["ast"], obs, kinds, namespaces)
            tiers(binary, path if schema else None, r, doc)
            direct += 4
            if mode + ".outer" not in r["open"]:
                require(want["effect"] == "skip" and doc["status"] == "valid" and doc["skipped"]
                        and doc["catalogUnchanged"] and doc["outputCatalog"] == {"tables": []},
                        ("earlier guarded target", ident))
                retained.append([ident, doc])
                continue
            compare(doc, want, REASONS[r["kind"]])
            pending.append([ident, doc["priorDiagnostic"], doc.get("staticContract")])
            resolved.add(ident)
            states[want["sqlstate"]] += 1
            rules[want["rule"]] += 1
        require((len(retained), fingerprint(retained)) == PRIOR[mode], ("retained relation drift", mode))
        if mode in OPEN:
            require((len(pending), fingerprint(pending)) == OPEN[mode], ("changed relation obligations", mode))
        profiles[mode] = dict(retained=len(retained), resolved=len(pending), states=states, rules=rules)
    require(len(resolved) == 19 and direct == 152 and digest(binary) == before, "incomplete relation check")
    return dict(binarySha256=before, priorBinarySha256=PRIOR_BINARY, serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                nativeSha256=NATIVE, inputsSha256=INPUTS, openStatementsSha256=INDEX, pgClassKindsSha256=KINDS,
                decisionsSha256=fingerprint(decisions), profiles=profiles, pairs=len(rows), assuranceChecks=direct)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "relation pairs,", report["assuranceChecks"], "direct checks")
