#!/usr/bin/env python3
"""Check locale, template and session decisions in isolated PostgreSQL 16.15.

Both spellings are pinned before dispatch. SET and CREATE COLLATION always
roll back. CREATE DATABASE runs only in a disposable, private cluster, with
removal of each new copy before the next spelling.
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

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-relation-commands"
INDEX = "8542b84bfeef3c7f60d5cf0f27903b88bf9e628d9e438e7da0d7687767bed0ab"
PRIOR_BINARY = "079de68f80a4cc165c0291cbdef3451dca329d14441d4ed6b4fb6e78b3b2138d"
INPUTS = "12f1416442755e1123dc429ad3bd74f20d475aae95f11a01006c0bd4f31bd376"
NATIVE = "4793a713570457f63a8bdd7cf3014cb74cbd24acf3b4518c0b5bb425f4945a6e"
PROFILE = "sqlean-pg16-stock-locale-analysis-v0.1"
MODES = {"fresh": None, "explicit": {"tables": []},
         "rich": {"tables": [dict(name="witness_1", columns=[dict(name="a", type="int")])]}}
REASONS = {"databaseDDL": "database.inventory", "createCollation": "create_collation.catalog",
           "guc": "guc_catalog"}
PRIOR = {
    "fresh": (5, "787682801a234f48116b6badd0b07a1b64bca56320d3030f21eefcadbbb73254"),
    "explicit": (6, "dd8f2e1444466469141f67a41dd0a0b8a9520faf747b68ada04f2427f50b4253"),
    "rich": (19, "5f414a695f185d5a1c06f0a61f072f4bffed4a889921b30a7ee24b6ecc06738d"),
}
OPEN = {
    "fresh": (14, "deea6258e9ca094dc8f38091851c990f1dfc38e9a022ded4e80875a8a281c004"),
    "explicit": (13, "45a6a98145f03bee4d2c4d2bfe794be86bdb6ae68ff964a7966c7c59ae64cd67"),
}


def key(r):
    return f"{r['sqlSha256']}:{r['ordinal']}"


def population():
    path = BASE / "open-statements.json"
    require(digest(path) == INDEX, "changed locale inventory")
    index = json.loads(path.read_bytes())
    rows = [r for r in index["records"] if r["kind"] in REASONS]
    pairs = [(key(r), r["source"], r["canonical"]) for r in rows]
    require(index["binarySha256"] == PRIOR_BINARY and len(rows) == 19 and fingerprint(pairs) == INPUTS,
            "unreviewed locale commands or prior parser")
    for r in rows:
        require(sha(r["source"]) == r["statementSha256"]
                and r["open"].keys() <= {"fresh.outer", "explicit.outer"}
                and set(r["open"].values()) == {REASONS[r["kind"]]}, ("locale obligations", key(r)))
    return rows


def inventory(db):
    require(db.autocommit and db.execute("""
        SELECT current_user='sqlean_test' AND current_database()='postgres'
          AND current_setting('server_version_num')='160015'
          AND current_schemas(true)=ARRAY['pg_catalog','public']::name[] AND pg_my_temp_schema()=0
          AND current_setting('plpgsql.extra_errors')='none' AND current_setting('work_mem')='4MB'
          AND NOT EXISTS(SELECT FROM pg_event_trigger)
          AND NOT EXISTS(SELECT FROM pg_extension WHERE extname<>'plpgsql')
          AND NOT EXISTS(SELECT FROM pg_collation WHERE collnamespace IN
            ('information_schema'::regnamespace,'public'::regnamespace))
          AND (SELECT count(*) FROM pg_database)=3
          AND (SELECT count(*) FROM pg_database WHERE datname IN ('postgres','template0','template1')
            AND pg_encoding_to_char(encoding)='UTF8' AND datcollate='C' AND datctype='C'
            AND datlocprovider='c' AND dattablespace=(SELECT oid FROM pg_tablespace WHERE spcname='pg_default'))=3
    """).fetchone() == (True,), "unexpected initial session, collations or database templates")


def database(db, text):
    from psycopg import Error, sql
    try:
        tag = db.execute(text, prepare=True).statusmessage
    except Error as exc:
        return exc.sqlstate, None, dict(rule="database-option", sqlstate=exc.sqlstate)
    row, = db.execute("""
        SELECT datname,pg_get_userbyid(datdba),pg_encoding_to_char(encoding),datlocprovider,datcollate,datctype,
               spcname,datistemplate,datallowconn,datconnlimit
        FROM pg_database JOIN pg_tablespace ON dattablespace=pg_tablespace.oid
        WHERE datname NOT IN ('postgres','template0','template1')
    """).fetchall()
    columns = ("name", "owner", "encoding", "provider", "collate", "ctype", "tablespace",
               "isTemplate", "allowConnections", "connectionLimit")
    effect = dict(zip(columns, row, strict=True), rule="database")
    require(effect["name"] in {"entry_latin1", "witness_1"} and tag == "CREATE DATABASE", effect)
    name = sql.Identifier(effect["name"])
    if effect["isTemplate"]:
        db.execute(sql.SQL("ALTER DATABASE {} IS_TEMPLATE FALSE").format(name))
    db.execute(sql.SQL("DROP DATABASE {}").format(name))
    return "00000", tag, effect


def collation(db):
    row, = db.execute("""
        SELECT collname,pg_get_userbyid(collowner),collprovider,collisdeterministic,
               CASE WHEN collencoding <> -1 THEN pg_encoding_to_char(collencoding) END,
               collcollate,collctype,colliculocale,collicurules,collversion
        FROM pg_collation WHERE collnamespace='public'::regnamespace
    """).fetchall()
    names = ("provider", "deterministic", "encoding", "collate", "ctype", "icu", "rules", "version")
    return dict(rule="collation", name=row[0], schema="public", owner=row[1], locale=dict(zip(names, row[2:], strict=True)))


def observe(db, text, kind):
    from psycopg import Error
    if kind == "databaseDDL":
        return database(db, text)
    try:
        with db.transaction(force_rollback=True):
            s = db.execute(text, prepare=True)
            tag = s.statusmessage
            if kind == "createCollation":
                require(tag == "CREATE COLLATION", tag)
                return "00000", tag, collation(db)
            if tag == "SHOW":
                (v,), = s.fetchall()
                col, = s.description
                require(col.name == "plpgsql.extra_errors" and col.type_code == 25, col)
                return "00000", tag, dict(rule="show", name=col.name, before="none", after=v)
            require(tag == "SET", tag)
            after, = db.execute("SHOW work_mem").fetchone()
            return "00000", tag, dict(rule="set-memory", name="work_mem", before="4MB", after=after)
    except Error as exc:
        require(kind == "createCollation", (text, exc.sqlstate))
        return exc.sqlstate, None, dict(rule="collation", sqlstate=exc.sqlstate)


def native(bins, rows):
    observations = []
    with local_cluster(bins.resolve()) as db:
        db.execute("LOAD 'plpgsql'")
        inventory(db)
        for r in rows:
            a, b = [observe(db, r[f], r["kind"]) for f in ("source", "canonical")]
            require(a == b, ("locale replay disagreement", key(r), a, b))
            inventory(db)
            observations.append(a)
    return observations


def compare(doc, obs, reason, ast):
    state, tag, effect = obs
    if tag == "CREATE DATABASE":
        options = ast["databaseDDL"]["command"]["edit"]["create"]["options"]
        src = next((o["template"]["name"] for o in options if "template" in o), "template1")
        effect = dict(effect, template=src)
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative"
            and doc["localeAnalysis"] == effect and doc["priorDiagnostic"]["code"] == reason,
            ("locale evidence", effect, doc))
    conditions = " ".join(doc["externalConditions"])
    require(all(x in conditions for x in ("16.15", "sqlean_test", "LOAD 'plpgsql'", "pristine UTF8",
                                         "top level", "empty public schema", "ICU provider")),
            ("locale prerequisites", doc))
    if state != "00000":
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + state
                and not any(k.startswith("output") for k in doc)
                and not {"resultRows", "catalogUnchanged", "commandTag"} & doc.keys(),
                ("locale refusal", effect, doc))
        return
    require(doc["status"] == "valid" and doc["commandTag"] == tag and "diagnostic" not in doc
            and doc["catalogUnchanged"] == (tag in {"SET", "SHOW"})
            and doc["typePrecision"] == "exact" and doc["evidence"] == "declarative-derivation",
            ("locale admission", effect, doc))
    if tag == "SHOW":
        require(doc["outputColumns"] == [dict(name=effect["name"], nullable=False, type="text")]
                and doc["outputCollations"] == ["default"] and doc["resultRows"] == [[effect["after"]]],
                ("session descriptor", doc))
    else:
        require(doc["outputColumns"] == doc["outputCollations"] == [] and "resultRows" not in doc, doc)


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
    observations = native(args.local_bin, rows)
    require(fingerprint(observations) == NATIVE, "changed native database, locale or session results")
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
                require("localeAnalysis" not in doc, ("supplied inventory lost", ident))
                retained.append([ident, doc])
                continue
            state, _, effect = obs
            require((doc["status"] == "valid" if state == "00000" else
                     doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state),
                    ("native disagreement", mode, r["source"], obs, doc))
            tiers(binary, path if schema else None, r, doc)
            direct += 4
            if mode + ".outer" not in r["open"]:
                retained.append([ident, doc])
                continue
            compare(doc, obs, REASONS[r["kind"]], a["ast"])
            pending.append([ident, doc["priorDiagnostic"], doc.get("staticContract")])
            resolved.add(ident)
            states[state] += 1
            rules[effect["rule"]] += 1
        require((len(retained), fingerprint(retained)) == PRIOR[mode], ("retained locale drift", mode))
        if mode in OPEN:
            require((len(pending), fingerprint(pending)) == OPEN[mode], ("changed locale obligations", mode))
        profiles[mode] = dict(retained=len(retained), resolved=len(pending), states=states, rules=rules)
    require(len(resolved) == 19 and direct == 152 and digest(binary) == before, "incomplete locale check")
    return dict(binarySha256=before, priorBinarySha256=PRIOR_BINARY, serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                nativeSha256=NATIVE, inputsSha256=INPUTS, openStatementsSha256=INDEX,
                decisionsSha256=fingerprint(decisions), profiles=profiles, pairs=len(rows), assuranceChecks=direct)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "locale pairs,", report["assuranceChecks"], "direct checks")
