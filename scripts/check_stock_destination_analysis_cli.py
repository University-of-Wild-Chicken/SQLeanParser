#!/usr/bin/env python3
"""Compare CTAS and EXPLAIN destinations against independently rolled-back PostgreSQL 16.15 commands."""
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
from check_stock_namespace_analysis_cli import key, tiers

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-relation-commands"
INDEX = "8542b84bfeef3c7f60d5cf0f27903b88bf9e628d9e438e7da0d7687767bed0ab"
INPUTS = "d97aa6acbbc5d0bccca1f1ec11a916ea15fff4480e3e952a98a1e86d93f6576b"
PRIOR_BINARY = "079de68f80a4cc165c0291cbdef3451dca329d14441d4ed6b4fb6e78b3b2138d"
RICH = "dc7b55f38504e1c6f4ee30ad6089464c4b017b172acbad4e6ee3e1adbee69f36"
OPEN = {
    "fresh": "b18a12ade4e8d4314274d60ce745311a5f49d223277b963b443288e5665bb869",
    "explicit": "722995b2c3dd6fc1d4bf67085349dff0e1d16b0d6ae59e3dd1bc36d396f06717",
}
NATIVE = "8af81d1483177d570affbb266dccb9f68975f7d9fd191c0ba845562334275753"
PROFILE = "sqlean-pg16-stock-destination-v0.1"
MODES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["x"]}}


def reviewed(binary, path):
    index = BASE / "open-statements.json"
    require(digest(index) == INDEX, "changed prior inventory")
    prior = json.loads(index.read_bytes())
    rows = [r for r in prior["records"] if r["kind"] in ("materialization", "explainCommand")]
    pairs = [(key(r), r["source"], r["canonical"]) for r in rows]
    require(prior["binarySha256"] == PRIOR_BINARY and len(rows) == len(set(map(key, rows))) == 6
            and fingerprint(pairs) == INPUTS, "unreviewed destination statements")
    for spelling in ("source", "canonical"):
        docs = typed(binary, path, [r[spelling] for r in rows], None)
        for row, doc in zip(rows, docs, strict=True):
            require(sha(row["source"]) == row["statementSha256"] and fingerprint(doc["ast"]) == row["astSha256"]
                    and doc["canonical"] == row["canonical"] and row["kind"] in doc["ast"],
                    ("changed destination statement", key(row)))
            row["ast"] = doc["ast"]
    return rows


def attributes(db, rel, projected=None):
    query = """
        SELECT a.attname, t.typname, a.atttypmod, c.collname, a.attnotnull
        FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
        LEFT JOIN pg_collation c ON c.oid=a.attcollation
        WHERE a.attrelid=%s::regclass AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
    """
    result = []
    for name, typ, mod, coll, nonnull in db.execute(query, (rel,)):
        if projected is not None and name not in projected:
            continue
        require(projected is not None or not nonnull, ("unexpected NOT NULL", name))
        result.append(dict(name=name, sqlType=typ, modifier=mod, collation=coll))
    return result


def public(db):
    return db.execute("SELECT relname, relkind, relpersistence FROM pg_class "
                      "WHERE relnamespace='public'::regnamespace").fetchall()


def observe(db, sql, ast):
    import psycopg
    explain = ast.get("explainCommand")
    create = (explain["child"]["materialization"]["cmd"] if explain
              else ast["materialization"]["command"])["create"]
    name = create["name"]
    query = create["query"]
    select = query["body"]["select"]
    with db.transaction(force_rollback=True):
        try:
            command = db.execute(sql, prepare=True)
        except psycopg.Error as error:
            require(error.sqlstate == "42P01" and select["source"]["schema"] == "pg_temp", (sql, error))
            return dict(rule="temporary-source", sqlstate=error.sqlstate)
        require([(c.name, c.type_code) for c in command.description or []]
                == ([("QUERY PLAN", 25)] if explain else []), sql)
        require(command.statusmessage.split()[0] == ("EXPLAIN" if explain else "SELECT"), sql)
        created = not explain or bool(explain["options"])
        require(public(db) == ([(name, "r", "p")] if created else []), (sql, public(db)))
        rule = "cte" if query["ctes"] else "catalog" if select["source"] else "literal"
        count = None
        if created:
            table = psycopg.sql.Identifier("public", name)
            fields = attributes(db, table.as_string(db))
            rows, = db.execute(psycopg.sql.SQL("SELECT count(*) FROM {}").format(table)).fetchone()
            if not explain:
                require(command.statusmessage == f"SELECT {rows}", sql)
            if rule == "catalog":
                require(rows > 0, sql)
            else:
                count = rows
        else:
            # The plain plan projects a catalog attribute without registering a destination.
            source = select["source"]
            table = psycopg.sql.Identifier(source["schema"], source["name"])
            names = [item["expr"]["name"] for item in select["items"]]
            fields = attributes(db, table.as_string(db), names)
            require([a["name"] for a in fields] == names, sql)
        return dict(rule=rule, sqlstate=None, creates=created, sourceRows=count,
                    destination=dict(schema="public", name=name, fields=fields, withData=True))


def native(bins, rows):
    results = []
    with local_cluster(bins) as db:
        require(not public(db) and db.execute("SELECT pg_my_temp_schema()").fetchone() == (0,), "initial profile")
        for row in rows:
            pair = []
            for spelling in ("source", "canonical"):
                pair.append(observe(db, row[spelling], row["ast"]))
                require(not public(db) and db.execute("SELECT pg_my_temp_schema()").fetchone() == (0,),
                        ("creation escaped rollback", key(row)))
            require(pair[0] == pair[1], ("native destination round trip", key(row)))
            results.append(pair[0])
    return results


def compare(doc, work, reason, explain):
    require(doc["profile"] == PROFILE and doc["priorDiagnostic"]["code"] == reason
            and doc["destinationAnalysis"] == work, ("destination resolution", doc, work))
    conditions = " ".join(doc["externalConditions"])
    require(all(t in conditions for t in ("16.15", "sqlean_test", "no temporary namespace",
                                          "public schema is empty", "statement snapshot")), conditions)
    if work["sqlstate"]:
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + work["sqlstate"]
                and "catalogUnchanged" not in doc and not any(k.startswith("output") for k in doc)
                and "commandTag" not in doc and "destinationDescriptor" not in doc, doc)
        return
    require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
            and doc["typePrecision"] == "exact" and "outputCatalog" not in doc and "diagnostic" not in doc
            and doc["catalogUnchanged"] is not work["creates"]
            and doc["commandTag"] == ("EXPLAIN" if explain else "SELECT"), doc)
    if explain:
        require(doc["outputColumns"] == [dict(name="QUERY PLAN", type="text", nullable=False)]
                and doc["outputCollations"] == ["default"] and "destinationDescriptor" not in doc
                and doc["explainedDestination"] == (work["destination"] if work["creates"] else None), doc)
    else:
        require(doc["outputColumns"] == doc["outputCollations"] == [] and "explainedDestination" not in doc
                and doc["destinationDescriptor"] == work["destination"], doc)


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows = reviewed(binary, path)
    observations = native(args.local_bin.resolve(), rows)
    require(fingerprint(observations) == NATIVE, "changed PostgreSQL destination outcomes")
    decisions, profiles, direct = [], {}, 0
    for mode, schema in MODES.items():
        left, right = [typed(binary, path, [r[f] for r in rows], schema) for f in ("source", "canonical")]
        retained, pending = [], []
        states = Counter()
        for row, work, a, b in zip(rows, observations, left, right, strict=True):
            ident = key(row)
            require(a["source"] == row["source"] and a["canonical"] == b["canonical"] == row["canonical"]
                    and a["ast"] == b["ast"] == row["ast"] and a["static"] == b["static"],
                    ("destination round trip", ident, mode))
            doc = a["static"]
            decisions.append([mode, ident, doc])
            tiers(binary, path if schema else None, row, doc)
            direct += 4
            if mode == "rich":
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == row["open"]["explicit.outer"]
                        and "destinationAnalysis" not in doc, doc)
                retained.append([ident, doc])
            else:
                compare(doc, work, row["open"][mode + ".outer"], row["kind"] == "explainCommand")
                pending.append([ident, doc["priorDiagnostic"], doc.get("staticContract")])
                states[work["sqlstate"] or "00000"] += 1
        if mode == "rich":
            require(fingerprint(retained) == RICH, "prior report drift")
        else:
            require(fingerprint(pending) == OPEN[mode], ("prior obligation drift", mode))
        profiles[mode] = dict(retained=len(retained), resolved=len(pending), states=states)
    require(direct == 72 and digest(binary) == before, "destination replay incomplete")
    return dict(binarySha256=before, priorBinarySha256=PRIOR_BINARY, serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                nativeSha256=NATIVE, inputsSha256=INPUTS, openStatementsSha256=INDEX, pairs=len(rows),
                distinctStatements=len({r["statementSha256"] for r in rows}), decisionsSha256=fingerprint(decisions),
                profiles=profiles, assuranceChecks=direct, nativeCommands=2 * len(rows))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "destination pairs,", report["assuranceChecks"], "direct checks")
