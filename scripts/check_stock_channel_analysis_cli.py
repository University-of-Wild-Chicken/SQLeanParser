#!/usr/bin/env python3
"""PostgreSQL 16.15 COPY descriptor checks for the stock catalog.

Native COPY runs exclusively over STDOUT. For an external channel, use
EXPLAIN on a fixed internal SELECT and a separate, fixed protocol control.
No file or program request is ever submitted to the server.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_copy_targets_cli import observe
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
INPUTS = "9e5c897d038b732a2d8e02b19decc9393ac7f575d01656d3f6da875d79cac035"
NATIVE = "b10db825c5c23ad0b3f73511609088854867b315bdc86668f7034c426604e082"
PROFILE = "sqlean-pg16-stock-channel-analysis-v0.1"
MODES = {"fresh": None, "explicit": {"tables": []},
         "rich": {"tables": [dict(name="witness_1", columns=[dict(name="a", type="int")])]}}
PRIOR = {
    "fresh": (5, "35c473c9ae6813f1fec70e0de5550a608b87b637cfb4b4a8ab0715971424cddd"),
    "explicit": (0, "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945"),
    "rich": (9, "b824bd374cc73091a00b57b1b3f35dafae763eda86d540cbc58100897900c042"),
}
OPEN = {
    "fresh": (4, "c62dbed124eb219d715636771255e71ab6142d49ee6b576695d293107685c032"),
    "explicit": (9, "a7cec0fad5118399e374d51f319167bea053c18de42b595f3e7fda07ed8d6c4d"),
}


def key(r):
    return f"{r['sqlSha256']}:{r['ordinal']}"


def population():
    path = BASE / "open-statements.json"
    require(digest(path) == INDEX, "changed COPY inventory")
    index = json.loads(path.read_bytes())
    rows = [r for r in index["records"] if r["kind"] == "copyCommand"]
    pairs = [(key(r), r["source"], r["canonical"]) for r in rows]
    require(index["binarySha256"] == PRIOR_BINARY and len(rows) == 9 and fingerprint(pairs) == INPUTS,
            "unreviewed COPY commands or prior parser")
    for r in rows:
        require(sha(r["source"]) == r["statementSha256"] and "explicit.outer" in r["open"]
                and r["open"].keys() <= {"fresh.outer", "explicit.outer"}
                and set(r["open"].values()) == {"copy.catalog"}, ("COPY inventory", key(r)))
    return rows


def attributes(db):
    require(db.execute("""
        SELECT current_setting('server_version_num')='160015' AND current_user='sqlean_test'
          AND current_database()='postgres' AND current_schemas(true)=ARRAY['pg_catalog','public']::name[]
          AND pg_my_temp_schema()=0 AND NOT EXISTS(SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)
          AND pg_has_role('pg_write_server_files','USAGE') AND pg_has_role('pg_execute_server_program','USAGE')
          AND has_table_privilege('pg_catalog.pg_class','SELECT')
          AND (SELECT relkind='r' AND NOT relrowsecurity FROM pg_class WHERE oid='pg_class'::regclass)
    """).fetchone() == (True,), "unreviewed COPY catalog or privilege context")
    rows = db.execute("""
        SELECT attname,atttypid,format_type(atttypid,atttypmod),NOT attnotnull,c.collname
        FROM pg_attribute a LEFT JOIN pg_collation c ON a.attcollation=c.oid
        WHERE attrelid='pg_catalog.pg_class'::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum
    """).fetchall()
    require(len(rows) == 33, "changed pg_class projection")
    attrs = [dict(name=n, oid=o, nullable=b, collation=c) for n, o, t, b, c in rows]
    labels = {"integer": "int32", "boolean": "bool"}
    columns = [dict(name=n, type=labels.get(t, t), nullable=b) for n, o, t, b, c in rows]
    return attrs, columns


def options(csv):
    return dict(defaultMarker=None, delimiter="," if csv else "\t", encoding="UTF8",
                escape='"' if csv else None, forceNotNull=[], forceNull=[], forceQuote=[],
                forceQuoteAll=False, format="csv" if csv else "text", freeze=False, header="off",
                nullMarker="" if csv else "\\N", quote='"' if csv else None)


def projection(db, cmd):
    """Only use the pinned query and options to select fixed native controls."""
    channel, = cmd["endpoint"]
    q = cmd["subject"]["statement"]["body"]["query"]["value"]
    items = q["body"]["select"]["items"]
    require(channel in ("file", "program") and
            (not items or len(items) == 1 and items[0]["expr"]["value"] == {"int": {"value": 1}}),
            "unknown static projection")
    csv = bool(cmd["options"])
    require(not csv or cmd["options"] == [["format", {"scalar": {"value": {"text": {"value": "csv"}}}}]],
            "unknown option")
    query = "SELECT 1" if items else "SELECT"
    plan = db.execute("EXPLAIN (VERBOSE, FORMAT JSON, COSTS OFF) " + query).fetchone()[0][0]["Plan"]
    require(plan["Node Type"] == "Result" and plan.get("Output", []) == (["1"] if items else []), plan)
    sibling = "COPY (" + query + ") TO STDOUT" + (" WITH (FORMAT csv)" if csv else "")
    require(observe(db, sibling) == "00000", sibling)
    facts = dict(channel=channel, columnCount=len(items), rule="literal-query", scope="static-projection")
    columns = [dict(name="?column?", type="int32", nullable=False)] if items else []
    return facts, columns, options(csv)


def native(bins, rows, documents):
    observations = []
    with local_cluster(bins.resolve()) as db:
        attrs, cols = attributes(db)
        for r, doc in zip(rows, documents, strict=True):
            require(fingerprint(doc["ast"]) == r["astSha256"], ("changed COPY AST", key(r)))
            cmd = doc["ast"]["copyCommand"]["cmd"]
            require(cmd["fromInput"] is False and cmd["predicate"] is None, key(r))
            if cmd["endpoint"] != "stdout":
                observations.append(projection(db, cmd))
                continue
            target = cmd["subject"]["relation"]["id"]
            require(not cmd["options"] and not cmd["subject"]["relation"]["columns"], target)
            # observe also rejects non-protocol COPY text before dispatch.
            a, b = [observe(db, r[form]) for form in ("source", "canonical")]
            require(a == b and a in ("00000", "42P01"), ("protocol COPY", key(r), a, b))
            if a == "42P01":
                observations.append((dict(rule="missing-relation", sqlstate=a, **target), None, None))
            else:
                require(target["name"] == "pg_class", target)
                facts = dict(channel="protocol", columnCount=len(cols), scope="static-projection",
                             rule="catalog-heap", schema="pg_catalog", name="pg_class", attributes=attrs)
                observations.append((facts, cols, options(False)))
    return observations


def compare(doc, obs, changed):
    facts, columns, opts = obs
    if changed:
        require(doc["profile"] == PROFILE and doc["assurance"] == "declarative"
                and doc["channelAnalysis"] == facts and doc["priorDiagnostic"]["code"] == "copy.catalog",
                ("channel evidence", facts, doc))
        assumptions = " ".join(doc["externalConditions"])
        require(all(x in assumptions for x in ("16.15", "sqlean_test", "empty public schema", "External I/O",
                                              "program execution", "outside this contract")),
                ("external conditions", doc))
    if columns is None:
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42P01"
                and doc["evidence"] == "none" and not {"copyColumns", "copyOptions", "outputColumns"} & doc.keys(),
                ("missing COPY relation", doc))
    else:
        require(doc["status"] == "valid" and doc["catalogUnchanged"] and doc["typePrecision"] == "exact"
                and doc["copyColumns"] == columns and doc["copyOptions"] == opts
                and doc["outputColumns"] == doc["outputCollations"] == [] and "diagnostic" not in doc
                and doc["evidence"] == "declarative-derivation", ("COPY descriptor", obs, doc))


def denied(binary, path, rows, observations):
    env = dict(tables=[], copyState=dict(database="postgres", readFiles=False, writeFiles=False,
                                         runPrograms=False, relations=[]))
    ext = [r for r, obs in zip(rows, observations, strict=True) if obs[0]["rule"] == "literal-query"]
    for form in ("source", "canonical"):
        docs = [a["static"] for a in typed(binary, path, [r[form] for r in ext], env)]
        require(len(docs) == 5 and all(d["status"] == "invalid" and d["diagnostic"]["code"] == "postgresql.42501"
                                      and "channelAnalysis" not in d for d in docs)
                and fingerprint(docs) == "b5797eee2915a351faaa8144d0423a147cf0d91ef9f35dff44dd0e98224a18f9",
                ("supplied endpoint denial", docs))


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
    fresh = typed(binary, path, [r["source"] for r in rows], None)
    observations = native(args.local_bin, rows, fresh)
    require(fingerprint(observations) == NATIVE, "changed stock descriptor or protocol controls")
    profiles, decisions, resolved, direct = {}, [], set(), 0
    for mode, schema in MODES.items():
        left = fresh if mode == "fresh" else typed(binary, path, [r["source"] for r in rows], schema)
        right = typed(binary, path, [r["canonical"] for r in rows], schema)
        retained, pending = [], []
        rules = Counter()
        for r, obs, a, b in zip(rows, observations, left, right, strict=True):
            ident = key(r)
            require(a["source"] == r["source"] and a["canonical"] == b["canonical"] == r["canonical"]
                    and a["ast"] == b["ast"] and fingerprint(a["ast"]) == r["astSha256"]
                    and a["static"] == b["static"], ("statement drift", ident, mode))
            doc = a["static"]
            decisions.append([mode, ident, doc])
            if mode == "rich":
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "copy.catalog"
                        and "channelAnalysis" not in doc, ("supplied inventory lost", ident))
                retained.append([ident, doc])
                continue
            changed = mode + ".outer" in r["open"]
            compare(doc, obs, changed)
            tiers(binary, path if schema else None, r, doc)
            direct += 4
            if not changed:
                retained.append([ident, doc])
                continue
            pending.append([ident, doc["priorDiagnostic"], doc.get("staticContract")])
            resolved.add(ident)
            rules[obs[0]["rule"]] += 1
        require((len(retained), fingerprint(retained)) == PRIOR[mode], ("retained COPY drift", mode))
        if mode in OPEN:
            require((len(pending), fingerprint(pending)) == OPEN[mode], ("changed COPY obligations", mode))
        profiles[mode] = dict(retained=len(retained), resolved=len(pending), rules=rules)
    denied(binary, path, rows, observations)
    require(len(resolved) == 9 and direct == 72 and digest(binary) == before, "incomplete channel check")
    return dict(binarySha256=before, priorBinarySha256=PRIOR_BINARY, serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                nativeSha256=NATIVE, inputsSha256=INPUTS, openStatementsSha256=INDEX,
                decisionsSha256=fingerprint(decisions), profiles=profiles, pairs=len(rows), assuranceChecks=direct,
                protocolPairs=4, externalDescriptors=5, externalExecutions=0, suppliedDenials=5)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "COPY pairs,", report["assuranceChecks"], "direct checks, no external execution")
