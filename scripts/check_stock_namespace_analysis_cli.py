#!/usr/bin/env python3
"""Check independent catalog renames, namespace failures and type creation on PostgreSQL 16.15."""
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
INPUTS = "d815c37cb75ce98bb59b478110d1464701debf9a17aa93f3bf18ac57003cf35f"
PRIOR_BINARY = "079de68f80a4cc165c0291cbdef3451dca329d14441d4ed6b4fb6e78b3b2138d"
PRIOR = {
    "fresh": (3, "9066b1d7bbbf1fe795fc2eb65ace608a2ab318c6776741e061f5ce9b6e7921dc"),
    "rich": (14, "62b84dfd83e80123d0bf56bb4bbf567386b9165c1c06728633065bc6a51e4d40"),
}
OPEN = {
    "fresh": (11, "23110a0ed77b9b39e479df9e28b3f99b1a9b803741dd7b59cb50875334f2a5cb"),
    "explicit": (14, "d66005acc96cfabe711908329a19a4df66ee1b3957b47aac09c0ce0bb286b4a7"),
}
NATIVE = "1e47668fbb6b342dc03235a8e673b7ff28167d5fb4d2fdbc382b36915fe55750"
PROFILE = "sqlean-pg16-initial-namespace-v0.1"
MODES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["x"]}}
RULES = dict(objectRename="rename", schemaMove="move", enumDDL="create-enum",
             typeDefinition="create-domain", textSearch="mapping")


def key(row):
    return f"{row['sqlSha256']}:{row['ordinal']}"


def reviewed(binary, path):
    index = BASE / "open-statements.json"
    require(digest(index) == INDEX, "changed prior inventory")
    prior = json.loads(index.read_bytes())
    rows = [r for r in prior["records"] if r["kind"] in RULES]
    pairs = [(key(r), r["source"], r["canonical"]) for r in rows]
    require(prior["binarySha256"] == PRIOR_BINARY and len(rows) == len(set(map(key, rows))) == 14
            and fingerprint(pairs) == INPUTS, "unreviewed namespace statements")
    for spelling in ("source", "canonical"):
        docs = typed(binary, path, [r[spelling] for r in rows], None)
        for row, doc in zip(rows, docs, strict=True):
            require(sha(row["source"]) == row["statementSha256"] and fingerprint(doc["ast"]) == row["astSha256"]
                    and doc["canonical"] == row["canonical"] and row["kind"] in doc["ast"],
                    ("changed namespace statement", key(row)))
    return rows


def addresses(db):
    """Observe names by stable OID. Ignore allocated temporary namespace names."""
    result = {}
    for catalog, name in [("pg_namespace", "nspname"), ("pg_type", "typname"), ("pg_proc", "proname"),
                          ("pg_language", "lanname"), ("pg_class", "relname")]:
        guard = " WHERE nspname !~ '^pg_(toast_)?temp_[0-9]+$'" if catalog == "pg_namespace" else ""
        for oid, value in db.execute(f"SELECT oid, {name} FROM pg_catalog.{catalog}{guard}"):
            result[catalog, oid] = value
    return result


def creation(db, added, rule):
    """Validate both directions of the type/array link before erasing allocated OIDs."""
    require(len(added) == 2 and {k[0] for k in added} == {"pg_type"}, added)
    query = """
        SELECT t.oid, a.oid, n.nspname, n.oid=pg_my_temp_schema(), t.typname, a.typname,
               pg_get_userbyid(t.typowner), t.typtype, t.typbasetype, pg_type_is_visible(t.oid),
               ARRAY(SELECT enumlabel FROM pg_enum WHERE enumtypid=t.oid ORDER BY enumsortorder)
        FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
        JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid AND a.typnamespace=t.typnamespace
          AND a.typowner=t.typowner AND a.typtype='b'
        WHERE t.oid=ANY(%s::oid[])
    """
    item, = db.execute(query, ([oid for _, oid in added],)).fetchall()
    oid, array_oid, schema, temp, name, array, owner, kind, base, visible, labels = item
    require({("pg_type", oid), ("pg_type", array_oid)} == added, added)
    if rule == "create-enum":
        require(temp and kind == "e" and not base and visible, item)
        schema = "pg_temp"
    else:
        require(rule == "create-domain" and kind == "d" and not temp and schema == "public"
                and base == 23 and not labels and not visible, item)
    return dict(schema=schema, name=name, array=array, owner=owner, baseOid=base or None, labels=labels)


def observe(db, sql, rule, before):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            command = db.execute(sql, prepare=True)
        except psycopg.Error as error:
            require(error.sqlstate, (sql, error))
            return dict(rule=rule, sqlstate=error.sqlstate, changes=[], created=None)
        after = addresses(db)
        require(before.keys() <= after.keys(), ("unexpected removal", sql))
        added = after.keys() - before.keys()
        changes = [dict(catalog=c, oid=o, before=before[c, o], after=after[c, o])
                   for c, o in sorted(before) if before[c, o] != after[c, o]]
        created = None
        if rule == "rename":
            require(command.statusmessage.startswith("ALTER ") and not added and changes, (sql, changes, added))
            if changes[0]["catalog"] == "pg_type":
                first, second = changes
                require(db.execute("SELECT typarray FROM pg_type WHERE oid=%s", (first["oid"],)).fetchone()
                        == (second["oid"],), changes)
        else:
            require(not changes and command.statusmessage in ("CREATE TYPE", "CREATE DOMAIN"), sql)
            created = creation(db, added, rule)
        return dict(rule=rule, sqlstate=None, changes=changes, created=created)


def native(bins, rows):
    results = []
    with local_cluster(bins) as db:
        before = addresses(db)
        require(db.execute("SHOW allow_system_table_mods").fetchone() == ("off",), "system catalogs writable")
        for row in rows:
            pair = []
            for spelling in ("source", "canonical"):
                result = observe(db, row[spelling], RULES[row["kind"]], before)
                require(addresses(db) == before and db.execute("SELECT pg_my_temp_schema()").fetchone() == (0,),
                        ("namespace escaped rollback", key(row)))
                pair.append(result)
            require(pair[0] == pair[1], ("native namespace round trip", key(row)))
            results.append(pair[0])
    return results


def compare(doc, work, reason):
    if reason:
        require(doc["profile"] == PROFILE and doc["priorDiagnostic"]["code"] == reason
                and doc["namespaceAnalysis"] == work, ("namespace resolution", doc, work))
        conditions = " ".join(doc["externalConditions"])
        require(all(t in conditions for t in ("16.15", "sqlean_test", "allow_system_table_mods off",
                                              "pg_temp", "empty public schema")), conditions)
    else:
        require("namespaceAnalysis" not in doc and work["sqlstate"], ("earlier rejection replaced", doc))
    if work["sqlstate"]:
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + work["sqlstate"]
                and "catalogUnchanged" not in doc and not any(k.startswith("output") for k in doc), doc)
    else:
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["outputColumns"] == doc["outputCollations"] == [] and doc["typePrecision"] == "exact"
                and "outputCatalog" not in doc and "diagnostic" not in doc
                and doc["catalogUnchanged"] is False and bool(work["changes"]) != bool(work["created"]), doc)


def tiers(binary, path, row, doc):
    checked = dict(doc, assurance="executable", status={
        "valid": "checked", "invalid": "rejected", "unsupported": "unsupported"}[doc["status"]])
    if doc["status"] == "valid":
        checked.update(typePrecision="family", evidence="checker-acceptance")
    for form in ("source", "canonical"):
        for tier, want in (("contract", doc), ("checked", checked)):
            got = assurance(binary, row[form], tier, path)
            require(got == want, ("assurance drift", key(row), form, tier, got, want))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows = reviewed(binary, path)
    observations = native(args.local_bin.resolve(), rows)
    require(fingerprint(observations) == NATIVE, "changed PostgreSQL namespace outcomes")
    decisions, profiles, resolved, direct = [], {}, set(), 0
    for mode, schema in MODES.items():
        left, right = [typed(binary, path, [r[f] for r in rows], schema) for f in ("source", "canonical")]
        retained, pending = [], []
        states = Counter()
        for row, work, a, b in zip(rows, observations, left, right, strict=True):
            ident = key(row)
            require(a["source"] == row["source"] and a["canonical"] == b["canonical"] == row["canonical"]
                    and a["ast"] == b["ast"] and fingerprint(a["ast"]) == row["astSha256"]
                    and a["static"] == b["static"], ("namespace round trip", ident, mode))
            doc = a["static"]
            decisions.append([mode, ident, doc])
            tiers(binary, path if schema else None, row, doc)
            direct += 4
            reason = row["open"].get(mode + ".outer")
            if mode == "rich":
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == row["open"]["explicit.outer"]
                        and "namespaceAnalysis" not in doc, doc)
            else:
                compare(doc, work, reason)
            if reason:
                resolved.add(ident)
                pending.append([ident, doc["priorDiagnostic"], doc.get("staticContract")])
                states[work["sqlstate"] or "00000"] += 1
            else:
                retained.append([ident, doc])
        if mode in PRIOR:
            require((len(retained), fingerprint(retained)) == PRIOR[mode], ("prior report drift", mode))
        if mode in OPEN:
            require((len(pending), fingerprint(pending)) == OPEN[mode], ("prior obligation drift", mode))
        profiles[mode] = dict(retained=len(retained), resolved=len(pending), states=states)
    require(len(resolved) == 14 and direct == 168 and digest(binary) == before, "namespace replay incomplete")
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
    print(report["pairs"], "namespace pairs,", report["assuranceChecks"], "direct checks")
