#!/usr/bin/env python3
"""Compare the remaining role edits with a private PostgreSQL 16.15 cluster.

Both spellings of every statement, including synthetic password fixtures,
are pinned before replay. Each command runs in its own rolled-back transaction.
The role inventory exposes only whether a password is absent.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_roles_cli import INITIAL, PROFILE as ROLE_PROFILE, check_initial, comparable, inventory
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-query-analysis"
INDEX = "16105c93f004b0ee7a46fd6f8b73b9c8eb162cd3a3894f367d96c538090eac60"
INPUTS = "f49c8feeac302405aeda189d092a885656ed3d2544e72e211c8f4b8d13b35563"
NATIVE = "b9246951f08454d49fad4b69190246704be42d8d809a46fb7405c87da4c7219f"
PRIOR_BINARY = "a092a7050ceff39fed345da49a27bf7aa1773dbca38d007dbd179929aafa4efb"
PRIOR = {
    "fresh": (9, "45eb8271cff6d5d7ce627164901265569cd68690dbec1a7cc4035c53549077fe"),
    "explicit": (2, "4d42f8306df2cd64dcc3aafbceb55a399010205042b3f44b086307a16cdb3c41"),
    "rich": (22, "cebefd3c061632e79c6b284f24ee686a09cfd91e08ea0cddbb77b75dc27dc4cd"),
}
OPEN = {
    "fresh": (13, "daaba50bd2bb457a722fae1ab95b2eaba043e731e28814d45232a0ed7e4810f1"),
    "explicit": (20, "c84b3284881edcf9158583cfa81ad842280eea87c8565b96ed1c29aa8f3483c1"),
}
PROFILE = "sqlean-pg16-initial-role-settings-v0.1"
MODES = {"fresh": None, "explicit": {"tables": []},
         "rich": {"tables": [dict(name="witness_1", columns=[dict(name="i", type="int")])]}}
SESSION = """SELECT current_user, session_user, current_database(), current_setting('role'),
    current_setting('application_name'), current_setting('work_mem'), current_setting('client_encoding'),
    current_setting('xmloption'), current_setting('enable_seqscan'), current_setting('random_page_cost'),
    current_setting('extra_float_digits'), current_setting('password_encryption')"""
DISPLAYS = ("sqlean_test", "sqlean_test", "postgres", "none", "", "4MB", "UTF8", "content",
            "on", "4", "1", "scram-sha-256")


def key(r):
    return f"{r['sqlSha256']}:{r['ordinal']}"


def population():
    path = BASE / "open-statements.json"
    require(digest(path) == INDEX, "changed role statement inventory")
    index = json.loads(path.read_bytes())
    rows = [r for r in index["records"] if r["kind"] == "roleDDL"]
    pairs = [(key(r), r["source"], r["canonical"]) for r in rows]
    require(index["binarySha256"] == PRIOR_BINARY and len(rows) == 22 and fingerprint(pairs) == INPUTS,
            "unreviewed role statements or prior parser")
    for r in rows:
        require(sha(r["source"]) == r["statementSha256"] and r["open"]
                and r["open"].keys() <= {"fresh.outer", "explicit.outer"}
                and set(r["open"].values()) == {"role.catalog"}, ("role inventory drift", key(r)))
    return rows


def observe(db, sql):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            cursor = db.execute(sql, prepare=True)
        except psycopg.Error as exc:
            return dict(rule="error", sqlstate=exc.sqlstate, setting=None)
        require(cursor.statusmessage == "ALTER ROLE" and db.execute(SESSION).fetchone() == DISPLAYS,
                ("unexpected tag or session change", sha(sql)))
        after = inventory(db)
        catalog = after["roleCatalog"]
        rows = catalog["settings"]["rows"]
        self, = [r for r in catalog["entries"] if r["name"] == "sqlean_test"]
        setting = None
        if rows:
            row, = rows
            item, = row["values"]
            setting = dict(role=row["role"], database=row["database"], name=item["name"], value=item["value"])
            rule = "store"
            rows.clear()
        elif not self["passwordFree"]:
            # The test values change only this Boolean in the observed projection.
            # No authentication fact is requested from the static certificate.
            rule = "credential"
            self["passwordFree"] = True
        else:
            rule = "reset"
        require(fingerprint(after) == INITIAL, ("unexpected collateral role change", sha(sql)))
        return dict(rule=rule, sqlstate="00000", setting=setting)


def native(bins, rows):
    results = []
    with local_cluster(bins.resolve()) as db:
        check_initial(db)
        require(db.execute(SESSION).fetchone() == DISPLAYS, "unexpected bootstrap displays")
        for r in rows:
            pair = []
            for form in ("source", "canonical"):
                pair.append(observe(db, r[form]))
                check_initial(db)
            require(pair[0] == pair[1], ("native role round trip", key(r)))
            results.append(pair[0])
    return results


def compare(doc, expected, ident):
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative"
            and doc["priorDiagnostic"]["code"] == "role.catalog" and doc["roleSettings"] == expected,
            ("role effect", ident))
    conditions = " ".join(doc["externalConditions"])
    require(all(fact in conditions for fact in ("16.15", "sqlean_test", "no pg_db_role_setting rows",
                                               "application_name", "UTF8", "4MB", "password handling")),
            ("bootstrap assumptions", ident))
    if expected["rule"] == "error":
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + expected["sqlstate"]
                and "catalogUnchanged" not in doc and not any(k.startswith("output") for k in doc),
                ("role refusal", ident))
    else:
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["catalogUnchanged"] is (expected["rule"] == "reset")
                and doc["outputColumns"] == doc["outputCollations"] == [] and doc["typePrecision"] == "exact"
                and "diagnostic" not in doc and "outputCatalog" not in doc, ("role acceptance", ident))


def stock_controls(binary, path, queries, docs, expected):
    """Check the new compact result and retain the prior obligation on a supplied table."""
    from check_role_prerequisites_cli import paired
    from check_role_transitions_cli import previous

    _, supplied = paired(binary, path, MODES["rich"], queries)
    for i, (query, doc, prior, want) in enumerate(zip(queries, docs, supplied, expected, strict=True)):
        require(prior["status"] == "unsupported" and prior["diagnostic"]["code"] == "role.catalog"
                and prior["staticContract"]["kind"] == "role-resolution" and "roleAction" not in prior,
                ("lost supplied role guard", i))
        if isinstance(want, str):
            # Preserve an earlier decision under its original profile.
            require(fingerprint(doc) == want and previous(doc) == prior, ("earlier role control", i))
        else:
            compare(doc, want, sha(query))
            require(prior == dict(previous(doc), profile=ROLE_PROFILE) and doc["priorDiagnostic"] == prior["diagnostic"],
                    ("changed role control prerequisite", i))
    return supplied


def stored(name, value):
    return dict(rule="store", sqlstate="00000", setting=dict(role="sqlean_test", database=None, name=name, value=value))


def retained_result(doc, expected, ident):
    require("roleSettings" not in doc, ("earlier decision replaced", ident))
    if expected["rule"] == "error":
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + expected["sqlstate"],
                ("earlier refusal", ident))
        return
    require(doc["status"] == "valid", ("earlier acceptance", ident))
    value = expected["setting"]
    if "roleTransition" in doc:
        row, = doc["roleTransition"]["edits"]["defaults"]
        pair, = row["values"]
        require(value == dict(role=row["role"], database=row["database"], name=pair[0], value=pair[1]),
                ("earlier role edit", ident))
    else:
        after = comparable(doc["outputCatalog"])
        rows = after["roleCatalog"]["settings"]["rows"]
        if value:
            row, = rows
            item, = row["values"]
            require(value == dict(role=row["role"], database=row["database"], name=item["name"], value=item["value"]),
                    ("earlier setting", ident))
            rows.clear()
        require(fingerprint(after) == INITIAL and doc["catalogUnchanged"] is (value is None),
                ("earlier role catalog", ident))


def tiers(binary, path, r, doc):
    checked = dict(doc, assurance="executable", status="rejected")
    if doc["status"] == "valid":
        checked.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    for form in ("source", "canonical"):
        for tier, want in (("contract", doc), ("checked", checked)):
            got = assurance(binary, r[form], tier, path)
            require(got == want, ("assurance drift", key(r), form, tier))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows = population()
    observations = native(args.local_bin, rows)
    require(fingerprint(observations) == NATIVE, "native role results changed")
    decisions, resolved, profiles, direct = [], set(), {}, 0
    for mode, schema in MODES.items():
        left, right = [typed(binary, path, [r[f] for r in rows], schema) for f in ("source", "canonical")]
        retained, pending = [], []
        rules, states = Counter(), Counter()
        for r, expected, a, b in zip(rows, observations, left, right, strict=True):
            ident = key(r)
            require(a["source"] == r["source"] and a["canonical"] == b["canonical"] == r["canonical"]
                    and a["ast"] == b["ast"] and fingerprint(a["ast"]) == r["astSha256"]
                    and a["static"] == b["static"], ("role round trip", ident, mode))
            doc = a["static"]
            decisions.append([mode, ident, doc])
            if mode != "rich":
                tiers(binary, path if schema else None, r, doc)
                direct += 4
            if mode + ".outer" not in r["open"]:
                retained.append([ident, doc])
                if mode != "rich":
                    retained_result(doc, expected, ident)
                continue
            compare(doc, expected, ident)
            pending.append([ident, doc["priorDiagnostic"], doc.get("staticContract")])
            resolved.add(ident)
            states[expected["sqlstate"]] += 1
            rules[expected["rule"]] += 1
        require((len(retained), fingerprint(retained)) == PRIOR[mode], ("changed earlier role report", mode))
        if mode in OPEN:
            require((len(pending), fingerprint(pending)) == OPEN[mode], ("changed role obligations", mode))
        profiles[mode] = dict(retained=len(retained), resolved=len(pending), states=states, rules=rules)
    require(len(resolved) == 22 and direct == 176 and digest(binary) == before, "incomplete role check")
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
    print(report["pairs"], "role pairs,", report["assuranceChecks"], "direct checks")
