#!/usr/bin/env python3
"""PostgreSQL 16.15 operator identities and family changes on an isolated stock catalog.

Pin both SQL forms and their ASTs before rollback execution. Compare exact
pg_operator rows, pg_opfamily and pg_opclass registrations, pg_amop/pg_amproc
members and dependencies, or the first PostgreSQL failure.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_initial_extension_opclass_cli as gin
import check_initial_extension_operator_cli as estimator
import check_initial_operator_ddl_cli as ddl
import check_initial_operators_cli as legacy
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

DEFINITIONS = {14, 15, 16, 18, 19, 20, 21, 24, 29, 33, 35, 37, 38, 42, 58, *range(64, 73), 76}
LOOKUPS = {13, 14, 19, 20, 28, 30}
COMMANDS = "89820e801d11cabd5ff685f816c3812a777c954372042750197d5611a08f5cc0"
TREES = "8106812d106fa6a774fd22689c76592a4fec623777d956d352aeb68e6df41496"
PRIOR = ["ad7c95459c4437f0937c6bba3ffe7c1aee490a50a36cd75b7f2e9e692321984e",
         "6683b90e708fff910c10f55ddb5f7217172af3d18f2b1eab646557c51522db68"]
NATIVE = "0d2f90ac4cd25af98aa7bcd636b58cf28eb925185ca91bb49f3ee37159078512"


def cases():
    rows = [ddl.CASES[i] for i in DEFINITIONS] + ddl.ADDITIONAL[:4]
    rows += [legacy.CASES[i][1:] for i in LOOKUPS]
    rows += [(sql, code) for _, sql, code, *_ in gin.CONTROLS[8:13]]
    rows += [(sql, code) for sql, code, _ in estimator.CONTROLS[4:7]]
    require(len({sql for sql, _ in rows}) == len(rows) == 43, "changed operator controls")
    return sorted(rows)


def reviewed(binary, path):
    rows = cases()
    fresh = typed(binary, path, [s for s, _ in rows], None)
    pairs = [(sql, doc["canonical"]) for (sql, _), doc in zip(rows, fresh, strict=True)]
    trees = [(sql, doc["ast"]) for (sql, _), doc in zip(rows, fresh, strict=True)]
    require(fingerprint(pairs) == COMMANDS and fingerprint(trees) == TREES, "unreviewed SQL or tree")
    return pairs, fresh


def signatures(db):
    return db.execute("""
        SELECT o.oid,oprnamespace::regnamespace::text,oprname,oprleft,oprright,oprresult,
               oprcode::oid,oprcom,oprnegate,oprrest::oid,oprjoin::oid,oprcanhash,oprcanmerge,oprowner
          FROM pg_operator o WHERE (oprleft=oprright AND oprleft IN(23,25) AND oprname IN('=','<>'))
          OR (oprleft=2277 AND oprright=2277 AND oprname='&&') ORDER BY oid
    """).fetchall()


def inventory(db):
    ddl.verify_snapshot(db)
    legacy.inventory(db)
    rows = signatures(db)
    require(rows == [
        (96, "pg_catalog", "=", 23, 23, 16, 65, 96, 518, 101, 105, True, True, 10),
        (98, "pg_catalog", "=", 25, 25, 16, 67, 98, 531, 101, 105, True, True, 10),
        (518, "pg_catalog", "<>", 23, 23, 16, 144, 518, 96, 102, 106, False, False, 10),
        (531, "pg_catalog", "<>", 25, 25, 16, 157, 531, 98, 102, 106, False, False, 10),
        (2750, "pg_catalog", "&&", 2277, 2277, 16, 2747, 2750, 0, 3817, 3818, False, False, 10),
    ], ("operator links changed", rows))
    require(db.execute("""
        SELECT oid,proname,proargtypes::text,prorettype,prokind,proretset,provolatile,
               proowner,has_function_privilege(oid,'execute') FROM pg_proc
         WHERE pronamespace='pg_catalog'::regnamespace
           AND (proname='eqsel' OR (proname='abs' AND proargtypes='23'::oidvector))
         ORDER BY oid
    """).fetchall() == [
        (101, "eqsel", "2281 26 2281 23", 701, "f", False, "s", 10, True),
        (1397, "abs", "23", 23, "f", False, "i", 10, True),
    ], "unexpected estimator or support function")
    require(db.execute("""
        SELECT f.oid,a.amopstrategy,a.amoplefttype,a.amoprighttype,a.amopopr
          FROM pg_opfamily f JOIN pg_amop a ON a.amopfamily=f.oid
         WHERE f.opfmethod=2742 AND f.opfname='array_ops' AND f.opfnamespace='pg_catalog'::regnamespace
         ORDER BY a.amopstrategy
    """).fetchall() == [(2745, i, 2277, 2277, op) for i, op in enumerate((2750, 2751, 2752, 1070), 1)],
            "expected anyarray GIN family")
    return rows


def alter(db, text, before):
    operand = 2277 if "anyarray" in text else 25 if "text" in text.lower() else 23
    row, = [r for r in before if r[3] == operand and r[2] != "<>"]
    modified = [r[:9] + (101,) + r[10:] if r == row else r for r in before]
    with db.transaction(force_rollback=True):
        db.execute(text, prepare=False)
        require(signatures(db) == modified, ("unexpected pg_operator change", text))
    require(signatures(db) == before, ("estimator escaped rollback", text))
    return "00000", None, dict(oid=row[0], operator=row[2], operandOids=[operand, operand],
                               before=row[9], after=101, join=row[10], implementation=row[6])


def native(bins, pairs):
    require(fingerprint(pairs) == COMMANDS, "unreviewed operator commands")
    changes = {s for s, *_ in estimator.CONTROLS[4:7]}
    records = []
    with local_cluster(bins) as db:
        initial = inventory(db)
        for pair, (sql, state) in zip(pairs, cases(), strict=True):
            first, second = (alter(db, text, initial) if sql in changes else ddl.observe(db, text)
                             for text in pair)
            require(first == second and first[0] == state, (pair, first, second, state))
            records.append(first)
        require(inventory(db) == initial, "modified operator catalog")
    return records


def previous(doc):
    prior = doc["priorDiagnostic"]
    if prior["code"] == "operator_object.catalog":
        suffix = "operator-aggregate-ddl"
    else:
        require(prior["code"] == "opfamily.catalog", (prior, doc))
        suffix = ("operator-family-definitions" if "operatorFamilyDefinitionState" in prior["message"]
                  else "operator-classes")
    old = dict(assurance="declarative", diagnostic=prior, evidence="none",
               profile=f"sqlean-pg16-{suffix}-v0.1", status="unsupported")
    if "staticContract" in doc:
        old["staticContract"] = doc["staticContract"]
    # The historical lookup fingerprint preserves the CLI's JSON field order.
    return dict(sorted(old.items()))


def confirm(compact, fresh):
    """Verify identical catalog evidence before comparing the earlier prerequisites."""
    detail = compact["standaloneOperator"]
    rule = ("lookup" if fresh["profile"] == "sqlean-pg16-operator-classes-v0.1" else
            "guarded-drop" if fresh["profile"] == ddl.OBJECT else "definition")
    code = fresh.get("diagnostic", {}).get("code")
    require(detail == dict(rule=rule, sqlstate=code and code.removeprefix("postgresql.")) and
            compact["externalConditions"], (detail, fresh))
    require({k: v for k, v in compact.items() if k not in {
        "externalConditions", "standaloneOperator", "priorDiagnostic", "staticContract"
    }} == {k: v for k, v in fresh.items() if k != "externalConditions"}, (compact, fresh))
    return previous(compact)


def check_result(doc, observed, text):
    state, _, effect = observed
    valid = state == "00000"
    require(doc["externalConditions"] and doc["status"] == ("valid" if valid else "invalid") and
            doc.get("diagnostic", {}).get("code") == (None if valid else "postgresql." + state),
            (text, doc, state))
    if not valid:
        require("addedOperatorFamilyRows" not in doc and "operatorEstimator" not in doc, doc)
    elif text.startswith("DROP "):
        row = doc.get("outputInitialObject") or doc.get("outputOperatorObject")
        require(effect == {"skipped": True} and doc["catalogUnchanged"] and row["skipped"], (text, doc))
    elif text.startswith("ALTER OPERATOR "):
        require(doc["operatorEstimator"] == effect and
                doc.get("catalogUnchanged", False) == (effect["before"] == effect["after"]), (text, doc))
    else:
        require(not doc.get("catalogUnchanged", False) and doc["addedOperatorFamilyRows"] == effect,
                (text, doc, effect))


def check(args, path):
    pairs, fresh = reviewed(args.binary, path)
    observations = native(args.local_bin, pairs)
    require(fingerprint(observations) == NATIVE, ("changed PostgreSQL results", fingerprint(observations)))
    texts, printed = zip(*pairs, strict=True)
    canonical = typed(args.binary, path, printed, None)
    compact = typed(args.binary, path, texts, {"tables": []})
    rendered = typed(args.binary, path, printed, {"tables": [], "rawModeVariables": []})
    path.write_text('{"tables":[]}')
    history, rows = [[], []], []
    for i, ((sql, form), observation) in enumerate(zip(pairs, observations, strict=True)):
        docs = [fresh[i], canonical[i], compact[i], rendered[i]]
        require(all(r["ast"] == fresh[i]["ast"] and r["canonical"] == form for r in docs) and
                fresh[i]["static"] == canonical[i]["static"] and compact[i]["static"] == rendered[i]["static"],
                ("operator rendering drift", sql))
        source, supplied = (r["static"] for r in docs[::2])
        record = dict(sqlSha256=sha(sql), canonicalSha256=sha(form), sqlstate=observation[0],
                      nativeRoutine=observation[1], effect=observation[2])
        for j, doc in enumerate((source, supplied)):
            check_result(doc, observation, sql)
            marker = doc.get("standaloneOperator")
            old = doc
            if marker is not None:
                old = previous(doc)
                if marker["rule"] in ("restriction", "gin"):
                    expected = "restriction" if "operatorEstimator" in doc else "gin"
                    require(marker == dict(rule=expected, sqlstate=None if observation[0] == "00000"
                                           else observation[0]), (sql, doc))
                else:
                    require(j == 1, (sql, doc))
                    confirm(doc, source)
            history[j].append((sql, old))
            record[("fresh", "explicit")[j]] = dict(rule=marker and marker["rule"], staticSha256=fingerprint(doc))
            if marker:
                checked = dict(doc, assurance="executable", status="rejected")
                if doc["status"] == "valid":
                    checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
                for text in (sql, form):
                    for tier, expected in (("contract", doc), ("checked", checked)):
                        reply = assurance(args.binary, text, tier, path if j else None)
                        require(reply == expected, ("operator tier", tier, text, reply, expected))
        rows.append(record)
    require(list(map(fingerprint, history)) == PRIOR, ("prior reports changed", list(map(fingerprint, history))))
    for key, count in (("fresh", 7), ("explicit", 42)):
        require(sum(row[key]["rule"] is not None for row in rows) == count, (key, count))
    for schema in ({"tables": [], "rawModeVariables": ["v"]},
                   {"tables": [{"name": "q", "columns": [{"name": "id", "type": "int"}]}]},
                   {"tables": [], "operatorFamilyDefinitionState": {}},
                   {"tables": [], "operatorObjectState": {}}):
        for doc in typed(args.binary, path, texts, schema):
            require("standaloneOperator" not in doc["static"], ("overrode supplied catalog", doc))
    return rows


def main():
    args = gin.arguments()
    with TemporaryDirectory() as tmp:
        rows = check(args, Path(tmp) / "empty.json")
    counts = {k: Counter(row[k]["rule"] for row in rows if row[k]["rule"]) for k in ("fresh", "explicit")}
    report = dict(serverVersion=160015, pairsSha256=COMMANDS, treesSha256=TREES, nativeSha256=NATIVE,
                  priorSha256=PRIOR, driverSha256=digest(Path(__file__)), binarySha256=digest(args.binary),
                  postgresSha256=digest(args.local_bin / "postgres"), counts=counts, records=rows)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"Verified {len(rows)} paired PostgreSQL operator commands. {counts}")


if __name__ == "__main__":
    main()
