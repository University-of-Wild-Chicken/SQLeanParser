#!/usr/bin/env python3
"""Check pg_class prerequisites of PostgreSQL 16.15 renames, comments and labels."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import probes
from check_security_label_cli import build_provider
from check_vendored_postgresql_cli import collect


MATCH = re.compile(
    r"(?:alter\s+(?:index|trigger|policy|rule|table|sequence|(?:materialized\s+)?view|foreign\s+table)\b.*?\brename\b"
    r"|security\s+label\b"
    r"|comment\s+on\s+(?:column|index|trigger|policy|rule|table|sequence|constraint|(?:materialized\s+)?view|foreign\s+table)\b)",
    re.I | re.S)
EMPTY = {"tables": []}
RENAME = "rename.missing_relation"
LABEL = "security_label.missing_relation"
COMMENT = "comment.missing_relation"
PARENT = "object_address.missing_relation"
DETAILS = {
    RENAME: ("rename-prerequisites", "closed-rename-target"),
    LABEL: ("security-label-prerequisites", "closed-label-target"),
    COMMENT: ("comment-prerequisites", "closed-comment-target"),
    PARENT: ("object-address-prerequisites", "closed-object-parent"),
}
# The first digest covers IDs, source and rendered SQL before native dispatch.
# The others cover prior judgments, retained judgments, lookup paths, native
# SQLSTATEs without providers and native label SQLSTATEs with the dummy provider.
SOURCE = (
    "c7ee07d16b11dea2e3e248d9581c0cfb864f6a6863c4cfa120efca061296fc19",
    "b5563bcbcada90246b5742a3e27e8edd65fba1b651bfc4807c8aedf8b496e333",
    "e8f7e2ca9450e4fd9bc978631e821b0903fdc69133d3b6f56a7948eeccd4407f",
    "9d6b256d77a432573c1a686b4245bd0f3065599e79d54a359abed56e79689525",
    "976f905daa93c15f00455a4d5c0a15ea65c7ecc6542f9e60fb4f69f287e68cb1",
    "3c618f422af878f4f7573b840e63b3d7a5bf8d765612aed90a8517900d84f0ea",
)
GENERATED = (
    "f5d37ffcf345ebfa811e63ad3d0cbef12e30b7b615a1113532c22bb757a26ac1",
    "a94077336b1a78d803dffafa7c1f78cabe24a5c582faa99329926223cdda7031",
    "f2ad276336a038edac747076ecb554eb1bfa8900497bdce2a794618f481acbed",
    "6d0e2d605f268564f6a14bedd728898d0d1c812fe5555f625fff530fd1acc2e4",
    "afbe16e1af25e6cdb632a6d2e1c6c7eaa21320bc2460dba9280857d518025f56",
    "f401a3a21de798ea9e002af736e7b2b709a70dc956605b23734981a1af182f09",
)
# None denotes a guarded skip, the other cases exclude writes.
UPSTREAM = {
    None: [0, 1, 4, 5, 32, 33, 248, 249],
    RENAME: [2, 3, *range(6, 19), *range(20, 25), *range(26, 32), 34, 35, 40, 48, 49, *range(52, 60),
             64, 74, 75, 90, 96, 98, 99, 253, 254, *range(264, 272)],
    COMMENT: [*range(100, 114), *range(133, 147), *range(151, 160), *range(164, 168), 272, 273, *range(278, 282)],
    PARENT: [*range(114, 122), 124, *range(129, 133), *range(147, 151), *range(160, 164), 274, 275, 276],
    LABEL: [170, 171, 173, 174, *range(176, 186), *range(187, 191), 192, *range(213, 242)],
}
PAIRS = {
    None: [*range(402, 423, 2), 4256, 4266, 4269, 4270, 4274, 4278, 4280, 4283, 4284],
    COMMENT: [52, *range(2984, 2989), 2996, 2997, 2998],
    PARENT: [279, 281, 3023, 3024, *range(3027, 3031)],
    LABEL: [128, 3064, 3065, 3066, 3067, 3069, 3077, 3078, 3080, 3124],
}


def corpus():
    commit, _, sources, _ = collect()
    commands = sorted(q for q in sources if MATCH.match(q))
    require(commit == COMMIT and len(commands) == 284 and
            digest(commands) == "fdd94b9ded81738a3b1930f6bb51f86fbcde4239babc3d011b67120577fe253c",
            "unreviewed object SQL")
    # The PostgreSQL raw parser rejects two of these upstream commands.
    texts = [q for i, q in enumerate(commands) if i not in {256, 266}]
    require(len(texts) == 282 and
            digest(texts) == "949ff2d7e9243f3636fffa3c3ff15cedda7fc62591009f81badb87038fa12579",
            "unreviewed object target corpus")
    return texts


def changed():
    texts = corpus()
    return {texts[i]: ("invalid" if reason else "valid", reason)
            for reason, indices in UPSTREAM.items() for i in indices}


def inspect(row, reason, target=None):
    kind, refutation = DETAILS[reason or RENAME]
    plan = row["staticContract"]
    require(plan["kind"] == kind and plan["stage"] == "catalog-check" and
            plan["resolution"] == "closed-relations" and plan["status"] == row["status"] and
            plan["conditions"] == row["externalConditions"] and plan["conditions"] and
            plan["obligations"] == [] and plan["obstruction"] == code(row) == reason and
            not {"outputCommentState", "outputRenameCatalog", "outputDescriptions", "commentAddress",
                 "labelAddress", "descriptionChange", "outputSecurityLabels"} & row.keys(), row)
    if reason is None:
        require(row["status"] == "valid" and row["catalogUnchanged"] and row["skipped"] and
                plan["ifRelationExists"] and "refutation" not in row and row["outputColumns"] == [] and
                len(plan["missingRelation"]) == 1, row)
    else:
        require(row["status"] == "invalid" and row["evidence"] == "none" and row["refutation"] == refutation
                and "skipped" not in row and "catalogUnchanged" not in row, row)
    require(plan["missingRelation"] and (target is None or target == plan["missingRelation"]), row)
    return plan["missingRelation"]


def observe(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
            return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def replay(args, path, inputs, reviewed, pins):
    ids, texts = zip(*inputs, strict=True)
    forms, rows = paired(args.binary, path, EMPTY, texts)
    require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), texts),
            "raw variables changed object resolution")
    items = list(zip(ids, texts, forms, strict=True))
    require(digest(items) == pins[0], ("unreviewed object SQL", digest(items)))
    decisions = {i: reason for reason, indices in reviewed.items() for i in indices}
    if reviewed is UPSTREAM and not args.baseline:
        from check_object_transitions_cli import previous
        protected = {i for i, row in zip(ids, rows, strict=True) if "objectTransition" in row}
        require(protected == {25, 97}, protected)
        for i in protected:
            row = rows[i]
            action = row["objectTransition"]
            require(row["status"] == "invalid" and code(row) == "postgresql.42501" and
                    action["before"] == action["after"] and action["sqlstate"] == "42501", (i, row))
            rows[i] = previous(row)
    if not args.baseline:
        # The independently replayed address transitions also cover role
        # labels and domain constraints, which do not need pg_class.
        from check_address_transitions_cli import previous as address_previous
        from transition_replay import verdict
        addressed = ({122, 123, *range(125, 129), 168, 169, 172, *range(193, 213), 277}
                     if reviewed is UPSTREAM else {280, 3026, 3084, 3085, 3105})
        require({i for i, row in zip(ids, rows, strict=True) if "addressTransition" in row} == addressed,
                "changed conditional address controls")
        for n, (i, row) in enumerate(zip(ids, rows, strict=True)):
            if i in addressed:
                state = ("22023" if i == 172 else "42602" if i in
                         {194, 195, 197, 198, 199, 200, 203, 207, 211} else "00000")
                require((row["addressTransition"]["sqlstate"] or "00000") == state and
                        (row["status"], code(row)) == verdict(state) and row["externalConditions"], (i, row))
                rows[n] = address_previous(row)
    if not args.baseline and reviewed is PAIRS:
        from check_stock_addresses_cli import EXPECTED, restore
        stock = set(ids).intersection(EXPECTED)
        require(stock == {3025, *(i for i, state in EXPECTED.items() if state == "22023")}, stock)
        for n, i in enumerate(ids):
            if i in stock:
                rows[n] = restore(rows[n], EXPECTED[i])
    kept = [(i, r) for i, r in zip(ids, rows, strict=True) if i not in decisions]
    require(digest(kept) == pins[2], "earlier object decisions changed")
    if args.baseline:
        require(digest(rows) == pins[1], "prior object judgments changed")
    paths, selected, reports = [], [], []
    for item, row in zip(items, rows, strict=True):
        i = item[0]
        if i not in decisions:
            continue
        selected.append(item)
        reports.append(row)
        if args.baseline:
            require(row["status"] == "unsupported", (i, row))
        else:
            paths.append((i, inspect(row, decisions[i])))
    require(len(selected) == len(decisions) and (args.baseline or digest(paths) == pins[3]), paths)
    direct(args.binary, path, selected, reports)
    return selected, decisions, pins


def native(db, selected, decisions, pins, loaded):
    states = []
    for i, sql, canonical in selected:
        if loaded and decisions[i] != LABEL:
            continue
        state = observe(db, sql)
        require(observe(db, canonical) == state and (state == "00000") == (decisions[i] is None),
                ("object SQLSTATE drift", i, sql, state))
        states.append((i, state))
    require(digest(states) == pins[5 if loaded else 4], ("native object lookup drift", loaded, states))
    return dict(Counter(state for _, state in states))


def controls(args, path, db):
    cases = [
        ("ALTER INDEX IF EXISTS t RENAME TO other", None),
        ("ALTER TABLE IF EXISTS t RENAME COLUMN x TO y", None),
        ("ALTER POLICY IF EXISTS p ON t RENAME TO q", RENAME),
        ("ALTER TRIGGER a ON t RENAME TO b", RENAME),
        ("COMMENT ON COLUMN t.x IS 'value'", COMMENT),
        ("COMMENT ON CONSTRAINT x ON t IS NULL", PARENT),
        ("COMMENT ON RULE r ON t IS NULL", PARENT),
        ("SECURITY LABEL ON COLUMN t.x IS 'classified'", LABEL),
    ]
    sql, reasons = zip(*cases, strict=True)
    forms, rows = paired(args.binary, path, EMPTY, sql)
    for text, form, row, reason in zip(sql, forms, rows, reasons, strict=True):
        if args.baseline:
            require(row["status"] == "unsupported", row)
        else:
            inspect(row, reason, ["t"])
        state = "00000" if reason is None else "42P01"
        require(observe(db, text) == observe(db, form) == state, (text, state))
    table = dict(name="t", columns=[dict(name="x", type="int", nullable=False)])
    key = dict(table, name="u", primaryKey=["x"], namedKeys={"t": ["x"]})
    for schema in (dict(tables=[table]), dict(tables=[key]), dict(EMPTY, unrelated=True)):
        _, rows = paired(args.binary, path, schema, sql)
        require(all(r["status"] == "unsupported" and "refutation" not in r for r in rows), (schema, rows))
    boundary = [
        "ALTER TABLE IF EXISTS private.t RENAME TO other",
        "ALTER INDEX IF EXISTS pg_type_oid_index RENAME TO other",
        "ALTER RULE r ON pg_description RENAME TO fresh",
        "SECURITY LABEL ON TABLE pg_temp.t IS NULL",
        "SECURITY LABEL ON ROLE t IS NULL",
        "COMMENT ON RULE r ON postgres.public.t IS NULL",
        "COMMENT ON CONSTRAINT x ON DOMAIN t IS NULL",
        "COMMENT ON DATABASE t IS NULL",
    ]
    rendered, rows = paired(args.binary, path, EMPTY, boundary)
    if args.baseline:
        require(rows[2]["status"] == "unsupported" and "refutation" not in rows[2], rows[2])
    else:
        # A supplied session still requires the original target inventories.
        _, prior = paired(args.binary, path.with_name("supplied.json"), dict(EMPTY, rawModeVariables=["x"]), boundary)
        for i, reason, state in [(0, "rename.catalog", "00000"), (1, "rename.catalog", "42501"),
                                 (5, "object_address.catalog", "42P01")]:
            row, pending = rows[i], prior[i]
            require(pending["status"] == "unsupported" and code(pending) == reason
                    and row["priorDiagnostic"] == pending["diagnostic"] and row["externalConditions"]
                    and "refutation" not in row, row)
            if i == 0:
                require(row["status"] == "valid" and row["catalogUnchanged"]
                        and row["controlAddress"] == dict(rule="skipped", sqlstate=None)
                        and row["staticContract"] == pending["staticContract"], row)
            elif i == 1:
                require(row["status"] == "invalid" and code(row) == "postgresql.42501"
                        and row["namespaceAnalysis"] == dict(rule="rename", sqlstate=state, changes=[], created=None)
                        and row["staticContract"] == pending["staticContract"], row)
            else:
                target = ["postgres", "public", "t"]
                facts = dict(failure="relation", target=target, skipped=False)
                require(row["status"] == "invalid" and code(row) == "postgresql." + state
                        and row["targetAnalysis"] == dict(phase="required", sqlstate=state, facts=facts)
                        and row["staticContract"]["target"] == dict(catalog="pg_rewrite", parent=target, path=["r"])
                        and row["staticContract"]["obligations"], row)
            direct(args.binary, path, [(i, boundary[i], rendered[i])], [row])
            require(observe(db, boundary[i]) == observe(db, rendered[i]) == state, boundary[i])
            rows[i] = pending
        require(rows[2]["status"] == "invalid" and code(rows[2]) == "postgresql.42501" and
                rows[2]["objectTransition"]["sqlstate"] == "42501", rows[2])
        from check_address_transitions_cli import previous as address_previous
        from check_object_visibility_cli import restore
        for i, catalog in [(4, "pg_authid"), (6, "pg_constraint")]:
            action = rows[i]["addressTransition"]
            require(rows[i]["status"] == "valid" and action["sqlstate"] is None and
                    action["address"]["catalog"] == catalog, rows[i])
            rows[i] = address_previous(rows[i])
        rows[7] = restore(rows[7], "00000")
        from check_stock_addresses_cli import restore as stock
        rows[3] = stock(rows[3], "22023")
    require(all(r["status"] == "unsupported" and "refutation" not in r
                for i, r in enumerate(rows) if i != 2), rows)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP TABLE t(x int)")
        for i, state in [(1, "00000"), (4, "00000"), (7, "00000")]:
            require(observe(db, sql[i]) == observe(db, forms[i]) == state, sql[i])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    cases = [(i, r["sql"]) for i, r in enumerate(probes() + probes(True))
             if r["mode"] == "default" and MATCH.match(r["sql"])]
    require(len(cases) == 153 and digest(cases) == "96a99b6e0b6b526ada0058e3c053f9b12ab345ef76968e0cdbdbcb4ea40aa540",
            "generated rename, comment or label cases changed")
    # Seven raw syntax probes put a .* suffix in an object name.
    generated = [(i, q) for i, q in cases if i not in {3107, 3117, 3122, 4247, 4248, 4285, 4286}]
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        sets = [replay(args, path, list(enumerate(corpus())), UPSTREAM, SOURCE),
                replay(args, path, generated, PAIRS, GENERATED)]
        stock = [native(db, *group, False) for group in sets]
        provider = build_provider(args.local_bin, Path(tmp))
        db.execute("LOAD '" + str(provider).replace("'", "''") + "'")
        loaded = [native(db, *group, True) for group in sets]
        controls(args, path, db)
    print("PostgreSQL 16.15 relation targets, upstream and generated", stock, "labels with provider", loaded)


if __name__ == "__main__":
    main()
