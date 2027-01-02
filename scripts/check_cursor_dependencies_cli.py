#!/usr/bin/env python3
"""PostgreSQL 16.15 cursor query sources, sequence targets and owning tables."""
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
from check_vendored_postgresql_cli import collect


EMPTY = {"tables": []}
CURSOR = "cursor.missing_relation"
SEQUENCE = "sequence.missing_relation"
OWNER = "sequence.missing_owner"
# Input IDs are pinned by the source and rendering digests. None is an
# unchanged success for ALTER SEQUENCE IF EXISTS.
DECLARATIONS = {i: CURSOR for i in [
    *range(31, 57), 58, 62, 63, *range(67, 85), *range(86, 112), 227, 228, 229, 233, *range(236, 243)]}
SEQUENCES = {
    **{i: SEQUENCE for i in [2, 3, 9, 10, *range(14, 32), 34, 35, 36]},
    79: OWNER, 0: None, 1: None,
}
GENERATED = {
    **{i: SEQUENCE for i in [
        34, 2060, 2062, 2067, 2068, 2072, 2076, 2083, 2084, 2088, *range(2091, 2097), 2099,
        2103, 2106, 2109, 2115, 2119, 30002, 30004, 30005, 30006, 30008, *range(30033, 30038),
        30039, 30048, 30049, 30050, 30073, 30075, 30086, 30087, 30093, 30099, 30100, 30101, 30107]},
    **{i: OWNER for i in [30029, 30040, 30052, 30070]},
    **{i: None for i in [223, 2057, 30000, 30032, 30043, 30053]},
}

# The SET SCHEMA checker now decides three of the 79 other sequence
# statements. Keep its outcomes separate from the original 28 decisions.
MOVES = {
    5: (["fkey_table_seq_renamed"], "foo", "42P01"),
    6: (["foreign_schema", "ft1_c11_seq"], "public", "3F000"),
    13: (["regtest_seq_1"], "regtest_schema_2", "42P01"),
}
AFTER_MOVES = "21afa38b8cb07cebdb60084928edd2bb71a8be80f5bdb63aa958779c663a9c7d"
OTHER_SEQUENCES = "617f8d34283a6a0da4640849a22fe6f0ac999bc716033e01201d50235711431f"
# Digests from the preceding parser after excluding the exact creation
# cohort. Its inventory, parameters and native outcomes have a separate gate.
OUTSIDE_CREATIONS = "20e32ebc4e7f00b32701b0531c9a28dd4f183bb52329d1728a24d55d16bd3a98"
OUTSIDE_BOTH = "1c31972b8e4298567750a05b7af03f25ecbbe8f6e5afb7c92951dff776999e1f"
GENERATED_OUTSIDE = "f47d939080a719d89d04981f9dbd5fd42a86ee2c4dc653b34c984273cf5db646"
OPEN_MOVES = "99f3e90db51a75b6318cce6b3496be561a9ae6c10e460d6252c0fbc9f7e9a8bb"
CLOSED_MOVES = "07919b4b1db00250108d2b9c341463566f9cc0ab983d4ff324193d9b6381af67"

# The historical modes predate distinct FROM lists. Declarations 47–49
# used to print "uctest a, uctest b" as an explicit CROSS JOIN.
LEGACY_CURSOR_SQL = "e6f02fc7c4ac773475fa5f114f5938964602f75f5e6c1cae3affc0b8f63abda8"

# For each group, bind the SQL and both spellings before any native dispatch,
# prior reports, retained reports, name paths and PostgreSQL SQLSTATEs.
PINS = [
    (
        "d7c4d67d12aa437c16db27469346c7c8c8bd21c1dea6292ad3c475bdf9af9b81",
        "6d028fcf793594b8ce9752f6811423a65cfde8f7400bf1bc2e9de988a4a514ac",
        "274bc51b0fe73c4b83fd25b1df1b8714d4a77dc83ed7c046ba4b9bb74db8ccf8",
        "fe9291729583302c91070644427fde35c7a7793c5b3c989627dd207bf174eb77",
        "707cbffabaa9cc6c53d68e2e6d985ac7f24bb62a2293a2668d3e010f0c365755",
    ),
    (
        "031d5f5abf4b4b906c57c435d06f2061d61683f7ed6b314d00713a8426bdb65e",
        "735db5a2170bc07cb0ab82833558cb419d1b1af901fd92d4e24f1c51c371109d",
        "8ce323b0f011f5d0bf4d1843e1d85400833f9d5e18d7cf1c715a3fbe8ac7ee8b",
        "ab993eb69029714ddd745b7d57e6b90325f9ebe6a1d1823c144e664f96272d26",
        "1ece034bae7d859ae338547fd4fc90c8c689dcf581b01b45ad3ea4732381cf1d",
    ),
    (
        "31ab7cdd3e13c09f55822877f8f94f16bf89f7c9222d94bd302a9e20af803c6e",
        "036cc6e07874f6c7f9b5c161beea0cb2f138c9ef104dbdafe4a83be833c79d2f",
        "b932330efb8c679eaae109b85f5cf41bb87dce4ac5a0a8d3d6c8bd7cc4a1e11d",
        "7428def511663ede87dbaa4f15a80ad742f50a558b3296649ac8c910b8873b69",
        "ffb018bb4d135af5e5ba59520f16ce9851cc7edabcf76e6ce3c8769fc7c15a0c",
    ),
]


def corpus():
    commit, _, texts, _ = collect()
    cursors = sorted(q for q in texts if re.match(r"(?:declare|close|fetch|move)\b", q, re.I))
    seq = re.compile(r"(?:(?:create(?:\s+(?:temp(?:orary)?|unlogged))?|alter)\s+sequence)\b", re.I)
    sequences = sorted(q for q in texts if seq.match(q))
    require(commit == COMMIT and len(cursors) == 283 and len(sequences) == 108 and
            digest(cursors) == "e6be3d5259d11d559eef0c730c183047d2776a8bd03399394eadd69bcf40b127" and
            digest(sequences) == "f442b0857db2a505d66f837832fd08baa5785b7a66a0b88fb670836bd0443909",
            "unreviewed cursor or sequence corpus")
    # One upstream sequence USING probe fails raw parsing.
    sequences.pop(81)
    return cursors, sequences


def changed():
    return {texts[i]: ("invalid" if reason else "valid", reason)
            for texts, cases in zip(corpus(), (DECLARATIONS, SEQUENCES), strict=True)
            for i, reason in cases.items()}


def generated():
    from check_sequence_production_pairs_cli import CONTROLS, RANGES
    inputs = probes()
    rows = [(i, inputs[i]["sql"]) for lo, hi in RANGES for i in range(lo, hi + 1)]
    require(len(rows) == 83 and len(CONTROLS) == 108, "sequence pair drift")
    return rows + list(enumerate(CONTROLS, 30000))


def inspect(row, reason, target=None):
    plan = row["staticContract"]
    require(plan["stage"] == "catalog-check" and plan["resolution"] == "closed-relations" and
            plan["conditions"] == row["externalConditions"] and plan["conditions"] and plan["obligations"] == [] and
            plan["status"] == row["status"] and code(row) == reason and plan["missingRelation"] and
            (target is None or plan["missingRelation"] == target) and
            not {"outputCursorState", "outputSequenceState", "outputCatalog", "outputPrivilegeState"} & row.keys(), row)
    if reason == CURSOR:
        require(plan["kind"] == "cursor-transition" and plan["command"] == "declare" and
                plan["unusedName"] and isinstance(plan["needsActiveTransaction"], bool) and plan["excluded"] == reason,
                plan)
    else:
        require(plan["kind"] == "sequence-prerequisites" and plan["obstruction"] == reason and
                (plan["ownedColumn"][:-1] if reason == OWNER else plan["target"]) == plan["missingRelation"], row)
    if reason is None:
        require(plan["operation"] == "alter" and plan["guarded"] and len(plan["target"]) == 1 and
                row["status"] == "valid" and row["catalogUnchanged"] and row["skipped"] and
                row["outputColumns"] == [] and "refutation" not in row, row)
    else:
        require(row["status"] == "invalid" and row["evidence"] == "none" and
                row["refutation"] == ("cursor-query-source" if reason == CURSOR else "sequence-dependency") and
                not {"skipped", "catalogUnchanged", "outputColumns"} & row.keys(), row)
    return plan["missingRelation"]


def observe(db, text):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text, prepare=True)
            return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def check_moves(args, path, db, items, kept, separate_creations):
    from check_schema_relation_targets_cli import ALTER, decision

    other = [(i, r) for i, r in kept if i not in MOVES]
    moves = [(i, r) for i, r in kept if i in MOVES]
    expected = (19, OUTSIDE_BOTH) if separate_creations else (76, OTHER_SEQUENCES)
    require((len(other), digest(other)) == expected, "unrelated sequence reports changed")
    require(digest(moves) == (OPEN_MOVES if args.before_moves else CLOSED_MOVES),
            "unexpected sequence schema move reports")
    for i, row in moves:
        target, destination, state = MOVES[i]
        _, query, form = items[i]
        plan = row["staticContract"]
        require(plan["operation"] == "setSchema" and plan["targetKind"] == "sequence" and
                plan["destination"] == destination and not plan["ifExists"], (i, row))
        if args.before_moves:
            require(row["status"] == "unsupported" and code(row) == "alter_object.state", (i, row))
        else:
            require(decision(row, ALTER) == target, (i, row))
        require(observe(db, query) == observe(db, form) == state, (i, query, state))
    direct(args.binary, path, [items[i] for i, _ in moves], [row for _, row in moves])


def sequence_controls(binary, db, items, kept):
    """Recheck the later sequence decisions and replay their original compact obligations."""
    from check_initial_control_sequences_cli import observe as sequence_observation, restore
    cases = {
        **{i: "missing-target" for i in (30001, 30003, 30047)},
        **{i: "create" for i in (30094, 30095, 30096)},
        **{i: "sequence-check" for i in (30030, 30071, 30091, 30098, 30102)},
        **{i: "sequence" for i in (30011, 30012, 30044, 30045, 30054, 30088, 30090, 30092)},
    }
    selected = [(i, q, f) for i, q, f in items if i in cases]
    require(len(selected) == len(cases) == 19 and {i for i, r in kept if "priorDiagnostic" in r} == cases.keys(),
            "changed generated sequence cohort")
    env = dict(tables=[dict(name="witness_1", columns=[dict(name="a", type="int")])])
    with TemporaryDirectory() as tmp:
        forms, prior = paired(binary, Path(tmp) / "tables.json", env, [q for _, q, _ in selected])
    current = dict(kept)
    for (i, q, form), rendered, old in zip(selected, forms, prior, strict=True):
        doc, rule = current[i], cases[i]
        a, b = [sequence_observation(db, text) for text in (q, form)]
        require(form == rendered and a == b and old["status"] == "unsupported"
                and old["diagnostic"] == doc["priorDiagnostic"] and old["staticContract"] == doc["staticContract"],
                ("generated sequence reports", i, a, b, doc, old))
        state, native_rule, effect = a
        if rule == "sequence":
            require(state != "00000" and doc["standaloneDDL"] == dict(rule=rule, sqlstate=state)
                    and doc["status"] == "invalid" and code(doc) == "postgresql." + state
                    and doc["evidence"] == "none" and doc["externalConditions"]
                    and not any(k.startswith("output") for k in doc), (i, doc))
        else:
            require(rule == native_rule and restore(doc, state, rule) == old and doc.get("outputSequence") == effect,
                    ("sequence effect", i, a, doc))
        current[i] = old
    return list(current.items())


def replay(args, path, db, cases, decisions, pins):
    ids, texts = zip(*cases, strict=True)
    if decisions is DECLARATIONS and not (args.baseline or args.before_moves or args.before_scans):
        from check_cursor_declaration_cli import restore
        forms, rows = restore(args.binary, path, texts, 13)
    else:
        forms, rows = paired(args.binary, path, EMPTY, texts)
        require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), texts),
                "empty raw variables changed resolution")
    items = list(zip(ids, texts, forms, strict=True))
    historical = args.baseline or args.before_moves or args.before_scans or args.before_creations
    spelling = LEGACY_CURSOR_SQL if decisions is DECLARATIONS and historical else pins[0]
    require(digest(items) == spelling, "unreviewed query or sequence SQL")
    kept = [(i, row) for i, row in zip(ids, rows, strict=True) if i not in decisions]
    check_schema_moves = decisions is SEQUENCES and not args.baseline
    if decisions is DECLARATIONS and not (args.baseline or args.before_moves or args.before_scans):
        from check_cursor_scan_effects_cli import IDS, prior_report
        # Keep the earlier SQL and obligation digests intact. Only the
        # independently checked named effects can differ on these inputs.
        kept = [(i, prior_report(row) if i in IDS else row) for i, row in kept]
    saved = AFTER_MOVES if check_schema_moves and not args.before_moves else pins[2]
    separate_creations = decisions is not DECLARATIONS and not (
        args.baseline or args.before_moves or args.before_scans or args.before_creations)
    if separate_creations:
        from check_sequence_creation_cli import GENERATED_CREATIONS, changed as creations

        if decisions is GENERATED:
            updates = {i: ("valid", None) for i in GENERATED_CREATIONS}
            saved = GENERATED_OUTSIDE
        else:
            cohort = creations()
            updates = {i: cohort[q] for i, q in cases if q in cohort}
            saved = OUTSIDE_CREATIONS
        observed = {i: (row["status"], row.get("diagnostic", {}).get("code"))
                    for i, row in kept if i in updates}
        require(len(updates) == (28 if decisions is GENERATED else 57) and observed == updates,
                ("changed creation cohort", observed))
        kept = [(i, row) for i, row in kept if i not in updates]
    if separate_creations and decisions is SEQUENCES:
        from check_system_protection_cli import confirm
        system = {77: "55000", 78: "42809"}
        kept = [(i, confirm(row, system[i]) if i in system else row) for i, row in kept]
    if separate_creations and decisions is GENERATED:
        kept = sequence_controls(args.binary, db, items, kept)
    require(digest(kept) == saved, "previous unrelated judgments changed")
    if check_schema_moves:
        check_moves(args, path, db, items, kept, separate_creations)
    if args.baseline:
        require(digest(rows) == pins[1], "prior reports changed")
    paths, selected, expected, states = [], [], [], []
    for item, row in zip(items, rows, strict=True):
        i, text, canonical = item
        if i not in decisions:
            continue
        reason = decisions[i]
        selected.append(item)
        expected.append(row)
        if args.baseline:
            require(row["status"] == "unsupported" and
                    code(row) == ("cursor_environment" if reason == CURSOR else "sequence.catalog"), (i, row))
        else:
            paths.append((i, inspect(row, reason)))
        state = observe(db, text)
        require(state == observe(db, canonical) and (state == "00000") == (reason is None),
                ("native result", i, text, state))
        states.append((i, state))
    require(len(selected) == len(decisions) and (args.baseline or digest(paths) == pins[3]), paths)
    require(digest(states) == pins[4], ("native SQLSTATE drift", states))
    direct(args.binary, path, selected, expected)
    return dict(Counter(state for _, state in states))


def controls(args, path, db):
    commands = [
        ("DECLARE c CURSOR FOR SELECT * FROM t", CURSOR),
        ("DECLARE c CURSOR WITH HOLD FOR SELECT * FROM ONLY t", CURSOR),
        ("DECLARE c CURSOR FOR SELECT count(*) FROM t", CURSOR),
        ("DECLARE c CURSOR FOR SELECT row_number() OVER (ORDER BY x) FROM t", CURSOR),
        ("DECLARE c CURSOR FOR SELECT x FROM t ORDER BY x FETCH FIRST 1 ROW WITH TIES", CURSOR),
        ("DECLARE c CURSOR FOR SELECT * FROM t TABLESAMPLE SYSTEM (10)", CURSOR),
        ("DECLARE c CURSOR FOR SELECT 1 UNION ALL SELECT x FROM t", CURSOR),
        ("DECLARE c CURSOR FOR SELECT * FROM (VALUES (1)) AS u(y) CROSS JOIN t", CURSOR),
        ("ALTER SEQUENCE t RESTART WITH 8", SEQUENCE),
        ("ALTER SEQUENCE IF EXISTS t CACHE 3", None),
        ("CREATE SEQUENCE fresh OWNED BY t.x", OWNER),
    ]
    texts, reasons = zip(*commands, strict=True)
    forms, empty = paired(args.binary, path, EMPTY, texts)
    for reason, row, text, canonical in zip(reasons, empty, texts, forms, strict=True):
        if args.baseline:
            require(row["status"] == "unsupported", (text, row))
        else:
            inspect(row, reason, ["t"])
        expected = "00000" if reason is None else "42P01"
        require(observe(db, text) == observe(db, canonical) == expected, (text, expected))

    table = dict(name="t", columns=[dict(name="x", type="int", nullable=False)])
    key = dict(table, name="other", primaryKey=["x"], namedKeys={"t": ["x"]})
    historical = args.baseline or args.before_moves or args.before_scans or args.before_creations
    for env in (dict(tables=[table]), dict(tables=[key]), dict(EMPTY, extra=True)):
        rendered, rows = paired(args.binary, path, env, texts)
        if env == dict(tables=[table]) and not historical:
            if not args.before_openings:
                from check_regression_cursors_cli import direct as check_opening, prior_admission, prior_opening
                # TABLESAMPLE and the sequence commands still defer. Restore
                # only the seven independently checked conditional openings.
                for i in (0, 1, 2, 3, 4, 6, 7):
                    for sql in (texts[i], rendered[i]):
                        check_opening(args.binary, path, sql, rows[i])
                    old = prior_opening(rows[i], "c", i == 1, None)
                    if i == 4 and not args.before_read_only:
                        old = prior_admission(old)
                    # digest uses the original Lean JSON field order.
                    rows[i] = dict(sorted(old.items()))
            require(digest(rows) == "78456cfc1e93ea53665c66a0a738333d2df633587a350b25649addacdc311cc7",
                    "changed supplied-table controls")
        require(all(r["status"] == "unsupported" and "refutation" not in r for r in rows), (env, rows))
    # The initial catalog now resolves both compound cursor sources at range-table lookup.
    _, initial = paired(args.binary, path, None, texts)
    require([(r["status"], code(r)) for r in initial] ==
            [("invalid", "postgresql.42P01")] * 8 +
            [("invalid", "postgresql.42P01"), ("valid", None), ("invalid", "postgresql.42P01")] and
            initial[9]["skipped"] and initial[9]["profile"] == "sqlean-pg16-initial-catalog-v0.1", initial)
    for doc in initial[6:8]:
        require(doc["priorDiagnostic"]["code"] == "cursor_environment" and doc["externalConditions"]
                and doc["targetAnalysis"] == dict(phase="range-table", sqlstate="42P01",
                                                  facts=dict(failure="relation", skipped=False, target=["t"])), doc)
    outside = [
        "DECLARE c CURSOR FOR WITH t AS (SELECT 1) SELECT * FROM t",
        "DECLARE c CURSOR FOR SELECT * FROM pg_class",
        "DECLARE c CURSOR FOR SELECT * FROM pg_temp.t",
        "DECLARE c CURSOR FOR SELECT * FROM generate_series(1,2) AS t",
        "FETCH NEXT FROM t", "CLOSE t",
        "ALTER SEQUENCE IF EXISTS private.t CYCLE",
        "ALTER SEQUENCE IF EXISTS pg_class CYCLE",
        "CREATE SEQUENCE IF NOT EXISTS fresh OWNED BY t.x",
        "CREATE SEQUENCE fresh OWNED BY pg_class.relname",
    ]
    printed, opened = paired(args.binary, path, EMPTY, outside)
    if not (args.baseline or args.before_moves or args.before_scans):
        from check_cursor_scan_effects_cli import prior_report
        for i, command in [(4, "fetch"), (5, "close")]:
            require(opened[i]["cursorEffect"]["name"] == "t" and
                    opened[i]["cursorEffect"]["command"] == command, opened[i])
            opened[i] = prior_report(opened[i])
    if not (args.baseline or args.before_moves or args.before_scans or args.before_creations):
        from check_cursor_declaration_cli import previous
        from check_system_protection_cli import confirm
        from check_stock_relation_analysis_cli import stock_controls
        doc = opened[2]
        require(code(doc) == "postgresql.42P01" and doc["status"] == "invalid" and doc["externalConditions"]
                and doc["targetAnalysis"] == dict(phase="range-table", sqlstate="42P01",
                                                  facts=dict(failure="schema", skipped=False, target=["pg_temp", "t"]))
                and observe(db, outside[2]) == observe(db, printed[2]) == "42P01", doc)
        _, (opened[2],) = paired(args.binary, path, dict(tables=[table]), [outside[2]])
        require(opened[2]["diagnostic"] == doc["priorDiagnostic"]
                and code(opened[2]) == "cursor_environment", opened[2])
        opened[6:9] = stock_controls(args.binary, db, outside[6:9], opened[6:9], [
            ("missing-target", "00000"), ("protected-heap", "42501"), ("sequence", "42P01")])
        for i in (0, 1, 3):
            require(code(opened[i]) == "postgresql.25P01" and opened[i]["externalConditions"]
                    and not opened[i]["cursorDeclaration"]["hold"], opened[i])
            opened[i] = previous(opened[i])
        opened[-1] = confirm(opened[-1], "55000")
    require(all(r["status"] == "unsupported" and "refutation" not in r for r in opened), opened)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE t(x integer)")
        for text, canonical, reason in zip(texts, forms, reasons, strict=True):
            if reason in (CURSOR, OWNER):
                require(observe(db, text) == observe(db, canonical) == "00000", ("present", text))
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP SEQUENCE t")
        for text, reason in commands:
            if reason in (None, SEQUENCE):
                require(observe(db, text) == "00000", ("shadowed", text))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true", help="before the cursor and sequence decisions")
    versions.add_argument("--before-moves", action="store_true", help="before the three sequence SET SCHEMA decisions")
    versions.add_argument("--before-scans", action="store_true", help="before named cursor effects")
    versions.add_argument("--before-creations", action="store_true", help="before conditional sequence creation")
    versions.add_argument("--before-openings", action="store_true", help="before conditional cursor opening")
    versions.add_argument("--before-read-only", action="store_true", help="before read-only FETCH WITH TIES")
    args = parser.parse_args()
    cursors, sequences = corpus()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        groups = [list(enumerate(cursors)), list(enumerate(sequences)), generated()]
        results = [replay(args, path, db, cases, changes, pins)
                   for cases, changes, pins in zip(groups, [DECLARATIONS, SEQUENCES, GENERATED], PINS, strict=True)]
        controls(args, path, db)
    if not args.baseline:
        print("Three paired sequence SET SCHEMA moves", "prior" if args.before_moves else "current",
              dict(Counter(state for _, _, state in MOVES.values())))
    print("PostgreSQL 16.15 cursor, sequence, generated and control sequence decisions", results)


if __name__ == "__main__":
    main()
