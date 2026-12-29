#!/usr/bin/env python3
"""Transaction defaults and immediate read-only changes on PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_session_setting_pairs_cli import actual, compare, snapshot


ISOLATION = ("read committed", "read uncommitted", "repeatable read", "serializable")
MODES = {
    **{"ISOLATION LEVEL " + value.upper(): ("isolation", value) for value in ISOLATION},
    "READ ONLY": ("read_only", "on"), "READ WRITE": ("read_only", "off"),
    "DEFERRABLE": ("deferrable", "on"), "NOT DEFERRABLE": ("deferrable", "off"),
}
KEYS = ["transaction_" + n for n in ("read_only", "deferrable", "isolation")]
TRACKED = KEYS + ["default_" + n for n in KEYS]
CONDITIONAL = [
    "SET TRANSACTION READ WRITE", "SET TRANSACTION ISOLATION LEVEL READ COMMITTED",
    "SET TRANSACTION ISOLATION LEVEL SERIALIZABLE", "SET LOCAL TRANSACTION NOT DEFERRABLE",
    "SET TRANSACTION DEFERRABLE", "SET TRANSACTION READ ONLY, READ WRITE",
    "SET SESSION TRANSACTION READ ONLY DEFERRABLE", "SET TRANSACTION READ ONLY, NOT DEFERRABLE",
    "SET default_transaction_unknown = on", "SET transaction_deferrable TO on",
]


def change(key, value=None, kind="display"):
    arg = dict(kind=kind)
    if kind == "display":
        arg["value"] = value
    if kind == "refuse":
        arg["sqlState"] = "22023"
    return dict(key=key, input=arg)


def cases():
    for scope in ("", "SESSION ", "LOCAL "):
        prefix = "SET " + scope
        for mode in ["READ ONLY", "READ ONLY, READ ONLY", "READ ONLY READ ONLY"]:
            edits = [change("transaction_read_only", "on")] * mode.count("READ ONLY")
            yield prefix + "TRANSACTION " + mode, "current", edits
        blocks = [(x,) for x in MODES] + list(product(MODES, repeat=2))
        blocks += [(x, "READ WRITE", "DEFERRABLE", "READ ONLY") for x in MODES]
        for block in blocks:
            edits = [change("default_transaction_" + MODES[m][0], MODES[m][1]) for m in block]
            yield prefix + "SESSION CHARACTERISTICS AS TRANSACTION " + ", ".join(block), "defaults", edits
        yield prefix + "SESSION CHARACTERISTICS AS TRANSACTION DEFERRABLE DEFERRABLE", "defaults", [
            change("default_transaction_deferrable", "on")] * 2
        for key in TRACKED[3:]:
            values = ([(f"'{v.upper()}'", v) for v in ISOLATION] if key.endswith("isolation") else
                      [("1", "on"), ("'of'", "off"), ("'Ye'", "on"), ("false", "off")])
            for value, display in values:
                yield prefix + key + " TO " + value, "defaults", [change(key, display)]
            for tail, kind in [(" TO DEFAULT", "restore"), (" FROM CURRENT", "current"),
                               (" TO 'invalid'", "refuse"), (" TO on, off", "refuse")]:
                yield prefix + key + tail, "defaults", [change(key, kind=kind)]
    for key in TRACKED[3:]:
        yield f'RESET "{key.upper()}"', "defaults", [change(key, kind="restore")]


def check_action(row, q, target, edits, answer):
    status = "valid" if answer[0] == "00000" else "invalid"
    plan = row["staticContract"]
    names = [e["key"].upper() if q.startswith('RESET "') else e["key"] for e in edits]
    require(plan["resolution"] == "transaction-modes" and not plan["obligations"]
            and plan["settings"] == names and row["status"] == plan["status"] == status
            and plan["action"] == dict(kind="transactionModes", target=target, changes=edits)
            and plan["conditions"] == row["externalConditions"] and "outputSessionSettings" not in row,
            (q, row, edits))
    if status == "invalid":
        require(answer[0] == "22023" and row["diagnostic"]["code"] == "postgresql.22023"
                and row["refutation"] == "transaction-modes", (q, answer, row))
    else:
        require(row["commandTag"] == answer[2] and row["outputColumns"] == row["resultRows"] == []
                and (plan["scope"] == "localScope") == q.startswith("SET LOCAL "), (q, row))


def trim(answer):
    return [({k: a[k] for k in TRACKED} if isinstance(a, dict) else a) for a in answer]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    items = list(cases())
    texts = [v[0] for v in items]
    require(len(texts) == len(set(texts)), "duplicate transaction mode tests")
    observations = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "modes.json"
        base = snapshot(db, args.local_bin)
        left = typed(args.binary, path, texts, dict(tables=[]))
        former = "SET default_transaction_isolation TO 'read committed'"
        extra = typed(args.binary, path, [former], dict(tables=[]))[0]["static"]
        require("SET SESSION CHARACTERISTICS AS TRANSACTION READ ONLY" in texts, "missing read-only default")
        if args.baseline:
            require(extra["status"] == "unsupported", former)
        else:
            check_action(extra, former, "defaults", [change("default_transaction_isolation", "read committed")],
                         ("00000", [], "SET"))
        canonical = [v["canonical"] for v in left]
        right = typed(args.binary, path, canonical, dict(tables=[], rawModeVariables=[]))
        direct(args.binary, path, [(i, texts[i], canonical[i]) for i in range(0, len(items), 23)],
               [r["static"] for r in left[::23]])
        for q, a, b in zip(texts, left, right, strict=True):
            require((a["canonical"], a["ast"], a["static"]) == (b["canonical"], b["ast"], b["static"]),
                    ("compact round trip", q))
        from check_setting_prerequisites_cli import idle_lookup
        for q, v in zip(CONDITIONAL, typed(args.binary, path, CONDITIONAL, dict(tables=[])), strict=True):
            row = v["static"]
            if not args.baseline:
                row = idle_lookup(db, q, v["canonical"], row)
            require(row["status"] == "unsupported", (q, row))
        for phase in ("idle", "active", "snapshot"):
            state = dict(base, phase="idle" if phase == "idle" else "active", snapshotTaken=phase == "snapshot")
            full = dict(tables=[], sessionSettings=state)
            first = typed(args.binary, path, texts, full)
            second = typed(args.binary, path, canonical, full)
            with ThreadPoolExecutor(3) as pool:
                answers = list(pool.map(lambda pair: actual(db, *pair, phase), zip(texts, canonical, strict=True)))
            for i, ((q, target, edits), a, b, x, answer) in enumerate(zip(
                    items, first, second, left, answers, strict=True)):
                require(a["static"] == b["static"] and a["ast"] == b["ast"] == x["ast"], (phase, q))
                compare(a["static"], state, answer, (phase, q))
                if args.baseline:
                    require(x["static"]["status"] == "unsupported", (q, x["static"]))
                else:
                    check_action(x["static"], q, target, edits, answer)
                if phase == "idle":
                    observations.append([q, canonical[i], target, edits])
                observations[i].append(trim(answer))
    counts = dict(sorted(Counter(row[4][0] for row in observations).items()))
    require(len(observations) == 327 and counts == {"00000": 309, "22023": 18}
            and digest(observations) == "1731c457b62159b8ab0f23204e78d15c0f1c0c22356750f6578793c149e8aaec",
            ("transaction modes drift", counts, digest(observations)))
    print("Transaction mode actions", len(items), counts, digest(observations))


if __name__ == "__main__":
    main()
