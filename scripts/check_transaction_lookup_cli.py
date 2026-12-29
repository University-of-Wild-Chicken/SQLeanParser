#!/usr/bin/env python3
"""Verify transaction lookup against an isolated PostgreSQL 16.15 instance."""

from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [2656, 2657, 2658, 2659, 2660, 2661, 2662, 2663, 2664, 2665, 2666, 15173, 15174, 15175, 15176, 15177, 15178, 23774, 23775, 23776, 23777, 37301, 37302]
GENERATED = [457, 458, 683, 684, 685, 16156]
PINS = (
    "99b391f78458b3361d884de994a32534ca4c7ab02243f4b9630992baaecd1fde",
    "f43ba9ca6081db9228c11c151cebf1d457d6a38033c4a657d25a0968997e8b76",
    "34379fbe62655858bbe5cf366c74f061a7b987cbac0159111ec28fce698e3089",
    "76c64d7e339dcfe2d20c6c38f583df8a6475b2d989804b011a110345931d36d4",
)


def changed():
    return changed_inputs(INDICES, {'42704': [2656, 2657, 2658, 2659, 2660, 2661, 2662, 2663, 2664, 2665, 2666, 15173, 15174, 15175, 15176, 15177, 15178, 23775, 23776, 23777, 37302], '3F000': [37301]})


def previous(row):
    if row["staticContract"]["operation"] == "constraints":
        reason = dict(code="transaction_control_environment",
                      message="Supply the transactionControl catalog and session snapshot")
    else:
        reason = dict(code="two_phase.inventory",
                      message="Supply the cluster's prepared transactions and the session's effective settings")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def observe(db, ast, query):
    import psycopg
    if "twoPhase" in ast:
        require(db.execute("SHOW max_prepared_transactions").fetchone() == ("0",) and
                db.execute("SELECT gid FROM pg_prepared_xacts").fetchall() == [], "unexpected prepared entry")
        # Finishing a prepared transaction is legal only as a top-level command.
        try:
            db.execute(query)
        except psycopg.Error as err:
            require(db.info.transaction_status == psycopg.pq.TransactionStatus.IDLE, "unexpected transaction")
            return dict(state=err.sqlstate, gid=ast["twoPhase"]["command"]["finish"]["gid"], maxPrepared=0)
        raise AssertionError("unexpected prepared transaction")
    with db.transaction(force_rollback=True):
        return dict(state=execute(db, query), phase="active")


def inspect(row, native):
    cert = row["transactionLookup"]
    require(cert.get("sqlstate", "00000") == native["state"], (cert, native))
    if "gid" in native:
        require(cert["gid"] == native["gid"] and cert["maxPrepared"] == native["maxPrepared"] and
                cert["preparedTransactions"] == [], cert)
    else:
        before = cert["before"]
        require(before["transaction"] == native["phase"] and not before["constraints"], cert)
        if native["state"] == "00000":
            require(cert["after"] == before and cert["commandTag"] == "SET CONSTRAINTS", cert)


def controls(args, db, path):
    # A real constraint changes the answer. The compact rule must not
    # override explicit inventories or infer anything from an unknown key.
    q = "SET CONSTRAINTS live DEFERRED"
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE t (x integer CONSTRAINT live UNIQUE DEFERRABLE)")
        require(execute(db, q) == "00000", q)
    doc, = typed(args.binary, path, [q], dict(tables=[], extra=[]))
    require("transactionLookup" not in doc["static"] and doc["static"]["status"] == "unsupported", doc)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
