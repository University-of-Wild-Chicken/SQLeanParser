#!/usr/bin/env python3
"""Compare typed lock, constraint and two-phase prerequisites with an isolated PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_lock_actions_cli import check_plan
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_transaction_control_cli import MODES
from check_transaction_lookup_cli import GENERATED, inspect, previous
from check_two_phase_transactions_cli import INVENTORY

CONTROL = [53, 115, 683, 684, 685, *range(4972, 4983), 6239, 6240, 6241, 6245, 6246, 16156]
FINISH = [457, 458]
REVIEWED = "106340d4d5b4eb3f863034c237699d00f5b54a263233a7154c47a1fdfc94a2c8"
HOLDERS = """SELECT mode FROM pg_locks WHERE locktype='relation' AND granted AND pid=pg_backend_pid()
 AND relation='public.witness_1'::regclass"""
SETUP = """CREATE ROLE guest;
CREATE TABLE public.witness_1(id int PRIMARY KEY);
CREATE TABLE public.child(id int CONSTRAINT witness_1 REFERENCES public.witness_1 DEFERRABLE);
GRANT SELECT ON public.witness_1 TO guest;
CREATE TABLE public.evidence(id int)"""
MODES_BY_LOCK = {"".join(x.title() for x in sql.split()) + "Lock": mode for mode, sql in MODES.items()}


def rows(binary, path, forms, env):
    left = typed(binary, path, [q for _, q in forms], env)
    pairs = [(i, q, r["canonical"]) for (i, q), r in zip(forms, left, strict=True)]
    right = typed(binary, path, [c for _, _, c in pairs], env)
    checks = []
    for (i, q, c), a, b in zip(pairs, left, right, strict=True):
        require(
            a["ast"] == b["ast"] and a["static"] == b["static"] and c == b["canonical"],
            ("typed transaction", i),
        )
        if i in {53, 115, 457, 458, 684, 4975, 6240, 16156}:
            checks.append(((i, q, c), a["static"]))
    direct(binary, path, [p for p, r in checks], [r for p, r in checks])
    return pairs, left


def compact(binary, path, forms, env):
    pairs, left = rows(binary, path, forms, env)
    require(len(pairs) == 24 and digest(pairs) == REVIEWED, "unreviewed transaction pairs")
    for (i, q, c), a in zip(pairs, left, strict=True):
        row = a["static"]
        if i in GENERATED:
            expected = dict(state="00000" if i == 684 else "42704", phase="active")
            if i in FINISH:
                expected.update(gid=a["ast"]["twoPhase"]["command"]["finish"]["gid"], maxPrepared=0)
            require(row["externalConditions"] and row["status"] == ("valid" if i == 684 else "invalid"), row)
            if i != 684:
                require(row["diagnostic"]["code"] == "postgresql.42704", row)
            inspect(row, expected)
            row = previous(row)
        report = row["staticContract"]
        finish = i in FINISH
        field, ty, code = (
            ("twoPhaseTransactions", "TwoPhaseContract.Site", "two_phase.inventory")
            if finish
            else ("transactionControl", "TransactionControlContract.State", "transaction_control_environment")
        )
        if i == 53:
            require(row["status"] == report["status"] == "valid"
                    and report["resolution"] == "transaction-action" and report["conditions"]
                    and report["kind"] == "transaction-prerequisites" and report["obligations"] == []
                    and report["action"] == {"kind": "setAll", "deferred": True}
                    and report["phase"] == "live" and report["all"] and report["targets"] == []
                    and report["operation"] == "constraints" and report["deferred"]
                    and row["commandTag"] == "SET CONSTRAINTS" and "warnings" not in row,
                    (i, row))
            continue
        if not finish and "lockTable" in a["ast"]["transactionControl"]["command"]:
            check_plan(row, a["ast"]["transactionControl"]["command"]["lockTable"])
            continue
        require(
            row["status"] == report["status"] == "unsupported"
            and row["diagnostic"]["code"] == code
            and row["evidence"] == "none"
            and report["resolution"] == "registration"
            and report["conditions"]
            and report["kind"] == "transaction-prerequisites"
            and report["obligations"] == [dict(field=field, type=ty)],
            (i, row),
        )
        if finish:
            action = a["ast"]["twoPhase"]["command"]["finish"]
            require(
                report["gid"] == action["gid"]
                and report["operation"] == ("commit-prepared" if action["commit"] else "rollback-prepared"),
                (i, report),
            )
            continue
        timing = a["ast"]["transactionControl"]["command"]["setConstraints"]
        target = timing["targets"]
        refs = [target[0], *target[1]] if target else []
        require(
            report["operation"] == "constraints"
            and report["deferred"] == timing["deferred"]
            and report["all"] == (target is None)
            and report["targets"] == [dict(path=[r["name"]]) for r in refs],
            (i, report),
        )
    return pairs, [r["static"] for r in left]


def scalar(db, sql):
    return db.execute(sql).fetchone()[0]


def inventory(db, phase):
    state = dict(
        transaction=phase,
        database=scalar(db, "SELECT current_database()"),
        schemas=scalar(db, "SELECT current_schemas(true)"),
        searchPath=scalar(db, "SELECT current_schemas(true)"),
        unusableSchemas=[],
        relations=[],
        constraints=[],
        otherRelations=[],
    )
    tables = []
    for name, kind in db.execute(
        """SELECT relname,relkind FROM pg_class WHERE relnamespace='public'::regnamespace
     AND relname IN ('witness_1','child','witness_1_pkey') ORDER BY relname"""
    ):
        ref = dict(name=name, schema="public")
        if kind == "i":
            state["otherRelations"].append(dict(id=ref, kind="index"))
            continue
        privileges = scalar(
            db,
            f"""SELECT ARRAY(SELECT p FROM unnest(ARRAY['select','insert','update','delete','truncate']) p WHERE has_table_privilege('public.{name}',p))""",
        )
        state["relations"].append(dict(id=ref, privileges=privileges, held=[], others=[]))
        tables.append(dict(ref, columns=[dict(name="id", type="int", nullable=name == "child")]))
    for table, name, kind, defer in db.execute(
        """SELECT conrelid::regclass::text,conname,contype,condeferrable FROM pg_constraint
    WHERE connamespace='public'::regnamespace AND conname IN ('witness_1','witness_1_pkey') ORDER BY conname"""
    ):
        state["constraints"].append(
            dict(
                name=name,
                table=dict(name=table, schema="public"),
                kind={"f": "foreignKey", "p": "primaryKey"}[kind],
                deferrable=defer,
                initiallyDeferred=False,
                deferred=False,
                pending=False,
            )
        )
    return dict(tables=tables, transactionControl=state)


def observe(db, phase, present, q):
    import psycopg

    if phase != "idle":
        db.execute("BEGIN")
    try:
        if phase == "failed":
            try:
                db.execute("SELECT 1/0")
            except psycopg.errors.DivisionByZero:
                pass
        try:
            db.execute(q)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        if q.startswith("LOCK"):
            locks = [MODES_BY_LOCK[m] for m, in db.execute(HOLDERS)]
            require(len(locks) == 1, ("mode registration", q, locks))
            return "00000", locks
        if phase == "active" and present:
            # A dangling reference tests the observed timing independently of
            # pg_constraint.condeferred, which records only the initial choice.
            try:
                db.execute("INSERT INTO child VALUES(99)")
            except psycopg.errors.ForeignKeyViolation:
                return "00000", False
            return "00000", True
        return "00000", False
    finally:
        if phase != "idle":
            db.execute("ROLLBACK")


def controls(binary, path, db, pairs):
    totals = Counter()
    for phase, present, guest in [
        ("active", False, False),
        ("active", True, False),
        ("active", True, True),
        ("idle", True, False),
        ("failed", True, False),
    ]:
        if present and not scalar(db, "SELECT to_regclass('public.child') IS NOT NULL"):
            db.execute(SETUP)
        if guest:
            db.execute("SET ROLE guest")
        selected = [p for p in pairs if p[0] in CONTROL and (not guest or p[1].startswith("LOCK"))]
        env = inventory(db, phase)
        rendered, answers = rows(binary, path, [p[:2] for p in selected], env)
        require(rendered == selected, ("changed lock spelling", phase))
        for (i, q, c), a in zip(selected, answers, strict=True):
            result = observe(db, phase, present, q)
            require(result == observe(db, phase, present, c), ("native transaction", phase, i))
            code, detail = result
            totals[code] += 1
            row = a["static"]
            require("staticContract" not in row, ("registered fallback", i))
            if code != "00000":
                require(
                    row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code,
                    (i, phase, code, row.get("diagnostic")),
                )
                continue
            require(row["status"] == "valid" and row["catalogUnchanged"], (i, phase, row.get("diagnostic")))
            after = row["outputTransactionControl"]
            if q.startswith("LOCK"):
                require(
                    next(r["held"] for r in after["relations"] if r["id"]["name"] == "witness_1") == detail,
                    (i, detail),
                )
            else:
                require(
                    all(t["deferred"] == (t["deferrable"] and detail) for t in after["constraints"])
                    and bool(row["warnings"]) == (phase == "idle"),
                    (i, detail, after),
                )
        if guest:
            db.execute("RESET ROLE")
    return totals


def prepared(binary, path, db, pairs):
    totals = Counter()
    for i, q, c in pairs:
        if i not in FINISH:
            continue
        for present, guest in [(False, False), (True, True), (True, False)]:
            for command in [q, c]:
                if present:
                    db.execute("BEGIN;INSERT INTO evidence VALUES (1);PREPARE TRANSACTION 'value_1'")
                try:
                    if guest:
                        db.execute("SET ROLE guest")
                    site = dict(
                        database=scalar(db, "SELECT current_database()"),
                        role=scalar(db, "SELECT current_user"),
                        superuser=scalar(db, "SELECT rolsuper FROM pg_roles WHERE rolname=current_user"),
                        maxPrepared=int(scalar(db, "SHOW max_prepared_transactions")),
                        entries=scalar(db, INVENTORY),
                        accessedTemporary=False,
                        exportedSnapshot=False,
                        pendingNotify=False,
                    )
                    rendered, answers = rows(binary, path, [(i, q)], dict(tables=[], twoPhaseTransactions=site))
                    require(rendered == [(i, q, c)], ("prepared spelling", i))
                    row = answers[0]["static"]
                    import psycopg

                    try:
                        tag = db.execute(command).statusmessage
                        require(
                            row["status"] == "valid"
                            and tag == row["commandTag"]
                            and row["outputPreparedTransactions"] == scalar(db, INVENTORY) == []
                            and row["outputTransactionState"]["phase"] == "idle"
                            and scalar(db, "SELECT count(*) FROM evidence") == int(i == 457),
                            (i, row),
                        )
                        totals["00000"] += 1
                    except psycopg.Error as exc:
                        require(
                            exc.sqlstate == ("42501" if guest else "42704")
                            and row["status"] == "invalid"
                            and row["diagnostic"]["code"] == "postgresql." + exc.sqlstate
                            and scalar(db, INVENTORY) == site["entries"],
                            (i, exc.sqlstate, row),
                        )
                        totals[exc.sqlstate] += 1
                finally:
                    db.execute("RESET ROLE")
                    if scalar(db, INVENTORY):
                        db.execute("ROLLBACK PREPARED 'value_1'")
                    db.execute("TRUNCATE evidence")
    return totals


def main():
    import psycopg

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    source = probes()
    forms = [(i, source[i]["sql"]) for i in CONTROL + FINISH]
    with TemporaryDirectory() as root:
        path = Path(root) / "catalog.json"
        pairs, bare = compact(args.binary, path, forms, dict(tables=[]))
        require(
            compact(args.binary, path, forms, dict(tables=[], rawModeVariables=[])) == (pairs, bare),
            "compact spellings",
        )
        with connection(args, max_prepared_transactions=2) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1],
            user=pg[pg.index("-U") + 1],
            dbname="postgres",
            autocommit=True,
            prepare_threshold=None,
        ) as db:
            require(
                db.info.server_version == 160015 and scalar(db, "SHOW max_prepared_transactions") == "2",
                "isolated PG16.15",
            )
            locks = controls(args.binary, path, db, pairs)
            endings = prepared(args.binary, path, db, pairs)
    print(
        "Passed 22 lock or constraint pairs in five contexts and both two-phase pairs with missing, unauthorized and available entries.",
        dict(locks),
        dict(endings),
    )


if __name__ == "__main__":
    main()
