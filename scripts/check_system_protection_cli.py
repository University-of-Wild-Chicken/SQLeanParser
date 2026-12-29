#!/usr/bin/env python3
"""Compare protection of stock heaps and sequence ownership with PostgreSQL 16.15."""
import json
import subprocess

from check_definition_prerequisites_cli import code, direct, paired
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, replay

INDICES = [1624, 1625, 1629, 3961, 4301, 4729, 4730, 4953, 4954, 7648, 25797, 25798]
ERRORS = {"42501": [1624, 1625, 1629, 3961, 4301, 4729, 4730, 7648, 25797, 25798],
          "55000": [4953], "42809": [4954]}
PINS = (
    "c237608a100e25db05afa70f3dc1875e911688eaaf73da12ab0f1375c2dfd6c5",
    "351231e119ffbe5eb529d0caff652fccfde74ccdc0ef949f1e4a60cd421dc888",
    "c8f17ed06eda69b5dda7d3210c4364e53c1a2f66ac78c33fd17a66eebf60e9b7",
    "8cebef4945fdbd2d53dfc95feb079465b2c8b24c54f7a88a7f2bbe75ed9e3f03",
)


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "systemProtection" not in row:
        return row
    contract = {k: row[k] for k in ("staticContract",) if k in row}
    return dict(assurance=row["assurance"], diagnostic=row["systemProtection"]["priorDiagnostic"],
                evidence="none", profile=row["profile"], **contract, status="unsupported")


def confirm(row, state="42501"):
    proof = row["systemProtection"]
    require(row["status"] == "invalid" and code(row) == "postgresql." + state and
            row["externalConditions"] and row["evidence"] == "none" and
            proof["sqlstate"] == state and proof["schema"] == "pg_catalog" and
            proof["relkind"] == ("i" if state == "42809" else "r"), (row, state))
    return previous(row)


def target(ast):
    key, = ast
    command, = ast[key].values() if key != "alterTable" else [ast[key]]
    if key == "sequenceDDL":
        return command["options"][0]["owned"]["column"]["table"]["name"]
    if key == "relationAlteration":
        return command["target"]["relation"]["name"]["path"][-1]
    if key in ("createIndex", "rowPolicy"):
        return command["table"]
    if key == "alterTable":
        return command["name"]
    return command["relation"]["name"]


def observe(db, ast, text):
    import psycopg
    name = target(ast)
    require(db.execute("SELECT current_setting('allow_system_table_mods'), current_schema, current_user").fetchone()
            == ("off", "public", "sqlean_test"), "unexpected protection settings")
    row, = db.execute("""SELECT n.nspname,c.relkind,c.oid,pg_get_userbyid(c.relowner)
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        WHERE c.relname=%s AND pg_table_is_visible(c.oid)""", (name,)).fetchall()
    schema, kind, oid, owner = row
    require(schema == "pg_catalog" and kind in ("i", "r") and oid < 16384 and owner == "sqlean_test", row)
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
    except psycopg.Error as exc:
        if exc.sqlstate == "42501":
            require(name in exc.diag.message_primary and "system catalog" in exc.diag.message_primary, text)
        else:
            sequence = ast["sequenceDDL"]["command"]["target"]["name"]
            require(exc.diag.source_function == "process_owned_by" and
                    db.execute("SELECT to_regclass('public.' || quote_ident(%s))",
                               (sequence,)).fetchone() == (None,), text)
        return dict(schema=schema, name=name, relkind=kind, oid=oid, owner=owner,
                    state=exc.sqlstate, function=exc.diag.source_function)
    raise AssertionError(("unexpected catalog write", text))


def inspect(row, native):
    confirm(row, native["state"])
    require(all(row["systemProtection"][k] == native[k] for k in ("name", "schema", "relkind")), (row, native))


def tiers(binary, path, pairs, rows):
    # Before the protection rule, executable ALTER TABLE stopped on an
    # unknown-table error, while the contract tier requested more metadata.
    regular = []
    for pair, row in zip(pairs, rows, strict=True):
        i, sql, form = pair
        if row["status"] != "unsupported" or i not in (1624, 25797, 25798):
            regular.append((pair, row))
            continue
        table = "pg_description" if i == 1624 else "pg_class"
        old = dict(assurance="executable", diagnostic=dict(code="expanded.rejected",
                   message=f"unknown table '{table}'"), evidence="none",
                   profile="sqlean-expanded-v0", status="rejected")
        for text in (sql, form):
            for tier, answer, status in [("contract", row, 3), ("checked", old, 1)]:
                result = subprocess.run([binary, "--assurance", tier, "--schema", path],
                                        input=text, text=True, capture_output=True, timeout=30)
                require(result.returncode == status and not result.stderr and
                        json.loads(result.stdout) == answer, (text, tier, result))
    direct(binary, path, [p for p, _ in regular], [r for _, r in regular])


def controls(args, db, path):
    sql = ["ALTER TABLE pg_class ALTER COLUMN relname SET NOT NULL",
           "CREATE SEQUENCE demo OWNED BY pg_catalog.pg_class.oid"]
    for extra in [dict(rawModeVariables=["x"]), dict(tables=[dict(name="pg_class", columns=[])])]:
        for row in paired(args.binary, path, {"tables": [], **extra}, sql)[1]:
            require("systemProtection" not in row, row)
    # A different, same-schema heap is eligible. No sequence can escape rollback.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE public.owner_table(oid integer)")
        db.execute("CREATE SEQUENCE demo OWNED BY public.owner_table.oid")
        require(db.execute("SELECT pg_get_serial_sequence('public.owner_table','oid')").fetchone() ==
                ("public.demo",), "missing owner dependency")


if __name__ == "__main__":
    replay(__doc__, INDICES, [], PINS, previous, changed(), observe, inspect, controls, direct_check=tiers)
