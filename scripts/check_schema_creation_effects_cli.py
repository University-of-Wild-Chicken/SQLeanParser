#!/usr/bin/env python3
"""Compare symbolic CREATE SCHEMA effects to concrete PostgreSQL 16.15 states."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_create_schema_cli import NAMESPACES, PROFILE as CONCRETE, STATE
from check_definition_prerequisites_cli import code, compare_typed, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_vendored_postgresql_cli import collect

PROFILE = "sqlean-pg16-conditional-schema-v0.1"
SCHEMA = re.compile(r"^\s*CREATE\s+SCHEMA\b", re.I)
# Five raw-parser rejections in the pinned 163-source cohort.
RAW_ERRORS = {25, 27, 29, 79, 81}
# Children and pre-existing identity refutations, indexed after raw errors.
RETAINED = {*range(4, 16), 24, 25, 39, 40, 43, 44, 45, 51, 52, 53, 75, 76, 78,
            86, 87, *range(90, 96), 111, 115, 119, 120, 121, 127, 130, *range(146, 150), 153, 154}
GENERATED = {74, 306, 307, 308, 552, 553, 554, 555, 557, 558, 560, 561, 562, 563, 565, 566}
# Canonical SQL, complete prior reports, unchanged reports.
PINS = [
    ("c7510bf89e36433a315ecd8a8aa76a07dcf1810eda8c54d74e287332579ea584",
     "a656efa2272fd797c8fae3e705b4d1020467116756478478e3a27113047facf2",
     "b95447f8afd10deb0e5c929ce79820e1f3b78a24f7ac697370110d678ef9642f"),
    ("f07b9c5bd5e48d40c9450360052ae45e1f2c178e03b6a19fabb769d40952d209",
     "4bab7f255053575d50902d728b39fb3913cac6bf35981b088e09f7242eb68947",
     "dd49bed2c3e8872dff4a38af9fcc9d11f74c2401109eac67ae0718ffebe89a35"),
]


def corpus():
    commit, _, queries, _ = collect()
    cohort = sorted(q for q in queries if SCHEMA.match(q))
    require(commit == COMMIT and len(cohort) == 163 and digest(cohort) ==
            "7531af2c885fa1c98b0c60c93255aafe29706ea02f173df3e51260f004376d22",
            "unreviewed CREATE SCHEMA cohort")
    return [q for i, q in enumerate(cohort) if i not in RAW_ERRORS]


def changed():
    rows = {q: ("valid", None) for i, q in enumerate(corpus()) if i not in RETAINED}
    require(len(rows) == 112, "standalone header count")
    return rows


def header(ast):
    cmd = ast["createSchema"]["command"]
    target = cmd["target"]
    name = target.get("named", {}).get("name")
    role = target["named"]["authorization"] if name is not None else target["authorization"]["role"]
    owner = role["named"] if isinstance(role, dict) else {
        None: "IMPLICIT_CURRENT_USER", "currentUser": "CURRENT_USER",
        "currentRole": "CURRENT_ROLE", "sessionUser": "SESSION_USER",
    }[role]
    return name, owner, cmd["ifNotExists"]


def effect(row, name, owner, guarded):
    expected = dict(name=name, requestedOwner=owner, ifNotExists=guarded,
                    target="written-name" if name is not None else "requested-owner",
                    whenVacant="create-with-requested-owner",
                    whenOccupied="preserve-existing-owner" if guarded else "excluded")
    conditions = row["externalConditions"]
    require(row == dict(assurance="declarative", evidence="declarative-derivation",
                        profile=PROFILE, status="valid", outputColumns=[], outputCollations=[],
                        typePrecision="exact", externalConditions=conditions, schemaEffect=expected),
            ("unexpected conditional effect", expected, row))
    require(len(conditions) == 4 and "database CREATE" in conditions[0] and "owner exists" in conditions[0]
            and ("written schema name" if name is not None else "does not start with pg_") in conditions[1]
            and ("occupied target keeps" if guarded else "target schema is absent") in conditions[2]
            and "concurrent changes" in conditions[3], ("unreported condition", row))


def replay(args, path, generated):
    if generated:
        sources = [(i, r["sql"]) for i, r in enumerate(probes() + probes(True)) if SCHEMA.match(r["sql"])]
        require(digest(sources) == "a9f9014867add8c0c6427b796c5e9e836d56ceb98d95ced12267f1c6aa150d45",
                "unreviewed generated schema forms")
    else:
        sources = list(enumerate(corpus()))
    texts = [q for _, q in sources]
    forms, rows = paired(args.binary, path, EMPTY, texts)
    asts = [a["ast"] for a in compare_typed(args.binary, path, texts)]
    canonical, before, remaining = PINS[generated]
    require(digest(forms) == canonical and (not args.baseline or digest(rows) == before),
            "canonical or previous report drift")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), texts) == (forms, rows),
            "compact spelling changed result")
    if not args.baseline:
        from check_schema_materialization_cli import restore_subset
        rows = restore_subset(sources, rows, generated, 12 if generated else 28)
    retained, cases, selected, native_cases = [], [], [], []
    for (i, q), form, row, ast in zip(sources, forms, rows, asts, strict=True):
        conditional = i in GENERATED if generated else i not in RETAINED
        if not conditional:
            retained.append((i, row))
            continue
        name, owner, guarded = header(ast)
        if args.baseline:
            require(row["status"] == "unsupported" and code(row) == "schema.environment"
                    and row["staticContract"]["executionOrder"] == [], (q, row))
        else:
            effect(row, name, owner, guarded)
        cases.append((i, q, form))
        native_cases.append((q, form, (name, owner, guarded)))
        selected.append(row)
    require(digest(retained) == remaining, "changed child or schema refutation")
    require({i for i, _, _ in cases} == GENERATED if generated else
            {q: ("valid", None) for _, q, _ in cases} == changed(), "wrong conditional cohort")
    direct(args.binary, path, cases, selected)
    return native_cases


def binding(state, info):
    name, request, guarded = info
    owner = (request["name"] if isinstance(request, dict) else
             state["sessionUser" if request == "SESSION_USER" else "currentUser"])
    return name or owner, owner, guarded


def predict(state, info):
    target, owner, guarded = binding(state, info)
    old = state["namespaces"]
    if owner not in state["roles"]:
        return "42704", "schema.role", None, old
    if not state["databaseCreate"]:
        return "42501", "schema.database_create", None, old
    if owner != state["currentUser"] and owner not in state["settableRoles"]:
        return "42501", "schema.set_role", None, old
    if target.startswith("pg_"):
        return "42939", "schema.reserved", None, old
    if target in {ns["name"] for ns in old}:
        return ("00000", None, False, old) if guarded else ("42P06", "schema.duplicate", None, old)
    return "00000", None, True, [dict(name=target, owner=owner)] + old


def observe(db, text):
    import psycopg
    require(re.fullmatch(r"CREATE\s+SCHEMA\s+[^;]+;?", text, re.I | re.S), "not one schema command")
    try:
        with db.transaction(force_rollback=True):
            db.execute(text, prepare=True)
            return "00000", db.execute(NAMESPACES).fetchone()[0]
    except psycopg.Error as exc:
        return exc.sqlstate, db.execute(NAMESPACES).fetchone()[0]


def native(args, db, path, cases, context):
    state = db.execute(STATE).fetchone()[0]
    forms, rows = paired(args.binary, path, dict(EMPTY, schemaState=state), [q for q, _, _ in cases])
    totals = Counter()
    for (q, form, info), rendered, row in zip(cases, forms, rows, strict=True):
        sqlstate, diagnostic, created, after = predict(state, info)
        require(form == rendered and row["profile"] == CONCRETE and code(row) == diagnostic
                and "schemaEffect" not in row, ("concrete precedence", context, q, row, diagnostic))
        if created is not None:
            require(row["status"] == "valid" and row["schemaCreated"] == created
                    and row["outputNamespaces"] == after, ("concrete success", context, q, row))
        else:
            require(row["status"] == "invalid" and "outputNamespaces" not in row,
                    ("concrete rejection", context, q, row))
        expected = sqlstate, sorted(after, key=lambda ns: ns["name"])
        for text in (q, form):
            actual = observe(db, text)
            require(actual == expected, ("native namespace result", context, text, expected, actual))
        totals[diagnostic or ("created" if created else "skipped")] += 1
    require(db.execute(NAMESPACES).fetchone()[0] == state["namespaces"], "escaped rollback")
    return totals


def matrix(args, db, path, cases):
    from psycopg.sql import SQL, Identifier
    totals = Counter()
    for context in ("missing", "fresh", "occupied", "denied", "different", "reserved"):
        with db.transaction(force_rollback=True):
            db.execute("CREATE ROLE previous_owner")
            db.execute("CREATE ROLE writer")
            initial = db.execute(STATE).fetchone()[0]
            if context != "missing":
                owners = {binding(initial, info)[1] for _, _, info in cases}
                for name in sorted(owners - set(initial["roles"])):
                    db.execute(SQL("CREATE ROLE {}").format(Identifier(name)))
            if context in {"occupied", "denied"}:
                targets = {binding(initial, info)[0] for _, _, info in cases}
                for name in sorted(targets | {"writer"}):
                    db.execute(SQL("CREATE SCHEMA {} AUTHORIZATION previous_owner").format(Identifier(name)))
            if context == "different":
                db.execute("GRANT CREATE ON DATABASE postgres TO writer")
            if context in {"denied", "different"}:
                db.execute("SET LOCAL ROLE writer")
            if context == "reserved":
                db.execute("GRANT CREATE ON DATABASE postgres TO pg_monitor")
                db.execute("SET LOCAL ROLE pg_monitor")
            results = native(args, db, path, cases, context)
            if context == "fresh":
                require(results == {"created": len(cases)}, ("fresh inventory", results))
            if context == "occupied":
                require(results == {"skipped": sum(guard for _, _, (_, _, guard) in cases),
                                    "schema.duplicate": sum(not guard for _, _, (_, _, guard) in cases)},
                        ("occupied inventory", results))
            if context == "denied":
                require(results == {"schema.database_create": len(cases)}, ("permissions", results))
            totals.update(results)
    require(totals == {"created": 453, "skipped": 18, "schema.duplicate": 110, "schema.database_create": 128,
                       "schema.set_role": 40, "schema.role": 15, "schema.reserved": 4}, totals)
    return totals


def outside(args, path):
    table = dict(schema="public", name="other", exposeUnqualified=True, columns=[dict(name="i", type="int")])
    for env in ({"tables": [table]}, dict(EMPTY, extensions=[]), dict(EMPTY, schemaState={})):
        forms, rows = paired(args.binary, path, env, ["CREATE SCHEMA s"])
        row = rows[0]
        expected = ("invalid", "environment.schemaState") if "schemaState" in env else ("unsupported", "schema.environment")
        require((row["status"], code(row)) == expected and "schemaEffect" not in row, (env, row))
        direct(args.binary, path, [(0, "CREATE SCHEMA s", forms[0])], rows)
    path.write_text(json.dumps(EMPTY))
    for tier in ("contract", "checked"):
        for flags, exit_code, status, reason in [
            ([], 1, "invalid" if tier == "contract" else "rejected", "postgresql.42704"),
            (["--max-depth", "0", "--schema", path], 4, "inconclusive", "resource.depth"),
        ]:
            cmd = [args.binary, "--assurance", tier, *flags]
            result = subprocess.run(cmd, input="CREATE SCHEMA x AUTHORIZATION no_such_role",
                                    text=True, capture_output=True, timeout=30)
            row = json.loads(result.stdout)
            require(result.returncode == exit_code and not result.stderr and row["status"] == status
                    and row["profile"] == CONCRETE and code(row) == reason and "schemaEffect" not in row,
                    ("initial catalog or depth", cmd, result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        path = Path(root) / "schema.json"
        cases = replay(args, path, False) + replay(args, path, True)
        outside(args, path)
        with local_cluster(args.local_bin) as db:
            result = matrix(args, db, path, cases)
    print("PostgreSQL 16.15 CREATE SCHEMA", "prior" if args.baseline else "conditional",
          "112 upstream and 16 generated headers in six catalogs", dict(result))


if __name__ == "__main__":
    main()
