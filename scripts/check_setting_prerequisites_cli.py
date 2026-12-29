#!/usr/bin/env python3
"""Replay compact GUC obligations and supplied backend images for PostgreSQL 16.15."""
import argparse
from collections import Counter
from contextlib import contextmanager
import hashlib
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_named_identity_effects_cli import check_plan as check_identity_plan
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes

IDS = [
    136,
    461,
    462,
    *range(585, 598),
    *range(599, 616),
    618,
    619,
    620,
    622,
    623,
    624,
    625,
    *range(628, 642),
    655,
    656,
    657,
    667,
    2120,
    2121,
]
REVIEWED = "d7c43494c92466714b92a481f800b02bfc6389073939cba0eecd6e75bcf8f6ac"
EXTRA = [135, 463, 626, 627, 663, 664, 665, 666]
EXTRA_DIGEST = "d4ccc178daa68f52ce2659f4ce9b6d7e61d4de497028f5fcf8c5308c16618ab1"
EXTENSIONS = {"witness_1", "abort", "between"}
FIXTURE = "b8e8d686f022f1788b74591719de7f09a6b5e2b85aa366053379af3b5f0f58c8"
NAMED = {
    "client_encoding": [136, 461, 462, 622],
    "transaction_deferrable": [585, 587, 589, 591, 592],
    "default_transaction_deferrable": [586, 588, 590, 593, 594],
    "timezone": [597, 615, 618, 619, 620, 655, 656, 657, 2120, 2121],
    "search_path": [599],
    "role": [600, 623],
    "session_authorization": [601, 602, 624],
    "xmloption": [603, 625],
    "transaction_isolation": [604],
    "witness_1.witness_1": [606, 609, 611, 613, 614, 628, 667],
    "witness_1.witness_1.witness_1": [629],
    "witness_1.abort": [630],
    "witness_1.between": [631],
}
KEYS = {i: k for k, ids in NAMED.items() for i in ids}
KEYS.update(
    {626: "abort", 627: "between", 663: "timezone", 664: "transaction_isolation", 665: "session_authorization"}
)
PLACEHOLDERS = [k for k in NAMED if "." in k]
IDENTITY = ["role", "session_authorization", "is_superuser"]
FIELDS = {k for k in NAMED if "." not in k} | set(IDENTITY)
STOCK = {136, 461, 462, 599, 603, 618, 619, 620, 622, 625, 655, 656, 657, 663, 2120, 2121}
PROFILE = "sqlean-pg16-session-settings-v0.1"
LEGACY = "sqlean-pg16-guc-v0.1"


def build(bins, root):
    source = Path(__file__).resolve().parents[1] / "fixtures/session_settings/custom.c"
    require(hashlib.sha256(source.read_bytes()).hexdigest() == FIXTURE, "local GUC fixture changed")
    inc = bins.resolve().parents[3] / "include/postgresql/16/server"
    if not (inc / "postgres.h").is_file():
        inc = Path(subprocess.check_output([bins / "pg_config", "--includedir-server"], text=True).strip())
    lib = root / "settings.so"
    subprocess.run(["cc", "-shared", "-fPIC", "-I", inc, source, "-o", lib], check=True)
    return lib


@contextmanager
def backend(control, lib):
    # Placeholders can survive a rollback. Each spelling and each terminal
    # transaction outcome therefore gets a new local backend.
    import psycopg

    with psycopg.connect(
        host=control.info.host,
        port=control.info.port,
        dbname="postgres",
        user="sqlean_test",
        autocommit=True,
        prepare_threshold=None,
    ) as db:
        if lib:
            db.execute(psycopg.sql.SQL("LOAD {}").format(psycopg.sql.Literal(str(lib))))
            for n in PLACEHOLDERS:
                db.execute(f"SET {n} = 'seed'")
        yield db


def scalar(db, query):
    return db.execute(query).fetchone()[0]


def entry(name, display, context="user", vartype="string", options=None, hidden=False):
    custom = vartype == "placeholder"
    value = dict(display=display, overridden=custom)
    return dict(
        name=name,
        context=context,
        vartype=vartype,
        min=0,
        max=0,
        unit="",
        enums=options or [],
        listInput=name == "search_path" or name == "witness_1",
        listQuote=name == "search_path",
        showAll=not hidden,
        resetAll=name not in IDENTITY + ["transaction_deferrable", "transaction_isolation"],
        readRestricted=False,
        description=None,
        current=value,
        onCommit=value,
        onRollback=value,
        reset=dict(display="" if custom else display, overridden=False),
    )


def snapshot(db, lib):
    names = FIELDS | (EXTENSIONS if lib else set())
    rows = db.execute(
        """SELECT name,context,vartype,enumvals,current_setting(name) FROM pg_settings
        WHERE lower(name)=ANY(%s) ORDER BY name""",
        (sorted(names),),
    ).fetchall()
    entries = []
    for name, context, kind, enums, value in rows:
        if name in EXTENSIONS:
            require((context, kind) == ("user", "string"), "unexpected registration")
            kind = "extension-string"
        entries.append(entry(name, value, context, kind, enums))
    for name in IDENTITY:
        if not any(e["name"] == name for e in entries):
            superuser = name == "is_superuser"
            entries.append(
                entry(
                    name,
                    scalar(db, "SHOW " + name),
                    "internal" if superuser else "user",
                    "bool" if superuser else "string",
                    hidden=True,
                )
            )
    require(names == {e["name"].lower() for e in entries}, names)
    if lib:
        for n in PLACEHOLDERS:
            entries.append(entry(n, scalar(db, "SHOW " + n), vartype="placeholder", hidden=True))
    roles = scalar(
        db,
        """SELECT json_agg(json_build_object('name',r.rolname,'superuser',r.rolsuper,
      'readAllSettings',pg_has_role(r.oid,'pg_read_all_settings','USAGE'),'parameterGrants','[]'::json,
      'catalogTextSearch','[]'::json,'settable',ARRAY(SELECT q.rolname FROM pg_roles q
      WHERE q.rolname IN (session_user,'witness_1','value_1') AND pg_has_role(r.oid,q.oid,'SET') ORDER BY q.rolname))
      ORDER BY r.rolname) FROM pg_roles r WHERE r.rolname IN (session_user,'witness_1','value_1')""",
    )
    state = dict(
        phase="active",
        snapshotTaken=False,
        recovery=False,
        authenticated="sqlean_test",
        roles=roles,
        entries=entries,
        allSettings=False,
        closedNames=[*sorted(EXTENSIONS), *PLACEHOLDERS],
        reservedPrefixes=[],
        quoteKeywords=[],
        timeZones=["UTC", "WITNESS_1", "VALUE_1"],
    )
    return dict(tables=[], sessionSettings=state)


def field(i):
    return KEYS.get(i, "witness_1")


def affected(i):
    n = field(i)
    if n in IDENTITY:
        return IDENTITY
    if n == "default_transaction_deferrable":
        return [n, "transaction_deferrable"]
    return [n]


def observe(control, lib, i, sql):
    import psycopg

    images = {}
    for ending, field_name in [("ROLLBACK", "onRollback"), ("COMMIT", "onCommit")]:
        with backend(control, lib) as db:
            db.execute("BEGIN")
            try:
                result = db.execute(sql)
                returned = result.fetchall() if result.description else []
            except psycopg.Error as exc:
                db.execute("ROLLBACK")
                return exc.sqlstate, None, None
            current = {n: scalar(db, "SHOW " + n) for n in affected(i)}
            if images:
                require(images["current"] == current, "session nondeterminism")
            images["current"] = current
            db.execute(ending)
            images[field_name] = {n: scalar(db, "SHOW " + n) for n in affected(i)}
    return "00000", images, returned


def samples(binary, path, forms, env):
    left = typed(binary, path, [q for i, q in forms], env)
    pairs = [(i, q, row["canonical"]) for (i, q), row in zip(forms, left, strict=True)]
    right = typed(binary, path, [c for i, q, c in pairs], env)
    for (i, q, c), a, b in zip(pairs, left, right, strict=True):
        require(
            a["ast"] == b["ast"] and "guc" in a["ast"] and c == b["canonical"] and a["static"] == b["static"],
            ("setting round trip", i),
        )
    selected = [
        (pair, a["static"])
        for pair, a in zip(pairs, left, strict=True)
        if pair[0] in set(EXTRA) | {136, 585, 597, 604, 607, 624, 628, 667}
    ]
    direct(binary, path, [p for p, r in selected], [r for p, r in selected])
    return pairs, left


MODE_DEFAULTS = {586, 588, 590, 593, 594}


def check_mode_default(i, q, row):
    report = row["staticContract"]
    count = 2 if i in {593, 594} else 1
    change = dict(key="default_transaction_deferrable", input=dict(kind="display", value="on"))
    require(
        row["profile"] == LEGACY and row["status"] == report["status"] == "valid"
        and row["evidence"] == "declarative-derivation" and row["outputColumns"] == row["resultRows"] == []
        and row["commandTag"] == report["operation"] == q.split()[0] == "SET"
        and report["resolution"] == "transaction-modes" and not report["obligations"]
        and report["settings"] == [change["key"]] * count
        and report["action"] == dict(kind="transactionModes", target="defaults", changes=[change] * count)
        and (report["scope"] == "localScope") == (i == 588)
        and report["conditions"] == row["externalConditions"] and "outputSessionSettings" not in row,
        ("transaction default", i, row),
    )


def check_authorization_reset(i, q, row):
    report = row["staticContract"]
    require(i in (602, 665) and row["profile"] == LEGACY and row["status"] == report["status"] == "valid"
            and row["evidence"] == "declarative-derivation" and row["outputColumns"] == row["resultRows"] == []
            and row["commandTag"] == report["operation"] == q.split()[0]
            and report["resolution"] == "identity-action" and not report["obligations"]
            and report["settings"] == ["session_authorization"]
            and report["action"] == dict(kind="restoreIdentity", sessionAuthorization=True)
            and report["scope"] == "implicit" and report["conditions"] == row["externalConditions"]
            and "outputSessionSettings" not in row, ("authorization reset", i, row))


NAMED_IDENTITIES = {
    600: (False, "witness_1"),
    601: (True, "witness_1"),
    623: (False, "value_1"),
    624: (True, "value_1"),
}


def check_named_identity(i, sql, row):
    authorization, target = NAMED_IDENTITIES[i]
    check_identity_plan(row, sql, authorization, target, "implicit", baseline=False)


PLACEHOLDER_WRITES = {606, 609, 611, 613, 667}


def check_placeholder(i, sql, row):
    plan = row["staticContract"]
    expected = dict(kind="display", value="true") if i in (606, 609) else dict(kind="restore")
    require(i in PLACEHOLDER_WRITES and row["profile"] == LEGACY and row["status"] == plan["status"] == "valid"
            and row["commandTag"] == plan["operation"] == sql.split()[0]
            and row["resultRows"] == row["outputColumns"] == plan["obligations"] == []
            and plan["key"] == field(i) and plan["settings"] == [field(i)] and plan["action"] == expected
            and plan["resolution"] == "stock-setting" and plan["conditions"] == row["externalConditions"]
            and any("unreserved custom placeholder" in t for t in plan["conditions"])
            and "outputSessionSettings" not in row, ("placeholder", i, row))


def idle_lookup(db, sql, canonical, row):
    """Recheck the compact idle backend before inspecting general registration requirements."""
    from check_session_lookup_cli import inspect, observe, previous
    from transition_replay import verdict
    for text in (sql, canonical):
        require(text.upper().startswith(("SET ", "SHOW ", "RESET ")) and ";" not in text.rstrip().removesuffix(";"),
                ("expected a single session command", text))
    live = observe(db, {}, sql)
    require(live == observe(db, {}, canonical) and row["externalConditions"] and
            (row["status"], row.get("diagnostic", {}).get("code")) == verdict(live["state"]), (sql, live, row))
    inspect(row, live)
    old = previous(row)
    require(old["staticContract"]["resolution"] == "registration" and
            old["staticContract"]["obligations"], (sql, old))
    return old


def compact(binary, path, forms, env, db):
    from check_session_lookup_cli import GENERATED
    pairs, left = samples(binary, path, forms, env)
    require(
        len(pairs) == 68 and digest(pairs[:60]) == REVIEWED and digest(pairs[60:]) == EXTRA_DIGEST,
        "unreviewed GUC grammar pairs",
    )
    for (i, q, c), a in zip(pairs, left, strict=True):
        row = a["static"]
        if i == 135:
            from check_role_routine_lookup_cli import restore
            row = restore(row, "00000")
        if i in GENERATED:
            row = idle_lookup(db, q, c, row)
        report = row["staticContract"]
        if i in PLACEHOLDER_WRITES:
            check_placeholder(i, q, row)
            continue
        if i in NAMED_IDENTITIES:
            check_named_identity(i, q, row)
            continue
        if i in (602, 665):
            check_authorization_reset(i, q, row)
            continue
        if i in MODE_DEFAULTS:
            check_mode_default(i, q, row)
            continue
        if i in STOCK:
            require(
                row["profile"] == LEGACY and row["status"] == report["status"] == "valid"
                and row["evidence"] == "declarative-derivation" and row["outputColumns"] == []
                and row["commandTag"] == report["operation"] == q.split()[0]
                and report["resolution"] == "stock-setting" and report["obligations"] == []
                and report["settings"] == [field(i)] and report["key"] == field(i)
                and report["action"]["kind"] in ("display", "identifier", "restore")
                and report["conditions"] == row["externalConditions"]
                and "outputSessionSettings" not in row,
                ("stock action", i, row),
            )
            continue
        status = "invalid" if i in {604, 664} else "unsupported"
        code = {604: "guc.snapshot", 664: "guc.reset", 135: "guc_all"}.get(
            i, "guc_name" if i in EXTRA else "guc_catalog"
        )
        require(
            row["profile"] == LEGACY
            and row["status"] == report["status"] == status
            and row["evidence"] == "none"
            and row["diagnostic"]["code"] == code,
            (i, row),
        )
        require(
            report["stage"] == "catalog-check"
            and report["conditions"]
            and report["kind"] == "session-setting-prerequisites"
            and report["obligations"] == [dict(field="sessionSettings", type="SessionGucContract.State")]
            and report["operation"] == q.split()[0]
            and report["settings"]
            == ([] if i == 135 else [field(i)] * (2 if i in {591, 592, 593, 594} else 1)),
            ("binding", i, report),
        )
        payload = next(iter(a["ast"]["guc"]["command"].values())) if i != 135 else {}
        require(report["scope"] == payload.get("scope", "implicit"), ("scope", i, report))
        if i == 604:
            require(
                report["input"] == dict(kind="snapshot", identifier="value_1")
                and report["resolution"] == "snapshot-refutation"
                and row["refutation"] == "transaction-snapshot",
                (i, report),
            )
        elif i == 664:
            require(
                report["resolution"] == "reset-refutation" and row["refutation"] == "transaction-reset",
                (i, report),
            )
        else:
            require(report["resolution"] == "registration", (i, report))
        if i in {607, 610, 633, 634}:
            require(report["input"] == dict(kind="values", arity=(3 if i == 633 else 2)), (i, report))
    return pairs, [a["static"] for a in left]


def compare(i, row, native):
    code, images, returned = native
    require(
        row["profile"] == PROFILE and "staticContract" not in row,
        ("session precedence", i, row.get("diagnostic")),
    )
    if code != "00000":
        require(
            row["status"] == "invalid"
            and row["diagnostic"]["code"] == "postgresql." + code
            and "outputSessionSettings" not in row,
            ("SQLSTATE", i, code, row.get("diagnostic")),
        )
        return
    require(row["status"] == "valid" and not row["warnings"], ("unexpected deferral", i, row.get("diagnostic")))
    entries = {e["name"].lower(): e for e in row["outputSessionSettings"]["entries"]}
    predicted = {
        k: {n: entries[n][k]["display"] for n in affected(i)} for k in ["current", "onCommit", "onRollback"]
    }
    require(
        predicted == images and row["resultRows"] == [list(t) for t in returned],
        ("backend image", i, predicted, images),
    )


def snapshot_controls(binary, path, ctl, env):
    from copy import deepcopy

    for iso, taken, scope, token, code in [
        ("repeatable read", False, "", "value_1", "22023"),
        ("serializable", False, "", "value_1", "22023"),
        ("repeatable read", True, "", "value_1", "25001"),
        ("repeatable read", False, "LOCAL ", "value_1", "0A000"),
    ]:
        data = deepcopy(env)
        state = data["sessionSettings"]
        state["snapshotTaken"] = taken
        e = next(e for e in state["entries"] if e["name"] == "transaction_isolation")
        e["current"] = dict(display=iso, overridden=True)
        sql = f"SET {scope}TRANSACTION SNAPSHOT '{token}'"
        pairs, left = samples(binary, path, [(604, sql)], data)
        compare(604, left[0]["static"], (code, None, None))
        import psycopg

        for q in pairs[0][1:]:
            with backend(ctl, None) as db:
                db.execute("BEGIN ISOLATION LEVEL " + iso)
                if taken:
                    db.execute("SELECT 1")
                try:
                    db.execute(q)
                except psycopg.Error as exc:
                    require(exc.sqlstate == code, ("snapshot precedence", q, code, exc.sqlstate))
                else:
                    raise AssertionError(("unexpected snapshot import", q))
                finally:
                    db.execute("ROLLBACK")
    schema = deepcopy(env)
    schema["sessionSettings"]["entries"] = [
        e for e in schema["sessionSettings"]["entries"] if e["name"] != "transaction_isolation"
    ]
    command = "SET TRANSACTION SNAPSHOT 'value_1'"
    row = typed(binary, path, [command], schema)[0]["static"]
    require(row["status"] == "unsupported" and row["diagnostic"]["code"] == "guc.scope", "missing isolation")
    candidate = "SET TRANSACTION SNAPSHOT '00000003-0000001A-1'"
    doc, = typed(binary, path, [candidate], dict(tables=[]))
    require(doc["static"]["diagnostic"]["code"] == "postgresql.0A000", doc)
    idle_lookup(ctl, candidate, doc["canonical"], doc["static"])
    # Isolation fails before file access in the idle projection. Once
    # isolation is sufficient, the registered backend still needs a live file.
    active = deepcopy(env)
    iso = next(e for e in active["sessionSettings"]["entries"] if e["name"] == "transaction_isolation")
    iso["current"] = dict(display="repeatable read", overridden=True)
    row = typed(binary, path, [candidate], active)[0]["static"]
    require(row["status"] == "unsupported" and row["diagnostic"]["code"] == "guc.scope", row)
    key = next(e for e in schema["sessionSettings"]["entries"] if e["name"].lower() == "timezone")
    key["vartype"] = "extension-string"
    row = typed(binary, path, ["SET TIME ZONE DEFAULT"], schema)[0]["static"]
    require(row["status"] == "invalid" and row["diagnostic"]["code"] == "guc.catalog", "stock name relabelled")


def reset_all(binary, path, bins, ctl, pair):
    from check_session_guc_cli import seed, pick

    pg = [
        str(bins / "psql"),
        "-h",
        ctl.info.host,
        "-p",
        str(ctl.info.port),
        "-U",
        ctl.info.user,
        "-d",
        ctl.info.dbname,
    ]
    state = seed(pg)
    state["phase"] = "active"
    e = pick(state, "work_mem")
    original = e["reset"]["display"]
    require(original != "8MB", "unexpected reset value")
    for k in ["current", "onCommit", "onRollback"]:
        e[k] = dict(display="8MB", overridden=True)
    for sql in pair[1:]:
        for outcome in ["COMMIT", "ROLLBACK"]:
            with backend(ctl, None) as db:
                db.execute("LOAD 'plpgsql'")
                db.execute("SET work_mem='8MB'")
                db.execute("BEGIN")
                db.execute(sql)
                require(scalar(db, "SHOW work_mem") == original, "immediate reset")
                db.execute(outcome)
                require(
                    scalar(db, "SHOW work_mem") == (original if outcome == "COMMIT" else "8MB"),
                    "terminal reset",
                )
    env = dict(tables=[], sessionSettings=state)
    generated, answers = samples(binary, path, [pair[:2]], env)
    row = answers[0]["static"]
    require(
        generated == [pair] and row["status"] == "valid" and row["commandTag"] == "RESET",
        ("RESET ALL", row.get("diagnostic")),
    )
    work = pick(row["outputSessionSettings"], "work_mem")
    require(work["current"] == work["onCommit"] == e["reset"] and work["onRollback"] == e["current"], work)
    state["allSettings"] = False
    row = typed(binary, path, [pair[1]], env)[0]["static"]
    require(row["status"] == "unsupported" and row["diagnostic"]["code"] == "guc.scope", "partial inventory")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    source = probes()
    require(all(source[i]["mode"] == "default" for i in IDS + EXTRA), IDS)
    forms = [(i, source[i]["sql"]) for i in IDS + EXTRA]
    with TemporaryDirectory() as root:
        root = Path(root)
        path = root / "input.json"
        lib = build(args.local_bin, root)
        observed = []
        with local_cluster(args.local_bin) as ctl:
            pairs, old = compact(args.binary, path, forms, dict(tables=[]), ctl)
            require(
                compact(args.binary, path, forms, dict(tables=[], rawModeVariables=[]), ctl) == (pairs, old),
                "descriptor disagreement",
            )
            reset_all(args.binary, path, args.local_bin, ctl, pairs[60])
            forms = [(i, q) for i, q in forms if i != 135]
            pairs = [p for p in pairs if p[0] != 135]
            for module, expected in [
                (None, "ae1276f1e18b4a0ff742b07445f8e139e6e0b6979b83024d5a98cd9f841ac020"),
                (lib, "4ad7919532b57fe7742f02036002d8673d317219b63882e6f12ef1d57d07b094"),
            ]:
                if module:
                    ctl.execute("CREATE ROLE witness_1; CREATE ROLE value_1")
                with backend(ctl, module) as db:
                    env = snapshot(db, module)
                native = []
                for i, q, c in pairs:
                    result = observe(ctl, module, i, q)
                    require(result == observe(ctl, module, i, c), ("native setting round trip", i))
                    if i in STOCK | MODE_DEFAULTS | PLACEHOLDER_WRITES | {602, 665}:
                        require(result[0] == "00000", ("stock setting rejected", i, result))
                    native.append((i, result))
                codes = [(i, r[0]) for i, r in native]
                extras = (
                    "3de90eeb5252e45408a95523f6b74d11cbe905b3030f7ca8e11f1b369a87fcbd"
                    if module
                    else "b728fa3bc891da7633fa62b9d811bc05676a370330de938afa286a7f95a9f19f"
                )
                require(
                    digest(codes[:60]) == expected and digest(codes[60:]) == extras, ("native GUC cases", codes)
                )
                observed.append(dict(Counter(code for _, code in codes)))
                new, answers = samples(args.binary, path, forms, env)
                require(pairs == new, "session changed rendering")
                for (i, result), a in zip(native, answers, strict=True):
                    compare(i, a["static"], result)
                if module is None:
                    snapshot_controls(args.binary, path, ctl, env)
    print(
        "Passed 68 GUC pairs in both compact spellings, fresh active backends and registered settings, with commit and rollback images.",
        observed,
    )


if __name__ == "__main__":
    main()
