#!/usr/bin/env python3
"""Compare standalone PARALLEL edits with an isolated PostgreSQL 16.15 cluster.

Execute only the pinned ALTER commands in rollback transactions. No
extension is installed. An existing conditional public function contract
gets a second, independent comparison against its explicit precondition.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql as psql

from audit_postgresql_extension_statements import inventory
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_routine_properties_cli import ATTRS

PAIRS = "165ede969e0931c8a9b6fa8b6e7dad855bf5fb3babd8a0c7ec840b23476905aa"
PREREQUISITES = "aff4356ccfa7b8386f28c13335f3d9b28fc74b8638fd68683ba2d120781fa494"
PRIOR_COMPACT = "b857522ea21f933514499e74e3c331016108137962c6091ff227818024aee738"
PRIOR_DEFAULT = "bcd630382a518a524156cb85331af28a5a55b699d51e7a0d379ad0f73ea45dee"
COMPACT_DIAGNOSTICS = "04a5fc03b8c34f91cf56a7a03efcc9706c25da3e1164400e82a8b51240d72ab1"
DEFAULT_DIAGNOSTICS = "012d7ff50d958713aed3b06fdd4ab47954b1884813eaf24ad232097bfda944ef"
NATIVE = "55bc20585e5141cbc6639f1c91d09feea828474c1a0898980a0f5e4d570baa55"
MODIFIER_PAIRS = "fcacb3e5211d097c5146179eb28de2e57b78dedfa400abd619e83985ab0f90c9"
BAD_MODIFIERS = ["numeric(0)", "numeric(1001)", "numeric(1,1001)", "numeric(1,-1001)",
                 "varchar(0)", "char(0)", "bit(0)", "varbit(0)", "char(10485761)",
                 "varchar(10485761)", "bit(83886081)", "numeric(0)[]", "numeric(0) array"]
VALID_MODIFIERS = ["numeric(10)", "numeric(3,-2)", "timestamp(7)", "time(7) with time zone", "interval(7)"]
EMPTY = {"tables": []}
STOCK = ["current_database", "current_schema", "gen_random_uuid", "left", "now", "pg_backend_pid",
         "quote_ident", "right"]
CONTROLS = [
    "ALTER FUNCTION pg_catalog.gen_random_uuid() PARALLEL RESTRICTED",
    "ALTER FUNCTION gen_random_uuid() PARALLEL UNSAFE",
    "ALTER FUNCTION gen_random_uuid PARALLEL SAFE",
    "ALTER ROUTINE pg_catalog.gen_random_uuid() PARALLEL UNSAFE",
    "ALTER FUNCTION pg_catalog.gen_random_uuid(integer) PARALLEL SAFE",
    "ALTER FUNCTION gen_random_uuid(text) PARALLEL RESTRICTED",
    "ALTER FUNCTION public.gen_random_uuid() PARALLEL SAFE",
    "ALTER FUNCTION missing.gen_random_uuid() PARALLEL UNSAFE",
    "ALTER FUNCTION missing.gen_random_uuid(does_not_exist) PARALLEL SAFE",
    "ALTER FUNCTION gen_random_uuid(missing.t) PARALLEL RESTRICTED",
    "ALTER FUNCTION pg_catalog.abs(text) PARALLEL SAFE",
    "ALTER FUNCTION gen_random_uuid(numeric(1)) PARALLEL SAFE",
    "ALTER FUNCTION gen_random_uuid(varchar(2)) PARALLEL SAFE",
    "ALTER FUNCTION pg_catalog.now() PARALLEL UNSAFE",
    "ALTER FUNCTION quote_ident(text) PARALLEL SAFE",
    "ALTER FUNCTION current_database() PARALLEL RESTRICTED",
    "ALTER FUNCTION pg_backend_pid() PARALLEL SAFE",
    "ALTER FUNCTION left(text, integer) PARALLEL RESTRICTED",
    "ALTER FUNCTION right(text, integer) PARALLEL RESTRICTED",
    "ALTER FUNCTION current_schema() PARALLEL RESTRICTED",
]


def pairs(binary, bins, path):
    _, rows = inventory(bins)
    pattern = re.compile(r"^alter\s+function\s+.*\bparallel\s+(?:safe|restricted|unsafe)\s*;?$", re.I | re.S)
    commands = [(r["source"], r["line"], r["ordinal"], r["sql"]) for r in rows if pattern.match(r["sql"])]
    require(len(commands) == 917, "extension property population changed")
    commands.extend(("control", 0, i, s) for i, s in enumerate(CONTROLS, 1))
    first = typed(binary, path, [c[-1] for c in commands], None)
    paired = [(*c, a["canonical"]) for c, a in zip(commands, first, strict=True)]
    require(fingerprint(paired) == PAIRS, ("unexpected ALTER input", fingerprint(paired)))
    return paired, first


def snapshot(db, schema, names):
    where = " FROM pg_proc p WHERE pronamespace=%s::regnamespace AND proname::text=ANY(%s)"
    meta = db.execute("SELECT proname, proargtypes::oid[]::int[], prorettype::int, prokind, "
                      "pg_get_userbyid(proowner)" + where + " ORDER BY p.oid", (schema, names)).fetchall()
    attrs, = db.execute(ATTRS.split("FROM pg_proc p WHERE")[0] + where, (schema, names)).fetchone()
    require(sorted(x[0] for x in meta) == sorted(names), (schema, names, meta))
    result = {}
    for (name, inputs, ret, kind, owner), fields in zip(meta, attrs, strict=True):
        require(kind == "f" and owner == "sqlean_test", (name, kind, owner))
        result[name] = dict(name=name, inputTypeOids=inputs, resultTypeOid=ret, before=fields)
    return result


def observe(db, statement, before):
    try:
        with db.transaction(force_rollback=True):
            db.execute(statement)
            after = snapshot(db, "pg_catalog", STOCK)
            require(before.keys() == after.keys(), "stock lookup changed")
            name = re.search(r'(?i)\b(?:function|routine)\s+(?:"?pg_catalog"?\.)?"?(\w+)', statement)[1]
            require(name in before and all(after[k] == v for k, v in before.items() if k != name), statement)
            return "00000", dict(before[name], after=after[name]["before"])
    except psycopg.Error as error:
        require(error.sqlstate in {"42704", "42883", "3F000", "22023"}, (statement, error))
        return error.sqlstate, None


def verify_public(db, text, model):
    """Reify the earlier compact contract's single, user-owned function."""
    obj, = model["catalog"]["objects"]
    require(obj["schema"] == "public" and obj["kind"] == "function", obj)
    name, args = obj["name"], obj["arguments"]
    require(set(args) <= {"text", "boolean", "smallint", "integer", "bigint", "uuid"}, args)
    create = psql.SQL("CREATE FUNCTION public.{}({}) RETURNS integer LANGUAGE sql RETURN 1").format(
        psql.Identifier(name), psql.SQL(", ").join(map(psql.SQL, args)))
    with db.transaction(force_rollback=True):
        db.execute(create)
        for phase in ("before", "after"):
            if phase == "after":
                db.execute(text)
            actual = snapshot(db, "public", [name])[name]
            expected, = model[phase]["attributes"]
            require(expected["oid"] == obj["oid"] and actual["resultTypeOid"] == 23 and
                    actual["before"] == dict(expected, oid=actual["before"]["oid"]), (text, actual, expected))


def native(paired, compact, bins, modifiers):
    models = [r["static"].get("routineAttributes") for r in compact]
    require(fingerprint([r["static"] for r, m in zip(compact, models, strict=True) if m]) == PRIOR_COMPACT,
            "prior conditional public function judgments changed")
    records = []
    with local_cluster(bins) as db:
        before = snapshot(db, "pg_catalog", STOCK)
        for sql, canonical, expected in modifiers:
            for text in (sql, canonical):
                require(observe(db, text, before) == (expected, None), ("modifier lookup", text))
        for (source, line, ordinal, sql, canonical), model in zip(paired, models, strict=True):
            state, change = observe(db, sql, before)
            require(observe(db, canonical, before) == (state, change), ("rendering changed result", sql))
            if model:
                require(state == "42883" and source != "control", sql)
                for text in (sql, canonical):
                    verify_public(db, text, model)
            records.append(dict(source=source, line=line or None, ordinal=ordinal, sqlSha256=sha(sql),
                                canonicalSha256=sha(canonical), sqlstate=state, change=change,
                                compactPublic=bool(model)))
        require(before == snapshot(db, "pg_catalog", STOCK), "stock change survived rollback")
    require(sum(bool(m) for m in models) == 117, "wrong conditional count")
    counts = Counter(r["sqlstate"] for r in records[:917])
    require(counts == {"00000": 1, "42704": 457, "42883": 459}, counts)
    require(fingerprint([before, records]) == NATIVE, ("native ALTER data", fingerprint([before, records])))
    return records, before


def verify(binary, path, paired, docs, records, compact, pool):
    rendered = typed(binary, path, [r[-1] for r in paired], EMPTY if compact else None)
    previous, diagnostics, checks = [], [], []
    for row, item, printed, native_row in zip(paired, docs, rendered, records, strict=True):
        source, _, _, sql, canonical = row
        require(item["ast"] == printed["ast"] and item["canonical"] == canonical == printed["canonical"]
                and item["static"] == printed["static"], ("round trip", sql))
        cmd = item["ast"]["routineProperties"]["command"]
        target = cmd["identity"]
        doc = item["static"]
        state = native_row["sqlstate"]
        old_public = compact and native_row["compactPublic"]
        success = state == "00000" or old_public
        require(doc["assurance"] == "declarative" and
                doc["status"] == ("valid" if success else "invalid") and
                doc["evidence"] == ("declarative-derivation" if success else "none"), (sql, state, doc))
        if not success:
            require(doc["diagnostic"]["code"] == "postgresql." + state, (sql, state, doc))
        result = doc.get("initialParallel")
        if result is None:
            previous.append(doc)
        else:
            diagnostics.append(result["priorDiagnostic"])
            require(not old_public and result["change"] == native_row["change"] and
                    result["name"] == target["name"] and result["schema"] == target["schema"] and
                    result["signatureWritten"] == (target["arguments"] is not None) and
                    doc["externalConditions"], (sql, state, doc, native_row))
            if success:
                change = result["change"]
                require(doc["catalogUnchanged"] == (change["before"] == change["after"]), (sql, doc))
        if source != "control":
            require(bool(result) == (not old_public if compact else success), (sql, doc))
        checked = dict(doc, assurance="executable", status="checked" if success else "rejected",
                       evidence="checker-acceptance" if success else "none")
        if success:
            checked["typePrecision"] = "family"
        for text in (sql, canonical):
            checks.append((text, "checked", checked))
            if source == "control":
                checks.append((text, "contract", doc))
    require(fingerprint(previous) == (PRIOR_COMPACT if compact else PRIOR_DEFAULT),
            ("prior judgments changed", compact, fingerprint(previous)))
    require(fingerprint(diagnostics) == (COMPACT_DIAGNOSTICS if compact else DEFAULT_DIAGNOSTICS),
            ("prior diagnostics changed", compact, fingerprint(diagnostics)))
    if compact:
        require(fingerprint([r["static"].get("staticContract") for r in docs]) == PREREQUISITES,
                "compact prerequisites changed")

    def compare(case):
        text, tier, expected = case
        actual = assurance(binary, text, tier, path if compact else None)
        require(actual == expected, (text, tier, actual, expected))

    list(pool.map(compare, checks))
    return dict(shippedDecisions=sum("initialParallel" in row["static"] for row in docs[:917]),
                controlDecisions=sum("initialParallel" in row["static"] for row in docs[917:]),
                priorDecisions=len(previous), assuranceChecks=len(checks))


def modifier_cases(binary, path):
    """Bounds errors precede a missing overload. Excess time precision still resolves the input type."""
    texts = [f"ALTER FUNCTION gen_random_uuid({t}) PARALLEL SAFE" for t in BAD_MODIFIERS + VALID_MODIFIERS]
    states = ["22023"] * len(BAD_MODIFIERS) + ["42883"] * len(VALID_MODIFIERS)
    paired = []
    for schema in (None, EMPTY):
        first = typed(binary, path, texts, schema)
        rendered = [doc["canonical"] for doc in first]
        second = typed(binary, path, rendered, schema)
        paired = list(zip(texts, rendered, states, strict=True))
        require(fingerprint(paired) == MODIFIER_PAIRS, ("unexpected modifier input", fingerprint(paired)))
        for (sql, canonical, state), a, b in zip(paired, first, second, strict=True):
            doc = a["static"]
            require(a["ast"] == b["ast"] and b["canonical"] == canonical and doc == b["static"] and
                    doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state,
                    ("modifier round trip", sql, a, b))
            for text in (sql, canonical):
                checked = assurance(binary, text, "checked", path if schema else None)
                require(checked == dict(doc, status="rejected", assurance="executable"), (sql, checked, doc))
    return paired


def boundaries(binary, path):
    for schema in (dict(tables=[], routinePropertyState=dict(attributes=[], supports=[], current=[])),
                   dict(tables=[], views=[]),
                   dict(tables=[dict(name="app", columns=[dict(name="v", type="integer")])])):
        path.write_text(json.dumps(schema))
        for tier in ("checked", "contract"):
            doc = assurance(binary, CONTROLS[0], tier, path)
            require("initialParallel" not in doc, ("supplied catalog overridden", schema, doc))
    for sql in ("ALTER FUNCTION pg_catalog.abs(integer) PARALLEL SAFE",
                "ALTER FUNCTION abs PARALLEL SAFE"):
        for schema in (None, EMPTY):
            doc = typed(binary, path, [sql], schema)[0]["static"]
            require("initialParallel" not in doc, ("partial overload inventory", sql, doc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", default=EXE, type=Path)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    binary, bins = Path(args.binary).resolve(), args.local_bin.resolve()
    hashes = {key: digest(p) for key, p in (("binarySha256", binary), ("postgresSha256", bins / "postgres"),
                                            ("driverSha256", Path(__file__)))}
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        path = Path(tmp) / "context.json"
        paired, first = pairs(binary, bins, path)
        compact = typed(binary, path, [r[3] for r in paired], EMPTY)
        modifiers = modifier_cases(binary, path)
        records, stock = native(paired, compact, bins, modifiers)
        shared = verify(binary, path, paired, first, records, False, pool)
        explicit = verify(binary, path, paired, compact, records, True, pool)
        boundaries(binary, path)
    require(digest(binary) == hashes["binarySha256"] and digest(bins / "postgres") == hashes["postgresSha256"],
            "executables changed during comparison")
    report = dict(**hashes, serverVersion=160015, inputs=917, controls=len(CONTROLS), pairsSha256=PAIRS,
                  modifierControls=len(modifiers), modifierPairsSha256=MODIFIER_PAIRS,
                  nativeSha256=NATIVE, counts=Counter(r["sqlstate"] for r in records[:917]),
                  conditionalPublic=sum(r["compactPublic"] for r in records), shared=shared, explicit=explicit)
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(report, records=records, stock=stock, modifiers=modifiers),
                                               sort_keys=True, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
