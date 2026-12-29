#!/usr/bin/env python3
"""Match PostgreSQL's stored inquiry-call OIDs without executing the calls."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE, EXIT_CODES
from check_guarded_utility_syntax_cli import describe
from check_initial_expressions_cli import typed
from check_initial_routine_options_cli import assurance
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, require
from check_stock_query_analysis_cli import compare as compare_stock
from check_vendored_postgresql_cli import collect


PROFILE = "sqlean-pg16-privilege-inquiry-v0.1"
# These generated probes have fully typed arguments in the scalar
# catalog. OID operands and the untyped SET literal still need inquiry
# resolution. The NULL control below exercises a separate scalar rule.
SCALAR_PROBES = {
    1922, 1926, 2181, 2185, 2250, 2254, 2256, 2260, 2262, 2266,
    2268, 2272, 2390, 2394, 2705, 2709, 3000, 3004, 3006, 3010,
    3012, 3013, 3020, 3021, 3024, 3028, 3138, 3142, 6205,
}
SOURCES = {
    "contrib/pg_walinspect/sql/pg_walinspect.sql": [97, 99, 101, 103],
    "src/test/modules/unsafe_tests/sql/guc_privs.sql": [59, 60, 61, 63, 64, 65, 67, 68, 105, 106, 107, 140, 146],
    "src/test/regress/sql/foreign_data.sql": [493, 508],
    "src/test/regress/sql/misc_functions.sql": [87, 174, 176, 178],
    "src/test/regress/sql/privileges.sql": [
        1077, 1079, 1081, 1082, 1214, 1217, 1220, 1351, 1352, 1353, 1503, 1504,
        1574, 1575, 1576, 1582, 1583, 1589, 1590, 1618, 1619, 1627, 1628, 1629,
        1652, 1687, 1692, 1703, 1704, 1705, 1921, 1922],
}
PIN = "55a990e1ba6074c546a5ceb6ea6b10f2ea72d6bf7d2a9454cc09e3f768db4746"
CONTROLS = [
    ("has_table_privilege(1::bigint, 't', 'z')", 1924),
    ("has_table_privilege(1::smallint, 't', 'z')", 1924),
    ("has_table_privilege(1::oid, 2::oid, 'z')", 1925),
    ("has_table_privilege('r'::text, 't', 'z')", 1922),
    ("has_table_privilege('r'::varchar, 't', 'z')", 1922),
    ("pg_has_role(NULL, NULL)", 2709),
    ("pg_has_role('nonexistent', 'MEMBER')", 2709),
    ("has_table_privilege(true, 'x')", None),
    ("has_table_privilege(1.2, 'x')", None),
    ("has_parameter_privilege(123, 'set')", None),
    ("has_column_privilege('tab', 1, 'select')", None),
    ("has_table_privilege('user', 't', 45)", None),
]


def upstream():
    commit, _, rows, _ = collect()
    keys = {(f, line) for f, lines in SOURCES.items() for line in lines}
    selected = [sql for sql, refs in rows.items() if any((f, line) in keys for f, line, *_ in refs)]
    hashes = sorted(hashlib.sha256(sql.encode()).hexdigest() for sql in selected)
    require(commit == COMMIT and len(hashes) == len(keys) == 55 and
            hashlib.sha256("".join(hashes).encode()).hexdigest() == PIN, "Changed inquiry sources")
    return selected


def inventory(db):
    require(db.info.server_version == 160015, db.info.server_version)
    rows = db.execute("""
        SELECT oid, proname, proargtypes::text, prorettype, proretset, provariadic, pronargdefaults, prokind
        FROM pg_catalog.pg_proc WHERE pronamespace = 'pg_catalog'::regnamespace
          AND (proname ~ '^has_.*_privilege$' OR proname = 'pg_has_role') ORDER BY oid
    """).fetchall()
    require(len(rows) == 87 and len({row[1] for row in rows}) == 14, rows)
    signatures = {}
    for oid, name, types, *attributes in rows:
        require(attributes == [16, False, 0, 0, "f"] and re.fullmatch("[a-z_]+", name), (oid, attributes))
        signatures[oid] = (name, list(map(int, types.split())))
    # Check the complete implicit conversion matrix used by the judgment.
    casts = db.execute("""
        SELECT castsource, casttarget FROM pg_cast
        WHERE castsource IN (16,19,20,21,23,25,26,700,701,1042,1043,1700)
          AND casttarget IN (19,21,25,26) AND castcontext = 'i'
    """).fetchall()
    expected = {(a, b) for a in [19, 25, 1042, 1043] for b in [19, 25] if a != b}
    expected.update((a, 26) for a in [20, 21, 23])
    require(set(casts) == expected, casts)
    categories = dict(db.execute("SELECT oid, typcategory FROM pg_type WHERE oid IN (19,21,25,26)"))
    require(categories == {19: "S", 21: "N", 25: "S", 26: "N"}, categories)
    return signatures


def generated(signatures):
    for oid, (name, types) in signatures.items():
        # Use declared string and integer types to exercise implicit casts.
        args = ", ".join({19: "'u'::text", 21: "1::smallint", 25: "'v'::varchar",
                          26: "NULL::oid"}[t] for t in types)
        if name == "has_parameter_privilege" and len(types) == 2:
            args = "'abc'::char(3), 'set'"
        yield f"SELECT pg_catalog.{name}({args}) AS answer", oid


def check(db, args, path, cache, signatures, sql, oid, *, scalar=False):
    result, rendered = typed(args.binary, sql, path)
    require(typed(args.binary, rendered, path) == (result, rendered), ("unstable", sql))
    if args.baseline:
        require(result["status"] == "unsupported", ("already resolved", sql, result))
    for form in (sql, rendered):
        native = observe(db, form, cache)
        if oid is None:
            require(native == {"status": "prepare_error", "sqlstate": "42883"}, (form, native))
        else:
            require(native["status"] == "described" and not native["parameters"], (form, native))
            (label, base), = native["columns"]
            require(base == "boolean", (form, native))
            # Inspect the outer function in the stored target expression.
            # A prepared-statement descriptor alone cannot identify an overload.
            with db.transaction(force_rollback=True):
                db.execute("CREATE TEMP VIEW inquiry_probe AS " + form)
                tree, = db.execute("""SELECT ev_action::text FROM pg_rewrite
                    WHERE ev_class='pg_temp.inquiry_probe'::regclass AND rulename='_RETURN'""").fetchone()
                match = re.search(r":targetList \(\{TARGETENTRY :expr \{FUNCEXPR :funcid (\d+) ", tree)
                require(match and int(match[1]) == oid, (form, oid, tree[:1250]))
        if args.baseline:
            continue
        for tier, expected in [("contract", "valid" if oid else "invalid"),
                               ("checked", "checked" if oid else "rejected")]:
            proc = subprocess.run([args.binary, "--assurance", tier, "--schema", path],
                                  input=form, text=True, capture_output=True, timeout=35)
            doc = json.loads(proc.stdout)
            require(proc.returncode == EXIT_CODES[expected] and not proc.stderr and doc["status"] == expected,
                    (form, tier, doc))
            if tier == "contract":
                require(doc == result, (form, result, doc))
            if scalar:
                # Basic SELECT reports a descriptor. The independent pg_rewrite
                # check above still requires the precise procedure on both forms.
                contract = tier == "contract"
                require(doc == dict(
                    status=expected, profile="sqlean-basic-select-v0.37", catalogUnchanged=True,
                    assurance="declarative" if contract else "executable",
                    evidence="declarative-derivation" if contract else "checker-acceptance",
                    typePrecision="exact" if contract else "family", outputCollations=[None],
                    outputColumns=[dict(name=label, type="bool", nullable=True)]), (form, tier, doc))
                continue
            require(doc["profile"] == PROFILE and doc["externalConditions"], (form, tier, doc))
            if oid is None:
                require(doc["diagnostic"]["code"] == "postgresql.42883" and "procedureOid" not in doc, doc)
            else:
                require(doc["procedureOid"] == oid and doc["argumentTypeOids"] == signatures[oid][1]
                        and doc["returnsSet"] is False and doc["catalogUnchanged"] is True
                        and doc["outputColumns"] == [{"name": label, "type": "bool", "nullable": True}]
                        and doc["outputCollations"] == [None], (form, doc))


def oid_inputs(db, args, path, cache):
    accepted = ["5", "00017", "  +07 ", "-1", "-2147483648", "4294967295",
                "0x10", "0XFFFFFFFF", "-0x80000000", "037777777777"]
    syntax = ["", "08", "0x", "0o17", "1_5", "5 6", "not_an_oid", "+", "-08"]
    overflow = ["4294967296", "-2147483649", "040000000000", "0x100000000",
                "18446744073709551616"]
    for raw in accepted + syntax + overflow:
        sql = f"SELECT has_column_privilege('{raw}'::pg_catalog.oid, 'key', 'SELECT')"
        result, canonical = typed(args.binary, sql, path)
        require(typed(args.binary, canonical, path) == (result, canonical), (sql, canonical))
        for form in (sql, canonical):
            native = observe(db, form, cache)
            state = "22P02" if raw in syntax else "22003"
            if raw in accepted:
                require(native == {"status": "described", "parameters": [],
                                   "columns": [["has_column_privilege", "boolean"]]}, (form, native))
            else:
                require(native == {"status": "prepare_error", "sqlstate": state}, (form, native))
            if args.baseline:
                require(result["status"] == "invalid" and result["diagnostic"]["code"] == "cast_signature",
                        (form, result))
            elif raw in accepted:
                require(result["status"] == "valid" and
                        result["outputColumns"] == [{"name": "has_column_privilege", "type": "bool",
                                                     "nullable": True}], (form, result))
            else:
                require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + state,
                        (form, result))
    for raw in ("0b10", "18446744073709551615"):
        sql = f"SELECT has_column_privilege('{raw}'::pg_catalog.oid, 'key', 'SELECT')"
        if not args.baseline:
            value, _ = typed(args.binary, sql, path)
            require(value["status"] == "unsupported" and value["diagnostic"]["code"] == "literal_input", value)


def numeric_boundaries(db, args, path, cache):
    # PostgreSQL reads even a nested literal before selecting the overload.
    bad_args = ("1e200000", "1e-200000", "0e-200000", "1e200000::int",
                "(1e200000 + 1)::integer", "1e-200000::integer")
    cases = [(f"SELECT has_table_privilege({arg}, 'x')", False) for arg in bad_args]
    if not args.baseline:
        # Exercise storage weight, display scale and exponent parsing separately.
        # Leading zeros do not consume weight. Trailing fractional zeros do
        # count toward scale, even when the significand itself is zero.
        for good, bad in (("1e131071", "1e131072"), ("1e-16383", "1e-16384"),
                          ("0.01e131073", "00.01e131074"), ("1.00e-16381", "1.0e-16383"),
                          ("0e200000", "0e-200000"), ("0e1073741823", "0e1073741824")):
            cases.extend([(f"SELECT {good}", True), (f"SELECT {bad}", False)])
    for sql, accepted in cases:
        expected = ({"status": "described", "parameters": [], "columns": [["?column?", "numeric"]]}
                    if accepted else {"status": "prepare_error", "sqlstate": "22003"})
        for schema in ((path,) if args.baseline else (None, path)):
            result, rendered = typed(args.binary, sql, schema)
            require(typed(args.binary, rendered, schema) == (result, rendered), sql)
            for form in (sql, rendered):
                native = observe(db, form, cache)
                require(native == expected, (form, native))
                for tier in (("contract",) if args.baseline else ("contract", "checked")):
                    review = assurance(args.binary, form, tier, schema)
                    require("procedureOid" not in review, (form, review))
                    if tier == "contract":
                        require(result == review, (result, review))
                    if args.baseline:
                        require(review["status"] == "unsupported" and
                                review["diagnostic"]["code"] == "function_signature", (form, review))
                    elif accepted:
                        # The executable tier deliberately reports scalar families.
                        exact = tier == "contract"
                        require(review["status"] == ("valid" if exact else "checked")
                                and review["typePrecision"] == ("exact" if exact else "family")
                                and review["outputColumns"] == [{"name": "?column?", "nullable": False,
                                                                "type": "numeric" if exact else "real"}],
                                (form, tier, review))
                    else:
                        require(review["status"] == ("invalid" if tier == "contract" else "rejected")
                                and review["diagnostic"]["code"] == "postgresql.22003"
                                and review["evidence"] == "none" and "outputColumns" not in review,
                                (form, tier, review))


def missing_schema(db, args, path, cache):
    for sql, reason in [("SELECT private.pg_has_role('a', 'b')", "function_signature"),
                        ("SELECT has_table_privilege('t'::private.oid, 'x')", "cast_type")]:
        result, canonical = typed(args.binary, sql, path)
        require(typed(args.binary, canonical, path) == (result, canonical), sql)
        for form in (sql, canonical):
            require(observe(db, form, cache) == {"status": "prepare_error", "sqlstate": "3F000"}, form)
            for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                review = assurance(args.binary, form, tier, path)
                claim = review["expressionResolution"]
                require(review["status"] == status and review["diagnostic"]["code"] == "postgresql.3F000"
                        and review["evidence"] == "none" and "procedureOid" not in review
                        and review["externalConditions"] and claim["name"] == "private"
                        and claim["rule"] == "schema" and claim["sqlstate"] == "3F000"
                        and claim["priorDiagnostic"]["code"] == reason, (form, tier, review))
                if tier == "contract":
                    require(result == review, (result, review))


def stock_boundaries(db, args, path):
    supplied = path.with_name("supplied.json")
    supplied.write_text('{"tables":[], "tableFunctions":[]}')
    for sql, state, fields in [
        ("SELECT pg_has_role('xx',2,3,4)", "42883", []),
        ("""SELECT has_table_privilege('a' COLLATE "C", 'b', 'Z')""", "00000", [["has_table_privilege", 16]]),
    ]:
        result, canonical = typed(args.binary, sql, path)
        require(typed(args.binary, canonical, path) == (result, canonical), sql)
        for form in (sql, canonical):
            require(describe(db, form) == (state, list(map(tuple, fields))), ("native drift", form))
            prior, _ = typed(args.binary, form, supplied)
            require(prior["status"] == "unsupported" and prior["diagnostic"]["code"] == "function_signature"
                    and "queryAnalysis" not in prior, (form, prior))
            if args.baseline:
                require(result["status"] == "unsupported", (form, result))
            else:
                compare_stock(result, "function_signature", dict(occurrence=form, sqlstate=state, fields=fields))
                require(result["queryAnalysis"]["rule"] == "stock-call" and
                        result["staticContract"]["kind"] == "select-application" and
                        result["priorDiagnostic"] == prior["diagnostic"], (form, result))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, connection(args) as client:
        path = Path(tmp) / "schema.json"
        path.write_text('{"tables":[]}')
        with psycopg.connect(host=client[client.index("-h")+1], user=client[client.index("-U")+1],
                             dbname="postgres", autocommit=True) as db:
            signatures, cache = inventory(db), {}
            oid_inputs(db, args, path, cache)
            numeric_boundaries(db, args, path, cache)
            if not args.baseline:
                for expr in ("NULLIF('1'::pg_catalog.oid, '1')", "NULLIF('1', 1::pg_catalog.oid)",
                             "NULLIF(1::pg_catalog.oid, '1')", "1e5::int"):
                    check(db, args, path, cache, signatures, f"SELECT has_table_privilege({expr}, 'x')", 1927)
                bad = "SELECT has_table_privilege(NULLIF(1::pg_catalog.oid, '08'), 'x')"
                bad_result, canonical = typed(args.binary, bad, path)
                require(typed(args.binary, canonical, path) == (bad_result, canonical) and
                        bad_result["status"] == "invalid" and
                        bad_result["diagnostic"]["code"] == "postgresql.22P02", bad_result)
                for form in (bad, canonical):
                    require(observe(db, form, cache) == {"status": "prepare_error", "sqlstate": "22P02"}, form)
            for q in upstream():
                name = re.search(r"(?i)\b(has_\w+_privilege)\(", q)[1].lower()
                choices = [oid for oid, (n, params) in signatures.items() if n == name]
                # Select the native procedure independently of the parser.
                with db.transaction(force_rollback=True):
                    db.execute("CREATE TEMP VIEW source_call AS " + q)
                    tree, = db.execute("""SELECT ev_action::text FROM pg_rewrite
                        WHERE ev_class='pg_temp.source_call'::regclass AND rulename='_RETURN'""").fetchone()
                    oid = int(re.search(r":funcid (\d+) ", tree)[1])
                    require(oid in choices, (name, oid))
                check(db, args, path, cache, signatures, q, oid)
            require(SCALAR_PROBES == {oid for oid, (name, types) in signatures.items() if 26 not in types
                                      and not (name == "has_parameter_privilege" and len(types) == 2)},
                    "changed scalar inquiry signatures")
            for q, oid in generated(signatures):
                check(db, args, path, cache, signatures, q, oid, scalar=oid in SCALAR_PROBES)
            for expr, oid in CONTROLS:
                # Bare NULL selects the string category over OID. The other
                # control using 2709 has text literals and keeps inquiry evidence.
                scalar = expr == "pg_has_role(NULL, NULL)"
                if scalar:
                    require(oid == 2709 and signatures[oid] == ("pg_has_role", [19, 25])
                            and signatures[2710] == ("pg_has_role", [26, 25]), "changed role overloads")
                check(db, args, path, cache, signatures, "SELECT " + expr, oid, scalar=scalar)
            missing_schema(db, args, path, cache)
            stock_boundaries(db, args, path)
            path.write_text('{"tables":[], "tableFunctions":[]}')
            require(typed(args.binary, "SELECT pg_has_role('x','y')", path)[0]["status"] == "unsupported",
                    "must respect richer catalogs")
    print("Verified 55 upstream privilege inquiries, 87 pg_proc signatures, 12 cast controls, "
          "24 OID inputs and six nested numeric boundaries." if args.baseline else
          "Verified 55 upstream privilege inquiries, 87 pg_proc signatures, 12 cast controls, "
          "24 OID inputs, 19 numeric boundaries, two schema errors, two stock calls and five other deferrals.")


if __name__ == "__main__":
    main()
