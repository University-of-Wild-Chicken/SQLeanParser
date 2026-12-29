#!/usr/bin/env python3
"""Verify conditional scalar projections without executing any input SELECT.

The only DDL runs on a disposable PostgreSQL cluster. Temporary views let
us check the exact function and operator identities chosen at parse time,
including internal calls that the wire-level result descriptor conceals.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-function-projection-v0.1"
RESOLVED = ids("""
    16517 16525 19506-19508 19512-19540 19546-19549 19590-19593 19603-19616 19692-19718 19801 19803
    19805-19807 19809 19811-19813 19815 19817-19823 19827 19831-19862 19898-19899 19912-19939
    20176-20184 20187-20196 20398-20414 20654-20679 20708-20714 20805-20824 20886 21227-21236
    21279-21280 21345-21347 21352-21363 22145-22152 22215 22227-22231 22320-22327 23368-23382 23410
    23412-23413 23416-23419 35278-35280 36375-36379 36382-36384 36718-36724 36728-36730
""")
PAIRS = "54249450841e0e918537d7e681e275687597acb221ff0a677cffd5f22d9ee514"
TREES = "06b2097b573b82455efcd06920c136db956530a11753d1042bce42674ec478a4"
PRIOR = "ebf9066eaf0aa14655b16b13db3bab8c8564c8d07e16f45dbfe3936065942d3b"
PLAN = "2777453cfd3d519c59986facfd65b5e1b8ba8230fa572c2c7f7409741755b07e"
NATIVE = "ccc445dcbb56bfdbc17da871a5b76f65bf9913f4056d3944f6428b84829d4026"
EXTENSIONS = {"cube": "1.5", "earthdistance": "1.2", "fuzzystrmatch": "1.2", "ltree": "1.2",
              "dblink": "1.2", "adminpack": "2.1", "pageinspect": "1.12", "pg_trgm": "1.6",
              "unaccent": "1.1", "pgstattuple": "1.5", "uuid-ossp": "1.1"}
TYPE_NAMES = {"float8": "double precision", "float4": "real", "int4": "int32", "int8": "bigint",
              "int2": "smallint", "_text": "text[]"}


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in RESOLVED}


def previous(row):
    diagnostic = dict(code="function_signature",
                      message="User-defined functions and other built-ins require a separate signature profile")
    return dict(assurance="declarative", diagnostic=diagnostic, evidence="none",
                profile="sqlean-basic-select-v0.37", staticContract=row["application"], status="unsupported")


def inspect(row):
    plan = row["staticContract"]
    require(row["status"] == "valid" and row["profile"] == PROFILE and row["evidence"] == "declarative-derivation"
            and row["typePrecision"] == "exact" and row["catalogUnchanged"] and "diagnostic" not in row
            and plan["status"] == "valid" and plan["kind"] == "select-function-projection"
            and plan["bindings"] and any(b["provider"] != "pg_catalog" for b in plan["bindings"])
            and plan["conditions"] == row["externalConditions"] and len(plan["conditions"]) == 3, row)
    for b in plan["bindings"]:
        require(len(b["inputs"]) == len(b["arguments"]) and b["kind"] in ("function", "operator")
                and b["provider"] in {*EXTENSIONS, "pg_catalog"}, b)
    return row["outputColumns"], row["outputCollations"], plan["bindings"]


def verify_changed(indexed):
    require([i for i, r in indexed] == RESOLVED and digest([(i, *inspect(r)) for i, r in indexed]) == PLAN,
            "changed conditional projections")
    require(digest([previous(r) for _, r in indexed]) == PRIOR, "previous application obligations changed")


def inventory(db):
    from psycopg.sql import Identifier, SQL
    for name in EXTENSIONS:
        db.execute(SQL("CREATE EXTENSION {}").format(Identifier(name)))
    versions = dict(db.execute("SELECT extname, extversion FROM pg_extension WHERE extname <> 'plpgsql'"))
    require(versions == EXTENSIONS, versions)
    # Identify extension members by OID, including resolved overloads and
    # argument order. pg_catalog is a separate provider for the builtin leaves.
    functions = db.execute("""
        SELECT p.oid, coalesce(e.extname, 'pg_catalog'), p.proname,
               ARRAY(SELECT a.typname FROM unnest(p.proargtypes) WITH ORDINALITY v(ty,i)
                     JOIN pg_type a ON a.oid=v.ty ORDER BY v.i), t.typname
        FROM pg_proc p JOIN pg_type t ON t.oid=p.prorettype
        LEFT JOIN pg_depend d ON d.classid='pg_proc'::regclass AND d.objid=p.oid
             AND d.refclassid='pg_extension'::regclass AND d.deptype='e'
        LEFT JOIN pg_extension e ON e.oid=d.refobjid
        WHERE (p.pronamespace='pg_catalog'::regnamespace OR
               (e.oid IS NOT NULL AND p.pronamespace='public'::regnamespace))
          AND p.prokind='f' AND NOT p.proretset AND p.provariadic=0 AND p.pronargdefaults=0""")
    rows = {("function", oid): (provider, name, tuple(args), result)
            for oid, provider, name, args, result in functions}
    operators = db.execute("""
        SELECT o.oid, coalesce(e.extname, 'pg_catalog'), o.oprname, l.typname, r.typname, t.typname
        FROM pg_operator o LEFT JOIN pg_type l ON l.oid=o.oprleft
        JOIN pg_type r ON r.oid=o.oprright JOIN pg_type t ON t.oid=o.oprresult
        LEFT JOIN pg_depend d ON d.classid='pg_operator'::regclass AND d.objid=o.oid
             AND d.deptype='e' AND d.refclassid='pg_extension'::regclass
        LEFT JOIN pg_extension e ON e.oid=d.refobjid
        WHERE o.oprnamespace='pg_catalog'::regnamespace OR
              (e.oid IS NOT NULL AND o.oprnamespace='public'::regnamespace)""")
    rows.update({("operator", oid): (provider, name, (left, right), result)
                 for oid, provider, name, left, right, result in operators})
    return rows


def view(db, sql, desc, catalog):
    # The pinned statements are single SELECTs. Only the view definition
    # is analyzed. Never run a query against the resulting view.
    names = ", ".join(f"v{i}" for i in range(len(desc)))
    with db.transaction(force_rollback=True):
        db.execute(f"CREATE TEMP VIEW function_projection({names}) AS " + sql)
        attrs = db.execute("""
            SELECT a.atttypid, t.typbasetype, n.nspname, t.typname, a.atttypmod, a.attcollation
            FROM pg_attribute a JOIN pg_type t ON a.atttypid=t.oid JOIN pg_namespace n ON t.typnamespace=n.oid
            WHERE a.attrelid='pg_temp.function_projection'::regclass AND a.attnum>0 ORDER BY a.attnum""")
        columns = []
        for (name, wire, mod), (oid, base, schema, typ, modifier, coll) in zip(desc, attrs, strict=True):
            require(wire == (base or oid) and mod == modifier and coll in (0, 100), (sql, name, typ, wire, oid))
            if typ == "numeric":
                require(modifier >= 4, (typ, modifier))
                label = f"numeric({(modifier-4) >> 16},{(modifier-4) & 2047})"
            else:
                require(modifier == -1, (typ, modifier))
                label = TYPE_NAMES.get(typ, typ) if schema == "pg_catalog" else f"{schema}.{typ}"
            columns.append([name, label, "default" if coll else None])
        tree, = db.execute("""SELECT ev_action::text FROM pg_rewrite
                WHERE ev_class='pg_temp.function_projection'::regclass AND rulename='_RETURN'""").fetchone()
        bindings = []
        for marker, oid in re.findall(r":(funcid|opno) (\d+)\b", tree):
            kind = "function" if marker == "funcid" else "operator"
            provider, name, args, result = catalog[(kind, int(oid))]
            if provider != "pg_catalog" or name in {"pi", "octet_length", "abs"}:
                bindings.append((kind, provider, name, args, result))
        return dict(columns=columns, bindings=sorted(bindings))


def compare(report, actual):
    columns, collations, bindings = inspect(report)
    require([[col["name"], col["type"], coll] for col, coll in zip(columns, collations, strict=True)]
            == actual["columns"], (columns, collations, actual))
    uses = [(b["kind"], b["provider"], b["name"], tuple(b["arguments"]), b["result"]) for b in bindings]
    require(sorted(uses) == actual["bindings"], (uses, actual))


def replay(args, path, db):
    from check_select_obligations_cli import native
    texts = corpus()
    queries = [texts[i] for i in RESOLVED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(RESOLVED, queries, forms, strict=True))
    require(len(pairs) == 345 and digest(pairs) == PAIRS, "changed scalar projection SQL")
    trees = [doc["ast"] for doc in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == TREES, "scalar projection AST drift")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries) == (forms, rows),
            "raw variable list changed scalar projection")
    if args.baseline:
        require(digest(rows) == PRIOR, "baseline application decisions changed")
    else:
        verify_changed(list(zip(RESOLVED, rows, strict=True)))
    fresh = []
    for i, sql, form in pairs:
        left = native(db, sql)
        require(left == native(db, form), (i, left))
        fresh.append(left[0])
    catalog = inventory(db)
    records = []
    for (i, sql, form), before, row in zip(pairs, fresh, rows, strict=True):
        desc = native(db, sql)
        require(desc[0] == "00000" and native(db, form) == desc, (i, sql, desc))
        actual = view(db, sql, desc[1], catalog)
        require(actual == view(db, form, desc[1], catalog), (i, sql, actual))
        if not args.baseline:
            compare(row, actual)
        records.append(dict(index=i, sql=sql, canonical=form, fresh=before, native=actual, static=row))
    pin = digest([(x["index"], x["fresh"], x["native"]) for x in records])
    require(pin == NATIVE, ("changed extension signatures", pin))
    # Cover both assurance tiers on one representative of each distinct
    # signature, including nested uses and every operator.
    seen, sample, results = set(), [], []
    for pair, rec in zip(pairs, records, strict=True):
        uses = set(rec["native"]["bindings"])
        if uses - seen:
            sample.append(pair)
            results.append(rec["static"])
            seen |= uses
    require(len(seen) == 78, len(seen))
    if not args.baseline:
        direct(args.binary, path, sample, results)
    controls(args, path, db, catalog)
    return records


def controls(args, path, db, catalog):
    from check_select_obligations_cli import native
    # Invalid arity, missing coercions, unsupported literal conversions and
    # qualified paths must not be certified from the unqualified candidates.
    queries = ["SELECT soundex('Kitten')", "SELECT earth_distance(ll_to_earth(4,5), ll_to_earth(1,2)) AS d",
               "SELECT daitch_mokotoff('Silva'), show_trgm('abc') AS grams",
               "SELECT dblink_exec('opaque input', false)", "SELECT ll_to_earth(5,-7)",
               f"SELECT index('{'a' * 1000}.b', 'b')",
               f"SELECT index('{'a' * 1001}', 'b')",
               "SELECT soundex(1)", "SELECT latitude()", "SELECT index('a..b', 'x')",
               "SELECT geo_distance('(a,b)'::point,'(1,2)'::point)",
               "SELECT cube(ARRAY['bad'::text])", "SELECT public.soundex('Kitten')",
               "SELECT unaccent('missing_dict', 'a')"]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    expected = ["00000"] * 6 + ["42622", "42883", "42883", "42601", "22P02", "42883", "00000", "42704"]
    for i, (sql, form, row, code) in enumerate(zip(queries, forms, rows, expected, strict=True)):
        desc = native(db, sql)
        require(desc == native(db, form) and desc[0] == code, (i, sql, form, desc))
        if i < 6 and not args.baseline:
            actual = view(db, sql, desc[1], catalog)
            require(view(db, form, desc[1], catalog) == actual, (i, sql))
            compare(row, actual)
        else:
            require(row["profile"] != PROFILE, (sql, row))
    if not args.baseline:
        direct(args.binary, path, list(zip(range(6), queries[:6], forms[:6], strict=True)), rows[:6])
    for schema in [dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, textSearchState={}),
                   dict(tables=[dict(name="extra", columns=[])])]:
        for r in paired(args.binary, path, schema, queries[:5])[1]:
            require(r["profile"] != PROFILE, (schema, r))
    # A prior namespace can replace the exact signature and result type.
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA shadow")
        db.execute("CREATE FUNCTION shadow.soundex(text) RETURNS int LANGUAGE SQL AS 'SELECT 1'")
        db.execute("SET LOCAL search_path = pg_catalog, shadow, public")
        for sql in (queries[0], forms[0]):
            require(native(db, sql) == ["00000", [["soundex", 23, -1]]], sql)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        path = Path(root) / "schema.json"
        records = replay(args, path, db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "binary changed during replay")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  extensions=EXTENSIONS, pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("345 projections, 389 columns and 698 function or operator sites in both spellings", dict(counts))


if __name__ == "__main__":
    main()
