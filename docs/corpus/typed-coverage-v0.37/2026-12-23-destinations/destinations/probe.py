#!/usr/bin/env python3
"""Compare PL/pgSQL destination paths, SQL operands and invocation results on PostgreSQL 16.15."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys

ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / "scripts/check_initial_database_transitions_cli.py").is_file())
sys.path.insert(0, str(ROOT / "scripts"))
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import inventory, require

FRONTIER = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/frontier"
PROBE_SHA = "5b9c2d3905c0392fd7787823f162da7c25056a78caeae246e9d19fbe98594a47"
BASE_SHA = "f323d4e5f900ed91f73672faba0ba78b0123a3cffdad3932aec0f1687626f099"


def previous():
    """Reuse the grammar audit, single-statement decoder and isolated schema from the original probe."""
    path = FRONTIER / "probe.py"
    require(sha256(path.read_bytes()).hexdigest() == PROBE_SHA, "changed historical parser checks")
    spec = spec_from_file_location("sqlean_pl_destination_frontier", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


old = previous()
HEAD, TAIL = old.HEAD, old.TAIL
# (block, name, field). A two-part name remains unresolved until binding.
OUTER_FIELD = ("src", "r", "x")
INNER_FIELD = (None, "r", "x")
INNER_VAR = (None, "v", None)
OUTER_VAR = (None, "src", "v")
INITIAL = [(1, 0)]
REPAIRS = {
    8: ("select", "SELECT 102"),
    12: ("execute", "EXECUTE 'SELECT $1 + 1' USING 102"),
    16: ("fetch", None),
    20: ("tree", "UPDATE cache SET val=105 WHERE id=1 RETURNING val"),
    24: ("tree", "WITH written AS (UPDATE cache SET val=106 WHERE id=1 RETURNING val) SELECT val FROM written"),
    28: ("diagnostics", None),
    32: ("stacked", None),
}
# The older parser also produced internally stable but incorrect renderings.
FAILED_CALLS = {20, 24, 41, 43, 58, 59, 60, 61, 63, 64, 67, 68}
FAILED_CREATE = {62}
UNAVAILABLE = {8, 12, 16, 28, 32, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 65, 66}
CHANGED = UNAVAILABLE | FAILED_CREATE | FAILED_CALLS
SOURCE = "2068f68f55b3aa70421c650ae8059652f0464952747da2c9f6a4ebf4eab5549a"
PINS = {
    "prior": "1e8f412d4789f15f0aef14ce80f805690f0a48c4ead8157bb6babeec4d91d620",
    "first": "c96e20df7dc1bad2417120e6582f7e1ce0d1f1e168b72d480a5d223ad2f09bab",
}


def adjacent():
    def case(name, body, *, kind="select", operand=None, targets=(OUTER_FIELD,), strict=False,
             values=(20, 10, 21, 11), stored=INITIAL, head=HEAD, tail=TAIL):
        return dict(group=name, sql=head + body + tail, expected=list(values), cache=stored,
                    kind=kind, operand=operand, targets=targets, strict=strict)

    yield case("afterFrom", "SELECT val FROM cache INTO src.r.x;", operand="SELECT val FROM cache",
               values=(20, 10, 21, 0))
    yield case("afterWhere", "SELECT val FROM cache WHERE id=1 INTO STRICT src.r.x;",
               operand="SELECT val FROM cache WHERE id=1", strict=True, values=(20, 10, 21, 0))
    yield case("beforeFrom", "SELECT val INTO src.r.x FROM cache;", operand="SELECT val FROM cache",
               values=(20, 10, 21, 0))
    yield case("beforeList", "SELECT INTO src.r.x val FROM cache;", operand="SELECT val FROM cache",
               values=(20, 10, 21, 0))
    yield case("mixedFirst", "SELECT 201,202,203,204 INTO STRICT src.r.x,v,r.x,src.v;", strict=True,
               operand="SELECT 201,202,203,204", targets=(OUTER_FIELD, INNER_VAR, INNER_FIELD, OUTER_VAR),
               values=(202, 204, 203, 201))
    yield case("mixedLast", "SELECT 201,202,203,204 INTO STRICT src.v,r.x,v,src.r.x;", strict=True,
               operand="SELECT 201,202,203,204", targets=(OUTER_VAR, INNER_FIELD, INNER_VAR, OUTER_FIELD),
               values=(203, 201, 202, 204))
    yield case("comments", "SELECT 205 INTO src /* . */ . r -- field\n .x;", operand="SELECT 205",
               values=(20, 10, 21, 205))
    yield case("quotedField", 'SELECT 206 INTO src.r."x.y";', operand="SELECT 206",
               targets=(("src", "r", "x.y"),), values=(20, 10, 21, 206),
               head=HEAD.replace("11 AS x", '11 AS "x.y"'), tail=TAIL.replace("src.r.x", 'src.r."x.y"'))
    yield case("quotedEach", 'SELECT 207 INTO "A.B"."R.S"."X.Y";', operand="SELECT 207",
               targets=(("A.B", "R.S", "X.Y"),), values=(20, 10, 21, 207),
               head=HEAD.replace("<<src>>", '<<"A.B">>').replace("r record", '"R.S" record', 1)
                        .replace("11 AS x INTO r", '11 AS "X.Y" INTO "R.S"'),
               tail=' RETURN QUERY SELECT v,"A.B".v,r.x,"A.B"."R.S"."X.Y"; END; END "A.B" $$')
    yield case("recordWithDot", 'SELECT 208 INTO "src.r".x;', kind="fieldInto", operand="SELECT 208",
               targets=((None, "src.r", "x"),), values=(20, 10, 21, 208),
               head=HEAD.replace("r record", '"src.r" record', 1).replace("11 AS x INTO r", '11 AS x INTO "src.r"'),
               tail=TAIL.replace("src.r.x", '"src.r".x'))
    yield case("fieldWithDot", 'SELECT 209 INTO src."r.x";', kind="fieldInto", operand="SELECT 209",
               targets=((None, "src", "r.x"),), values=(20, 10, 21, 209),
               head=HEAD.replace("r record", '"r.x" int := 11', 1).replace("SELECT 11 AS x INTO r; ", ""),
               tail=TAIL.replace("src.r.x", 'src."r.x"'))
    yield case("executeAfter", "EXECUTE 'SELECT $1 + 1' USING 209 INTO src.r.x;", kind="execute",
               operand="EXECUTE 'SELECT $1 + 1' USING 209", values=(20, 10, 21, 210))
    yield case("executeMixed", "EXECUTE 'SELECT $1, $2' INTO STRICT src.r.x,r.x USING 211,212;",
               kind="execute", operand="EXECUTE 'SELECT $1, $2' USING 211,212",
               strict=True, targets=(OUTER_FIELD, INNER_FIELD), values=(20, 10, 212, 211))
    yield case("fetchMixed", "OPEN src.cur; FETCH NEXT FROM src.cur INTO r.x,src.r.x; CLOSE src.cur;",
               kind="fetch", targets=(INNER_FIELD, OUTER_FIELD), values=(20, 10, 213, 214),
               head=HEAD.replace("104 AS n", "213,214"))
    yield case("fetchLocal", "OPEN cur; FETCH cur INTO src.r.x; CLOSE cur;",
               kind="fetch", values=(20, 10, 21, 104))
    yield case("diagMixed", "PERFORM 1; GET DIAGNOSTICS src.r.x = ROW_COUNT, v := ROW_COUNT;",
               kind="diagnostics", targets=(OUTER_FIELD, INNER_VAR), values=(1, 10, 21, 1))
    yield case("stackedMixed", "BEGIN RAISE EXCEPTION '215' USING DETAIL='216'; EXCEPTION WHEN OTHERS THEN "
               "GET STACKED DIAGNOSTICS r.x = PG_EXCEPTION_DETAIL,src.r.x = MESSAGE_TEXT; END;",
               kind="stacked", targets=(INNER_FIELD, OUTER_FIELD), values=(20, 10, 216, 215))
    insert = "INSERT INTO cache VALUES (2,217) RETURNING val"
    yield case("insert", insert + " INTO STRICT src.r.x;", kind="insert", operand=insert,
               strict=True, values=(20, 10, 21, 217), stored=[(1, 0), (2, 217)])
    upsert = "INSERT INTO cache VALUES (1,218) ON CONFLICT (id) DO UPDATE SET val=218 RETURNING val,id"
    yield case("upsert", upsert + " INTO STRICT src.r.x,r.x;", kind="insert", operand=upsert,
               strict=True, targets=(OUTER_FIELD, INNER_FIELD), values=(20, 10, 1, 218), stored=[(1, 218)])
    delete = "DELETE FROM cache WHERE id=1 RETURNING val"
    yield case("delete", delete + " INTO src.r.x;", kind="tree", operand=delete,
               values=(20, 10, 21, 0), stored=[])
    update = "UPDATE cache SET val=219 WHERE id=1 RETURNING val,id"
    yield case("updateMixed", update + " INTO src.r.x,r.x;", kind="tree", operand=update,
               targets=(OUTER_FIELD, INNER_FIELD), values=(20, 10, 1, 219), stored=[(1, 219)])
    yield case("updateReversed", update + " INTO r.x,src.r.x;", kind="tree", operand=update,
               targets=(INNER_FIELD, OUTER_FIELD), values=(20, 10, 219, 1), stored=[(1, 219)])
    write = "UPDATE cache SET val=220 WHERE CURRENT OF cur RETURNING val"
    yield case("positioned", "OPEN cur; FETCH NEXT FROM cur INTO v; " + write + " INTO src.r.x; CLOSE cur;",
               head=HEAD.replace("SCROLL CURSOR FOR SELECT 104 AS n", "CURSOR FOR SELECT id FROM cache FOR UPDATE"),
               kind="tree", operand=write, values=(1, 10, 21, 220), stored=[(1, 220)])
    cte = "WITH written AS (UPDATE cache SET val=221 RETURNING val) SELECT val FROM written"
    yield case("afterCte", cte + " INTO src.r.x;", kind="tree", operand=cte,
               values=(20, 10, 21, 221), stored=[(1, 221)])
    yield case("keywordField", 'SELECT 222 INTO src.r.select;', operand="SELECT 222",
               targets=(("src", "r", "select"),), values=(20, 10, 21, 222),
               head=HEAD.replace("11 AS x", '11 AS "select"'), tail=TAIL.replace('src.r.x', 'src.r."select"'))
    yield case("keywordRecord", "SELECT 223 INTO src.select.x;", operand="SELECT 223",
               targets=(("src", "select", "x"),), values=(20, 10, 21, 223),
               head=HEAD.replace("r record", '"select" record', 1).replace("11 AS x INTO r", '11 AS x INTO "select"'),
               tail=TAIL.replace("src.r.x", 'src."select".x'))
    yield case("suffixColumn", "SELECT z INTO src.r.x.id FROM cache z;",
               operand="SELECT z.id FROM cache z", values=(20, 10, 21, 1))
    yield case("suffixIndex", "SELECT (ARRAY[9]) INTO src.r.x[1];",
               operand="SELECT (ARRAY[9])[1]", values=(20, 10, 21, 9))


def fixtures():
    data = (FRONTIER / "results.json").read_bytes()
    require(sha256(data).hexdigest() == BASE_SHA, "changed original destination comparison")
    prior = json.loads(data)["cases"]
    rows = []
    for i, item in enumerate(prior, 1):
        require(i == item["case"], item)
        row = dict(group=item["group"], sql=item["sql"], expected=item["expected"], target=item["target"],
                   cache=[(1, item["stored"])])
        if i in REPAIRS:
            kind, operand = REPAIRS[i]
            row.update(kind=kind, operand=operand, targets=(OUTER_FIELD,), strict=i in {8, 12, 20, 24})
        rows.append(row)
    rows.extend(adjacent())
    require(len(prior) == 40 and len(rows) == len({r["sql"] for r in rows}) == 68, "fixture count")
    for i, row in enumerate(rows, 1):
        row["case"] = i
    pin = old.digest([old.SETUP, old.CALL, old.STORE, old.ABSENT, rows])
    require(pin == SOURCE, ("fixture drift", pin))
    return rows, prior


def statement(ast):
    """Reach the tested statement after initializing both records."""
    outer = ast["routine"]["definition"]["body"]["plpgsql"]["block"]
    require(outer["constructor"] == "namedBlock", outer)
    inner = outer["body"]
    if inner["constructor"] == "intoRows":
        inner = inner["next"]
    require(inner["constructor"] == "declared" and inner["body"]["constructor"] == "intoRows", inner)
    return inner["body"]["next"]


def check_shape(binary, row, ast):
    """Check the entire destination list and the independent statement with no INTO clause."""
    kind, sql = row["kind"], row["operand"]
    targets = [dict(blockName=b, name=n, field=f) for b, n, f in row["targets"]]
    node = statement(ast)
    if kind in ("diagnostics", "fetch"):
        node = node["next"]
    if kind == "stacked":
        node = node["handlers"]["action"]
    if row["group"] == "positioned":
        node = node["next"]["next"]
    tag = node["constructor"]
    strict = row["strict"]
    operand = None
    if kind in ("select", "fieldInto", "insert"):
        # Standalone SQL has a different outer wrapper from PL/pgSQL.
        key = "insert" if kind == "insert" else "query"
        operand = old.typed(binary, sql)["ast"][key][key]
        require(node["command"] == {key: dict(value=operand)} and node["strict"] == strict, node)
        if kind == "fieldInto":
            require(tag == "fieldInto" and node["targets"] == [[n, f] for _, n, f in row["targets"]], node)
        else:
            require(tag == "qualifiedInto" and node["targets"] == targets, node)
    elif kind in ("tree", "execute"):
        # RETURN QUERY retains a MutationTree even for simple UPDATE/DELETE.
        # EXECUTE without a target keeps the same SQL and USING arguments.
        control = ("RETURN QUERY " if kind == "tree" else "") + sql
        reference = statement(old.typed(binary, HEAD + control + ";" + TAIL)["ast"])
        require(tag == reference["constructor"] == ("mutationRows" if kind == "tree" else "executeSQL"), node)
        require(node["dest"] == {"qualifiedInto": dict(strict=strict, targets=targets)}, node)
        keys = ["tree"] if kind == "tree" else ["command", "args"]
        operand = {k: node[k] for k in keys}
        require(operand == {k: reference[k] for k in keys}, (row["group"], node, reference))
    elif kind == "fetch":
        local = row["group"] == "fetchLocal"
        require(node["name"] == "cur", node)
        if local:
            require(tag == "cursorAction", node)
            action = node["action"]
        else:
            require(tag == "qualifiedCursor" and node["label"] == "src", node)
            action = node["command"]["action"]["command"]
        motion = "first" if row["group"] == "fetch" else "next"
        require(action == {"fetchQualified": dict(motion=motion, targets=targets)}, node)
    else:
        require(kind in ("diagnostics", "stacked") and tag == "qualifiedDiagnostics", node)
        items = (["detail", "message"][-len(targets):] if kind == "stacked" else ["rowCount"] * len(targets))
        require(node["stacked"] == (kind == "stacked") and
                node["entries"] == [[t, key] for t, key in zip(targets, items, strict=True)], node)
    return dict(constructor=tag, targets=targets, operandSha256=old.digest(operand) if sql else None)


def parse(binary, row, name, domain, prior):
    i, sql = row["case"], row["sql"]
    report = dict(raw=old.raw(binary, sql, domain), **old.typed(binary, sql))
    require((report["status"] == "typed-unavailable") == (name == "prior" and i in UNAVAILABLE), (i, report))
    if report["status"] == "typed":
        text = report["canonical"]
        ast = report.pop("ast")
        require(old.typed(binary, text) == dict(status="typed", ast=ast, canonical=text),
                ("unstable typed rendering", name, i))
        report.update(roundTrip=True, astSha256=old.digest(ast), canonicalRaw=old.raw(binary, text, domain))
        if "kind" in row and (name == "first" or i not in CHANGED):
            report["shape"] = check_shape(binary, row, ast)
    if i <= len(prior):
        base = prior[i - 1]["first"]
        require(report["raw"] == base["raw"], ("changed grammar result", i))
        if name == "prior" or i not in REPAIRS:
            require(report == {k: v for k, v in base.items() if k not in ("nativeCanonical", "misplacedField")},
                    ("changed historical parse", name, i, report))
    return report


def observe(db, row, text):
    """A failed invocation invalidates its savepoint as well. Check rollback in the parent."""
    from psycopg import Error
    created = False
    try:
        with db.transaction(force_rollback=True):
            db.execute(text, prepare=True)
            created = True
            returned = db.execute(old.CALL, prepare=True).fetchall()
            stored = db.execute(old.STORE).fetchall()
            require(returned == [tuple(row["expected"])] and stored == row["cache"],
                    (row["group"], row.get("case"), returned, stored))
            result = dict(create="00000", invoke="00000", returned=returned, cache=stored)
    except Error as exc:
        result = dict(create="00000" if created else exc.sqlstate, invoke=exc.sqlstate if created else None,
                      message=exc.diag.message_primary, context=exc.diag.context)
    require(db.execute(old.ABSENT).fetchone() == (True,) and db.execute(old.STORE).fetchall() == INITIAL,
            ("escaped rollback", text))
    return dict(result, rollback=True)


def counts(cases, name):
    typed = [r[name] for r in cases if r[name]["status"] == "typed"]
    native = [t["nativeCanonical"] for t in typed]
    return dict(raw=len(cases), typed=len(typed), exactRoundTrip=sum(t["roundTrip"] for t in typed),
                nativeReplay=sum(x["invoke"] == "00000" for x in native),
                createErrors=sum(x["create"] != "00000" for x in native),
                invokeErrors=sum(x["invoke"] not in (None, "00000") for x in native))


def compare(bins, local_bin):
    rows, prior = fixtures()
    hashes = {name: old.binary_sha(p) for name, p in bins.items()}
    domain = inventory()
    for name, binary in bins.items():
        parsed = [parse(binary, row, name, domain, prior) for row in rows]
        # Check the entire ordered batch, including every rendering, before sending it to the server.
        pin = old.digest(parsed)
        require(pin == PINS[name], ("unreviewed parser output", name, pin))
        for row, report in zip(rows, parsed, strict=True):
            row[name] = report
    if len(bins) == 2:
        require({r["case"] for r in rows if r["prior"] != r["first"]} == CHANGED, "unexpected parser delta")
    require(hashes == {name: old.binary_sha(p) for name, p in bins.items()}, "changed parser binary")
    with local_cluster(local_bin.resolve()) as db, db.transaction(force_rollback=True):
        old.setup(db)
        for row in rows:
            i = row["case"]
            result = observe(db, row, row["sql"])
            require(result["invoke"] == "00000", ("source failed", i, result))
            if i <= len(prior):
                require(old.digest(result) == old.digest(prior[i - 1]["native"]), ("changed source result", i))
            row["native"] = result
            for name in bins:
                report = row[name]
                if report["status"] != "typed":
                    continue
                outcome = observe(db, row, report["canonical"])
                if name == "prior" and i in FAILED_CREATE:
                    require(outcome["create"] == "42601" and outcome["invoke"] is None, (i, outcome))
                elif name == "prior" and i in FAILED_CALLS:
                    require(outcome["create"] == "00000" and outcome["invoke"] == ("42809" if i == 68 else "42P01"),
                            (i, outcome))
                else:
                    require(outcome == result, ("canonical mismatch", name, i, outcome))
                report["nativeCanonical"] = outcome
    groups = {"original": rows[:40], "adjacent": rows[40:]}
    return dict(postgres=160015, setup=old.SETUP, call=old.CALL, store=old.STORE, rollbackCheck=old.ABSENT,
                previousReportSha256=BASE_SHA, binaries=hashes, sourceSha256=SOURCE, pins=PINS,
                counts={k: {n: counts(v, n) for n in bins} for k, v in groups.items()}, cases=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("prior", "first", "local-bin", "output"):
        parser.add_argument("--" + arg, type=Path, required=True)
    args = parser.parse_args()
    result = compare({"prior": args.prior.resolve(), "first": args.first.resolve()}, args.local_bin)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(result["counts"])


if __name__ == "__main__":
    main()
