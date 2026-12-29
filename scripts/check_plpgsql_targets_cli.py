#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 positional PL/pgSQL targets and execution phases."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_range_cli import declarations
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, command, observe, vectors


PAIRS = "a454aa04532056793fbaf77fb7464efeb54651a8781609962e857c4a2cdb4eb9"
EXPECTED = {("body-execution", "22000"): 3, ("body-execution", "22003"): 9, ("body-operator", "42883"): 33,
            ("lookup", "42704"): 6, ("lookup", "42804"): 11, ("lookup", "42883"): 193,
            ("lookup", "54023"): 1, ("output-resolution", "42704"): 6, ("success", "00000"): 298}


def arguments(line, proc):
    if line != 229:
        for vector in vectors(proc, arithmetic=True):
            yield command(proc, vector).split("(", 1)[1][:-1]
        for vector in vectors(proc, arithmetic=False):
            yield ", ".join("NULL::" + t for t in vector["types"])
    for arg in ["", "NULL", "1", "1,2,TRUE", "ARRAY[1],NULL", "TRUE", "NULL::integer",
                "ARRAY[1,2]", "ARRAY[ARRAY[1],ARRAY[2]]", "NULL::text", "'z'::varchar",
                "NULL::int4range", "NULL::int4multirange", "NULL::integer[]", "NULL::boolean[]"]:
        yield arg
    if line in (1565, 1575):
        for arg in ["-2147483648", "2147483645", "2147483646", "2147483647", "2147483647::bigint",
                    "9223372036854775805", "9223372036854775806", "9223372036854775807",
                    "1.25", "-5.5::numeric", "1e512", "32765::smallint", "32766::smallint", "32767::smallint",
                    "1::smallint", "NULL::smallint",
                    "NULL::date", "NULL::timestamp", "NULL::timestamptz", "NULL::interval",
                    "NULL::varchar", "NULL::uuid", "NULL::real", "NULL::double precision",
                    "NULL::int4range[]", "NULL::jsonb", "NULL::time"]:
            yield arg
    if line == 1565:
        yield ",".join(["1"] * 101)
    if line == 587:
        for size in ["0", "1", "2", "3", "4", "NULL", "NULL::integer", "1::smallint", "4::bigint"]:
            yield f"ARRAY[ARRAY[1],ARRAY[2]],3,{size}"
        for arg in ["NULL,1,3", "ARRAY[1],1,4", "ARRAY[]::integer[],1,3", "ARRAY[NULL],NULL,1",
                    "ARRAY[1],2::bigint,1"]:
            yield arg
    if line == 1656:
        for arg in ["1,ARRAY[2],3.25,4.6", "1,ARRAY[2],3,4::bigint",
                    "1,ARRAY[ARRAY[2],ARRAY[3]],3,4", "1,ARRAY[ARRAY[2]],3,TRUE",
                    "1,ARRAY[2],NULL,NULL", "1,ARRAY[2],3,'b'::text", "NULL,ARRAY[1],3,4",
                    "TRUE,ARRAY[FALSE,NULL],'a'::text,'b'", "1,ARRAY[1],3,4,NULL,NULL"]:
            yield arg
    if line == 1621:
        for arg in ["1,2::bigint", "1,TRUE", "NULL,NULL", "'a','b'", "'a','b'::text", "1,2.45"]:
            yield arg
    if line in (868, 1612, 1758):
        for arg in ["int4range(2,2)", "numrange(-0.1,1e-4)", "int8range(-4,9)"]:
            yield arg


def plan(db, form, sql):
    """Parse and Describe observes a single record column without executing its body."""
    from psycopg import pq
    with db.transaction(force_rollback=True):
        db.execute(form, prepare=False)
        handle = db.pgconn
        parsed = handle.prepare(b"", sql.encode())
        if parsed.status == pq.ExecStatus.FATAL_ERROR:
            return parsed.error_field(pq.DiagnosticField.SQLSTATE).decode()
        require(parsed.status == pq.ExecStatus.COMMAND_OK, (form, sql, parsed.error_message))
        result = handle.describe_prepared(b"")
        require(result.status == pq.ExecStatus.COMMAND_OK and result.nparams == 0, (form, sql))
        return [[result.fname(i).decode(), db.execute("SELECT format_type(%s::oid, NULL)",
                                                     (result.ftype(i),)).fetchone()[0]]
                for i in range(result.nfields)]


def display(db, columns):
    return [[col["name"], db.execute("SELECT format_type(%s::regtype, NULL)", (col["type"],)).fetchone()[0]]
            for col in columns]


def compare(args, db, path, forms, proc, query):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
    native, second = [observe(db, sql, query) for sql in forms]
    planned, other = [plan(db, sql, query) for sql in forms]
    context = (forms[1], query, native, planned)
    require(native == second and planned == other, (context, second, other))
    state = native["sqlstate"]
    if isinstance(planned, str):
        require(state == planned, context)
        stage = "lookup"
    elif state == "42704":
        require(planned[0][1] == "record", context)
        stage = "output-resolution"
    elif state == "42883":
        stage = "body-operator"
    elif state in ("22000", "22003"):
        stage = "body-execution"
    else:
        require(state == "00000" and planned == native["fields"] and len(native["rows"]) == 1, context)
        stage = "success"
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    if args.baseline:
        require(all(doc["status"] == "unsupported" and "namedCall" not in doc for doc in docs), (context, docs))
        return stage, state
    doc = docs[0]
    detail, col, entry = (doc.get(k) for k in ("namedCall", "selectedCall", "plpgsqlTarget"))
    context += (doc,)
    static_ok = stage in ("success", "body-execution")
    expected = ["valid", "checked"] if static_ok else ["invalid", "rejected"]
    require([d["status"] for d in docs] == expected * 2, context)
    require(detail and all(d["stage"] == "plpgsql-body" and d["externalConditions"] and
                           d.get("namedCall") == detail and d.get("selectedCall") == col and
                           d.get("plpgsqlTarget") == entry and "declaredRange" not in d and
                           "recordCall" not in d for d in docs), context)
    if static_ok:
        require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2, context)
    else:
        require(all(d["diagnostic"]["code"] == "postgresql." + state for d in docs), context)
    if stage == "lookup":
        require(detail["stage"] != "bound" and detail["sqlstate"] == state and col is None and entry is None,
                context)
        return stage, state
    n = len(proc["args"])
    require(detail["stage"] == "bound" and detail["positions"] == list(range(n)) and detail["defaults"] == []
            and len(detail["inputTypes"]) == len(detail["nullInputs"]) == detail["supplied"] == n, context)
    require(col and display(db, [col]) == planned and not col["setReturning"], context)
    if col["type"] == "record" and col["fields"] is None:
        row = query.replace("SELECT ", "SELECT * FROM ", 1)
        require(all(plan(db, form, row) == "42704" for form in forms), context)
        require(stage == "output-resolution" or (proc["strict"] and any(detail["nullInputs"])), context)
    elif col["type"] == "record":
        # The projection sees one record, while FROM reveals both original OUT attributes.
        row = query.replace("SELECT ", "SELECT * FROM ", 1)
        require(len(col["fields"]) == 2 and all(plan(db, form, row) == display(db, col["fields"])
                                                  for form in forms), context)
    else:
        require([c["type"] for c in col["fields"]] == [col["type"]], context)
    skip = proc["strict"] and any(detail["nullInputs"])
    require(all(d.get("routineBodySkipped", False) == skip for d in docs), context)
    if skip:
        require(entry == {"stage": "strict-bypass"} and native["rows"] == [[None]], context)
    elif stage == "output-resolution":
        require(entry == {"stage": stage, "sqlstate": state}, context)
    elif stage == "body-execution":
        require(entry == {"stage": stage, "sqlstate": state} and
                any("execution are external" in c for c in doc["externalConditions"]), context)
    else:
        require(entry == {"stage": "body-entry"}, context)
        if stage == "body-operator":
            require(all(d["controlStage"] == stage for d in docs), context)
    if stage != "success" or skip or col["type"] == "record":
        for form in forms:
            tree = typed(args.binary, form, path)["static"]["bodyAssurance"]
            require(tree["status"] == doc["status"] and tree["selectedCall"] == col and
                    tree["plpgsqlTarget"] == entry and tree["namedCall"] == detail, context)
    return stage, state


def numeric_arrays(args, db, path):
    """Check all 36 directions, including the 15 narrowing array assignments."""
    nums = ["smallint", "integer", "bigint", "numeric", "real", "double precision"]
    path.write_text('{"tables":[]}')
    pairs = []
    for i, src in enumerate(nums):
        for j, dst in enumerate(nums):
            source = f"CREATE FUNCTION f(i {src}) RETURNS {dst}[] LANGUAGE plpgsql AS $$BEGIN RETURN ARRAY[i]; END$$"
            original = typed(args.binary, source)
            canonical = original["canonical"]
            other = typed(args.binary, canonical)
            require(original["ast"] == other["ast"] and canonical == other["canonical"], source)
            query = f"SELECT public.f(1::{src})"
            for form in [source, canonical]:
                observed = observe(db, form, query)
                require(observed == {"sqlstate": "00000", "fields": [["f", dst + "[]"]], "rows": [["{1}"]]},
                        (form, observed))
                for tier, status in [("contract", "valid"), ("checked", "checked")]:
                    doc = assurance(args.binary, form, tier, path)
                    if args.baseline and i > j:
                        require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] ==
                                "plpgsql_assignment_cast", (form, doc))
                    else:
                        require(doc["status"] == status and doc["stage"] == "plpgsql-body", (form, doc))
            pairs.append((canonical, query))
    return pairs


def controls(args, path, forms):
    base = "SELECT public.f1(1)"
    entries = [dict(routineNamedCall=q) for q in [
        "SELECT f1(1)", "SELECT other.f1(1)", "SELECT public.f1(x)", "SELECT public.f1(NULL::mood)",
        "SELECT public.f1(NULL::money)", "SELECT public.f1(NULL::xml)", "SELECT public.f1(NULL::cidr)",
        "SELECT public.f1(32768::smallint)", "SELECT public.f1(ARRAY[ARRAY[1],ARRAY[2,3]])",
        base + " FROM t", base + " WHERE false", base + ", 2", base + "; SELECT 2"]]
    entries.extend([dict(routineNamedCall=base, extra=True), dict(routineNamedCall=base,
                                                                  routineInvocationTypes=["integer"])])
    for env in entries:
        path.write_text(json.dumps(dict(tables=[], **env)))
        for form in forms:
            for tier in ("contract", "checked"):
                doc = assurance(args.binary, form, tier, path)
                require(doc["status"] == "unsupported" and "selectedCall" not in doc and
                        "plpgsqlTarget" not in doc, (env, doc))


def inputs(binary):
    for line, forms, proc in declarations(binary):
        yield line, forms, proc, dict.fromkeys(arguments(line, proc))
    # A STRICT call may skip specialization of the individual OUT fields.
    source = ("CREATE FUNCTION dup_strict(i anyelement, OUT j anyelement, OUT k anyarray) "
              "LANGUAGE plpgsql STRICT AS $$BEGIN j:=i; k:=ARRAY[j,j]; END$$")
    original = typed(binary, source)
    other = typed(binary, original["canonical"])
    require(original["ast"] == other["ast"] and original["canonical"] == other["canonical"], source)
    proc = original["static"]["outputRoutine"]
    require(proc["strict"], proc)
    yield None, (source, original["canonical"]), proc, [
        "NULL::integer[]", "NULL::boolean[]", "ARRAY[1,2]", "ARRAY[ARRAY[1]]", "NULL::integer"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    pairs, counts = [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        arrays = numeric_arrays(args, db, path)
        for line, forms, proc, actuals in inputs(args.binary):
            if line == 1565:
                controls(args, path, forms)
            for actual in actuals:
                target = "SELECT public." + proc["name"] + "(" + actual + ")"
                if actual.startswith("NULL::"):
                    target += " AS projected"
                stage, state = compare(args, db, path, forms, proc, target)
                counts[(stage, state)] += 1
                pairs.append((forms[1], target))
    require(len(pairs) == len(set(pairs)) == 560 and len(arrays) == len(set(arrays)) == 36 and
            digest(encoded([pairs, arrays])) == PAIRS, "changed PL/pgSQL targets or array casts")
    require(counts == EXPECTED, counts)
    print("PL/pgSQL targets", len(pairs), dict(sorted(counts.items())), "numeric arrays", len(arrays),
          digest(encoded([pairs, arrays])))


if __name__ == "__main__":
    main()
