#!/usr/bin/env python3
"""Compare projected anonymous SQL records with PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_from_cli import filter_control, pagination_control
from check_polymorphic_obligations_cli import typed
from check_polymorphic_records_cli import functions
from check_polymorphic_source_calls import digest, encoded
from check_polymorphic_targets_cli import format_name
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, observe


def declarations(binary):
    yield from functions(binary)
    source = "CREATE FUNCTION single_col(a anyelement) RETURNS record LANGUAGE SQL AS 'SELECT $1'"
    yield "single_col", source, typed(binary, source)["canonical"]


def queries(key):
    name = "public." + ("array_to_set" if key in ("532", "550") else key)
    if key == "single_col":
        for projection in ("t", "t.*", "i", "t, t.i", "i, missing"):
            yield "SELECT " + projection + " FROM " + name + "(1) AS t(i integer)"
        return
    for arg in (("1", "b=>NULL, a=>1") if key in ("simple_row", "common_row")
                else ("ARRAY[1,NULL]", "NULL::integer[]")):
        call = f"{name}({arg})"
        for projection in ("t", "t.*", "t.v AS value, i, t.i", "v, *, t", "i, missing", "o.i"):
            yield "SELECT " + projection + " FROM " + call + " AS t(i int, v int)"
        rows = f"ROWS FROM ({call} AS (i int, v text)) WITH ORDINALITY AS t(a,b,n)"
        for projection in ("t.*", "n, b, a", "t, t.n", "missing"):
            yield "SELECT " + projection + " FROM " + rows
        yield "SELECT t.* FROM " + call + " AS t(i int, v bool)"
        yield "SELECT missing FROM " + call + " AS t(i int, v bool)"
        yield "SELECT missing FROM " + call + " AS t(i int, i text)"
        yield "SELECT t.* FROM " + call + " AS t"
        yield "SELECT t.dup FROM ROWS FROM (" + call + " AS (i int,v int)) AS t(dup,dup)"


PAIRS = "16494035a14fbca9404d90b92879064b05dfb019670d3324581b323167475095"
OBSERVATIONS = "657199ab42e50f8954c134f3929302c56fda80f00333a0f60ca39628c034edd6"
EXPECTED = {"00000": 90, "42703": 37, "42P01": 12, "42701": 12, "42601": 12, "42702": 12, "42P13": 10}


def compare(args, db, path, forms, call, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    state = obs["sqlstate"]
    require(obs == other, (forms, call, obs, other))
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    summary = [state, obs.get("fields"), obs.get("rows")]
    if args.baseline:
        require(all(d["status"] == "unsupported" and "namedCall" not in d and "rangeProjection" not in d
                    for d in docs), (forms, call, docs))
        return summary
    doc = docs[0]
    context = (forms, call, obs, doc)
    expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
    keys = ("namedCall", "recordCall", "rangeProjection", "diagnostic")
    require([d["status"] for d in docs] == expected * 2 and doc["namedCall"]["stage"] == "bound" and all(
        d["externalConditions"] and "declaredRange" not in d and all(d.get(k) == doc.get(k) for k in keys)
        for d in docs), context)
    if state != "00000":
        require(doc["diagnostic"]["code"] == "postgresql." + state, context)
    record = doc.get("recordCall")
    targets = doc.get("rangeProjection")
    if state in ("42701", "42601"):
        require(record["sqlstate"] == state and targets is None, context)
    elif state in ("42703", "42P01", "42702"):
        require(record is None and targets["sqlstate"] == state and
                targets["targetIndex"] == int(call.startswith("SELECT i, missing")), context)
    elif state == "42P13":
        require(targets["columns"] and record["columns"] and "routineBodySkipped" not in doc, context)
    else:
        require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2, context)
        fields = [[c["name"], format_name(c["type"])] for c in targets["columns"]]
        require(fields == obs["fields"], context)
        if record["withOrdinality"]:
            require(len(record["columns"]) == 2 and len(record["visibleColumns"]) == 3, context)
        if call.startswith("SELECT t FROM"):
            require(fields == [["t", "record"]], context)
    if state not in seen:
        seen.add(state)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in keys[:3]) and body["status"] == doc["status"],
                    (context, body))
    return summary


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    pairs, results, seen = [], [], set()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        for key, source, canonical in declarations(args.binary):
            forms = (source, canonical)
            require(typed(args.binary, source)["ast"] == typed(args.binary, canonical)["ast"], key)
            for call in queries(key):
                pairs.append([key, *forms, call])
                results.append(compare(args, db, path, forms, call, seen))
            if key == "single_col":
                filter_control(args, db, path, forms, "SELECT t.x FROM public.single_col(1) t(x int) WHERE false", "empty")
                pagination_control(args, db, path, forms, "SELECT t.x FROM public.single_col(1) t(x int) WHERE false LIMIT 1")
                for call in ["SELECT t.* FROM public.single_col(1) t(x local_type)",
                             "SELECT t.x FROM public.single_col(1) t(x int) WHERE false LIMIT 1+1",
                             "SELECT t.* FROM public.single_col(1) t(x int); SELECT 2"]:
                    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
                    for form in forms:
                        for tier in ("contract", "checked"):
                            d = assurance(args.binary, form, tier, path)
                            require(d["status"] == "unsupported" and "rangeProjection" not in d, (call, d))
    counts = Counter(r[0] for r in results)
    require(len(pairs) == len(set(map(tuple, pairs))) and digest(encoded(pairs)) == PAIRS, "changed record cases")
    require(counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS, (counts, digest(encoded(results))))
    print("Record projections", len(pairs), dict(sorted(counts.items())), PAIRS)


if __name__ == "__main__":
    main()
