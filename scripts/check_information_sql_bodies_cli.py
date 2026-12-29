#!/usr/bin/env python3
"""Compare standalone public copies of PostgreSQL 16.15 information_schema and pg_proc SQL functions.

Both spellings must match the reviewed set before rollback-only creation
in an isolated temporary cluster. This never installs an information schema
or invokes a created function. Polymorphic queries are only parsed and described with concrete argument OIDs.
"""
import argparse
from collections import Counter
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_catalog_sql_bodies_cli import cli
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_source_bodies import is_sql_routine
from extract_statement_corpus import statement_spans

SOURCE = "6680d96b4619788df3ca4ad5b4b0c5e946ecb68ea1e80e3782b4f0e1f3c0c5b2"
REVIEWED = "840e76eb730ffc57bb712b71584d987e7d8ea42df42e33e444785f2055868680"
NATIVE = "d23cc2f744b5ebaa5707171f8185b8c0a1978026976fd7741caa771c7ea9a088"
LINES = [43, 54, 63, 70, 79, 94, 109, 129, 140, 155, 170]
CONTROLS = [
    ('(oid,int4) RETURNS integer LANGUAGE SQL RETURN CASE WHEN $1 IN (100,101) THEN ($2 - 2) & 3 ELSE NULL END', '00000'),
    ('(oid,int4) RETURNS integer LANGUAGE SQL RETURN CASE $1 WHEN 10 THEN 7 ELSE ($2 >> 1) END', '00000'),
    ('(pg_type) RETURNS oid LANGUAGE SQL RETURN $1.typbasetype', '00000'),
    ('(pg_attribute) RETURNS int4 LANGUAGE SQL RETURN $1.atttypmod', '00000'),
    ('(oid,int4) RETURNS text LANGUAGE SQL RETURN pg_catalog.upper(pg_catalog.format_type($1,$2))', '00000'),
    ('(oid,int4) RETURNS integer LANGUAGE SQL RETURN pg_catalog.pg_encoding_max_length((SELECT encoding FROM pg_catalog.pg_database WHERE datname = pg_catalog.current_database()))', '00000'),
    ('(oid,int4) RETURNS integer LANGUAGE SQL RETURN CASE WHEN $1 IN (100,101) THEN $2 ELSE true END', '42804'),
    ('(oid,int4) RETURNS integer LANGUAGE SQL RETURN CASE WHEN $1 IN (100,101) THEN $3 ELSE 3 END', '42P02'),
    ('(pg_type) RETURNS int4 LANGUAGE SQL RETURN $1.no_field', '42703'),
    ('(pg_attribute) RETURNS int4 LANGUAGE SQL RETURN $1.typtypmod', '42703'),
    ('(oid,int4) RETURNS integer LANGUAGE SQL RETURN pg_catalog.pg_encoding_max_length((SELECT unknown_column FROM pg_catalog.pg_database WHERE datname = pg_catalog.current_database()))', '42703'),
    ('(oid,int4) RETURNS integer LANGUAGE SQL RETURN information_schema._pg_bad_length($1,$2)', '42883'),
    ('(oid,int4) RETURNS integer LANGUAGE SQL RETURN ($2 & true)', '42883'),
    ('(pg_type,pg_attribute) RETURNS int4 LANGUAGE SQL RETURN $2.typbasetype', '42703'),
    ('(oid,smallint) RETURNS integer LANGUAGE SQL BEGIN ATOMIC SELECT (o.r).missing FROM (SELECT information_schema._pg_expandarray(indkey) AS r FROM pg_catalog.pg_index WHERE indexrelid = $1) o WHERE (o.r).x = $2; END', '42703'),
]
MODULE = ROOT / "SQLean/RoutineContract/InformationSQL.lean"
PROC_DAT = ROOT / "fixtures/postgresql_scalar_catalog/pg_proc.dat"
PROC_SHA = "18399cd7414c40469e4e1786f69d70d75c4ffbe1bcf915825b24659f3231e5fd"
PROC_OIDS = [1285, 1290, 2003, 2004]


def bootstrap():
    """Reconstruct only standalone public declarations for the four SQL
    bodies stored in pg_proc.dat. The other 46 rows refer to system_functions.sql.
    The bootstrap entries may have a different CREATE cost default."""
    data = PROC_DAT.read_bytes()
    require(digest(data) == PROC_SHA, "pg_proc.dat drift")
    inline, links = {}, 0
    for record in re.findall(r"\{ oid => .*?\},", data.decode(), re.S):
        if "prolang => 'sql'" not in record:
            continue
        if "see system_functions.sql" in record:
            links += 1
            continue
        row = dict(re.findall(r"\b(\w+) => '([^']*)'", record))
        oid = int(row["oid"])
        require(oid not in inline and row["prorettype"] == "text" and row["provolatile"] == "s"
                and row.get("proparallel", "s") == "s", row)
        strict = "STRICT " if row.get("proisstrict", "t") == "t" else ""
        args = row["proargtypes"].replace(" ", ",")
        query = (f"CREATE FUNCTION {row['proname']}({args}) RETURNS text LANGUAGE sql STABLE "
                 f"{strict}PARALLEL SAFE AS '{row['prosrc']}';")
        inline[oid] = (row["prosrc"], query)
    require(links == 46 and list(inline) == PROC_OIDS, (links, inline))
    return inline


def information_file(local_bin):
    return local_bin.resolve().parents[3] / "share/postgresql/16/information_schema.sql"


def sources(local_bin):
    raw = information_file(local_bin).read_bytes()
    require(digest(raw) == SOURCE, "information_schema.sql drift")
    src = raw.decode()
    items = [(1 + src.count("\n", 0, start), src[start:end], "00000")
             for start, end in statement_spans(src) if is_sql_routine(src[start:end])]
    require([line for line, _, _ in items] == LINES, "information schema helper inventory changed")
    controls = [(-n, "CREATE FUNCTION info_probe" + body + ";", code)
                    for n, (body, code) in enumerate(CONTROLS, 1)]
    return items + controls + [(oid, text, "00000") for oid, (_, text) in bootstrap().items()]


# Input, result and OUT OIDs are compared independently of names in pg_proc.
REGISTRATION = """
SELECT json_build_object(
  'name',p.proname,'inputs',p.proargtypes::oid[],'result',p.prorettype,
  'set',p.proretset,'args',p.proallargtypes,'modes',p.proargmodes,
  'names',p.proargnames,'inline',p.prosqlbody IS NOT NULL,'volatility',p.provolatile,
  'strict',p.proisstrict,'parallel',p.proparallel,'security',p.prosecdef,
  'cost',p.procost,'rows',p.prorows,
  'stock',EXISTS(SELECT FROM pg_proc c
       WHERE (c.pronamespace='information_schema'::regnamespace
              OR (c.pronamespace='pg_catalog'::regnamespace AND c.oid IN (1285,1290,2003,2004)))
         AND c.proname=p.proname AND c.provolatile=p.provolatile
         AND c.proisstrict=p.proisstrict AND c.proparallel=p.proparallel
         AND c.proargtypes=p.proargtypes AND c.prorettype=p.prorettype AND c.proretset=p.proretset
         AND c.proallargtypes IS NOT DISTINCT FROM p.proallargtypes
         AND c.proargmodes IS NOT DISTINCT FROM p.proargmodes
         AND c.proargnames IS NOT DISTINCT FROM p.proargnames))
FROM pg_proc p
WHERE p.pronamespace='public'::regnamespace AND p.prolang=(SELECT oid FROM pg_language WHERE lanname='sql')
"""


ELEMENTS = [
    (1007, 23, "integer"), (1016, 20, "bigint"), (1231, 1700, "numeric"), (1000, 16, "boolean"),
    (1009, 25, "text"), (199, 114, "json"), (1182, 1082, "date"),
]
GUARD_SHA = "92bb1fe5caf6947d62f3efeec0025be889ece91b3973be6fd2003b5e7d2712b3"
POLYMORPHIC_GUARDS = [
    ("CREATE FUNCTION info_probe_unknown_index(anyarray, OUT x anyelement, OUT n int) RETURNS SETOF record LANGUAGE SQL AS 'SELECT $1[unknown_index], 1 FROM pg_catalog.generate_series(1,2,1) AS g(s)';", [1007], '42703'),
    ("CREATE FUNCTION info_probe_extra_dimension(anyarray, OUT x anyelement, OUT n int) RETURNS SETOF record LANGUAGE SQL AS 'SELECT $1[s], $2 FROM pg_catalog.generate_series(1,2,1) AS g(s)';", [1007], '42P02'),
    ("CREATE FUNCTION info_probe_extra_quote(anyelement) RETURNS text LANGUAGE SQL AS 'SELECT pg_catalog.quote_literal($2::pg_catalog.text)';", [23], '42P02'),
    ("CREATE FUNCTION info_probe_wrong_function(anyelement) RETURNS text LANGUAGE SQL AS 'SELECT pg_catalog.quote_missing($1::pg_catalog.text)';", [23], '42883'),
    ("CREATE FUNCTION info_probe_extra_concat(text,anynonarray) RETURNS text LANGUAGE SQL AS 'SELECT $1 OPERATOR(pg_catalog.||) $3::pg_catalog.text';", [25, 23], '42P02'),
    ("CREATE FUNCTION info_probe_wrong_operator(anynonarray,text) RETURNS text LANGUAGE SQL AS 'SELECT $1::pg_catalog.text OPERATOR(pg_catalog.&) $2';", [23, 25], '42883'),
]


def name_inputs(conn):
    import check_initial_system_relations_cli as relations
    from check_initial_creation_cli import list_field

    with conn.transaction(force_rollback=True):
        conn.execute("SET TRANSACTION READ ONLY")
        descriptor_source = (ROOT / "SQLean/PgCatalogContract/StockFields.lean").read_text()
        expected = descriptor_source[descriptor_source.index("private def part0"):
                                     descriptor_source.index("\n\nend SQLean.InitialCatalog.SystemRelations")]
        require(relations.render(relations.descriptors(conn)) == expected, "catalog row fields changed")
        known = [name for name, in conn.execute("""
            SELECT DISTINCT proname::text COLLATE "C" FROM pg_proc
            WHERE pronamespace='pg_catalog'::regnamespace ORDER BY 1""").fetchall()]
        routines = (ROOT / "SQLean/InitialCatalog/Routines.lean").read_text()
        require(known == re.findall(r'"([a-zA-Z0-9_]+)"', routines), "catalog routines changed")
        types = [name for name, in conn.execute("""
            SELECT typname::text COLLATE "C" FROM pg_type
            WHERE typnamespace='pg_catalog'::regnamespace ORDER BY 1""").fetchall()]
        require(types == list_field("Types.lean", "catalogNames"), "pg_catalog types changed")
        names = [name for name, in conn.execute("""
            SELECT proname FROM pg_proc WHERE pronamespace='information_schema'::regnamespace
            ORDER BY proname COLLATE "C" """).fetchall()]
        source = MODULE.read_text()
        group = re.search(r"def informationHelpers : List Name :=\s*(\[.*?\])", source, re.S)
        require(group and names == json.loads(group.group(1)), "information schema procedures changed")
        require(conn.execute("""
            SELECT castsource,casttarget,castcontext FROM pg_cast
            WHERE castsource=16 OR (castsource=23 AND casttarget=16) ORDER BY 1,2
        """).fetchall() == [(16, 23, 'e'), (16, 25, 'a'), (16, 1042, 'a'), (16, 1043, 'a'), (23, 16, 'e')],
                "boolean and integer assignment casts changed")
        require(conn.execute("""
            SELECT oprleft,oprright FROM pg_operator WHERE oprname='&' ORDER BY 1,2
        """).fetchall() == [(t, t) for t in (20, 21, 23, 774, 829, 869, 1560)], "bitwise overloads changed")
        for label, rows in [
            ("bitAndTargets", conn.execute("""
                 SELECT o.oprleft FROM pg_operator o JOIN pg_type t ON t.oid=o.oprleft
                 WHERE o.oprname='&' AND o.oprnamespace='pg_catalog'::regnamespace
                       AND t.typtype='b' ORDER BY 1
            """).fetchall()),
            ("implicitFromText", conn.execute("""
                 SELECT casttarget FROM pg_cast WHERE castsource=25 AND castcontext='i' ORDER BY 1
            """).fetchall()),
        ]:
            match = re.search(r"def " + label + r" : List Nat := (\[.*?\])", source)
            require(match and json.loads(match[1]) == [oid for oid, in rows], (label, rows))


def overloads(conn):
    rows = conn.execute("""
        SELECT n.nspname,p.proname,p.proargtypes::oid[]
        FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
        WHERE p.proname IN ('_pg_expandarray','anytextcat','quote_literal','quote_nullable','textanycat')
        ORDER BY 1,2,3
    """).fetchall()
    source = MODULE.read_text()
    expected = source.split("def overloads : List LanguageRoutineContract.Identity :=\n", 1)[1].split("\n\n", 1)[0]
    entries = [f'⟨"{ns}","{name}",{json.dumps(args, separators=(",", ":"))}⟩' for ns, name, args in rows]
    require("  [" + ",\n   ".join(entries) + "]" == expected, ("changed overload inventory", rows))


BOUND_SHA = "5913688ecd5c7b4d54ca82f01c0b7dafc510b572bd312054c5cd658d2d9ae3fa"

SPECIALIZED_SHA = "c005ac4a807a383830c56c92c065b6e681c529b759110b5d0d80c5c8425085dc"


def fixed_signature(text, element="integer"):
    """Instantiate the fixed arguments in the header, preserving the exact
    SQL body. Ordinary Parse allows extra parameter slots to be inferred,
    so it cannot validate a call's fixed parameter count on its own."""
    header, body = text.split(" AS '", 1)
    header = re.sub(r'"?anyarray"?', element + "[]", header)
    header = re.sub(r'"?any(?:element|nonarray)"?', element, header)
    return header + " AS '" + body


def vectors(guards):
    require(digest(encoded(guards)) == GUARD_SHA, "new polymorphic SQL needs review")
    bound = [[fixed_signature(a), fixed_signature(b)] for a, b, _, _ in guards]
    require(digest(encoded(bound)) == BOUND_SHA, "new fixed-argument controls need review")
    rows = [[fixed_signature(a, element), fixed_signature(b, element),
             [{1007: element + "[]", 23: element, 25: "text"}[oid] for oid in oids], code, element]
            for a, b, oids, code in guards for _, _, element in ELEMENTS]
    require(len(rows) == 42 and digest(encoded(rows)) == SPECIALIZED_SHA, "specialized input drift")
    return rows


def guard_replay(conn, guards):
    import psycopg
    concrete = vectors(guards)
    for i, (source, canonical, types, code) in enumerate(guards):
        expected = [{1007: 2277, 25: 25, 23: 2283 if types == [23] else 2776}[oid] for oid in types]
        for col, text in enumerate((source, canonical)):
            with conn.transaction(force_rollback=True):
                conn.execute("SET LOCAL check_function_bodies=on")
                conn.execute(text)
                (entry,), = conn.execute(REGISTRATION).fetchall()
                require(list(map(int, entry["inputs"])) == expected and not entry["inline"] and
                        entry["set"] == (types == [1007]) and int(entry["result"]) ==
                        (2249 if types == [1007] else 25), entry)
                # Every concrete registration runs the SQL validator. No
                # routine body is invoked. Parse alone can infer extra slots.
                for row in concrete[i * len(ELEMENTS):(i + 1) * len(ELEMENTS)]:
                    try:
                        with conn.transaction(force_rollback=True):
                            conn.execute(row[col])
                    except psycopg.Error as exc:
                        require(exc.sqlstate == code, (text, row, code, exc.sqlstate))
                    else:
                        raise AssertionError(("accepted invalid fixed body", text, row))


def supplied_views(binary, text, path, types):
    path.write_text(json.dumps({"tables": [], "routineInvocationTypes": types}))
    yield cli(binary, text, schema=path)["static"], "invalid"
    yield cli(binary, text, "contract", path), "invalid"
    yield cli(binary, text, "checked", path), "rejected"


def invalid_invocations(binary, guards, path):
    for i, (_, _, types, code, element) in enumerate(vectors(guards)):
        source, rendered = guards[i // len(ELEMENTS)][:2]
        spellings = [types]
        if element == "integer":
            spellings.append([name.replace("integer", "int4") for name in types])
        for text in (source, rendered):
            for supplied in spellings:
                for view, status in supplied_views(binary, text, path, supplied):
                    require(view["status"] == status and view["stage"] == "sql-body" and
                            view["diagnostic"]["code"] == "postgresql." + code and
                            view["sqlBodyFailure"] == {"resolver": "invocationRoutine", "elementType": element,
                                                       "inputTypes": types, "sqlstate": code} and
                            view["externalConditions"] and "outputRoutine" not in view and
                            "creationAssurance" not in view and "polymorphicFamily" not in view, (text, types, view))
            if element == "integer":
                # A missing vector, wrong arity or incompatible family must
                # still stop at invocation resolution, before body analysis.
                wrong = (["integer"] if types == ["integer[]"] else
                         ["text", "integer"] if types == ["integer"] else ["integer[]", "integer[]"])
                for inputs in ([], wrong):
                    expected = "routine_polymorphic_invocation" if len(inputs) != len(types) else "routine_polymorphic_binding"
                    for view, _ in supplied_views(binary, text, path, inputs):
                        require(view["status"] == "unsupported" and view["diagnostic"]["code"] == expected
                                and "sqlBodyFailure" not in view, (text, inputs, view))


def describe_sql(conn, line, inputs):
    from psycopg import pq
    body, = conn.execute("SELECT prosrc FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone()
    descriptors = []
    for arr, elem, _ in ELEMENTS:
        actual = [{2277: arr, 2283: elem, 2776: elem, 25: 25}[int(t)] for t in inputs]
        expected = [elem, 23] if line == 43 else [25]
        parsed = conn.pgconn.prepare(b"", body.encode(), actual)
        require(parsed.status == pq.ExecStatus.COMMAND_OK, (line, actual, parsed.error_message))
        desc = conn.pgconn.describe_prepared(b"")
        require(desc.status == pq.ExecStatus.COMMAND_OK and [desc.param_type(i) for i in range(desc.nparams)] == actual
                and [desc.ftype(i) for i in range(desc.nfields)] == expected, (line, actual, expected))
        descriptors.append([actual, expected])
    return descriptors


def registered(conn, line, text):
    import psycopg
    try:
        with conn.transaction(force_rollback=True):
            conn.execute("SET LOCAL check_function_bodies=on")
            conn.execute(text)
            (record,), = conn.execute(REGISTRATION).fetchall()
            require(record['stock'] == (line > 0) and record["inline"] == (line != 43 and line not in PROC_OIDS), (line, record))
            source = None
            if not record["inline"]:
                body, = conn.execute("SELECT prosrc FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone()
                source = digest(body.encode())
                record["descriptors"] = describe_sql(conn, line, record["inputs"])
        return ["00000", record, source]
    except psycopg.Error as exc:
        return [exc.sqlstate, None, None]


def compare(bins, pairs, guards):
    require(digest(encoded(pairs)) == REVIEWED, "unreviewed source or canonical text")
    records = []
    with local_cluster(bins) as conn:
        require(conn.execute(REGISTRATION).fetchall() == [], "pre-existing public functions")
        overloads(conn)
        name_inputs(conn)
        guard_replay(conn, guards)
        pg = conn.execute("SELECT oid,prosrc FROM pg_proc WHERE oid IN (1285,1290,2003,2004)").fetchall()
        require(dict(pg) == {oid: body for oid, (body, _) in bootstrap().items()}, "stock SQL prosrc drift")
        for line, source, canonical, code in pairs:
            a, b = [registered(conn, line, text) for text in (source, canonical)]
            require(a[:2] == b[:2] and a[0] == code, (line, a, b, code))
            records.append([a[0], a[1], [a[2], b[2]]])
        require(conn.execute(REGISTRATION).fetchall() == [], "surviving public functions")
    return records


TYPES = {21: "smallint", 23: "integer", 25: "text", 26: "oid", 71: "pg_type",
         75: "pg_attribute", 2277: "anyarray", 2283: "anyelement", 2776: "anynonarray"}


def validate(line, result, state, pg, tier):
    if state != "00000":
        expected = "rejected" if tier == "checked" else "invalid"
        require(result["status"] == expected and result["diagnostic"]["code"] == "postgresql." + state
                and result["stage"] == "sql-body" and "informationSQL" not in result, (line, result))
        return
    status, evidence = (("checked", "checker-acceptance") if tier == "checked" else
                        ("valid", "declarative-derivation"))
    require((result["status"], result["evidence"], result["stage"]) == (status, evidence, "sql-body")
            and result["profile"] == "sqlean-pg16-routine-body-v0.1" and result["outputColumns"] == []
            and result["externalConditions"], (line, result))
    outputs = pg["args"][1:] if pg["set"] else [pg["result"]]
    require(result["informationSQL"] == {
        "inputs": [TYPES[int(oid)] for oid in pg["inputs"]],
        "results": [TYPES[int(oid)] for oid in outputs],
        "fields": pg["names"][1:] if pg["set"] else [],
    }, (line, result, pg))
    require(result["functionVolatility"] == {"s": "stable", "i": "immutable", "v": "volatile"}[pg["volatility"]]
            and result["strictOnNullInput"] == pg["strict"] and result["securityDefiner"] == pg["security"]
            and result["parallelSafety"] == {"s": "safe", "u": "unsafe"}[pg["parallel"]]
            and result["plannerCost"] == pg["cost"] and result["plannerRows"] == pg["rows"], (line, result, pg))




def array_body(body, names, tier, installed):
    expected = ("checked", "checker-acceptance") if tier == "checked" else ("valid", "declarative-derivation")
    require((body["status"], body["evidence"]) == expected and body["stage"] == "sql-body"
            and body["profile"] == "sqlean-pg16-routine-body-v0.1"
            and body["externalConditions"] and body["outputColumns"] == [], body)
    require(body["arrayRangeBody"] == {
        "setReturning": True, "outputs": names,
        "rangeSource": "pg_catalog.generate_series(integer,integer,integer)",
        "specializations": [{"argument": t + "[]", "results": [t, "integer"]} for _, _, t in ELEMENTS],
    }, body)
    caller = body["invocationAssurance"]
    require(caller["status"] == "unsupported" and caller["diagnostic"]["code"] == "routine_polymorphic_invocation"
            and caller["staticContract"]["rule"] == "array-range"
            and caller["staticContract"]["declaredOutputs"] == names, caller)
    if installed:
        require(body["familyContext"] == dict(schema="public", domain="broad", policy="uniform",
                                              count=7, admitted=7, refused=0), body)
        vectors = [{"types": [t + "[]"], "expectedRecord": None} for _, _, t in ELEMENTS]
        require(caller["polymorphicFamily"]["broadDecisions"] == dict(
            count=7, validCount=7, accepted=vectors, refutations=[]), caller)
    else:
        require(not {"outputRoutine", "creationAssurance", "familyContext"}.intersection(body), body)
    return caller


def registration(view, pg, source_digest, tier):
    creation = view if tier == "typed" else view["creationAssurance"]
    required = "checked" if tier == "checked" else "valid"
    evidence = "checker-acceptance" if tier == "checked" else "declarative-derivation"
    require(creation["stage"] == "sql-creation" and creation["profile"] == "sqlean-pg16-language-routines-v0.1"
            and creation["status"] == required and creation["evidence"] == evidence, creation)
    proc = creation["outputRoutine"]
    require(proc["schema"] == "public" and proc["language"] == 14 and proc["name"] == pg["name"]
            and digest(proc["source"].encode()) == source_digest
            and proc["args"] == list(map(int, pg["inputs"])) and proc["result"] == int(pg["result"])
            and proc["setResult"] == pg["set"] and proc["volatility"] == pg["volatility"]
            and proc["strict"] == pg["strict"] and proc["parallelSafety"] == pg["parallel"]
            and proc["cost"] == pg["cost"] and proc["rows"] == pg["rows"], (proc, pg))
    if pg["set"]:
        require(proc["argumentNames"] == pg["names"] and
                proc["parameterLayout"] == {"allTypes": list(map(int, pg["args"])),
                                            "modes": pg["modes"], "variadic": 0}, (proc, pg))
    body = view["bodyAssurance"] if tier == "typed" else view
    if pg["set"]:
        body = array_body(body, pg["names"][1:], tier, True)
    require(body["status"] == "unsupported" and body["stage"] == "sql-body"
            and body["profile"] == "sqlean-pg16-routine-body-v0.1"
            and body["diagnostic"]["code"] == "routine_polymorphic_invocation", body)
    if tier != "typed":
        return
    contract = body["staticContract"]
    require(contract["kind"] == "polymorphic" and contract["stage"] == "conditional-sql-body"
            and contract["rule"] == ("array-range" if pg["set"] else "qualified-text-output")
            and contract["conditions"] and contract["obligations"] and contract["setReturning"] == pg["set"]
            and contract["specialization"]["elementTypes"] == [name for _, _, name in ELEMENTS]
            and contract["specialization"]["callerSupplied"] is False
            and contract["specialization"]["resolver"] == "invocationRoutine", contract)
    inputs = [{"position": index, "type": TYPES[int(oid)]} for index, oid in enumerate(pg["inputs"], 1)]
    require(contract["inputs"] == inputs and contract["declaredOutputs"] == (pg["names"][1:] if pg["set"] else [])
            and contract["resultTypes"] == (["anyelement", "integer"] if pg["set"] else ["text"]), contract)


def invocation(binary, text, path, descriptors):
    labels = {elem: name for _, elem, name in ELEMENTS}
    labels.update({array: name + "[]" for array, _, name in ELEMENTS})
    display = {**labels, 16: "bool", 23: "int32"}
    for actual, result in descriptors:
        vector = [labels[oid] for oid in actual]
        path.write_text(json.dumps({"tables": [], "routineInvocationTypes": vector}))
        for mode, accepted in [("contract", "valid"), ("checked", "checked")]:
            view = cli(binary, text, mode, path)
            require(view["status"] == accepted and "creationAssurance" not in view and
                    "polymorphicFamily" not in view, (text, vector, view))
            if len(result) == 2:
                require([(c["name"], c["type"]) for c in view["routineOutputColumns"]] ==
                        [("x", display[result[0]]), ("n", display[result[1]])], view)
            else:
                require(view["sqlBodyResultTypes"] == [labels[result[0]]], view)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    inputs = [binary, args.local_bin / "postgres", MODULE, PROC_DAT, information_file(args.local_bin), Path(__file__)]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = [(n, s, cli(binary, s)["canonical"], code) for n, s, code in sources(args.local_bin)]
    guards = [(s, cli(binary, s)["canonical"], oids, code) for s, oids, code in POLYMORPHIC_GUARDS]
    records = compare(args.local_bin, pairs, guards)
    require(digest(encoded(records)) == NATIVE, "stock function metadata or first errors changed")
    with TemporaryDirectory() as temp:
        empty = Path(temp) / "schema.json"
        empty.write_text('{"tables":[]}')
        for (n, source, rendered, _), (state, pg, sources_hash) in zip(pairs, records, strict=True):
            original = cli(binary, source)
            for text, source_hash in zip((source, rendered), sources_hash, strict=True):
                item = cli(binary, text)
                require(item["canonical"] == rendered and item["ast"] == original["ast"], n)
                for tier in ("typed", "contract", "checked"):
                    view = item["static"] if tier == "typed" else cli(binary, text, tier)
                    if pg and not pg["inline"]:
                        registration(view, pg, source_hash, tier)
                    else:
                        validate(n, view, state, pg, tier)
                supplied = cli(binary, text, schema=empty)["static"]
                if n in LINES[1:] or n < 0:
                    require(supplied["initialSql"]["priorDiagnostic"]["code"] == "routine_signature"
                            and supplied["externalConditions"], (n, supplied))
                    if state == "00000":
                        proc = supplied["outputRoutine"]
                        require(supplied["status"] == "valid" and supplied["stage"] == "sql-creation"
                                and proc["schema"] == "public" and proc["language"] == 14
                                and proc["name"] == pg["name"] and proc["args"] == list(map(int, pg["inputs"]))
                                and proc["result"] == int(pg["result"]) and proc["source"] == "" and pg["inline"],
                                (n, proc, pg))
                    else:
                        validate(n, supplied, state, pg, "typed")
                        require("outputRoutine" not in supplied, supplied)
                elif n == 43:
                    array_body(supplied, pg["names"][1:], "typed", False)
                else:
                    require(supplied["status"] == "unsupported" and "informationSQL" not in supplied
                            and "outputRoutine" not in supplied, ("stock fallback with supplied schema", n, supplied))
                if pg and not pg["inline"]:
                    invocation(binary, text, Path(temp) / "context.json", pg["descriptors"])
                    # The exact same signatures already exist in the stock
                    # namespaces. Never issue these commands to PostgreSQL.
                    namespace = "information_schema" if n == 43 else "pg_catalog"
                    duplicate = text.replace("CREATE FUNCTION ", f"CREATE FUNCTION {namespace}.", 1)
                    existing = cli(binary, duplicate)["static"]
                    require(existing["status"] != "valid" and "outputRoutine" not in existing, (n, existing))
        for source, rendered, _, code in guards:
            for text in (source, rendered):
                item = cli(binary, text)
                creation = item["static"]
                body = creation["bodyAssurance"]
                require(item["canonical"] == rendered and creation["status"] == "valid"
                        and body["status"] == "invalid" and body["stage"] == "sql-body"
                        and body["controlBody"] == {
                            "rule": "invocation-error",
                            "analysis": {"elements": [name for _, _, name in ELEMENTS], "sqlstate": code},
                        }
                        and body.get("staticContract", {}).get("rule") not in {"array-range", "qualified-text-output"},
                        (text, body))
                require(body["priorDiagnostic"]["code"] == "routine_polymorphic_invocation" and
                        body["diagnostic"]["code"] == "postgresql." + code and body["externalConditions"] and
                        "sqlBodyFailure" not in body and "sqlBodyFailure" not in creation, (text, body))
        invalid_invocations(binary, guards, Path(temp) / "invalid-context.json")
    counts = dict(Counter(state for state, _, _ in records))
    require(hashes == [digest(p.read_bytes()) for p in inputs], "replay inputs changed")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "report overwrites input")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "moduleSha256": hashes[2], "sourceSha256": SOURCE, "procSha256": PROC_SHA,
                  "pairsSha256": REVIEWED, "nativeSha256": NATIVE, "guardsSha256": GUARD_SHA,
                  "driverSha256": hashes[5], "fixedControlsSha256": BOUND_SHA,
                  "specializedGuardsSha256": SPECIALIZED_SHA, "invalidVectors": vectors(guards),
                  "pairs": pairs, "observations": records, "guards": guards, "registrationCounts": counts}
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"Passed {len(LINES)} information schema helpers, {len(PROC_OIDS)} SQL prosrc declarations, "
          f"35 successful and 42 rejected supplied vectors and {len(CONTROLS) + len(guards)} boundary controls in both spellings")


if __name__ == "__main__":
    main()
