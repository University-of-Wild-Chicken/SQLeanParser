#!/usr/bin/env python3
"""Resolve pending COMMENT, ALTER EXTENSION, ALTER OWNER and SECURITY LABEL addresses."""
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY
from transition_replay import replay, verdict

# Generated SQL is pinned separately from the upstream statements.
STATES = {
    "42704": [
        154, 155, 156, *range(158, 164), 203, 208, 209, 213, 284, 285, 286, 288,
        *range(2175, 2178), *range(2181, 2194), 2198, 2200, *range(2203, 2210),
        2211, 2212, 2213, *range(2215, 2227), 2951, 2992, 2993, 2994, 3000,
        *range(3039, 3049), *range(3053, 3064), 4445, 4460, 4461, 4462,
        *range(4482, 4490), 4506, 4507, 4508,
    ],
    "42883": [200, 277, 282, 283, 3019, 3021, 3031, 3032, 3034, 3035, 3036, 3038, 4446, 4447],
    "00000": [274, *range(3005, 3011)],
    "42809": [275, 3011, 3016],
    "22023": [
        *range(439, 444), 445, 446, 3082, *range(3086, 3097), *range(3101, 3105),
        3106, 3108, 3112, 3114, 3115, 3116, *range(3118, 3122), 3123,
    ],
    "3F000": [3025, 4448, 4452, 4459, 4505, 4512, 4516, 4520],
}
EXPECTED = {i: state for state, ids in STATES.items() for i in ids}
GENERATED = sorted(EXPECTED)
PINS = (
    "99c7eb751583027b0fa3644078dc752ef0f11f8423365da5f32d06bb75ffcb94",
    "ede4060f67bfa805c6adbf749db40d7049ca076f125a5a35b849cae9e5166c4d",
    "e6839fff84833b980e96232f9d72c2b3363d7e6e1a5c323a2c4f412b63deaaf9",
    "a02bbd6583e2ed4cd196a9b041b9b1f42d04b37963e5a582d0956b6b685d5832",
)


def previous(row):
    return dict(assurance=row["assurance"], diagnostic=row["addressLookup"]["priorDiagnostic"],
                evidence="none", profile=row["profile"], staticContract=row["staticContract"],
                status="unsupported")


def restore(row, state):
    """Verify the new result before comparing the conditional prerequisites."""
    evidence = row["addressLookup"]
    status, code = verdict(state)
    if row["assurance"] == "executable":
        status = "checked" if status == "valid" else "rejected"
    require(row["status"] == status and row.get("diagnostic", {}).get("code") == code
            and (evidence["sqlstate"] or "00000") == state and row["externalConditions"]
            and row["staticContract"]["status"] == "unsupported", row)
    if state == "22023":
        require(evidence["kind"] == "provider" and evidence["loaded"] == []
                and evidence["requested"] == row["staticContract"]["provider"]
                and "outputSecurityLabels" not in row, row)
    return previous(row)


def description(db, catalog, oid):
    return db.execute("SELECT obj_description(%s, %s)", (oid, catalog)).fetchone()[0]


def observe(db, ast, query, address=None):
    import psycopg
    target = ast.get("catalogObject", {}).get("cmd", {}).get("comment", {})
    if address is None and (ty := target.get("target", {}).get("typeName")) and not ty["domain"]:
        ref = ty["type"]["named"]["type"]
        require(ref["base"]["name"] == "int", ref)
        address = "pg_type", (1007 if ref["arrayKeyword"] or ref["bounds"] else 23)
    result = dict(command=next(iter(ast)))
    if address:
        result.update(catalog=address[0], oid=address[1], before=description(db, *address))
    try:
        with db.transaction(force_rollback=True):
            db.execute(query)
            result["state"] = "00000"
            require(address and target, query)
            result["after"] = description(db, *address)
            require(result["after"] == (target["value"] or None), (query, result))
    except psycopg.Error as error:
        result["state"] = error.sqlstate
    if address:
        require(description(db, *address) == result["before"], (query, result))
    return result


def inspect(row, native):
    restore(row, native["state"])
    evidence = row["addressLookup"]
    if native["state"] == "00000":
        require(evidence["kind"] == "description" and evidence["subId"] == 0 and
                all(evidence[k] == native[k] for k in ("catalog", "oid", "before", "after"))
                and row.get("catalogUnchanged", False) == (native["before"] == native["after"]), row)


# The extra controls change only the extension name. The stock plpgsql row
# exists, so the member's address and prior membership become observable.
MEMBER_STATES = {
    "42883": [20153, 20156, 20160, 20161, 22180, 22198, 22199, 22200, 22207, 22208,
              22209, 22211, 22212, 22213],
    "42704": [20154, 20158, 20159, 20162, 22172, 22173, *range(22175, 22179),
              *range(22181, 22192), *range(22203, 22207), *range(22215, 22221),
              *range(22948, 22952), 22954],
    "42809": [20155, 22192, 22193],
    "00000": [20163, *range(22222, 22227)],
    "55000": [22221],
}
MEMBERS = {i: state for state, ids in MEMBER_STATES.items() for i in ids}


def extension_edges(db):
    return db.execute("""
        SELECT classid::regclass::text,objid,objsubid,refclassid::regclass::text,refobjid,refobjsubid,deptype
        FROM pg_depend WHERE refclassid='pg_extension'::regclass ORDER BY 1,2
    """).fetchall()


def check_members(args, db, path):
    from transition_replay import probes, digest, execute
    generated = probes() + probes(True)
    ids = sorted(MEMBERS)
    texts = [generated[i - 20000]["sql"].replace("ALTER EXTENSION witness_1 ", "ALTER EXTENSION plpgsql ")
             for i in ids]
    docs = typed(args.binary, path, texts, EMPTY)
    pairs = [(i, q, a["canonical"]) for i, q, a in zip(ids, texts, docs, strict=True)]
    require(len(pairs) == 60 and digest(pairs) ==
            "2ad66f8f6c3a176f6b58296e922b4e66a844f10615609ee1c8893e4d82be1b33" and
            digest([a["ast"] for a in docs]) ==
            "ac1a2b3b7869afeaac8cde7e033dfb1f757375a55924ecd1b233873ee0d58b92", "unreviewed extension members")
    forms = typed(args.binary, path, [c for _, _, c in pairs], EMPTY)
    rows = []
    initial = [("pg_language", 13666, 0, "pg_extension", 13662, 0, "e"),
               *(("pg_proc", oid, 0, "pg_extension", 13662, 0, "e") for oid in range(13663, 13666))]
    require(extension_edges(db) == initial, "initial membership")
    for (i, q, c), a, b in zip(pairs, docs, forms, strict=True):
        require(a["ast"] == b["ast"] and a["static"] == b["static"] and c == b["canonical"], q)
        state = MEMBERS[i]
        row = a["static"]
        rows.append(row if args.baseline else restore(row, state))
        expected = initial.copy()
        if state == "00000":
            oid = 23 if i in (20163, 22222) else 1007
            expected.append(("pg_type", oid, 0, "pg_extension", 13662, 0, "e"))
            if not args.baseline:
                detail = row["addressLookup"]
                require(detail["kind"] == "membership" and detail["catalog"] == "pg_type"
                        and (detail["oid"], detail["subId"], detail["extensionOid"]) == (oid, 0, 13662)
                        and not row["catalogUnchanged"], row)
        for text in (q, c):
            with db.transaction(force_rollback=True):
                require(execute(db, text) == state and extension_edges(db) == expected, (i, text))
                require(db.execute("""SELECT count(*) FROM pg_init_privs
                    WHERE classoid='pg_type'::regclass AND objoid IN (23,1007)""").fetchone() == (0,), text)
    require(extension_edges(db) == initial and digest(rows) ==
            "83ab3d4a314ccc7afd78403437748a4a46e5b36d8537e91641340bdebd181b1b", "prior extension obligations")


def controls(args, db, path):
    check_members(args, db, path)
    if args.baseline:
        return
    # Comments on real casts need a pg_cast row. A possible conversion
    # through the type's input and output functions does not suffice.
    cases = [
        ("COMMENT ON TYPE integer[] IS 'vector'", "00000", ("pg_type", 1007)),
        ("COMMENT ON TYPE bigint IS NULL", "00000", ("pg_type", 20)),
        ("COMMENT ON TYPE numeric IS 'number'", "00000", ("pg_type", 1700)),
        ("COMMENT ON TYPE int IS ''", "00000", ("pg_type", 23)),
        ("COMMENT ON TYPE pg_catalog.int4 IS 'number'", "00000", ("pg_type", 23)),
        ("COMMENT ON CAST (int AS bigint) IS 'wide'", "00000", ("pg_cast", 10010)),
        ("COMMENT ON CAST (text AS int) IS 'io'", "42704", None),
        ("COMMENT ON DOMAIN text IS NULL", "42809", None),
        ("COMMENT ON PROCEDURE absent() IS NULL", "42883", None),
        ("COMMENT ON TRANSFORM FOR integer LANGUAGE absent IS NULL", "42704", None),
        ("COMMENT ON CONSTRAINT absent ON DOMAIN foo.bar IS NULL", "3F000", None),
        ("ALTER EXTENSION absent ADD FUNCTION never_registered", "42704", None),
        ("ALTER EXTENSION plpgsql ADD FUNCTION never_registered", "42883", None),
        ("ALTER TYPE unknown_schema.t OWNER TO unknown_owner", "42704", None),
        ("ALTER OPERATOR CLASS unknown_schema.cls USING unknown_method OWNER TO CURRENT_ROLE", "42704", None),
        ("ALTER AGGREGATE ghost(*) OWNER TO CURRENT_USER", "42883", None),
        ("SECURITY LABEL FOR custom ON TYPE int IS 'sensitive'", "22023", None),
        ("SECURITY LABEL ON TYPE int IS NULL", "22023", None),
    ]
    texts = [q for q, _, _ in cases]
    docs = typed(args.binary, path, texts, EMPTY)
    forms = typed(args.binary, path, [a["canonical"] for a in docs], EMPTY)
    richer = typed(args.binary, path, texts, dict(EMPTY, rawModeVariables=["var"]))
    for (q, state, address), a, b, c in zip(cases, docs, forms, richer, strict=True):
        require(a["ast"] == b["ast"] and a["static"] == b["static"] and
                "addressLookup" not in c["static"], q)
        native = observe(db, a["ast"], q, address)
        require(native == observe(db, b["ast"], b["canonical"], address)
                and native["state"] == state, (q, native))
        inspect(a["static"], native)


if __name__ == "__main__":
    require(len(EXPECTED) == sum(map(len, STATES.values())) == 164, "duplicate generated probe")
    replay(__doc__, [], GENERATED, PINS, previous, {}, observe, inspect, controls)
