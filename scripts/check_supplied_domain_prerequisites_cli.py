#!/usr/bin/env python3
"""Check domain and composite prerequisites at the public CLI and PostgreSQL utility boundary."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_composite_creation_cli import check_plan
from check_definition_prerequisites_cli import NAMESPACE, code, digest, direct, paired, relation_names
from check_domain_production_pairs_cli import (RANGES, compare, local_cluster, observe as observe_domain,
                                               snapshot as domain_snapshot)
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_type_definitions_cli import predicate

DOMAINS = tuple(i for lo, hi in RANGES for i in range(lo, hi + 1))
TYPES = (20, 38, 60, *range(143, 145), *range(146, 149), 326, 1158, *range(1160, 1163),
         *range(1167, 1180), 1181, 1183, 1186, 1187, 1398, 1399, 1411, 2671, 2672, 4775,
         4776, 4778, 4780, *range(4782, 4785), *range(4786, 4793), 6463, 6465, 6466, 6468, 6470)
SOURCE = ("25777e9c63179f4dd9aa8832b8aa87e8c8af328afde979f4a375dbcb8ee6e71d",
          "dcc45dc7290690c427a4547f694eb7951866317865967886cd75e3a34fa4b003")
INITIAL = ("fd0e0dab26b7a89dabcb3fa522c361346879f44abcc34ae9e624c76e06e2a1e8",
           "160f3155c041545a86db407a6836c8cf75b2b4265222b02f7f27322496e9e025")
CONTROLS = [
 'ALTER TYPE witness_1 ADD ATTRIBUTE p int[]',
 'ALTER TYPE witness_1 ADD ATTRIBUTE witness_1 int[]',
 'ALTER TYPE witness_1 ALTER ATTRIBUTE witness_1 SET DATA TYPE int[]',
 'ALTER TYPE witness_1 ALTER ATTRIBUTE absent TYPE int[]',
 'ALTER TYPE witness_1 ADD ATTRIBUTE p integer ARRAY[10]',
 'CREATE TYPE t2 AS (field integer ARRAY[2])',
 'CREATE TYPE t2 AS (x int, x integer ARRAY)',
 'CREATE TYPE t2 AS (x int[], y int[])',
 'ALTER DOMAIN witness_1 SET DEFAULT DEFAULT::absent',
 'ALTER DOMAIN witness_1 SET DEFAULT DEFAULT::public.absent',
 'ALTER DOMAIN witness_1 SET DEFAULT missing + DEFAULT',
 'ALTER DOMAIN witness_1 SET DEFAULT DEFAULT + missing',
 'ALTER DOMAIN witness_1 SET DEFAULT (SELECT 1) + DEFAULT',
 'ALTER DOMAIN witness_1 SET DEFAULT DEFAULT + (SELECT 1)',
 'ALTER DOMAIN witness_1 SET DEFAULT DEFAULT AT TIME ZONE zone',
 'ALTER DOMAIN witness_1 SET DEFAULT DEFAULT IN (SELECT 1)',
 'ALTER DOMAIN witness_1 ADD CHECK (DEFAULT LIKE ANY (SELECT 1))',
 'ALTER DOMAIN witness_1 ADD CHECK (DEFAULT::int IS NULL)',
 'ALTER DOMAIN witness_1 ADD CHECK (VALUE IS NOT NULL)',
 'ALTER DOMAIN witness_1 ADD CHECK (VALUE > 1)',
 'CREATE DOMAIN t2 AS int CHECK (DEFAULT IS NULL)',
 'CREATE DOMAIN t2 AS int PRIMARY KEY',
 'CREATE DOMAIN t2 AS int UNIQUE',
 'CREATE DOMAIN t2 AS int GENERATED ALWAYS AS IDENTITY',
 'ALTER DOMAIN witness_1 ADD UNIQUE (x)',
 'ALTER DOMAIN witness_1 ADD PRIMARY KEY (x)',
 'ALTER DOMAIN witness_1 ADD CHECK (DEFAULT) NOT VALID',
 'CREATE DOMAIN t2 int DEFAULT 1.25',
 'CREATE DOMAIN t2 int DEFAULT (1 + 1)',
 'CREATE DOMAIN t2 int UNIQUE CHECK (DEFAULT)',
]
DUP=[
 'ALTER DOMAIN witness_1 ADD CONSTRAINT chk CHECK (DEFAULT)',
 'ALTER DOMAIN witness_1 ADD CONSTRAINT chk CHECK (DEFAULT::absent)',
 'ALTER DOMAIN witness_1 ADD CONSTRAINT chk CHECK (1.25)',
 'ALTER DOMAIN witness_1 ADD CONSTRAINT chk CHECK (NOT BETWEEN)',
 'ALTER DOMAIN witness_1 ADD CONSTRAINT chk CHECK (DEFAULT) NOT VALID',
 'ALTER DOMAIN witness_1 ADD CONSTRAINT chk UNIQUE (x)',
]
CONTROL_DIGEST = "f1972f57266b64290924f71feb7becb724d6bf2dcb67e0647349375eb4523d93"
DUP_DIGEST = "b8831a1296f04772e743f465a2d98808710328ff20f5865c9eaf50cd55e0b6ec"
STATES = {
    "absent": [],
    "local_domain": ["CREATE DOMAIN public.witness_1 AS integer"],
    "local_type": ["CREATE TYPE public.witness_1 AS (witness_1 integer)"],
    "schema_types": ["CREATE SCHEMA witness_1", "CREATE DOMAIN public.witness_1 AS integer",
                     "CREATE TYPE witness_1.witness_1 AS (witness_1 int)"],
    "schema_domains": ["CREATE SCHEMA witness_1", "CREATE TYPE public.witness_1 AS (n int)",
                       "CREATE DOMAIN witness_1.witness_1 AS int"],
    "wrong": ["CREATE TYPE public.witness_1 AS ENUM ('existing')"],
    "no_role": ["CREATE ROLE ordinary NOLOGIN", "CREATE DOMAIN public.witness_1 AS integer",
                "SET LOCAL ROLE ordinary"],
}
NAMES = ["witness_1", "_witness_1", "t2", "_t2"]
TYPES_SQL = """SELECT n.nspname,t.typname,pg_get_userbyid(t.typowner),t.typtype,t.typtypmod,
  t.typnotnull,t.typdefault,b.typname,t.typrelid::int FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
  LEFT JOIN pg_type b ON t.typbasetype=b.oid WHERE t.typname=ANY(%s) ORDER BY t.oid"""
FIELDS_SQL = """SELECT attname,attisdropped,t.typname,a.atttypmod,a.attndims,a.attcollation::int
  FROM pg_attribute a LEFT JOIN pg_type t ON a.atttypid=t.oid
  WHERE attrelid=%s AND attnum>0 ORDER BY attnum"""


def snapshot(db):
    # The setup creates only independent standalone composites, domains
    # without stored cells and one opaque enum. Keep implicit arrays.
    state = db.execute(NAMESPACE).fetchone()[0]
    arrays = db.execute("""SELECT a.typname FROM pg_type e JOIN pg_type a ON e.typarray=a.oid
        WHERE e.typnamespace='pg_catalog'::regnamespace AND e.typname IN ('int2','int4','int8','bool')
          AND has_type_privilege(a.oid,'USAGE') ORDER BY e.oid""").fetchall()
    state["builtinUsage"].extend([n for n, in arrays])
    state.update(closedNames=NAMES, domains=[], bases=[], composites=[], otherTypes=[], otherRelations=[])
    for ns, n, owner, kind, mod, nn, default, base, rel in db.execute(TYPES_SQL, (NAMES,)):
        ident = {"schema": ns, "name": n}
        if kind == "d":
            require(default is None and base in ("int4", "_int4"), (n, base, default))
            state["domains"].append(dict(id=ident, owner=owner, base=dict(name=base, modifier=mod, collation=None),
                                         defaultValue=default, notNull=nn, values=[], constraints=[]))
        elif kind == "c":
            slots = []
            for key, dropped, ty, modifier, dims, coll in db.execute(FIELDS_SQL, (rel,)):
                if dropped:
                    slots.append(None)
                else:
                    require(coll == 0 and dims == int(ty.startswith("_")), (key, ty, dims, coll))
                    slots.append(dict(name=key, type=dict(name=ty, modifier=modifier, collation=None)))
            state["composites"].append(dict(id=ident, owner=owner, slots=slots, independent=True))
        else:
            state["otherTypes"].append(ident)
    return {"tables": [], "typeDefinitionState": state}


def execute(db, text, project):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", snapshot(db)["typeDefinitionState"] if project else None


def native(db, pairs, project):
    seen = []
    for i, a, b in pairs:
        left = execute(db, a, project)
        right = execute(db, b, project)
        require(left == right, ("native spelling drift", i, left, right))
        seen.append(left)
    return seen


def render(binary, path, sources):
    forms, _ = paired(binary, path, EMPTY, sources)
    return list(zip(sources, forms, strict=True))


OBSERVED = {
    "absent": "783033c6e5ecf17eca9b918d7a57310483caee86825b29b512e028c2aebc6404",
    "local_domain": "91a5a5c5d1b8fd06fe85adec6bed47b5bc12b8b0cdac6988daa8e72e3ff500e9",
    "local_type": "afeb0774d167d8e938afb916d63a73632cb6fd8c657fd44dd97e653835e7d191",
    "schema_types": "42a3dbe74774bc3eca3efd686699b2eea5a13cc0a357a285de7704d0fd0c2df1",
    "schema_domains": "174288fcb4a85d19204968d86e83e80a6a64d6fc1e4272c90e7ea370a32ec88b",
    "wrong": "9d6cf91e0f55f81b258287d3e12fd5542394af0c820240731eb74f16d7898883",
    "no_role": "15fd594e0650407744bec27b0632d8f17de15a87734032502a74b98e21b3be85",
    "type": "5d8cc7cf8dd135bd870e2f31f589c62a055b57c94bcb6495d51d6ab4ee89c944",
    "domain": "0dcf46aa0a92b867ef6f74f905ee196b8170bcfda23b43e9f526c63a98b46a59",
    "shell": "8b49bff505e2190bc003b3b076da064f3e91bb34a13b01272c96b7161374ca8c",
}

# Number of exact first errors, intrinsic refusals and unresolved
# registrations respectively when only the compact state is supplied.
COMPACT = {
    "absent": (352, 0, 31), "local_domain": (381, 0, 2), "local_type": (383, 0, 0),
    "schema_types": (381, 0, 2), "schema_domains": (383, 0, 0),
    "wrong": (1, 349, 33), "no_role": (383, 0, 0),
}


def inspect(row, is_domain):
    c = row["staticContract"]
    pending = row["status"] == "unsupported"
    field, kind = (("domainState", "WrittenDomainContract.State") if is_domain else
                   ("typeDefinitionState", "TypeDefinitionContract.State"))
    require(c["kind"] == "type-prerequisites" and c["stage"] == "catalog-check" and
            c["resolution"] == ("registration" if pending else "catalog-independent-refutation") and
            c["action"] and c["target"] and c["conditions"] and c["checkOrder"] and
            c["obligations"] == [{"field": field, "type": kind}] and
            row["status"] == c["status"] == ("unsupported" if pending else "invalid") and
            row["evidence"] == "none" and
            "outputDomainState" not in row and "outputTypeDefinitionState" not in row, row)
    if c["action"] == "create-composite":
        require(c["checkOrder"] == ["creation schema and CREATE", "name occupancy",
                                    "duplicate field names", "field types and USAGE"], c)
    if pending:
        require(code(row) in ("domain.catalog", "type_definition.catalog") and "refutation" not in row, row)
    elif is_domain:
        require(row["refutation"] == "all-domain-catalogs" and len(c["clauseSqlstate"]) == 5 and
                isinstance(c["markerExcludesTyping"], bool), row)
    else:
        require(row["refutation"] == "all-composite-catalogs" and code(row) == "composite.duplicate", row)


def check_pairs(binary, path, env, pairs):
    forms, rows = paired(binary, path, env, [q for _, q, _ in pairs])
    require(forms == [f for _, _, f in pairs], "context changed the canonical rendering")
    return rows


def reviewed(binary, path):
    raw = probes() + probes(True)
    groups = []
    for ids, expected, original in zip((DOMAINS, TYPES), SOURCE, INITIAL, strict=True):
        require(all(raw[i]["mode"] == "default" for i in ids), "production IDs")
        sources = [raw[i]["sql"] for i in ids]
        forms, rows = paired(binary, path, EMPTY, sources)
        pairs = list(zip(ids, sources, forms, strict=True))
        require(digest(pairs) == expected, ("unreviewed corpus", digest(pairs)))
        from check_domain_transitions_cli import prerequisites
        direct(binary, path, pairs, rows)
        from check_type_transitions_cli import GENERATED, generated
        rows = [generated(i, row) if i in GENERATED else prerequisites(i, row)
                for i, row in zip(ids, rows, strict=True)]
        for (i, q, _), row in zip(pairs, rows, strict=True):
            if ids == TYPES and i in {326, 2671, 2672}:
                target = ["witness_1", "witness_1"] if i == 2671 else ["witness_1"]
                field = dict(name="witness_1", type=dict(name="int4", modifier=-1, collation=None))
                check_plan(row, target, [field] if i == 2672 else [])
                continue
            inspect(row, " DOMAIN " in q)
            if ids == TYPES:
                require(row["status"] == ("invalid" if i == 6463 else "unsupported"), (i, row))
        if ids == DOMAINS:
            require(sum(r["status"] == "invalid" for r in rows) == 350 and
                    sum(r["staticContract"].get("markerExcludesTyping", False) for r in rows) == 192,
                    "unexpected domain boundary")
        fresh = check_pairs(binary, path, None, pairs)
        require(digest(fresh) == original, ("initial answers changed", digest(fresh)))
        groups.append((pairs, rows))
    return groups


def type_rows(label, pairs, rows, native_rows):
    open_ids = set()
    for (i, q, _), row, (state, result) in zip(pairs, rows, native_rows, strict=True):
        require(row["profile"] == "sqlean-pg16-type-definitions-v0.1", row)
        if row["status"] == "unsupported":
            require("outputTypeDefinitionState" not in row and "staticContract" not in row, row)
            open_ids.add(i)
        elif state == "00000":
            require(row["status"] == "valid" and row["outputTypeDefinitionState"] == result and
                    row["externalConditions"] and row["evidence"] == "declarative-derivation", (i, q, row, result))
        else:
            # This existing detailed profile groups name and privilege
            # failures. Pin PostgreSQL's ordered SQLSTATE separately.
            require(row["status"] == "invalid" and "outputTypeDefinitionState" not in row and
                    code(row) in ("type_definition.name", "type_definition.privilege"), (i, q, row, state))
    if label == "absent":
        # The compact domain representation omits array dimensionality.
        # The full domain inventory resolves both declarations below.
        require(open_ids == {4778, 4780}, open_ids)
    elif label == "wrong":
        require(open_ids == {20, 60, 143, 144, 146, 147, 148, 326, 1398, 1399, 1411, 2672,
                             4776, 4778, 4780, 4787, 4788, 4790, 4791, 6463}, open_ids)
    else:
        require(not open_ids, open_ids)


def compact(binary, path, db, label, domain_group, type_group):
    dp, open_domain = domain_group
    tp, _ = type_group
    schema = snapshot(db)
    observed = native(db, dp, False)
    typed_observations = native(db, tp, True)
    require(schema == snapshot(db) and digest([c for c, _ in observed + typed_observations]) == OBSERVED[label],
            (label, "native order or rollback"))
    domain_rows = check_pairs(binary, path, schema, dp)
    exact = intrinsic = pending = 0
    choices = {}
    for pair, row, old, (state, _) in zip(dp, domain_rows, open_domain, observed, strict=True):
        if "staticContract" in row:
            require(row == old and (state != "00000" or row["status"] == "unsupported"), (label, pair, row))
            pending += int(row["status"] == "unsupported")
            intrinsic += int(row["status"] == "invalid")
        else:
            require(row["status"] == "invalid" and state != "00000" and code(row) == "postgresql." + state
                    and row["refutation"] == "domain-namespace" and row["externalConditions"] and
                    "outputDomainState" not in row and "outputTypeDefinitionState" not in row, (label, pair, state, row))
            exact += 1
        choices.setdefault((row["status"], code(row)), (pair, row))
    require(COMPACT[label] == (exact, intrinsic, pending), (label, exact, intrinsic, pending))
    if label == "local_domain":
        direct(binary, path, dp, domain_rows)
    else:
        examples, reports = zip(*choices.values())
        direct(binary, path, examples, reports)
    rows = check_pairs(binary, path, schema, tp)
    type_rows(label, tp, rows, typed_observations)
    if label in ("local_type", "schema_domains"):
        direct(binary, path, tp, rows)
    if label in ("absent", "local_domain", "wrong"):
        full = domain_snapshot(db)
        selected = [p for p in tp if " DOMAIN " in p[1]]
        require(len(selected) == 24, "ordinary domain declarations")
        detailed = check_pairs(binary, path, full, selected)
        for (i, source, form), report in zip(selected, detailed, strict=True):
            expected = observe_domain(db, source)
            require(expected == observe_domain(db, form), (label, i))
            compare(report, expected, (label, i))
        direct(binary, path, selected, detailed)


def controls(binary, path, db):
    rendered = render(binary, path, CONTROLS)
    repeated = render(binary, path, DUP)
    require(digest(rendered) == CONTROL_DIGEST and digest(repeated) == DUP_DIGEST, "unreviewed controls")
    pairs = [(i, a, b) for i, (a, b) in enumerate(rendered)]
    dup = [(i, a, b) for i, (a, b) in enumerate(repeated)]
    for label, setup in [("type", STATES["local_type"]), ("domain", STATES["local_domain"]),
                         ("shell", ["CREATE TYPE witness_1"])]:
        with db.transaction(force_rollback=True):
            for q in setup:
                db.execute(q)
            env = snapshot(db)
            obs = native(db, pairs[:8], True) + native(db, pairs[8:], False)
            require(digest([s for s, _ in obs]) == OBSERVED[label], ("control outcomes", label))
            rows = check_pairs(binary, path, env, pairs)
            direct(binary, path, pairs, rows)
            type_rows(label, pairs[:8], rows[:8], obs[:8])
            for (i, q, _), row, (state, _) in zip(pairs[8:], rows[8:], obs[8:], strict=True):
                if "staticContract" in row:
                    inspect(row, True)
                    require(row["status"] == "unsupported" or state != "00000", (i, q, state))
                else:
                    require(code(row) == "postgresql." + state and state != "00000", (i, q, state, row))
            if label == "shell":
                # A shell has a name, but typeDefinitionState cannot
                # distinguish it from an opaque defined type.
                require(rows[8]["status"] == "invalid" and "staticContract" in rows[8]
                        and rows[18]["status"] == "unsupported", rows[8])
            if label == "type":
                state = env["typeDefinitionState"]
                for missing in ("int4", "_int4"):
                    sparse = dict(state, builtinUsage=[v for v in state["builtinUsage"] if v != missing])
                    guard = check_pairs(binary, path, dict(env, typeDefinitionState=sparse), [pairs[0], pairs[2]])
                    require(all(r["status"] == "unsupported" and code(r) == "type_definition.type" for r in guard), guard)
            if label == "domain":
                require(code(rows[8]) == "domain.default_marker" and code(rows[9]) == "domain.default_marker",
                        "a named cast needs independent lookup before choosing an error")
                full = domain_snapshot(db)
                db.execute("ALTER DOMAIN witness_1 ADD CONSTRAINT chk CHECK (VALUE > 0)")
                name, src, valid = db.execute("""SELECT conname,pg_get_expr(conbin,0),convalidated
                    FROM pg_constraint WHERE conname='chk' AND contypid='witness_1'::regtype""").fetchone()
                check = dict(name=name, predicate=predicate(src), validated=valid, dropClear=True)
                comp = env["typeDefinitionState"]
                comp["domains"][0]["constraints"] = [check]
                full["domainState"]["domains"][0]["constraints"] = [check]
                expected = native(db, dup, False)
                require([s for s, _ in expected] == ["42710"] * 5 + ["42601"], expected)
                for context in (env, full):
                    earlier = check_pairs(binary, path, context, dup)
                    for answer, (s, _) in zip(earlier, expected, strict=True):
                        require(code(answer) == "postgresql." + s and answer["status"] == "invalid", answer)
                    direct(binary, path, dup, earlier)
                for bad in [dict(env, typeDefinitionState={}), dict(env, currentDatabase=""),
                            dict(env, typeDefinitionState=dict(comp, schemas=comp["schemas"] * 2))]:
                    guard = check_pairs(binary, path, bad, [pairs[11], pairs[24]])
                    require(all(r["status"] == "unsupported" and "staticContract" not in r for r in guard), guard)


ARRAY_INPUTS = (
    "CREATE TYPE t2 AS (a boolean[], b smallint ARRAY, c bigint[4], d integer[])",
    "ALTER TYPE witness_1 ADD ATTRIBUTE x BOOLEAN ARRAY [99]",
    "ALTER TYPE witness_1 ALTER ATTRIBUTE witness_1 SET DATA TYPE SMALLINT[]",
    "ALTER TYPE witness_1 ADD ATTRIBUTE y BIGINT ARRAY",
    "ALTER TYPE witness_1 ADD ATTRIBUTE z integer[][]",
    "CREATE TYPE t2 AS (a text[])",
)
PATH_INPUTS = (
    "ALTER DOMAIN witness_1 SET DEFAULT DEFAULT",
    "ALTER DOMAIN witness_1 ADD CHECK (VALUE > 1)",
    "ALTER DOMAIN public.witness_1 ADD CHECK (DEFAULT)",
    "ALTER DOMAIN postgres.public.witness_1 ADD CHECK (DEFAULT)",
    "ALTER DOMAIN other_db.public.witness_1 ADD CHECK (DEFAULT)",
    "ALTER DOMAIN missing_schema.witness_1 ADD CHECK (DEFAULT)",
    "CREATE DOMAIN public.t2 INT PRIMARY KEY",
    "CREATE DOMAIN t2 INT DEFAULT 1.25",
    "ALTER DOMAIN witness_1 ADD CHECK (DEFAULT::absent)",
    "ALTER DOMAIN pg_catalog.int4 SET DEFAULT DEFAULT",
)
EXTRA_DIGEST = "e155a6f2c7d0f07e6ed1406c95ffeeef49dc3dd4d625ef3b338b532f1c477fae"
PATH_CODES = {
    "absent": ("42704", "42704", "42704", "42704", "0A000", "3F000", "42601", "00000", "42704", "42809"),
    "local_domain": ("42601", "00000", "42601", "42601", "0A000", "3F000", "42601", "00000", "42704", "42809"),
    "no_role": ("42501", "42501", "42501", "42501", "0A000", "3F000", "42501", "42501", "42501", "42809"),
}


def array_controls(binary, path, db, pairs):
    with db.transaction(force_rollback=True):
        for ddl in STATES["local_type"]:
            db.execute(ddl)
        env = snapshot(db)
        facts = env["typeDefinitionState"]
        results = native(db, pairs[:4], True)
        # A second array dimension is outside the profile. The collatable
        # array needs a separate _text USAGE fact absent from this snapshot.
        require(all(s == "00000" for s, _ in results + native(db, pairs[4:], False)), "native array setup")
        answers = check_pairs(binary, path, env, pairs)
        type_rows("arrays", pairs[:4], answers[:4], results)
        require(all(a["status"] == "unsupported" and code(a) == "type_definition.type"
                    for a in answers[4:]), answers[4:])
        direct(binary, path, pairs, answers)
        for missing in ("int2", "_int2", "int8", "_int8", "bool", "_bool"):
            require(missing in facts["builtinUsage"], missing)
            sparse = dict(facts, builtinUsage=[n for n in facts["builtinUsage"] if n != missing])
            one, = check_pairs(binary, path, dict(env, typeDefinitionState=sparse), pairs[:1])
            require(one["status"] == "unsupported" and code(one) == "type_definition.type" and
                    "outputTypeDefinitionState" not in one, (missing, one))


def path_controls(binary, path, db, pairs):
    for label, expected in PATH_CODES.items():
        with db.transaction(force_rollback=True):
            for statement in STATES[label]:
                db.execute(statement)
            env = relation_names(db)
            actual = native(db, pairs, False)
            require(tuple(s for s, _ in actual) == expected, (label, actual))
            rows = check_pairs(binary, path, env, pairs)
            # Relation metadata does not establish the kind or owner of
            # an existing type. A known absence on the path is conclusive.
            exact = {4}
            if label == "absent":
                exact.update({0, 1, 2, 3, 8})
            if label == "no_role":
                exact.update({6, 7})
            for i, (s, row) in enumerate(zip(expected, rows, strict=True)):
                if i in exact:
                    require(row["status"] == "invalid" and code(row) == "postgresql." + s, (label, i, row))
                else:
                    inspect(row, True)
                    expected_code = ("domain.catalog" if i in (1, 7) else
                                     "domain.key" if i == 6 else "domain.default_marker")
                    require(code(row) == expected_code and (s != "00000" or row["status"] == "unsupported"),
                            (label, i, row))
            selected = [0, 4, 6]
            direct(binary, path, [pairs[i] for i in selected], [rows[i] for i in selected])
            if label == "absent":
                unknown = {k: v for k, v in env.items() if k != "currentDatabase"}
                for row in check_pairs(binary, path, unknown, pairs[3:5]):
                    require(code(row) == "domain.default_marker" and row["status"] == "invalid", row)
                conflict = dict(env, typeDefinitionState=snapshot(db)["typeDefinitionState"])
                blocked, = check_pairs(binary, path, conflict, pairs[:1])
                require(blocked["status"] == "unsupported" and "staticContract" not in blocked, blocked)


def supplemental(binary, path, db):
    forms = render(binary, path, ARRAY_INPUTS + PATH_INPUTS)
    require(digest(forms) == EXTRA_DIGEST, "unreviewed array or search path controls")
    pairs = [(i, a, b) for i, (a, b) in enumerate(forms)]
    array_controls(binary, path, db, pairs[:len(ARRAY_INPUTS)])
    path_controls(binary, path, db, pairs[len(ARRAY_INPUTS):])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as temporary:
        path = Path(temporary) / "types.json"
        domain_group, type_group = reviewed(args.binary, path)
        with local_cluster(args.local_bin) as db:
            require(db.info.server_version == 160015, db.info.server_version)
            before = snapshot(db)
            for name, setup in STATES.items():
                with db.transaction(force_rollback=True):
                    for statement in setup:
                        db.execute(statement)
                    compact(args.binary, path, db, name, domain_group, type_group)
                require(snapshot(db) == before, ("rollback failure", name))
            controls(args.binary, path, db)
            supplemental(args.binary, path, db)
            require(snapshot(db) == before, "control rollback failure")
    print("Domain and composite prerequisites passed for 437 production pairs, 351 catalog-independent "
          "refusals, 3 conditional composite creations and 83 pending registrations. "
          "Seven compact inventories cover 3,059 pair comparisons. "
          "Full domain catalogs resolve the array domains. 46 controls and 6 duplicate-name pairs passed.")


if __name__ == "__main__":
    main()
