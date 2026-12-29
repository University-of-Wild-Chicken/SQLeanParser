#!/usr/bin/env python3
"""Verify conditional PostgreSQL 16.15 role transitions in rollback-only sessions."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_roles_cli import check_initial, eligible, fingerprint, inventory, literal, sha
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus

# Indices into sorted unique PostgreSQL inputs. Check both spellings and
# typed trees before any DDL. The credential examples stay in the corpus.
INDICES = [
    697, 696, 9202, 9245, 2247, 2251, 2252, 2248, 2250, 2249, 709, 710, 711, 708,
    707, 4699, 679, 666, 678, 682, 669, 689, 672, 2184, 2181, 2257, 2258, 686,
    693, 2198, 2185, 2197, 2201, 2188, 2241, 2191, 2238, 2245, 688, 668, 665, 674,
    746, 687, 667, 664, 673, 692, 2240, 2187, 2183, 2193, 2256, 2239, 2186, 2182,
    2192, 2244, 9369, 9192, 9318, 2246, 699, 698, 7943, 726, 725, 724, 723, 720,
    721, 701, 700, 703, 702, 705, 704, 4543, 4559, 4613, 4588, 4596, 4592, 4574,
    4535, 4569, 706, 730, 728, 727, 4623, 4707, 4584, 4624, 4625, 4666, 4626, 4708,
    4560, 4663, 9343, 10330, 9217, 8983, 25341, 9203, 743, 722, 4600, 4601, 4602, 4603,
    714, 715, 713, 712, 716, 663, 4604, 4605, 4606, 4607, 4608, 4609, 718, 717,
    4610, 4611, 4612, 9295, 3736, 2253, 11639, 719, 729, 9301, 744, 745, 737, 738,
    736, 735, 734, 733, 742, 741, 2254, 2255, 739, 740, 732, 731, 4671,
]
PAIRS = "2a1966c99e91b9e02916092c85459a3bae4e4283ef35fce4f159bee73b81c274"
TREES = "0b2fdd37c4f87c0ac730136de8d747ad2a940ab7cc16bc8698cbb02252e7d3ff"
PRIOR = "600cfb37cbb03ea8c9f69128b0c00064040de5056cb21e20f197bd77158025f3"
NATIVE = "62c28cf457a1e47905e763c87c5a1b57d01f8a5b96499e39e602483572f3b057"
ERRORS = {4592: "XX000", 11639: "42704"}


def previous(row):
    return dict(assurance="declarative", diagnostic=dict(code="role.catalog",
                message="The role and privilege snapshot must include the current and target role"),
                evidence="none", profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", "postgresql." + ERRORS[i]) if i in ERRORS else ("valid", None)
            for i in INDICES}


def additional(doc):
    """Build the fixture independently of the conditional static result."""
    edit = doc["ast"]["roleDDL"]["command"]["edit"]
    refs = []
    if "declaration" in edit:
        decl = edit["declaration"]
        if decl["create"]:
            refs = [r for a in decl["options"] for r in a.get("members", {}).get("roles", [])
                    if r != decl["target"]]
        else:
            refs = [decl["target"]]
    elif "settings" in edit:
        refs = [edit["settings"]["command"]["target"]]
    elif "rename" in edit:
        refs = [dict(named=dict(name=edit["rename"]["name"]))]
    elif "dropList" in edit:
        refs = edit["dropList"]["targets"]
    elif "alter" in edit:
        refs = [edit["alter"]["target"]]
    names = [r["named"]["name"] for r in refs if isinstance(r, dict) and "named" in r]
    return list(dict.fromkeys(n for n in names if not n.startswith("pg_") and n != "sqlean_test"))


def normalized(edits):
    if edits is None:
        return None
    result = dict(edits)
    for key in ("written", "removed", "addedGrants", "removedGrants"):
        result[key] = sorted(edits[key], key=lambda x: json.dumps(x, sort_keys=True))
    return result


def without_password(row):
    return {k: v for k, v in row.items() if k != "passwordFree"}


def changes(before, after):
    old, new = before["roleCatalog"], after["roleCatalog"]
    prior = [without_password(e) for e in old["entries"]]
    current = [without_password(e) for e in new["entries"]]
    edges = old["memberships"]["edges"]
    grants = new["memberships"]["edges"]
    require(not old["settings"]["rows"] and old["settings"]["current"] == new["settings"]["current"],
            "expected unchanged current parameters and no previous defaults")
    defaults = [dict(role=row["role"], database=row["database"],
                     values=[[v["name"], v["value"]] for v in row["values"]])
                for row in new["settings"]["rows"]]
    return normalized(dict(written=[e for e in current if e not in prior],
                           removed=[n for n in before["schemaState"]["roles"] if n not in after["schemaState"]["roles"]],
                           addedGrants=[e for e in grants if e not in edges],
                           removedGrants=[e for e in edges if e not in grants], defaults=defaults))


def probe(db, text, names):
    with db.transaction(force_rollback=True):
        for name in names:
            db.execute(sql.SQL("CREATE ROLE {}").format(sql.Identifier(name)))
        before = inventory(db)
        state = "00000"
        try:
            with db.transaction():
                db.execute(text, prepare=True)
        except psycopg.Error as exc:
            state = exc.sqlstate
        after = inventory(db)
        require(state == "00000" or before == after, "failed command changed the role catalog")
        return dict(state=state, additionalRoles=names, beforeSha256=fingerprint(before),
                    afterSha256=fingerprint(after), edits=changes(before, after) if state == "00000" else None)


def inspect(i, row, actual, registration):
    effect = row["roleTransition"]
    status = actual["state"]
    require("outputCatalog" not in row and row["externalConditions"] and
            row["status"] == ("valid" if status == "00000" else "invalid") and
            code(row) == (None if status == "00000" else "postgresql." + status), (i, row))
    require(effect["additionalRoles"] == actual["additionalRoles"] and
            normalized(effect["edits"]) == actual["edits"], (i, effect, actual))
    require((effect["kind"] == "registration") is registration and
            (effect["kind"] == "refusal") is (status != "00000"), (i, effect))


def replay(db, pairs, docs, baseline):
    check_initial(db)
    records = []
    for (i, text, form), doc in zip(pairs, docs, strict=True):
        names = additional(doc)
        row = doc["static"]
        actual = probe(db, text, names)
        require(actual == probe(db, form, names) and actual["state"] == ERRORS.get(i, "00000"),
                ("unexpected native role result", i, actual))
        # A role reference can be absent in the initial catalog even when
        # the statement has a successful transition under its bindings.
        fresh = probe(db, text, [])["state"] if names else actual["state"]
        if not baseline:
            inspect(i, row, actual, literal(text))
        fields = dict(sqlSha256=sha(text), canonicalSha256=sha(form)) if literal(text) else dict(sql=text, canonical=form)
        records.append(dict(index=i, **fields, static=row, native=actual, initialState=fresh))
    check_initial(db)
    return records


def controls(binary, path, db, baseline):
    queries = ["ALTER ROLE ordinary REPLICATION", "ALTER ROLE CURRENT_USER NOSUPERUSER",
               "CREATE GROUP new_team ADMIN captain USER member", "DROP GROUP IF EXISTS a, b, a",
               "ALTER USER ordinary SET lc_messages TO 'C'", "ALTER ROLE ordinary SET search_path = ordinary",
               "ALTER ROLE ordinary SET application_name = 'app'", "ALTER ROLE ordinary RENAME TO replacement"]
    states = ["00000", "0A000", "00000", "00000", "00000", "00000", "00000", "00000"]
    docs = typed(binary, path, queries, EMPTY)
    forms, rows = paired(binary, path, EMPTY, queries)
    require(digest(list(zip(queries, forms))) == CONTROLS, ("role controls", digest(list(zip(queries, forms)))))
    for i, (text, form, state, doc) in enumerate(zip(queries, forms, states, docs, strict=True)):
        names = additional(doc)
        result = probe(db, text, names)
        require(result["state"] == state and result == probe(db, form, names), (i, result))
        if not baseline:
            inspect(i, rows[i], result, False)
    for extra in [dict(rawModeVariables=["x"]), dict(extra=True), dict(tables=[dict(name="x", columns=[])]),
                  inventory(db)]:
        other = paired(binary, path, {**EMPTY, **extra}, queries)[1]
        require(not any("roleTransition" in r for r in other), "unexpected role transition for richer input")
    bound = paired(binary, path, inventory(db), [queries[0]])[1][0]
    require(code(bound) == "postgresql.42704", "expected missing target in the supplied catalog")
    check_initial(db)


CONTROLS = "bdfd0c672f609029ef1566ae69eb89b165ead922922490580f5f91541aa21685"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    texts = corpus()
    source = [texts[i] for i in INDICES]
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "roles.json"
        docs = typed(args.binary, path, source, EMPTY)
        rows = [d["static"] for d in docs]
        pairs = [(i, q, d["canonical"]) for i, q, d in zip(INDICES, source, docs, strict=True)]
        require(len(set(source)) == 153 and digest(pairs) == PAIRS and digest([d["ast"] for d in docs]) == TREES,
                "unreviewed role pairs")
        require(all((eligible(q) and eligible(f)) or (literal(q) and literal(f)) for _, q, f in pairs)
                and sum(literal(q) for q in source) == 26, "unexpected role declaration or credential form")
        require(digest(rows if args.baseline else [previous(r) for r in rows]) == PRIOR,
                "prior role obligations changed")
        require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), source)[1] == rows, "raw context drift")
        path.write_text(json.dumps(EMPTY))
        direct(args.binary, path, pairs, rows)
        records = replay(db, pairs, docs, args.baseline)
        native = digest([(r["native"], r["initialState"]) for r in records])
        require(native == NATIVE, ("native role facts", native))
        controls(args.binary, path, db, args.baseline)
    require(sha256(args.binary.read_bytes()).hexdigest() == binary, "parser changed")
    counts = Counter(r["status"] for r in rows)
    print("PostgreSQL 16.15 conditional role checks", counts)
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(baseline=args.baseline, parserSha256=binary, postgres=160015,
            counts=counts, nativeSha256=NATIVE, pairSha256=PAIRS, treeSha256=TREES, records=records),
            sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
