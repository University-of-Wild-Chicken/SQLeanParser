#!/usr/bin/env python3
"""Check fixed pg_proc overloads on the Cartesian product of implicit pg_cast sources."""
import argparse
from collections import Counter
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_raw_actions_cli import digest

NAMES = """sin cos tan cot asin acos atan atan2 sind cosd tand cotd asind acosd atand atan2d
           sinh cosh tanh asinh acosh atanh log10 starts_with encode decode to_char to_number to_date""".split()
FIXTURE = ROOT / "fixtures/functions/implicit_calls.tsv"
FIELDS = {
    "pg_node_tree": ("pg_attrdef", "adbin"),
    "pg_dependencies": ("pg_statistic_ext_data", "stxddependencies"),
    "pg_ndistinct": ("pg_statistic_ext_data", "stxdndistinct"),
    "pg_mcv_list": ("pg_statistic_ext_data", "stxdmcv"),
}
LABELS = {"float8": "double precision", "bool": "bool", "numeric": "numeric", "bytea": "bytea",
          "text": "text", "date": "date"}


def inventory(db):
    require(db.info.server_version == 160015, "PostgreSQL 16.15 required")
    rows = db.execute("""
        SELECT proname, oid, ARRAY(SELECT typname FROM unnest(proargtypes) WITH ORDINALITY x(t,i)
                                   JOIN pg_type ON oid=x.t ORDER BY i),
               (SELECT typname FROM pg_type WHERE oid=prorettype), prokind, proretset,
               proargmodes, provariadic::int, pronargdefaults
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
        ORDER BY oid""", (NAMES,)).fetchall()
    require(len(rows) == 37 and {r[0] for r in rows} == set(NAMES)
            and all(r[4:] == ("f", False, None, 0, 0) for r in rows), "fixed declarations changed")
    signatures = {oid: (name, inputs, result) for name, oid, inputs, result, *_ in rows}
    targets = sorted({t for _, inputs, _ in signatures.values() for t in inputs})
    casts = db.execute("""
        SELECT a.typname, b.typname, c.castmethod FROM pg_cast c
        JOIN pg_type a ON c.castsource=a.oid JOIN pg_type b ON c.casttarget=b.oid
        WHERE c.castcontext='i' AND b.typname=ANY(%s) ORDER BY b.typname, a.typname""",
                       (targets,)).fetchall()
    require(len(casts) == 34, "changed implicit cast inventory")
    choices = {t: {t} for t in targets}
    for src, dest, _ in casts:
        choices[dest].add(src)
    # A source vector can reach several overloads. PostgreSQL ranks all of them.
    vectors = sorted({(name, actual) for name, inputs, _ in signatures.values()
                      for actual in product(*(choices[t] for t in inputs))})
    return signatures, vectors, fingerprint([rows, casts])


def cases(vectors):
    for name, actual in vectors:
        relations = sorted({FIELDS[t][0] for t in actual if t in FIELDS})
        suffix = " FROM " + ", ".join("pg_catalog." + r for r in relations) if relations else ""
        args = [FIELDS[t][1] if t in FIELDS else f'NULL::pg_catalog."{t}"' for t in actual]
        for marker in ("", "VARIADIC "):
            expr = ", ".join([*args[:-1], marker + args[-1]])
            yield name, actual, bool(relations), f"SELECT pg_catalog.{name}({expr}) AS v{suffix}"


def native(db, sql):
    # View analysis records the selected OID. Never read any statistics rows.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW scalar_input_probe AS " + sql)
        row, = db.execute("""
            SELECT substring(r.ev_action::text FROM ':funcid ([0-9]+)')::integer,
                   a.attname, t.typname, a.atttypmod, c.collname
            FROM pg_rewrite r JOIN pg_attribute a ON a.attrelid=r.ev_class
            JOIN pg_type t ON t.oid=a.atttypid LEFT JOIN pg_collation c ON c.oid=a.attcollation
            WHERE r.ev_class='pg_temp.scalar_input_probe'::regclass AND r.rulename='_RETURN'
              AND a.attnum>0 AND NOT a.attisdropped""").fetchall()
        return row


def fixture(signatures, cases_, observations):
    selected = {}
    for (name, actual, _, sql), row in zip(cases_, observations, strict=True):
        oid, attname, out, mod, _ = row
        called, types, result = signatures[oid]
        require(called == name and (attname, out, mod) == ("v", result, -1), (sql, row))
        require(selected.setdefault((name, actual), oid) == oid, ("different marked selection", sql))
    require(set(signatures) == set(selected.values()), "uncovered pg_proc signature")
    lines = ["name\targuments\tselectedInputs\tresult\toid"]
    for (name, actual), oid in selected.items():
        _, expected, result = signatures[oid]
        lines.append("\t".join([name, ",".join(actual), ",".join(expected), result, str(oid)]))
    return "\n".join(lines) + "\n"


PRIOR = "e54e0d547ddacb2c1a89864e056c653f26d353299b0aa44c16827cd34dced8e7"
BEFORE = {"fresh": "a130de9f87b97995dabfb8cf0fce4fda1aeae620afc38072561e873e0f9fd029",
          "explicit": "277423607fa69518cde0ca82dd2d945bb0a24695528e53c7092d42ab251ab339"}
SOURCES = "a2b0830db9d3810a8323f9b97f540e4258cdb4d6b729c40c75a847ca299314fe"
SYNTAX = "35b81987741d9325438eeb4c17e0ab668b03436a233817f977a523e0b9a804ab"
COMMA_SYNTAX = "e01587526832a4d76c6f20940a05edbd79e231c507960c62e4c1b008efc60650"
REPORTS = {"fresh": "04fa30c60e3a263bc0a56870ef816a7e742d0b18325e662a74b372399cd3f3d0",
           "explicit": "74768f610ebea98d886f90d7126d1db65f841068e13c03238ed9c9046757ea05"}
CATALOG = "1102d1a8203a9b89b2db4339ff32e9e2018ba00795a61594dc8d1944128de0c0"
SELECTIONS = "20c6cbcb8f037aa732175663c5850b7ccf267902740d8cafc6cd46bd636d75a3"
DESCRIPTORS = "112a587cf34d3924895bc14680ec3fce541f02d6383b14218306ff8d98f7b342"


def check_syntax(sources, rows):
    # The two-relation probes used to normalize a FROM list to CROSS JOIN.
    # Reconstruct only that historical representation for the original pin.
    comma = ' FROM "pg_catalog"."pg_attrdef", "pg_catalog"."pg_statistic_ext_data";'
    cross = ' FROM ("pg_catalog"."pg_attrdef" CROSS JOIN "pg_catalog"."pg_statistic_ext_data");'
    historical = []
    changed = 0
    for sql, row in zip(sources, rows, strict=True):
        ast, text = row["ast"], row["canonical"]
        if sql.endswith(" FROM pg_catalog.pg_attrdef, pg_catalog.pg_statistic_ext_data"):
            ast = deepcopy(ast)
            join = ast["query"]["query"]["body"]["select"]["source"]
            require(join["constructor"] == "join" and join["kind"] == "cross" and
                    join["condition"] == {"constructor": "comma"} and text.endswith(comma),
                    ("lost FROM-list separator", sql, text))
            join["condition"] = {"constructor": "none"}
            text = text.removesuffix(comma) + cross
            changed += 1
        historical.append((ast, text))
    require(changed == 54 and fingerprint(historical) == SYNTAX, ("unexpected syntax change", changed))
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == COMMA_SYNTAX,
            "changed typed syntax or canonical SQL")
    return changed


def prior_counts(mode):
    counts = dict(cast_type=350, pg_scalar_operands=160, function_signature=16)
    counts.update(dict(system_catalog_snapshot=587, retained=201) if mode == "fresh" else dict(retained=788))
    return counts


def check(mode, items, observations, rows, earlier):
    counts, changes = Counter(), Counter()
    for i, ((_, _, catalog, sql), view, row) in enumerate(zip(items, observations, rows, strict=True)):
        result = row["static"]
        code = result.get("diagnostic", {}).get("code")
        if catalog and mode == "explicit":
            # The application schema has no tables. No catalog fields
            # are available to bind, unlike the fresh-cluster replay.
            require(result["status"] == "invalid" and code == "relation_binding", (sql, result))
            counts["absentRelation"] += 1
        else:
            require(result["status"] == "valid" and code is None, (sql, result))
            col, = result["outputColumns"]
            require((col["name"], col["type"]) == ("v", LABELS[view[2]]) and
                    result["outputCollations"] == [view[4]], (sql, result, view))
            counts["catalog" if catalog else "sourceFree"] += 1
        if earlier is not None:
            old = earlier[i]["static"]
            if old["status"] == "unsupported":
                require(result["status"] == "valid", (sql, old, result))
                changes[old["diagnostic"]["code"]] += 1
            else:
                require(old["status"] == result["status"] and all(old.get(k) == result.get(k) for k in
                        ("outputColumns", "outputCollations", "diagnostic")), ("changed result", sql, old, result))
                changes["retained"] += 1
    if earlier is not None:
        require(changes == prior_counts(mode), ("different original calls", mode, changes))
    return counts


def run(args, path):
    binary, prior = args.binary, args.prior_binary
    h = digest(binary)
    require(prior is None or digest(prior) == PRIOR, "unexpected prior parser")
    profiles = {}
    with local_cluster(args.local_bin) as db:
        signatures, vectors, inventory_hash = inventory(db)
        items = list(cases(vectors))
        sources = [sql for *_, sql in items]
        require(inventory_hash == CATALOG and digest(FIXTURE) == SELECTIONS and
                len(items) == len(set(sources)) == 1314 and fingerprint(sources) == SOURCES,
                "changed PostgreSQL signature, source or cast inventory")
        for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
            forms = sources
            profiles[mode] = {}
            for spelling in ("source", "canonical"):
                rows = typed(binary, path, forms, schema)
                require([r["source"] for r in rows] == [q.removesuffix(";") for q in forms],
                        ("source drift", mode, spelling))
                comma_lists = check_syntax(sources, rows)
                if mode == "fresh":
                    observations = [native(db, sql) for sql in forms]
                    require(fingerprint(observations) == DESCRIPTORS and
                            fixture(signatures, items, observations) == FIXTURE.read_text(),
                            ("native selection changed", spelling))
                earlier = None
                if prior is not None:
                    earlier = typed(prior, path, forms, schema)
                    require(fingerprint([(r["ast"], r["canonical"]) for r in earlier]) == SYNTAX and
                            fingerprint([r["static"] for r in earlier]) == BEFORE[mode], ("prior drift", mode))
                counts = check(mode, items, observations, rows, earlier)
                reports = fingerprint([r["static"] for r in rows])
                require(reports == REPORTS[mode], ("changed cast decisions", mode, spelling, reports))
                profiles[mode][spelling] = dict(counts=counts, priorCounts=prior_counts(mode),
                                                priorReportsSha256=BEFORE[mode],
                                                reportsSha256=reports)
                forms = [r["canonical"] for r in rows]
    require(digest(binary) == h and (prior is None or digest(prior) == PRIOR), "changed parser")
    return dict(binarySha256=h, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), signatures=len(signatures), names=len(NAMES),
                argumentVectors=len(vectors), programs=len(items), implicitCasts=34, inventorySha256=CATALOG,
                fixtureSha256=SELECTIONS, sourcesSha256=SOURCES, syntaxSha256=COMMA_SYNTAX,
                priorSyntaxSha256=SYNTAX, commaLists=comma_lists,
                nativeSha256=DESCRIPTORS, profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    options = parser.parse_args()
    with TemporaryDirectory() as temp:
        result = run(options, Path(temp) / "schema.json")
    if options.report_json:
        options.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["programs"], "fixed call projections,", result["argumentVectors"], "argument vectors")
