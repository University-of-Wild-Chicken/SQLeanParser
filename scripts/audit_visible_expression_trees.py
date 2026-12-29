#!/usr/bin/env python3
"""Audit fixed PostgreSQL 16.15 signatures inside multi-argument expressions.

Cover every type-compatible parent slot and every embeddable non-nullary
child, then generate sibling calls and three-level trees. Each statement
has a matching registry in public. The root changes result type when its
identity is separate from all the children. Analyze temporary views for
both paths and both spellings without executing the expressions.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from itertools import cycle, islice
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import generate_postgresql_scalar_catalog as catalog
from check_assurance_cli import EXE
from check_catalog_coercions_cli import type_sql
from check_domain_production_pairs_cli import typed
from check_exact_builtins_cli import LABELS
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import INVENTORY, PATHS, PROFILE, sql_name

BATCH = 128
SAMPLE = "ee40cee10109bbee7d1dfcfaee242181a03a9f24b456d6608fde3caee9955a49"
PRIOR = "32af9b40bf77fca04be8bf93684f1c90aeca6fd0fccd247c23082954820e1b44"


@dataclass(frozen=True)
class Tree:
    fact: catalog.Fact
    children: tuple = ()

    def sql(self):
        args = [f"CAST(NULL AS {type_sql(t)})" for t in self.fact.inputs]
        for i, child in self.children:
            require(self.fact.inputs[i] == child.fact.output, (self, i, child))
            args[i] = child.sql()
        return f'"{self.fact.name}"({", ".join(args)})'

    def postorder(self):
        for _, child in self.children:
            yield from child.postorder()
        yield self.fact


def trees(facts):
    outputs, slots = defaultdict(list), defaultdict(list)
    for f in facts:
        if f.inputs:
            outputs[f.output].append(Tree(f))
        if len(f.inputs) > 1:
            for i, t in enumerate(f.inputs):
                slots[t].append((f, i))

    # Rotate among compatible children for each input type. Cover the
    # converse relation as well, since some slots have many possible children.
    pick = {t: cycle(nodes) for t, nodes in outputs.items()}
    for t, positions in slots.items():
        if t in outputs:
            for parent, i in positions:
                yield "slot", Tree(parent, ((i, next(pick[t])),))
            for child, (parent, i) in zip(outputs[t], cycle(positions)):
                yield "child", Tree(parent, ((i, child),))

    for parent in facts:
        if len(parent.inputs) < 2:
            continue
        branches = [(i, next(pick[t])) for i, t in enumerate(parent.inputs) if t in pick]
        if len(branches) >= 2:
            yield "siblings", Tree(parent, tuple(branches))
        for j, (i, child) in enumerate(branches):
            options = [(k, t) for k, t in enumerate(child.fact.inputs) if t in pick]
            if options:
                k, t = options[parent.oid % len(options)]
                branches[j] = i, Tree(child.fact, ((k, next(pick[t])),))
                yield "deep", Tree(parent, tuple(branches))
                break


def declaration(f, result):
    types = ", ".join(map(type_sql, f.inputs))
    target = type_sql(result)
    return (f'CREATE FUNCTION public."{f.name}"({types}) RETURNS {target} '
            f'LANGUAGE SQL AS $$SELECT CAST(NULL AS {target})$$')


@dataclass
class Case:
    shape: str
    sql: str
    tree: Tree
    results: dict
    definitions: list


def make_case(shape, tree):
    nodes = list(tree.postorder())
    results = {f.oid: f.output for f in nodes[:-1]}
    results.setdefault(tree.fact.oid, "int4" if tree.fact.output == "bool" else "bool")
    ddl = [declaration(f, results[f.oid]) for f in dict.fromkeys(nodes)]
    return Case(shape, "SELECT " + tree.sql(), tree, results, ddl)


def population(facts):
    items = {}
    for shape, tree in trees(facts):
        c = make_case(shape, tree)
        if c.sql in items:
            require(items[c.sql].tree == tree, ("duplicate SQL", c.sql))
        else:
            items[c.sql] = c
    require(fingerprint([(c.sql, c.definitions) for c in items.values()]) == SAMPLE, "sample changed")
    parents = {f.oid for f in facts if len(f.inputs) > 1}
    positions = {(f.oid, i, t) for f in facts if f.oid in parents for i, t in enumerate(f.inputs)}
    outputs = {f.output for f in facts if f.inputs}
    inputs = {t for _, _, t in positions}
    expected = {(oid, i) for oid, i, t in positions if t in outputs}
    actual = {(c.tree.fact.oid, i) for c in items.values() for i, _ in c.tree.children}
    children = {node.fact.oid for c in items.values() for _, node in c.tree.children}
    require(actual == expected and children == {f.oid for f in facts if f.inputs and f.output in inputs},
            "an eligible parent slot or child is missing")
    inventory = dict(identities=len(facts), multiArgumentParents=len(parents),
                     representedParents=len({oid for oid, _ in actual}), parentSlots=len(positions),
                     eligibleSlots=len(expected), childIdentities=len(children),
                     eligiblePairs=sum(t == f.output for _, _, t in positions for f in facts if f.inputs))
    return list(items.values()), inventory


# PostgreSQL stores explicit calls before their arguments. Ignore nodes for
# typmod coercions such as NUMERIC(12,2), which have another funcformat.
CALL = re.compile(r"\{FUNCEXPR :funcid (\d+) :funcresulttype (\d+) "
                  r":funcretset false :funcvariadic false :funcformat 0 ")


def view(db, sql):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW tree_test AS " + sql)
        db.execute("SET LOCAL search_path = pg_catalog")
        row, = db.execute("""
            SELECT a.attname, a.atttypid, a.atttypmod, c.collname, r.ev_action::text
              FROM pg_rewrite r JOIN pg_attribute a ON a.attrelid=r.ev_class
              LEFT JOIN pg_collation c ON c.oid=a.attcollation
             WHERE r.ev_class='pg_temp.tree_test'::regclass AND r.rulename='_RETURN'
               AND a.attnum>0 AND NOT a.attisdropped""").fetchall()
        return row[:4], [(int(oid), int(t)) for oid, t in CALL.findall(row[4])]


def native(db, case, canonical, types):
    results = {}
    with db.transaction(force_rollback=True):
        for ddl in case.definitions:
            db.execute(ddl)
        entries = db.execute("""
            SELECT p.oid, p.proname, p.proargtypes::oid[], p.prorettype, a.oid, a.prorettype
              FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_proc a
                ON p.proname=a.proname AND p.proargtypes=a.proargtypes
             WHERE p.pronamespace='pg_catalog'::regnamespace AND a.pronamespace='public'::regnamespace
               AND p.prokind='f' AND a.prokind='f'""").fetchall()
        identities = {p: (n, args, t, a, u) for p, n, args, t, a, u in entries}
        require(identities.keys() == case.results.keys(), (case.sql, entries))
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path = " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            source = view(db, case.sql)
            require(view(db, canonical) == source, ("canonical binding changed", mode, case.sql))
            (label, output, mod, coll), calls = source
            ordered = iter(calls)

            def visit(node):
                fact = node.fact
                name, args, stock, app, public = identities[fact.oid]
                oid, result = next(ordered)
                expected = (fact.oid, stock) if mode == "implicit" else (app, public)
                require((oid, result) == expected and name == fact.name and
                        args == [types[t] for t in fact.inputs] and stock == types[fact.output]
                        and public == types[case.results[fact.oid]], (case.sql, fact, calls, expected))
                for _, child in node.children:
                    yield from visit(child)
                yield name, fact.inputs, fact.oid if oid == fact.oid else None, result

            selected = list(visit(case.tree))
            require(next(ordered, None) is None and label == case.tree.fact.name and mod == -1
                    and output == selected[-1][-1], (case.sql, source, selected))
            results[mode] = (path, selected, label, output, coll)
    return results


def programs(facts, sample, all_pairs):
    yield from sample
    if not all_pairs:
        return
    # Prepend exactly the same sample in both modes. Complete the binary
    # parent/slot/child relation without repeating any sampled edge.
    seen = {(c.tree.fact.oid, i, child.fact.oid) for c in sample if c.shape in ("slot", "child")
            for i, child in c.tree.children}
    outputs = defaultdict(list)
    for f in facts:
        if f.inputs:
            outputs[f.output].append(Tree(f))
    for f in facts:
        if len(f.inputs) > 1:
            for i, t in enumerate(f.inputs):
                for node in outputs[t]:
                    if (f.oid, i, node.fact.oid) not in seen:
                        yield make_case("pair", Tree(f, ((i, node),)))


def expected(observation, names):
    path, selected, label, output, collation = observation
    bindings = [dict(name=n, schema=path[0], kind="function", searchPath=path, variadicNotation=False,
                     inputs=list(map(sql_name, args)), stockOid=stock, result=sql_name(names[result]))
                for n, args, stock, result in selected]
    return dict(outputColumns=[dict(name=label, type=LABELS[names[output]], nullable=True)],
                outputCollations=[collation], visibleRoutines=bindings,
                profile=PROFILE, assurance="declarative", status="valid", catalogUnchanged=True,
                evidence="declarative-derivation", typePrecision="exact")


def summarize(report, required):
    if report["status"] == "unsupported":
        return "deferred"
    if (report.get("externalConditions") and "diagnostic" not in report and "visibleRoutine" not in report
            and all(report.get(k) == v for k, v in required.items())):
        return "matched"
    return "different"


def check_batch(opts, snapshot, db, types, names, items):
    sources = [c.sql for c in items]
    syntax, native_rows = [], []
    profiles = {}
    for mode, path in PATHS.items():
        contexts = [dict(tables=[], routineRegistry=dict(searchPath=path, definitions=c.definitions))
                    for c in items]
        schema = dict(statementContexts=contexts)
        before = typed(opts.prior_binary, snapshot, sources, schema)
        rows = typed(opts.binary, snapshot, sources, schema)
        rendered = typed(opts.binary, snapshot, [r["canonical"] for r in rows], schema)
        current = [(r["ast"], r["canonical"]) for r in rows]
        if not syntax:
            syntax = current
            native_rows = [native(db, c, r["canonical"], types) for c, r in zip(items, rows, strict=True)]
        require(current == syntax, "path-dependent syntax")
        transitions, reasons, shapes = Counter(), Counter(), Counter()
        examples = []
        for i, (case, old, a, b, obs) in enumerate(zip(items, before, rows, rendered, native_rows, strict=True)):
            require(old["source"] == a["source"] == case.sql and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] == old["ast"] and a["canonical"] == b["canonical"] == old["canonical"]
                    and a["static"] == b["static"], ("syntax or rendering changed", mode, case.sql))
            if i == 0:
                snapshot.write_text(json.dumps(contexts[i]))
                for sql in (case.sql, a["canonical"]):
                    require(direct(opts.binary, snapshot, sql, "contract") == a["static"], (mode, sql))
            goal = expected(obs[mode], names)
            prior, now = (summarize(r["static"], goal) for r in (old, a))
            transitions[prior + "/" + now] += 1
            shapes[case.shape + "/" + now] += 1
            if now != "matched":
                reason = a["static"].get("diagnostic", {}).get("code", "descriptor_or_binding")
                reasons[reason] += 1
                if reasons[reason] <= 5:
                    examples.append(dict(shape=case.shape, source=case.sql, canonical=a["canonical"],
                                         expected=goal, actual=a["static"], schema=contexts[i], reason=reason))
        profiles[mode] = dict(transitions=transitions, shapes=shapes, reasons=reasons, examples=examples,
                              prior=fingerprint([r["static"] for r in before]),
                              reports=fingerprint([r["static"] for r in rows]))
    return dict(profiles=profiles, syntax=fingerprint(syntax), native=fingerprint(native_rows),
                sources=fingerprint([(c.sql, c.definitions) for c in items]),
                shapes=Counter(c.shape for c in items),
                calls=sum(len(x["implicit"][1]) for x in native_rows),
                rootTypeChanges=sum(x["implicit"][3] != x["publicFirst"][3] for x in native_rows))


def worker(task):
    opts, index = task
    facts = catalog.stock_identities()
    sample, _ = population(facts)
    stream = programs(facts, sample, opts.all_pairs)
    parts = {}
    with TemporaryDirectory() as folder, local_cluster(opts.local_bin) as db:
        require(fingerprint(catalog.validate_stock_inventory(db)) == INVENTORY, "stock catalog changed")
        types = dict(db.execute("""SELECT typname, oid FROM pg_catalog.pg_type
                                   WHERE typnamespace='pg_catalog'::regnamespace""").fetchall())
        names = {oid: t for t, oid in types.items()}
        n = 0
        while batch := list(islice(stream, BATCH)):
            if n % opts.jobs == index:
                parts[n] = check_batch(opts, Path(folder) / "schema.json", db, types, names, batch)
                if n % 20 == 0:
                    print(f"Compared batch {n} ending at {n * BATCH + len(batch)}", flush=True)
            n += 1
    return parts


def profile(parts, mode):
    blocks = [p["profiles"][mode] for p in parts]
    transitions = sum((p["transitions"] for p in blocks), Counter())
    outcomes = Counter()
    for key, count in transitions.items():
        outcomes[key.split("/")[1]] += count
    samples = defaultdict(list)
    for b in blocks:
        for ex in b["examples"]:
            group = samples[ex["reason"]]
            if len(group) < 5:
                group.append(ex)
    return dict(transitions=transitions, decisions=outcomes,
                shapes=sum((p["shapes"] for p in blocks), Counter()),
                reasons=sum((p["reasons"] for p in blocks), Counter()), examples=samples,
                priorReportsSha256=fingerprint([p["prior"] for p in blocks]),
                reportsSha256=fingerprint([p["reports"] for p in blocks]))


def audit(opts):
    binary = digest(opts.binary)
    require(opts.jobs > 0 and digest(opts.prior_binary) == PRIOR, "invalid jobs or comparison binary")
    facts = catalog.stock_identities()
    sample, inventory = population(facts)
    size = len(sample)
    if opts.all_pairs:
        size = inventory["eligiblePairs"] + sum(c.shape in ("siblings", "deep") for c in sample)
    require(len({c.sql for c in programs(facts, sample, opts.all_pairs)}) == size, "duplicate or missing SQL")
    with ProcessPoolExecutor(max_workers=opts.jobs) as pool:
        batches = pool.map(worker, [(opts, j) for j in range(opts.jobs)])
        results = {n: item for batch in batches for n, item in batch.items()}
    require(sorted(results) == list(range((size + BATCH - 1) // BATCH)), "missing batches")
    parts = [results[n] for n in sorted(results)]
    shapes = sum((p["shapes"] for p in parts), Counter())
    require(sum(shapes.values()) == size, "incorrect population")
    profiles = {mode: profile(parts, mode) for mode in PATHS}
    for p in profiles.values():
        require(sum(p["decisions"].values()) == size, p["decisions"])
    require(binary == digest(opts.binary) and digest(opts.prior_binary) == PRIOR, "parser changed")
    return dict(binarySha256=binary, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                postgresSha256=digest(opts.local_bin / "postgres"), serverVersion=160015,
                inventorySha256=INVENTORY, inventory=inventory, sampleSha256=SAMPLE,
                allPairs=opts.all_pairs, samplePrograms=len(sample), programs=size, contexts=size * len(PATHS),
                paths=PATHS, profiles=profiles, shapes=shapes, callsPerPath=sum(p["calls"] for p in parts),
                rootTypeChanges=sum(p["rootTypeChanges"] for p in parts), batchSize=BATCH,
                nativeChecks=2 * size * len(PATHS), typedChecks=2 * size * len(PATHS),
                priorTypedChecks=size * len(PATHS), directChecks=2 * len(parts) * len(PATHS),
                sourcesSha256=fingerprint([p["sources"] for p in parts]),
                syntaxSha256=fingerprint([p["syntax"] for p in parts]),
                nativeSha256=fingerprint([p["native"] for p in parts]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--all-pairs", action="store_true", help="Test every compatible single-edge pairing too")
    parser.add_argument("--require-decisions", action="store_true")
    args = parser.parse_args()
    report = audit(args)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    decisions = sum((p["decisions"] for p in report["profiles"].values()), Counter())
    print(report["contexts"], "contexts", dict(decisions))
    require(not decisions["different"], "incorrect PostgreSQL descriptor, call binding or verdict")
    if args.require_decisions:
        require(not decisions["deferred"], "remaining unsupported cases")
