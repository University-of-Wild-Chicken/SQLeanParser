#!/usr/bin/env python3
"""Check positional FROM bindings by analyzing views without reading their rows."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import paired, compare_typed, direct
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_module_functions import install, PL_NAME
from check_select_dependencies_cli import corpus, EMPTY, previous as prior_reports
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-range-projection-v0.1"
PAIRS = "0a12732dc64699736a5b76fd27de99569d9e5acc941d2ec606fddeb7a72aa3da"
TREES = "93a67fe61fc3507e60c4c7a9927226f36b7fddd3e996dfd84be3b590d6e17bb9"
LIST_PAIRS = "e463d65ef75b4ad5f37f1b60ef16d6a30768a2cb7bd42684a06f1e9b349ce137"
LIST_TREES = "fd15935082f6e45223604d422e686f7c882bbc1aa1d37883ae253065904080c2"
PRIOR = "4204d26045e32331abe6a3a72dc1382fa8d97d65d6ef803c93cf819e4a65467f"
REVIEWED = ids("""
    16600-16611 16613-16623 16663 16675 16678-16681 16684-16686 16689-16696 16703-16706 16745-16748 16878-16879
    16887-17044 17088-17102 17106-17131 17141 17155 17166 17223-17247 17294-17298 17342-17343 17345
    17460-17462 17464-17465 17467 17469-17470 17472 17474 17476 17478 17539 17564
    17598-17606 17635 17722-17725 17744 17776-17779 17821 17845-17846 17857-17859 17863 17885
    17980-17981 18353 18892-18893 19044 19174 19228-19229 21000 22173-22174 25171 32566
    33048-33052 33099 33102 33111 33115-33116 33118-33120 33139-33141 33143 33145-33147 33171-33172
    33193-33194 33278 33280-33287 33329-33330 33346-33347 33371-33375 33377 33389-33392 33398-33403 33430
    33435 33439-33441 33444-33445 33456 33502-34240 34245-34246 34266-34267 34291 34448-34450 34454
    34638 34721 34734-34736 34738-34739 34768 35176-35177 36065 36243-36245 36624 36839
    36995 37134-37135 37137 37235-37237 37239-37243 37245-37247 37249-37252 37254-37264 37268-37269 37272-37273
""")
REGISTERED = ids("""
    16600-16611 16613-16623 16663 16887-17041 17089-17102 17106-17128 17141 17294-17298 17461-17462 17564
    17845-17846 17857-17859 17863 17980-17981 19044 19228-19229 21000 22173-22174 33374-33375 33377
    33502-34234 34638 34768 37134-37135 37137
""")

EXTENSIONS = ("dblink", "tablefunc", "pg_buffercache", "pageinspect", "pgstattuple", "postgres_fdw", "xml2")


def setup(db, binaries, work, texts):
    from psycopg.sql import SQL, Identifier
    install([str(binaries / "psql"), "-U", "sqlean_test", "-d", "postgres", "-h", db.info.host], binaries, work)
    for extension in EXTENSIONS:
        db.execute(SQL("CREATE EXTENSION {}").format(Identifier(extension)))
    # corpus() checks the digest of the complete ordered SQL population.
    definition, = [s for s in texts if s.lower().startswith(f"create function {PL_NAME}(")]
    db.execute(definition)


def catalog(db):
    """Reconstruct visible shapes from pg_proc and named result row types."""
    result = {}
    for oid, name, args, many, scalar, fields, ext in db.execute("""
        SELECT p.oid, p.proname, ARRAY(SELECT format_type(x,NULL) FROM unnest(p.proargtypes) x),
               p.proretset, format_type(p.prorettype, NULL),
               CASE WHEN t.typrelid<>0 THEN
                   ARRAY(SELECT ARRAY[a.attname::text, format_type(a.atttypid,a.atttypmod)]
                           FROM pg_attribute a WHERE a.attrelid=t.typrelid AND a.attnum>0
                           AND NOT a.attisdropped ORDER BY a.attnum)
                    ELSE ARRAY(SELECT ARRAY[p.proargnames[j],format_type(p.proallargtypes[j],NULL)]
                                 FROM generate_subscripts(p.proargmodes,1) j
                                WHERE p.proargmodes[j] IN ('o','b','t') ORDER BY j) END,
               e.extname
        FROM pg_proc p JOIN pg_type t ON p.prorettype=t.oid
        LEFT JOIN pg_depend d ON d.classid='pg_proc'::regclass AND d.objid=p.oid
                      AND d.refclassid='pg_extension'::regclass AND d.deptype='e'
        LEFT JOIN pg_extension e ON e.oid=d.refobjid
        WHERE p.pronamespace='public'::regnamespace AND p.prokind='f'"""):
        if fields:
            layout = dict(kind="composite", columns=[dict(name=n, type=t.upper()) for n, t in fields])
        elif scalar == "record":
            layout = dict(kind="record")
        else:
            layout = dict(kind="scalar", type=scalar.upper())
        entry = dict(schema="public", name=name, inputs=[t.upper() for t in args],
                     exposeUnqualified=True, result=layout)
        result[oid] = dict(origin=ext or ("stats_ext.sql" if name == PL_NAME else name),
                           returnsSet=many, binding=entry)
    return result


def observe(db, statement, functions):
    import psycopg
    from psycopg import pq
    # Describe the parsed target list first. A view requires unique names,
    # even when a legal SELECT has repeated names such as ?column?.
    result = db.pgconn.prepare(b"", statement.encode())
    if result.status == pq.ExecStatus.FATAL_ERROR:
        return result.error_field(pq.DiagnosticField.SQLSTATE).decode()
    require(result.status == pq.ExecStatus.COMMAND_OK, statement)
    desc = db.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK and desc.nfields, statement)
    names = [desc.fname(i).decode() for i in range(desc.nfields)]
    aliases = ",".join(f"c{i}" for i in range(desc.nfields))
    try:
        with db.transaction(force_rollback=True):
            db.execute(f"CREATE TEMP VIEW range_probe({aliases}) AS " + statement, prepare=False)
            fields = db.execute("""
                SELECT a.atttypid, a.atttypmod, format_type(a.atttypid,a.atttypmod), c.collname
                  FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation
                 WHERE a.attrelid='pg_temp.range_probe'::regclass AND a.attnum>0
                 ORDER BY a.attnum""").fetchall()
            bound = db.execute("""
                SELECT DISTINCT d.refobjid FROM pg_depend d JOIN pg_rewrite r
                    ON d.classid='pg_rewrite'::regclass AND d.objid=r.oid
                WHERE r.ev_class='pg_temp.range_probe'::regclass AND d.refclassid='pg_proc'::regclass ORDER BY d.refobjid""").fetchall()
            signatures = [functions[oid] for oid, in bound if oid in functions]
            columns = []
            for i, (name, (oid, modifier, data_type, collation)) in enumerate(zip(names, fields, strict=True)):
                require((oid, modifier) == (desc.ftype(i), desc.fmod(i)), (statement, i, fields))
                columns.append([name, data_type, collation])
            return dict(functions=signatures, columns=columns)
    except psycopg.Error as exc:
        require(exc.sqlstate is not None, exc)
        return exc.sqlstate


# A nested second function and two NAME-to-TEXT conversions need other rules.
RESOLVED = [i for i in REGISTERED if i not in {21000, 33375, 37135}]
AGGREGATE = {19228, 19229, 34448, 34449, 34450, 34734, 34735, 34736, 34738, 34739, 34768}
NATIVE = "aa4ee34ba8c3b8ea6fe78f764dfc0076dec5162d0507c134006686a33528f70b"
CURRENT = "95aa1c9cb1808dd93207ce1df716bed0271b0067e094a770e1408df9efde3792"
TYPES = {"boolean": "bool", "integer": "int32", "timestamp without time zone": "timestamp"}


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in RESOLVED}


def previous(i, row):
    profile = "sqlean-pg16-aggregate-v0.1" if i in AGGREGATE else "sqlean-basic-select-v0.37"
    return dict(assurance="declarative", diagnostic=dict(code="table_function_descriptor", message=(
        "Require a resolved positional table function and concrete result descriptor")),
        evidence="none", profile=profile, staticContract=row["application"], status="unsupported")


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED and digest(indexed) == CURRENT,
            ("range projection changed", len(indexed), digest(indexed)))
    for i, row in indexed:
        req = row["application"]
        require(req["kind"] == "select-application" and req["path"] == row["staticContract"]["path"], (i, row))


def compare(row, actual):
    contract = row["staticContract"]
    require(row["profile"] == PROFILE and row["status"] == contract["status"] == "valid" and
            row["evidence"] == "declarative-derivation" and "diagnostic" not in row and
            contract["kind"] == "select-range-projection" and contract["requiredCatalog"] == "tableFunctions"
            and contract["conditions"] == row["externalConditions"] and len(contract["conditions"]) == 3, row)
    require(isinstance(actual, dict) and actual["functions"] ==
            [{k: contract[k] for k in ("origin", "returnsSet", "binding")}], (contract, actual))
    columns = [[c["name"], c["type"], coll]
               for c, coll in zip(row["outputColumns"], row["outputCollations"], strict=True)]
    require(columns == [[n, TYPES.get(t, t), c] for n, t, c in actual["columns"]], (columns, actual))


def replay(args, path, texts, db, functions):
    sqls = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, sqls)
    pairs = list(zip(REVIEWED, sqls, forms, strict=True))
    legacy = args.baseline or args.before_actions
    require(len(REVIEWED) == 1199 and len(REGISTERED) == 980 and len(RESOLVED) == 977
            and digest(pairs) == (PAIRS if legacy else LIST_PAIRS),
            "range projection population or spelling changed")
    entries = compare_typed(args.binary, path, sqls)
    require(digest([e["ast"] for e in entries]) == (TREES if legacy else LIST_TREES),
            "range AST changed")
    by_index = dict(zip(REVIEWED, rows, strict=True))
    resolved = [(i, by_index[i]) for i in RESOLVED]
    if not args.baseline:
        verify_changed(resolved)
    historical = by_index.copy()
    if not (args.baseline or args.before_actions):
        import check_range_actions_cli as actions
        # Check the full new reports before restoring each prior obligation.
        # Keep the public rows for the script comparison and native replay.
        require(set(actions.REVIEWED) == set(REVIEWED) - set(RESOLVED), "range cohorts drifted")
        recent = [(i, by_index[i]) for i in actions.RESOLVED]
        actions.verify_changed(recent)
        historical.update((i, actions.previous(i, row)) for i, row in recent)
        from check_table_source_lookup_cli import restore_sources
        historical = dict(restore_sources(historical.items(), 34))
    before = [previous(i, row) if not args.baseline and i in RESOLVED else row
              for i, row in historical.items()]
    require(digest(before) == PRIOR, ("range application obligations changed", digest(before)))
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), sqls) == (forms, rows),
            "empty raw variables changed range projection")
    observed, bindings = {}, {}
    for i, sql, canonical in pairs:
        if i not in REGISTERED:
            continue
        actual = observe(db, sql, functions)
        require(actual == observe(db, canonical, functions), (i, sql, actual))
        observed[i] = actual
        if i in RESOLVED:
            if not args.baseline:
                compare(by_index[i], actual)
            signature, = actual["functions"]
            binding = signature["binding"]
            bindings[(binding["name"], tuple(binding["inputs"]))] = binding
    require(digest(list(observed.items())) == NATIVE, ("live range layouts", digest(list(observed.items()))))
    # Independent check with a real function catalog. A supplied binding takes
    # precedence and must agree on every column, including nullability.
    selected = [(i, sql, form) for i, sql, form in pairs if i in RESOLVED]
    supplied = dict(EMPTY, tableFunctions=list(bindings.values()))
    forms2, bound = paired(args.binary, path, supplied, [s for _, s, _ in selected])
    for (i, sql, form), spelling, full in zip(selected, forms2, bound, strict=True):
        require(form == spelling and full["status"] == "valid" and full["profile"] != PROFILE, (i, full))
        if not args.baseline:
            require(all(full[k] == by_index[i][k] for k in ("outputColumns", "outputCollations")), (i, full))
    return [dict(index=i, sql=sql, canonical=form, static=by_index[i], native=observed.get(i))
            for i, sql, form in pairs], digest(bound)


def controls(args, path, db, functions, cases):
    positive = [
        "SELECT * FROM public.test_regex('a','a','') WITH ORDINALITY AS z(m,k)",
        "SELECT z.estimated AS n FROM check_estimated_rows('select 1') AS z",
        "SELECT * FROM ROWS FROM (public.test_predtest(NULL)) WITH ORDINALITY",
        "SELECT * FROM dblink('a', false) AS d(n integer, s text COLLATE \"C\")",
        "SELECT * FROM dblink_get_result('a', false) AS d(n integer)",
        "SELECT * FROM dblink_get_notify('a')",
        "SELECT * FROM public.dblink_get_result('q') AS d(t text)",
        "SELECT * FROM crosstab('select 1, 2, 3', 1) AS x(id integer, val integer)",
    ]
    denied = [
        ("SELECT * FROM test_regex(5,'a','b')", "42883"),
        ("SELECT * FROM absent.test_regex('a','a','')", "3F000"),
        ("SELECT * FROM test_regex('a','b','') AS z(x text)", "42601"),
        ("SELECT * FROM check_estimated_rows('x') AS z(x,y,w)", "42P10"),
        ("SELECT * FROM dblink('a')", "42601"),
        ("SELECT * FROM dblink('a') AS z(x int,x int)", "42701"),
        ("SELECT * FROM test_regex('x','y')", "42883"),
    ]
    # Count overloads by their native identity. The extra examples exercise
    # signatures absent from the corpus, including crosstab(text, integer).
    def signature(observation):
        target, = observation["functions"]
        entry = target["binding"]
        return entry["name"], tuple(entry["inputs"])

    covered = {signature(r["native"]) for r in cases if r["index"] in RESOLVED}
    require(len(covered) == 32, "upstream range signatures changed")
    sqls = positive + [sql for sql, _ in denied]
    forms, rows = paired(args.binary, path, EMPTY, sqls)
    pairs = list(zip(range(len(sqls)), sqls, forms, strict=True))
    for (i, sql, form), row in zip(pairs, rows, strict=True):
        result = observe(db, sql, functions)
        require(result == observe(db, form, functions), (sql, result))
        if i < len(positive):
            require(isinstance(result, dict), (sql, result))
            covered.add(signature(result))
            if not args.baseline:
                compare(row, result)
        else:
            require(result == denied[i-len(positive)][1] and row.get("profile") != PROFILE, (sql, row, result))
    require(len(covered) == 36, "missing a registered overload")
    if args.baseline:
        prior_reports(args.binary, path, pairs, rows,
                      "a975a7e3c433b9597dcf3fffcece2be702e920879758228615329fb1ab8ae098")
    else:
        n = len(positive)
        direct(args.binary, path, pairs[:n], rows[:n])
        if args.before_actions:
            prior_reports(args.binary, path, pairs[n:], rows[n:],
                          "04817efdba3f394d1cc2dc4063fec4db05684a25680029d3cea15aa799a8caa9")
        else:
            # The prior range controls run with installed modules. The compact
            # stock lookup has no such modules, so compare that outcome in a
            # separate cluster and retain the installed-module checks above.
            from check_initial_standalone_calls_cli import previous as prior_call
            from check_table_source_lookup_cli import previous as original
            restored = []
            with local_cluster(args.local_bin) as stock:
                for i, sql, form in pairs[n:]:
                    row = rows[i]
                    state = "3F000" if i == 9 else "42883"
                    require(observe(stock, sql, {}) == observe(stock, form, {}) == state, (i, sql))
                    if i == 9:
                        # Namespace lookup precedes signature matching. Restore
                        # the old contract in the CLI's serialized key order.
                        require(row["standaloneCalls"]["rule"] == "application", row)
                        prior = prior_call(row, dict(status="prepare_error", sqlstate=state))
                        restored.append(dict(sorted(prior.items())))
                        continue
                    require(row["status"] == "invalid" and row["externalConditions"] and
                            row["diagnostic"]["code"] == "postgresql.42883" and
                            row["tableSourceLookup"]["rule"] == "range-call", (i, row))
                    restored.append(original(row))
            require(digest(restored) ==
                    "36f7741058c3cabcae16af6cfb73a81c582859086cf46fa03d203edb297e470c",
                    "range control obligations changed")
            direct(args.binary, path, pairs[n:], rows[n:])
            # Extra schema inputs leave the namespace open.
            scoped_forms, scoped = paired(args.binary, path, dict(EMPTY, rawModeVariables=["v"]), sqls[9:10])
            require(scoped_forms == forms[9:10] and
                    scoped == [{k: v for k, v in restored[9 - n].items() if k != "staticContract"}], scoped)
            prior_reports(args.binary, path, pairs[9:10], scoped,
                          "62150d4c1b9882b6ef9b1082c97f04cb9750f7ef1a679327152e55fa2402fbfc")
    for schema in [dict(EMPTY, rawModeVariables=["v"]), dict(EMPTY, tableFunctions=[]),
                   dict(tables=[dict(name="unrelated", columns=[])])]:
        for row in paired(args.binary, path, schema, positive)[1]:
            require(row.get("profile") != PROFILE, (schema, row))
    # A present declaration with a different return type supersedes the
    # projection, even when the SQL and argument types are unchanged.
    shadow = dict(name="test_regex", schema="public", exposeUnqualified=True,
                  inputs=["text"] * 3, result=dict(kind="scalar", type="boolean"))
    row, = paired(args.binary, path, dict(EMPTY, tableFunctions=[shadow]), positive[:1])[1]
    require(row["status"] == "valid" and row["outputColumns"][0]["type"] == "bool", row)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-actions", action="store_true",
                          help="after the original range projections, before range actions")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    texts = corpus()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        require(observe(db, "SELECT * FROM test_regex('a','a','')", {}) == "42883", "expected absent module")
        setup(db, args.local_bin.resolve(), Path(tmp), texts)
        functions = catalog(db)
        cases, bound = replay(args, path, texts, db, functions)
        controls(args, path, db, functions, cases)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during replay")
    counts = Counter(r["static"]["status"] for r in cases)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, boundSha256=bound, cases=cases)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("1199 range queries, 980 native pairs, 977 complete bindings, 36 signatures, 15 controls", dict(counts))


if __name__ == "__main__":
    main()
