#!/usr/bin/env python3
"""Check unqualified SELECT calls with a public installation and implicit pg_catalog lookup."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_installed_call_targets_cli as targets
import check_installed_queries_cli as installed
import check_registered_values_cli as values
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance


INPUTS = "c1e6edbc72e96f45bcd16e6ac0fc524945ade12e953fb562e94666e0d58270d7"
CONTEXTS = "d71f91e39c65a4057ecf6e9040a5ac75f07a6d367558d1531f7b9e87ea528176"
NATIVE = "3159e1e77c1c2dd5f2e51cba55f10e1d9b71cd8fdaddcadcb6536f0dce66e5e0"
SYNTAX = "c92e07579fb44ce7fbd5b2b81161c8f4294f1d7d10547127844f3c4e2be46b75"
BEFORE = "62d4a59602a7fc9d1914d811dd287d9437a917d1af1b5dbebba6467b9ff44a7b"
RETAINED = "a8ad740cbffeb3d03ac64d4c257cb2cbe206c78f8cb6375a0121de1f9da84f8a"
RETAINED_PAIRS = "4739e5951c38357799d3b256aef436dc2ffb5407cd322662bffcc15b989e6573"
STOCK_UNNEST = range(1313, 1317)
# Indices in the pinned, ordered inventory only identify old decisions
# and the extra candidate comparisons. Native queries determine results.
PREVIOUS = [(214, 553), (684, 769), (1113, 1115), (1313, 1317), (1319, 1323),
            (1360, 1363), (1459, 1463), (1502, 1505), (1515, 1519), (1544, 1547),
            (1577, 1581), (1649, 1653), (1697, 1701)]
HOMONYMS = {*range(69, 92), 774, 984, *range(1557, 1563)}


def cases(binary):
    result = []
    for cohort, generate in (("targets", targets.programs), ("values", values.programs)):
        for c in generate(binary):
            sql = c["caller"]
            require(sql.startswith("SELECT public."), ("missing written namespace", sql))
            result.append(dict(c, qualified=sql, caller=sql.replace("public.", "", 1), sourceGroup=cohort))
    return result


def inventory(inputs):
    rows = [(installed.schema(c["installed"]), c["caller"]) for c in inputs]
    keys = {fingerprint(pair) for pair in rows}
    require(len(keys) == len(rows) == 1723 and fingerprint(rows) == INPUTS
            and fingerprint(sorted(keys)) == CONTEXTS, "changed unqualified caller inventory")
    return rows


def programs(binary):
    return inventory(cases(binary))


def replay(args, inputs, batch):
    path, indices = batch
    queries = [inputs[i]["caller"] for i in indices]
    items = installed.typed(args.binary, path, queries)
    printed = [item["canonical"] for item in items]
    again = installed.typed(args.binary, path, printed)
    results = []
    for i, query, canonical, item, back in zip(indices, queries, printed, items, again, strict=True):
        require(item["ast"] == back["ast"] and canonical == back["canonical"], ("changed AST", i, query))
        pairs = []
        for sql, row in ((query, item), (canonical, back)):
            left, right = [assurance(args.binary, sql, tier, path) for tier in ("contract", "checked")]
            require(left == row["static"], ("different script contract", i, sql))
            pairs.append([left, right])
        require(pairs[0] == pairs[1], ("different rendered reports", i, query, canonical))
        old = None
        if args.prior_binary:
            old = [assurance(args.prior_binary, query, tier, path) for tier in ("contract", "checked")]
        results.append((i, [canonical, fingerprint(item["ast"])], pairs, old))
    return results


def check_catalog(db):
    db.execute("SET search_path TO public")
    require(db.info.server_version == 160015 and db.execute("SELECT current_schemas(true)").fetchone()[0]
            == ["pg_catalog", "public"], "unexpected PostgreSQL version or search path")
    entries = db.execute("""
        SELECT oid, proname, proargtypes::text, proargnames, provariadic FROM pg_catalog.pg_proc
        WHERE pronamespace = 'pg_catalog'::regnamespace AND proname IN ('concat', 'unnest') ORDER BY oid
    """).fetchall()
    require(entries == [(1293, "unnest", "4537", None, 0), (2331, "unnest", "2277", None, 0),
                        (3058, "concat", "2276", None, 2276),
                        (3322, "unnest", "3614", ["tsvector", "lexeme", "positions", "weights"], 0)],
            ("different stock overloads", entries))


def selected_schema(db, case, name):
    # A view stores the resolved FuncExpr before the planner can inline
    # the SQL function. Resolve the selected OID in the same transaction.
    with db.transaction(force_rollback=True):
        db.execute(case["installed"], prepare=False)
        db.execute("CREATE TEMP VIEW inspect_lookup AS " + case["caller"], prepare=False)
        action, = db.execute("""
            SELECT ev_action::text FROM pg_catalog.pg_rewrite
            WHERE ev_class = 'pg_temp.inspect_lookup'::regclass AND rulename = '_RETURN'
        """).fetchone()
        ids = [int(n) for n in re.findall(r":funcid (\d+)", action)]
        selected = db.execute("""
            SELECT n.nspname FROM pg_catalog.pg_proc p
            JOIN pg_catalog.pg_namespace n ON p.pronamespace = n.oid
            WHERE p.oid = ANY(%s::oid[]) AND p.proname = %s
        """, (ids, name)).fetchall()
        require(len(selected) == 1, ("no unique selected function", case["caller"], selected))
        return selected[0][0]


def compare_lookup(db, i, case, observed, pair):
    name = "unnest" if i == 774 else "concat"
    variants = {}
    for ns in ("pg_catalog", "public"):
        text = case["qualified"].replace("public.", ns + ".", 1)
        variants[ns] = targets.native(db, case["installed"], text)
    if observed[0] == "00000":
        winner = selected_schema(db, case, name)
        require(observed == variants[winner] and variants["public"] != variants["pg_catalog"],
                ("wrong candidate result", i, observed, variants))
    elif observed[0] == "42883":
        require(all(v[0] == "42883" for v in variants.values()), ("unexpected available candidate", i, variants))
        winner = None
    else:
        # Lookup succeeded before the polymorphic type error.
        require(observed == variants["public"] and observed != variants["pg_catalog"],
                ("cannot distinguish failing signature", i, observed, variants))
        winner = "public"
    selection = pair[0]["stockSelection"]
    require(selection == pair[1]["stockSelection"] and selection["name"] == name
            and selection["schema"] == winner and selection["reason"]
            and (selection["reason"] == "no-match") == (winner is None),
            ("wrong lookup", i, selection, observed, variants))
    return dict(index=i, name=name, schema=winner, sqlstate=observed[0], reason=selection["reason"],
                public=variants["public"][0], stock=variants["pg_catalog"][0])


def verify(i, case, canonical, pair, observed):
    code, fields, rows, planned = observed
    left, right = pair
    detail = (i, case["caller"], observed, left, right)
    # The VALUES relation may already have failed before routine selection.
    if case.get("kind") in values.EARLY:
        require((left["diagnostic"]["code"], code) == values.EARLY[case["kind"]]
                and (left["status"], right["status"]) == ("invalid", "rejected")
                and right["diagnostic"]["code"] == "expanded.rejected", detail)
        return
    hazard = code in ("22000", "22003")
    good = code == "00000" or hazard
    require((left["status"], right["status"]) == (("valid", "checked") if good else ("invalid", "rejected"))
            and left["externalConditions"] and left["profile"] == right["profile"], detail)
    if good:
        columns = left["outputColumns"]
        descriptor = [[c["name"], targets.type_name(c["type"])] for c in columns]
        require(left["evidence"] == "declarative-derivation" and right["evidence"] == "checker-acceptance"
                and columns == right["outputColumns"] and left["typePrecision"] == "exact"
                and left["outputCollations"] == right["outputCollations"]
                and left["catalogUnchanged"] and descriptor == planned and (hazard or descriptor == fields), detail)
    else:
        require(left["diagnostic"] == right["diagnostic"] and left["diagnostic"]["code"] == "postgresql." + code
                and all(r["evidence"] == "none" and "outputColumns" not in r for r in pair), detail)
    if i in STOCK_UNNEST:
        require(left["profile"] == "sqlean-pg16-set-returning-select-v0.1" and good, detail)
        return
    if i in HOMONYMS:
        return
    if "targetList" in left:
        require(left["targetList"] == right["targetList"], detail)
        target, = left["targetList"]["targets"]
    else:
        target = left
        require(left["namedCall"] == right["namedCall"] and left["routineLookup"] == right["routineLookup"], detail)
    lookup = target["routineLookup"]
    require(lookup["schema"] == "public" and lookup["searchPath"] == ["pg_catalog", "public"]
            and lookup["qualifiedCall"] == canonical.replace("SELECT ", 'SELECT "public".', 1)
            and target["namedCall"], detail)
    if good:
        require(target["namedCall"]["stage"] == "bound", detail)
        if "selectedCall" in target:
            projection = target["selectedCall"]
            require(planned == [[projection["name"], targets.type_name(projection["type"])]], detail)
            if target.get("strictSkip"):
                require(rows == ([] if projection["setReturning"] else [[None]]), detail)
    if hazard:
        require(fields is None and target["plpgsqlTarget"] == dict(stage="body-execution", sqlstate=code), detail)


def controls(binary, inputs, tmp):
    path = tmp / "competing.json"
    count = 0
    for i in (69, 70, 774, 1557):
        case = inputs[i]
        sql = case["caller"]
        name = "unnest" if i == 774 else "concat"
        extra = f"CREATE FUNCTION public.{name}(x text, y integer) RETURNS text LANGUAGE SQL AS 'SELECT x'"
        for definition, query in ((extra, sql), (case["installed"], sql),
                                  (None, sql.replace("SELECT ", "SELECT missing.", 1))):
            catalog = installed.schema(case["installed"])
            if definition:
                catalog["routineRegistry"]["definitions"].append(definition)
            path.write_text(json.dumps(catalog))
            pair = [assurance(binary, query, tier, path) for tier in ("contract", "checked")]
            require(pair[0]["status"] == "unsupported" and pair[1]["status"] in ("unsupported", "rejected")
                    and all("stockSelection" not in r and r["evidence"] == "none" for r in pair),
                    ("unsupported lookup decided", i, query, pair))
            count += 1
    return count


def run(args, tmp):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(not args.prior_binary or digest(args.prior_binary) == targets.PRIOR, "wrong predecessor")
    inputs = cases(args.binary)
    size = len(inventory(inputs))
    earlier = {i for a, b in PREVIOUS for i in range(a, b)}
    syntax, reports, before, native = [[None] * size for _ in range(4)]
    counts, groups, states, runtime = Counter(unsupported=0), defaultdict(Counter), Counter(), Counter()
    selections = {}
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        check_catalog(db)

        def chunk(batch):
            return replay(args, inputs, batch)

        for batch in pool.map(chunk, installed.batches(inputs, tmp)):
            for i, form, pairs, prior in batch:
                case = inputs[i]
                result = targets.native(db, case["definition"], case["caller"])
                other = targets.native(db, case["installed"], form[0])
                require(result == other, ("changed PostgreSQL observation", i, result, other))
                verify(i, case, form[0], pairs[0], result)
                if i in HOMONYMS:
                    selections[i] = compare_lookup(db, i, case, result, pairs[0])
                if i in STOCK_UNNEST:
                    require(selected_schema(db, case, "unnest") == "pg_catalog", ("wrong unnest overload", i))
                syntax[i], reports[i], before[i], native[i] = form, pairs, prior, result
                status = pairs[0][0]["status"]
                category = ("retained" if i in earlier else "resolved") + status.capitalize()
                counts[category] += 1
                groups[case["sourceGroup"]][category] += 1
                states["00000" if status == "valid" else result[0]] += 1
                if status == "valid" and result[0] != "00000":
                    runtime[result[0]] += 1
        require(not db.execute("SELECT 1 FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall(),
                "unexpected persistent routine")
    require(fingerprint(syntax) == SYNTAX and fingerprint(native) == NATIVE,
            ("different syntax or native results", fingerprint(syntax), fingerprint(native)))
    require(fingerprint([[i, [pair[0] for pair in reports[i]]] for i in sorted(earlier)]) == RETAINED
            and fingerprint([[i, reports[i]] for i in sorted(earlier) if i not in STOCK_UNNEST]) == RETAINED_PAIRS,
            "changed existing contract or previously decided tier")
    if args.prior_binary:
        require(fingerprint(before) == BEFORE and digest(args.prior_binary) == targets.PRIOR
                and {i for i, pair in enumerate(before) if pair[0]["status"] != "unsupported"} == earlier
                and all(before[i][1]["status"] == "rejected" for i in STOCK_UNNEST), "different prior results")
    require(counts == dict(resolvedValid=823, resolvedInvalid=437, retainedValid=220, retainedInvalid=243,
                           unsupported=0) and runtime == {"22000": 3, "22003": 9}, (counts, runtime))
    require(Counter(s["schema"] for s in selections.values()) == {"public": 25, "pg_catalog": 2, None: 4},
            "different stock lookup counts")
    boundaries = controls(args.binary, inputs, tmp)
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return dict(binarySha256=binary, postgresSha256=pg, driverSha256=digest(Path(__file__)), serverVersion=160015,
                priorBinarySha256=targets.PRIOR, priorReportsSha256=BEFORE, retainedSha256=RETAINED,
                retainedPairsSha256=RETAINED_PAIRS, contextsSha256=CONTEXTS, inputsSha256=INPUTS,
                nativeSha256=NATIVE, syntaxSha256=SYNTAX, reportsSha256=fingerprint(reports),
                contexts=size, distinctSources=len({x["caller"] for x in inputs}),
                installations=len({x["installed"] for x in inputs}), counts=counts, cohorts=groups,
                sqlstates=Counter(x[0] for x in native), staticStates=states, staticallyValidWithExecutionError=runtime,
                stockSelections=[selections[i] for i in sorted(selections)], boundaryControls=boundaries,
                newlyCheckedStockUnnest=len(STOCK_UNNEST), typedChecks=2 * size, nativeChecks=2 * size,
                assuranceChecks=4 * size)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Unqualified installed calls", result["contexts"], result["counts"], result["staticallyValidWithExecutionError"])
