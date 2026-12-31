#!/usr/bin/env python3
"""Check disjoint standalone caller inventories on the same parser and PostgreSQL server."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_installed_queries_cli as queries
import check_registered_caller_population as earlier
from audit_polymorphic_target_callers import reports
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def boundaries(binary, tmp):
    echo = "CREATE FUNCTION public.echoing(x anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT x'"
    base = queries.schema(echo)
    competing = queries.schema(echo)
    competing["routineRegistry"]["definitions"].append(echo.replace("anyelement", "integer"))
    duplicate = queries.schema(echo)
    duplicate["routineRegistry"]["definitions"].append(echo)
    hidden = queries.schema(echo)
    hidden["routineRegistry"]["searchPath"] = ["pg_catalog"]
    stock = queries.schema(echo.replace("echoing", "unnest"))
    sql = "SELECT * FROM echoing(3) AS t(x)"
    ordered = sql + " ORDER BY x"
    controls = [
        (dict(base, rawModeVariables=["x"]), ordered),
        (dict(base, routineNamedCall=ordered), ordered),
        (competing, ordered), (duplicate, ordered), (hidden, ordered),
        (queries.schema(echo.replace("echoing", "other")), ordered),
        (base, ordered.replace("echoing", "missing.echoing")),
        (base, sql + " CROSS JOIN echoing(4) AS u(y)"),
        (base, sql + " UNION SELECT 1"),
    ]
    absent = [(dict(tables=[]), ordered), (stock, ordered.replace("echoing", "unnest"))]
    for schema, text in controls + absent:
        _, left, right = reports(binary, tmp, schema, text)
        expected = ("invalid", "postgresql.42883") if (schema, text) in absent else (
            "unsupported", "table_function_descriptor")
        require((left["status"], left["diagnostic"]["code"]) == expected and right["status"] == "rejected"
                and all("routineLookup" not in r and "concreteInvocation" not in r and r["evidence"] == "none"
                        for r in (left, right)), ("unexpected installed candidate", text, left, right))
    return dict(deferred=len(controls), stockRejections=len(absent))


def unqualified(binary, pg, tmp):
    """Exercise search-path lookup and demand separately from the qualified input inventory."""
    definition = ("CREATE FUNCTION public.arith(x anyelement) RETURNS anyelement "
                  "LANGUAGE plpgsql AS $$ BEGIN RETURN x+1; END $$")
    call = "SELECT x FROM arith(2147483647) AS t(x)"
    examples = [
        (call + " WHERE false", "00000", []),
        (call + " LIMIT 0", "00000", []),
        (call + " ORDER BY x", "22003", None),
        (call + " WHERE absent", "42703", None),
        ("SELECT x, count(*) AS n FROM arith(2) AS t(x) GROUP BY x", "00000", [["3", "1"]]),
    ]
    with queries.local_cluster(pg) as db:
        for sql, expected, rows in examples:
            item, left, right = reports(binary, tmp, queries.schema(definition), sql)
            case = dict(installed=definition, definition=definition, caller=sql)
            result = queries.reference.native(db, case, item["canonical"])
            require((result["sqlstate"], result["rows"]) == (expected, rows)
                    and bool(left.get("routineBodySkipped")) == (rows == []), (sql, result, left))
            queries.verify(left, right, result, sql)
            qualified, = queries.typed(binary, tmp, [sql.replace(" arith(", " public.arith(")])
            queries.normalized(left, sql, qualified["canonical"])
    return len(examples)


def validate(binary, pg, prior, doc, groups, cases):
    expected = json.loads(queries.BASELINE.read_bytes())
    require(fingerprint(expected) == queries.PRIOR and doc["priorSha256"] == queries.PRIOR
            and doc["priorBinarySha256"] == expected["binarySha256"]
            and doc["retainedSha256"] == expected["retainedSha256"], "different predecessor")
    require(doc["binarySha256"] == prior["binarySha256"] == binary and
            doc["postgresSha256"] == prior["postgresSha256"] == pg and
            doc["serverVersion"] == prior["serverVersion"] == 160015, "different executables")
    require(doc["driverSha256"] == digest(Path(queries.__file__)) and
            doc["matrixSha256"] == digest(Path(queries.matrix.__file__)) and
            doc["referenceSha256"] == digest(Path(queries.reference.__file__)), "different query checker")
    rows = [(queries.schema(c["installed"]), c["caller"]) for c in cases]
    inventory = earlier.distinct(dict(groups, installed=rows))
    current = inventory["groups"]["installed"]
    require(doc["contextsSha256"] == current["contextsSha256"] == queries.CONTEXTS and
            doc["inputsSha256"] == fingerprint(cases) == queries.matrix.INPUTS and
            doc["nativeSha256"] == queries.NATIVE and doc["contexts"] == current["contexts"] == len(cases)
            and doc["distinctSources"] == current["distinctSources"] and
            doc["installations"] == len({c["installed"] for c in cases}) and
            doc["languages"] == Counter(c["language"] for c in cases), "changed installed inputs")
    require(not current["earlierGroups"] and inventory["contexts"] == prior["contexts"] + doc["contexts"]
            and inventory["distinctSources"] == prior["distinctSources"] + doc["distinctSources"]
            and inventory["contextsSha256"] == "674a78c86ed3a3f85a86986cd871dc46c6c3689036dd487d005b7f851e2037f4",
            ("changed standalone inventory", inventory))
    require(doc["typedChecks"] == doc["nativeChecks"] == 2 * len(rows) and
            doc["assuranceChecks"] == 4 * len(rows), "incomplete replay")
    # Pin the output summaries independently of machine-specific executable hashes.
    metrics = {k: doc[k] for k in ("syntaxSha256", "reportsSha256", "counts", "cohorts",
                                   "sqlstates", "errorPhase", "nativeStages")}
    require(fingerprint(metrics) == "aef3c4c9ce7df1723922a296d3545ec8c8c4af3e3a7633d85f96698c9b061daa",
            ("different query observations", fingerprint(metrics)))
    counts = Counter(doc["counts"])
    states = Counter(prior["staticStates"])
    states.update(doc["sqlstates"])
    require(sum(counts.values()) == len(rows) and counts["resolvedValid"] + counts["resolvedInvalid"]
            == expected["counts"]["unsupported"] and sum(states.values()) == inventory["contexts"],
            "unaccounted query decisions")
    return dict(inventory, binarySha256=binary, postgresSha256=pg, serverVersion=160015,
                driverSha256=digest(Path(__file__)), valid=states["00000"],
                invalid=inventory["contexts"] - states["00000"], contractStates=states,
                newDecisions=prior["contexts"] + expected["counts"]["unsupported"],
                retained=counts["retainedValid"] + counts["retainedInvalid"],
                reportsSha256={"registered-caller-population": fingerprint(prior),
                               "installed-queries": fingerprint(doc)})


def run(args, tmp):
    def load(name):
        return json.loads((args.reports / (name + ".json")).read_bytes())

    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    prior = load("registered-caller-population")
    groups, inputs = earlier.programs(args.binary, tmp)
    previous = {key: load(name) for key, (_, name) in earlier.DRIVERS.items()}
    require(prior == earlier.validate(binary, pg, previous, earlier.distinct(groups), inputs),
            "stale registered caller report")
    result = validate(binary, pg, prior, load("installed-queries"), groups, queries.matrix.programs(args.binary))
    result["controls"] = boundaries(args.binary, tmp)
    result["unqualifiedExamples"] = unqualified(args.binary, args.local_bin, tmp)
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--reports", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder) / "input.json")
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Distinct standalone callers", result["contexts"], "valid", result["valid"], "invalid", result["invalid"])
