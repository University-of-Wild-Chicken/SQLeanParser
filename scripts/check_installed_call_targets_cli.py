#!/usr/bin/env python3
"""Replay variadic, PL/pgSQL and named SELECT targets with installed definitions."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_polymorphic_target_callers import reports
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import normalized
import check_plpgsql_targets_cli as positional
import check_polymorphic_named_cli as named
from check_polymorphic_obligations_cli import typed
import check_polymorphic_variadic_cli as variadic
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_registered_sql_targets_cli import metadata
from check_sql_polymorphic_families_cli import assurance, observe

INPUTS = "5045ac01299c7644327db3705a72328379191e8dd5d30eb0f27cb34a35bc4231"
CONTEXTS = "d35ce84efe89607b3ac05ada53988c03f7b717f1c7f6c153850f625f4245f112"
NATIVE = "ddc96f268da28ab029f98b3199ef4a24ec0f072ee7180cbb9ac6f388f5541c14"
SYNTAX = "4ae1db53e4b79e5f25c05479e4c28e713ce549007b61a9112df1ce43f60e9581"
PRIOR = "5ea57e7ac1bb2fabac83227c69d86b72a8c0f31700ebabde9c7e7ab98b5f462b"
BEFORE = "04b98576680b04ec5888ef910a622183d729a33101ad9caedaf4f4e3a1bf41b7"
RETAINED = "05fd645103e6e629387146a7b5f8977a7c65281c0071f03fdca5ee37a7aafc94"

# Half-open intervals in the pinned input order. The previous results
# identify changes only. PostgreSQL supplies the actual expectations.
DEFERRED = [(0, 12), (23, 35), (46, 58), (69, 81), (92, 104), (115, 127),
            (138, 150), (173, 174), (176, 188), (211, 212), (553, 684),
            (769, 778), (780, 782), (792, 800), (816, 849), (930, 968),
            (983, 986), (1089, 1113), (1124, 1132), (1140, 1165), (1171, 1313)]


def cases(binary):
    for source, synthetic in variadic.declarations():
        definition = typed(binary, source)
        name = definition["static"]["outputRoutine"]["name"]
        for args in variadic.cases(name):
            yield "var", synthetic, source, definition["canonical"], name, f"SELECT public.{name}({args})"
    for line, forms, proc, actuals in positional.inputs(binary):
        for args in actuals:
            text = f"SELECT public.{proc['name']}({args})"
            if args.startswith("NULL::"):
                text += " AS projected"
            yield "pl", line, *forms, proc["name"], text
    for lang, proc, forms in named.declarations(binary):
        if proc["kind"] == "p":
            continue
        for args in dict.fromkeys(x for x, _ in named.trials(proc)):
            yield "named", lang, *forms, proc["name"], f"{named.target(proc)}({args})"


def schema(installed):
    return dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[installed]))


def programs(binary):
    distinct = {}
    for cohort, label, source, canonical, name, sql in cases(binary):
        prefix, token, suffix = canonical.partition(sql_identifier(name))
        require(prefix in ("CREATE FUNCTION ", "CREATE OR REPLACE FUNCTION ") and suffix.startswith("("),
                ("unrecognized function definition", canonical))
        stored = prefix + "public." + token + suffix
        distinct.setdefault((stored, sql), dict(installed=stored, caller=sql, definition=source,
                                                 cohort=cohort, label=label))
    inputs = list(distinct.values())
    require(len(inputs) == 1313 and fingerprint([list(c.values()) for c in inputs]) == INPUTS,
            "changed installed caller inputs")
    return inputs


def summary(left, right):
    return [left["status"], left.get("diagnostic", {}).get("code"), fingerprint([left, right])]


def spelling(result, source, canonical):
    if "targetList" in result:
        return result
    # The existing anonymous-record rule retains the caller text, including
    # the terminator only in the single-command interface.
    return normalized(result, source, canonical)


def replay(args, tmp, item):
    i, case = item
    file = tmp / f"caller-{i}.json"
    query = case["caller"]
    catalog = schema(case["installed"])
    row, left, right = reports(args.binary, file, catalog, query)
    printed = row["canonical"]
    back = typed(args.binary, printed, file)
    canonical, executable = [assurance(args.binary, printed, level, file) for level in ("contract", "checked")]
    require(row["ast"] == back["ast"] and back["canonical"] == printed and
            spelling(left, query, printed) == spelling(back["static"], printed.removesuffix(";"), printed)
            == spelling(canonical, printed, printed) and
            spelling(right, query, printed) == spelling(executable, printed, printed),
            ("target round trip", i, query, printed))
    prior = None
    if args.prior_binary:
        prior = summary(*(assurance(args.prior_binary, query, tier, file) for tier in ("contract", "checked")))
    file.unlink()
    return [printed, fingerprint(row["ast"])], left, right, prior


def native(db, definition, query):
    result = observe(db, definition, query)
    # Describe distinguishes argument rejection from late failures
    # specializing OUT fields and from execution errors in a typed body.
    planned = positional.plan(db, definition, query)
    return [result["sqlstate"], result.get("fields"), result.get("rows"), planned]


def type_name(label):
    if label.endswith("[]"):
        return type_name(label[:-2]) + "[]"
    return {"float4": "real", "float8": "double precision",
            "time": "time without time zone"}.get(label, metadata(label))


def verify(i, case, left, right, observed):
    code, fields, rows, planned = observed
    detail = (i, case["caller"], observed, left, right)
    value_error = code in ("22000", "22003")
    accepted = code == "00000" or value_error
    expected = ("valid", "checked") if accepted else ("invalid", "rejected")
    require((left["status"], right["status"]) == expected and left["externalConditions"]
            and left["externalConditions"] == right["externalConditions"], detail)
    if "targetList" in left:
        require(left["targetList"] == right["targetList"], detail)
        target, = left["targetList"]["targets"]
    else:
        require(not accepted and "targetList" not in right and left["namedCall"] == right["namedCall"] and
                left["routineLookup"]["name"] == "array_to_set" and code == "42883", detail)
        target = left
    lookup = target["routineLookup"]
    require(lookup["schema"] == "public" and lookup["searchPath"] == ["pg_catalog", "public"]
            and target["concreteInvocation"]["candidateCount"] == 1 and target["namedCall"], detail)
    entry = target.get("plpgsqlTarget")
    if not accepted:
        require(left["diagnostic"] == right["diagnostic"] and left["diagnostic"]["code"] == "postgresql." + code
                and all(x["evidence"] == "none" and "outputColumns" not in x for x in (left, right)), detail)
        if isinstance(planned, str):
            require(planned == code, detail)
        elif code == "42704":
            require(planned[0][1] == "record" and entry == dict(stage="output-resolution", sqlstate=code), detail)
        return
    require(left["evidence"] == "declarative-derivation" and right["evidence"] == "checker-acceptance" and
            left["outputColumns"] == right["outputColumns"] and left["outputCollations"] == right["outputCollations"]
            and left["catalogUnchanged"] and left["typePrecision"] == "exact", detail)
    selected = target["selectedCall"]
    result = [[col["name"], type_name(col["type"])] for col in left["outputColumns"]]
    require(result == planned == [[selected["name"], type_name(selected["type"])]] and
            target["namedCall"]["stage"] == "bound", detail)
    if value_error:
        require(entry == dict(stage="body-execution", sqlstate=code) and fields is None, detail)
    else:
        require(fields == planned, detail)
        if target["strictSkip"]:
            require(rows == ([] if selected["setReturning"] else [[None]]), detail)
            if entry:
                require(entry == dict(stage="strict-bypass"), detail)


def run(args, tmp):
    parser, postgres = digest(args.binary), digest(args.local_bin / "postgres")
    require(not args.prior_binary or digest(args.prior_binary) == PRIOR, "wrong predecessor")
    inputs = programs(args.binary)
    keys = {fingerprint([schema(c["installed"]), c["caller"]]) for c in inputs}
    require(len(keys) == len(inputs) and fingerprint(sorted(keys)) == CONTEXTS, "different target population")
    pending = {i for a, b in DEFERRED for i in range(a, b)}
    require(fingerprint(sorted(pending)) == "3a1d5d86c20b58b192d9d9241ed60dff6a7ece85dd59cfab643bc7794127f1b2",
            "changed comparison population")
    before, retained, after, observations, syntax = [], [], [], [], []
    counts, cohorts, states, runtime = Counter(), defaultdict(Counter), Counter(), Counter()
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        require(db.info.server_version == 160015, db.info.server_version)
        for i, (form, left, right, old) in enumerate(pool.map(lambda x: replay(args, tmp, x), enumerate(inputs))):
            case = inputs[i]
            result = native(db, case["definition"], case["caller"])
            other = native(db, case["installed"], form[0])
            require(result == other, ("different PostgreSQL observations", i, result, other))
            verify(i, case, left, right, result)
            syntax.append(form)
            observations.append(result)
            status, _, pair = summary(left, right)
            after.append(pair)
            if old:
                before.append(old)
            if i not in pending:
                retained.append([i, pair])
            category = ("resolved" if i in pending else "retained") + status.capitalize()
            counts[category] += 1
            cohorts[case["cohort"]][category] += 1
            states["00000" if status == "valid" else result[0]] += 1
            if result[0] != "00000" and status == "valid":
                runtime[result[0]] += 1
    require(fingerprint(syntax) == SYNTAX, ("different caller syntax", fingerprint(syntax)))
    require(fingerprint(observations) == NATIVE, ("different native results", fingerprint(observations)))
    if args.prior_binary:
        require(fingerprint(before) == BEFORE and digest(args.prior_binary) == PRIOR and
                {i for i, x in enumerate(before) if x[0] == "unsupported"} == pending, "different prior reports")
    require(fingerprint(retained) == RETAINED and counts == dict(
        resolvedValid=282, resolvedInvalid=239, retainedValid=404, retainedInvalid=388),
        ("changed target decisions", counts, fingerprint(retained)))
    require(digest(args.binary) == parser and digest(args.local_bin / "postgres") == postgres, "executables changed")
    return dict(binarySha256=parser, postgresSha256=postgres, driverSha256=digest(Path(__file__)),
                serverVersion=160015, priorBinarySha256=PRIOR, priorReportsSha256=BEFORE, retainedSha256=RETAINED,
                contextsSha256=CONTEXTS, nativeSha256=NATIVE, inputsSha256=INPUTS, syntaxSha256=fingerprint(syntax),
                reportsSha256=fingerprint(after), contexts=len(keys), distinctSources=len({x["caller"] for x in inputs}),
                installations=len({x["installed"] for x in inputs}), counts=counts, cohorts=cohorts, staticStates=states,
                sqlstates=Counter(x[0] for x in observations), staticallyValidWithExecutionError=runtime,
                typedChecks=2 * len(inputs), nativeChecks=2 * len(inputs), assuranceChecks=4 * len(inputs))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    cli.add_argument("--jobs", type=int, default=3)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Installed call targets", result["contexts"], result["counts"], result["staticallyValidWithExecutionError"])
