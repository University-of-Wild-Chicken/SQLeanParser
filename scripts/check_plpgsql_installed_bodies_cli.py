#!/usr/bin/env python3
"""Compare the initial compilation, unresolved caller and installed PL/pgSQL body."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance, typed
from check_plpgsql_source_bodies import checked_statement, complete_definitions
from check_postgresql_grammar_cli import require
from plpgsql_installed_context import INLINE, SITES, installed_caller, outcome, same

PAIR_DIGEST = "3633a476ba0d988c530b4a16bdb4be0caa3ff8a780db72f20cab4c345828f2ba"


def digest(text):
    return sha256(text.encode()).hexdigest()


def rename(kind, sql):
    if kind == "append":
        return (sql.replace("S 1", "Team Space").replace("F_BRTRIG", "add_note")
                .replace("c3", "notes").replace("_trig_update", "_v2"),
                dict(schema="Team Space", function="add_note", field="notes", suffix="_v2"))
    if kind == "fallthrough":
        return (sql.replace("addr_nsp.trig", "alt_name.f"), dict(schema="alt_name", function="f"))
    if kind == "seg":
        return (sql.replace("regress_seg_schema", "new_seg").replace("exfun", "run_ext"),
                dict(schema="new_seg", function="run_ext"))
    if kind == "target":
        return (sql.replace("fx(x WSlot", "target_count(v metric").replace("x =", "v ="),
                dict(type_name="metric", function="target_count"))
    name = {"record": "test_01", "array": "plpgsql_arr_domain", "domain": "plpgsql_domain"}[kind]
    return sql.replace(name, "alt_type"), dict(type_name="alt_type")


def programs(binary):
    _, _, definitions = complete_definitions([])
    source = {}
    for (path, _, line, sql), *_ in definitions:
        key = path, line
        if key in SITES:
            require(key not in source, key)
            source[key] = sql
    require(source.keys() == SITES.keys(), source.keys())
    pairs = []
    for key, (kind, state) in SITES.items():
        forms = [(source[key], {})]
        if kind != "hstore":
            forms.append(rename(kind, source[key]))
            require(forms[1][0] != forms[0][0], key)
        for text, setup in forms:
            item = typed(binary, text)
            canonical = item["canonical"]
            second = typed(binary, canonical)
            require(same(item["ast"], second["ast"]) and canonical == second["canonical"], key)
            pairs.append((*key, kind, state, setup, text, canonical))
    # No unreviewed SQL reaches the temporary server.
    fingerprint = digest(json.dumps(pairs, sort_keys=True))
    require(fingerprint == PAIR_DIGEST, ("changed body input or rendering", fingerprint))
    return pairs


def compare_observation(body, observation, explicit):
    """Check the concrete binding chosen by each proof against the independent installation."""
    kind, state = outcome(body)
    entry = body["installedBody"]
    require((kind, state) == (observation["kind"], observation["state"]), (kind, state, observation))
    if kind in INLINE:
        local = entry["resolvedLocal"]
        require(explicit["inlineCompilation"]["status"] == "valid"
                and same(explicit["inlineType"]["resolvedLocal"], local)
                and same(explicit["inlineType"]["environment"], entry["environment"])
                and local["type"] == observation["type"] and local["value"] == observation.get("value")
                and same(local["failedWrite"], observation.get("failedWrite")), (entry, observation))
        return
    proof = body["invocationAssurance"]["staticContract"]
    if kind == "target":
        require(entry["target"] == observation["target"] and proof["missingType"] == observation["type"]
                and proof["routine"] == observation["function"] and observation["validatorState"] == state
                and observation["firstCallState"] == state and observation["scalarState"] is None
                and observation["uncheckedCreateState"] is None, (entry, observation))
    else:
        require(observation["compiled"] and entry["schema"] == observation["schema"]
                and entry["routine"] == observation["function"], (entry, observation))
    if kind == "fallthrough":
        require(same(entry["firing"], explicit["triggerFallthrough"])
                and observation["skippedState"] is None and observation["insertedRows"] == 0, entry)
        return
    facts = explicit["bodyContext"]["facts"]
    require(same(facts["environment"], entry["environment"]), (entry, facts))
    if kind == "seg":
        require(entry["version"] == facts["version"] == observation["requestedVersion"]
                and entry["extension"] == observation["extension"], observation)
    if kind == "append":
        require(entry["suffix"] == observation["suffix"] and entry["field"] == observation["field"]
                and observation["calls"][0] == dict(input=None, result=None)
                and all(c["result"] == c["input"] + entry["suffix"] for c in observation["calls"][1:]),
                (entry, observation))


def inspect(binary, empty, text, observation, baseline):
    item = typed(binary, text)
    supplied = checked_statement(binary, empty, text)
    require(same(item["ast"], supplied["ast"]) and item["canonical"] == supplied["canonical"], text)
    static, compact = dict(item["static"]), supplied["static"]
    body = static.pop("bodyAssurance")
    inline = observation["kind"] in INLINE
    explicit = compact if inline else compact["bodyAssurance"]
    require(static["status"] == "invalid" and static["diagnostic"]["code"] == "postgresql." + observation["stock"]
            and "installedBody" not in static and "installedBody" not in explicit, (text, static))
    if inline:
        compilation = static.pop("inlineCompilation")
        require(compilation["diagnostic"] == static["diagnostic"] and compilation["status"] == "invalid"
                and static["initialInlineType"]["entry"] == "unreachable", static)
    if baseline:
        require(body["status"] == "unsupported" and "installedBody" not in body, body)
    else:
        installed_caller(body)
        compare_observation(body, observation, explicit)
    for tier, rejected in (("contract", "invalid"), ("checked", "rejected")):
        direct = assurance(binary, text, tier)
        if inline:
            previous = direct.pop("bodyAssurance")
            creation = direct
        else:
            creation = direct.pop("creationAssurance")
            previous = direct
        require(creation["status"] == rejected and creation["diagnostic"] == static["diagnostic"], creation)
        if tier == "contract":
            require(same(creation, static), (creation, static))
        if baseline:
            require(previous["status"] == "unsupported" and previous["independentBody"] == body["independentBody"]
                    and previous["diagnostic"] == body["diagnostic"], previous)
        else:
            installed_caller(previous)
            require(same(previous["installedBody"], body["installedBody"])
                    and same(previous.get("directContract"), body.get("directContract"))
                    and (tier != "contract" or same(previous, body)), (previous, body))
    return body


def main():
    from plpgsql_installed_replay import replay
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    pairs = programs(args.binary)
    rows = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for path, line, kind, state, setup, source, canonical in pairs:
            observations, judgments = [], []
            for text in (source, canonical):
                obs = replay(db, kind, text, **setup)
                require(obs["state"] == state, (kind, line, obs))
                observations.append(obs)
                judgments.append(inspect(args.binary, empty, text, obs, args.baseline))
            require(same(*observations) and same(*judgments), (path, line, observations, judgments))
            rows.append(dict(source=path, line=line, renamed=bool(setup), sqlSha256=digest(source),
                             canonicalSha256=digest(canonical.removesuffix(";")),
                             observation=observations[0], bodyAssurance=judgments[0]))
    counts = Counter(r["observation"]["state"] or "00000" for r in rows if not r["renamed"])
    require(counts == {"00000": 4, "23514": 2, "42804": 2, "2F005": 1, "42710": 1, "42601": 1}, counts)
    if args.report_json:
        report = dict(binarySha256=sha256(args.binary.read_bytes()).hexdigest(), postgresql=160015,
                      baseline=args.baseline, pairsSha256=PAIR_DIGEST, outcomes=counts, rows=rows)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Matched {len(SITES)} upstream and {len(rows) - len(SITES)} renamed body installations "
          f"on {2*len(rows)} spellings with PostgreSQL 16.15. Baseline = {args.baseline}.")


if __name__ == "__main__":
    main()
