#!/usr/bin/env python3
"""Verify the archived session boundaries with PostgreSQL 16.15 Parse and Describe.

All SQL sent to the private server goes through prepare and describe_prepared.
No test input is bound or executed. RowDescription omits collations, so the
collation expectations are specified separately from the wire observations.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
import check_session_parameters_cli as params

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-28-catalog-parameters"
PRIOR_BINARY = "89eee89a19e8d33612b0c04ac903f2c03fa98dbd099f20e6583b40f03c1c81ba"
CHECKPOINT = BASE.parent / "2026-12-28-session-arrays/session-boundaries.json"
CHECKPOINT_SHA = "28ba04d98ff0143240105b83db7e207bef1148ee106774204ccff82e84e87cfa"
CHECKPOINT_BINARY = "1774aa23ff5143a374d96a178dffdfbad82dae61e6e878868b00e0f2cd5f40f8"
ARCHIVE = {
    "session-boundaries": "49fc6d59198a1d067832e112e778cccd6ba2c9978f39b4fa675c3a3061a2553f",
    "parameter-open": "4c6d47430b7f0e05714aa6b5d66514740be58242d589e3307983178ce14f267b",
    "fixture-parameters": "a0cea11d1c020b8387145ee1415ecbcb4ef81471fb5bff4e6948b411c890ba24",
}
PAIRS = "ca8be7f7a2714bcf9be7dc612bc65375face273495ce9dfaa91339da8d706468"
NATIVE = "034a38071df0224a36f7b8e7b0e8dd4ec273f25d65095b6704acf7950d2470a0"
PRIOR = "a15951155548444b5cbec3ad2c4578644ddb701b621229afa044d3907b12edae"
PRIOR_RICH = "78fe44225e17fb106bff9f9b4a8d3de3d23da3fa2172dc85c9cb62b962bef814"
RICH = "f81b2ec4649c6463d41f94e26ca6cbf8606caf90de943709234b2a5a32a93d61"
FIXED = "1af17c0ce2fd7b42b62c4f0dd2f88a8140234e422dbd4a675e7fa5c8b42b7379"
PROFILES = {"fresh": None, "explicit": {"tables": []}}
RICHER = {"variables": dict(tables=[], rawModeVariables=["v"]),
          "relation": dict(tables=[dict(name="another_table", columns=[dict(name="x", type="integer")])])}
FOCUS = {0, 1, 3, 5, 12, 14, 28, 29, 35, 41, 48, 55, 61, 66,
         69, 70, 72, 75, 78, 81, 84, 87, 90, 93, 96, 99, 144, 147, 159, 174, 180, 186}
# The pinned PAIRS inventory fixes these pg_collation_for queries by index.
# The basic checker now gets past the name-to-text coercion in current_setting.
# The remaining signature diagnostic is also recorded by the stock session rule.
REWORDED = {1, 2, 4, 5, 8, 9, 11, 12, 63, 64, 66, 67, 189}
SIGNATURE = dict(code="function_signature",
                 message="User-defined functions and other built-ins require a separate signature profile")
PRIOR_SIGNATURE = dict(code="function_signature",
                       message="These arguments require inference outside the exact built-in signature profile")

# Add multiple result columns so name[] parameter identity, C collation,
# and the distinction between text from names and ordinary text are visible.
EXTRA = [
    "SELECT current_schemas($1) @> $2 AS hit, $2 AS path",
    "SELECT current_schemas($2) <@ $1 AS hit, $1 AS path, $2 AS flag",
    "SELECT current_schemas($1) = $2 AS hit, $2 AS path",
    "SELECT current_schemas($1) @> CAST($2 AS name[]) AS hit, $2 AS path, current_setting($3) AS setting",
    "SELECT current_setting(current_user,$1) AS tag, current_schemas($1) @> $2 AS hit, $2 AS path",
    "SELECT pg_catalog.current_schemas($1) AS names, current_setting(current_database(),$1) AS setting",
    "SELECT current_schemas($1) @> ARRAY[current_user] AS hit, current_schemas($1) AS path",
    "SELECT current_schemas($2) @> $1 AS hit, current_schemas($1) AS path",
    "SELECT current_schemas($1) @> $2 AS hit, current_setting($2) AS tag",
    "SELECT current_schemas($2) @> $3 AS hit, $3 AS path",
    "SELECT current_schemas($1) @> $2 AS hit, CAST($1 AS name[]) AS path",
    "SELECT current_schemas($1) @> $2 AS hit, $2 AS path, current_setting('version') AS tag",
]

# Only these old binding errors may change in the wider statement audit.
# Pin complete SQL strings with their PostgreSQL SQLSTATEs. The two
# already-valid projections are deliberately absent.
CORRECTIONS = {EXTRA[i]: "00000" for i in (0, 1, 3, 4, 6, 11)}
CORRECTIONS.update({EXTRA[7]: "42883", EXTRA[8]: "42883", EXTRA[9]: "42P18", EXTRA[10]: "42846"})
CORRECTIONS_SHA = "9e4e109467721585ef20372f22805e63c3a91395df2e10bb9d0a8eace32b627f"


def projection_change(sql, profile):
    if profile not in PROFILES or sql not in CORRECTIONS:
        return None
    require(fingerprint(CORRECTIONS) == CORRECTIONS_SHA, "unreviewed projection changes")
    code = CORRECTIONS[sql]
    current = ("valid", "") if code == "00000" else ("invalid", "postgresql." + code)
    return ("invalid", "parameter_binding", *current)


# Compare the declared-parameter checks separately from inferred parameters.
# The last, deliberately incomplete vector is a separate policy control.
DECLARED = [
    (69, "bool", [16]), (69, "text", [25]), (69, "int", [23]), (70, "bool?", [16]),
    (72, "bool", [16]), (87, "bool,name[]", [16, 1003]), (87, "bool,text", [16, 25]),
    (90, "bool,int", [16, 23]), (90, "bool,text", [16, 25]), (99, "int", [23]),
    (144, "name[]", [1003]), (147, "int,name[]", [23, 1003]), (159, "int,bool", [23, 16]),
    (174, "name[],bool", [1003, 16]), (180, "int,bool", [23, 16]), (159, "bool", [16]),
]


def archived(name):
    path = BASE / (name + ".json")
    require(digest(path) == ARCHIVE[name], ("changed prior input", name))
    data = json.loads(path.read_bytes())
    require(data["binarySha256"] == PRIOR_BINARY, ("wrong prior binary", name))
    return data["records"]


def inputs(binary, path):
    rows = archived("session-boundaries")
    require(len(rows) == len({r["source"] for r in rows}) == len({r["canonical"] for r in rows}) == 189,
            "session boundary population changed")
    for mode in PROFILES:
        require(Counter(r[mode]["comparison"] for r in rows) ==
                dict(valid=27, sqlstate=11, needsBinding=84, unsupported=58, otherDiagnostic=9), mode)
    previous, = archived("parameter-open")
    require(previous["open"] == {"fresh.outer": "function_signature", "explicit.outer": "function_signature"},
            previous)
    rows.append(dict(previous, family="open", ast=previous["astSha256"]))
    fixtures = archived("fixture-parameters")
    require([r["case"] for r in fixtures] == ["t5687", "t5689", "t5690"], "changed fixture population")
    for fixture in fixtures:
        n = fixture["native"]
        rows.append(dict(fixture, family="fixture", ast=fixture["astSha256"], statementSha256=fixture["sqlSha256"],
                         native=[n["state"], n["parameterOids"], n["columns"]]))
    for source, item in zip(EXTRA, typed(binary, path, EXTRA, None), strict=True):
        rows.append(dict(family="projection", source=source, canonical=item["canonical"],
                         ast=fingerprint(item["ast"]), statementSha256=sha(source)))
    require(all(sha(r["source"]) == r["statementSha256"] for r in rows), "source digest mismatch")
    return rows


def forms(rows):
    return [r[key] for r in rows for key in ("source", "canonical")]


def native(bins, rows):
    # The unnamed statement is replaced before the next Parse. No Bind
    # or Execute is issued, including for non-collatable scalar inputs.
    with local_cluster(bins.resolve()) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        observed = [params.observe(conn, q) for q in forms(rows)]
        fixed = [(i, types, ids, [params.observe(conn, q, ids) for q in forms([rows[i]])])
                 for i, types, ids in DECLARED]
    for r, a, b in zip(rows, observed[::2], observed[1::2], strict=True):
        require(a == b and ("native" not in r or fingerprint(a) == fingerprint(r["native"])),
                ("native description changed", r["source"], a, b))
    return observed, fixed


def replay(binary, path, rows, schema):
    docs = typed(binary, path, forms(rows), schema)
    for r, a, b in zip(rows, docs[::2], docs[1::2], strict=True):
        require(a["ast"] == b["ast"] and fingerprint(a["ast"]) == r["ast"]
                and a["canonical"] == b["canonical"] == r["canonical"]
                and a["static"] == b["static"], ("syntax or spelling drift", r["source"]))
    return [d["static"] for d in docs]


def supplied(binary, path, rows, fixed):
    # All sixteen declared vectors previously produced this executable rejection.
    # Reconstruct only the nine reviewed changes when verifying the old digest.
    message = "containment requires exact operator-family resolution; use the independent contract tier"
    rejected = dict(assurance="executable", status="rejected", evidence="none", profile="sqlean-expanded-v0",
                    diagnostic=dict(code="expanded.rejected", message=message))
    current, historical = [], []
    records = [dict(index=i, statementSha256=rows[i]["statementSha256"], types=types,
                    suppliedOids=ids, native=pair[0]) for i, types, ids, pair in fixed]
    for mode, schema in PROFILES.items():
        path.write_text(json.dumps(schema))
        for record, (i, types, ids, (a, b)) in zip(records, fixed, strict=True):
            require(a == b, ("fixed vector spelling", i, types))
            replies = {}
            for tier in ("contract", "checked"):
                x, y = [params.direct(binary, path if schema else None, sql, tier, types)
                        for sql in forms([rows[i]])]
                require(x == y, ("fixed vector drift", i, types, tier))
                current.append([mode, i, types, tier, x, y])
                replies[tier] = x
            contract, checked = replies["contract"], replies["checked"]
            # Extended Parse can infer missing slots. --param-types declares
            # the complete positional vector, even for queries using only $2.
            truncated = (i, types) == (159, "bool")
            accepted = a[0] == "00000" and not truncated
            if accepted:
                cols = [dict(name="v", type="bool", nullable=types == "bool?")]
                expected = dict(assurance="executable", status="checked", evidence="checker-acceptance",
                                profile="sqlean-expanded-v0", typePrecision="family", catalogUnchanged=True,
                                outputColumns=cols)
                require(a[1] == ids and a[2] == [("v", 16)] and contract["status"] == "valid"
                        and contract["outputColumns"] == cols and contract["outputCollations"] == [None]
                        and checked == expected, (mode, i, types, a, replies))
            else:
                require(contract["status"] == "invalid" and checked == rejected, (mode, i, types, replies))
                if truncated:
                    require(a == ("00000", [16, 16], [("v", 16)])
                            and contract["diagnostic"]["code"] == "parameter_binding",
                            ("truncated vector", contract, a))
            historical.append([mode, i, types, "contract", contract, contract])
            old = rejected if accepted else checked
            historical.append([mode, i, types, "checked", old, old])
            record[mode] = dict(contract=contract["status"], checked=checked["status"],
                                contractDiagnostic=contract.get("diagnostic", {}).get("code"),
                                checkedDiagnostic=checked.get("diagnostic", {}).get("code"),
                                contractSha256=fingerprint(contract), checkedSha256=fingerprint(checked),
                                priorCheckedSha256=fingerprint(old))
        require(Counter(r[mode]["checked"] for r in records) == dict(checked=9, rejected=7), mode)
    require(fingerprint(historical) == FIXED, "prior declared parameter reports changed")
    corrected = sum(r["fresh"]["checked"] == "checked" for r in records)
    changes = sum(2 for old, now in zip(historical, current, strict=True) if old != now)
    require(corrected == 9 and changes == 36 and 2 * len(current) == 128, "declared population changed")
    return dict(declaredSha256=fingerprint(current), priorDeclaredSha256=FIXED, declaredRecords=records,
                correctedVectors=corrected, correctedDeclaredChecks=changes,
                preservedDeclaredChecks=2 * len(current) - changes)


def collations(row, fields):
    # A name or name[] input propagates C through current_setting and
    # pg_collation_for. All columns of a successful nested boundary
    # share the same leaf. The three-column archived query mixes leaves.
    if row["family"] == "open":
        return ["C", "C", "default"]
    text = row["source"].lower()
    named = any(term in text for term in ("current_user", "current_database()", "::name"))
    if row["family"] == "nested":
        return ["C" if named or "current_schemas(" in text else "default"] * len(fields)
    return [{1003: "C", 25: "C" if named else "default", 16: None}[oid] for _, oid in fields]


def nested(doc, observation):
    code, inputs, fields = observation
    expected = dict(fields=[dict(name=n, typeOid=t) for n, t in fields])
    require(not inputs and doc["profile"] == "sqlean-pg16-session-query-v0.1"
            and doc["sessionQuery"] == expected and doc["externalConditions"]
            and doc["priorDiagnostic"]["code"] == "function_signature", (doc, observation))
    if code == "00000":
        cols = [dict(name=n, type="text", nullable=True) for n, _ in fields]
        require(all(t == 25 for _, t in fields) and doc["status"] == "valid" and doc["catalogUnchanged"]
                and doc["typePrecision"] == "exact" and doc["outputColumns"] == cols
                and doc["evidence"] == "declarative-derivation" and "diagnostic" not in doc, (doc, fields))
    else:
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code
                and doc["evidence"] == "none" and "outputColumns" not in doc, (code, doc))


def compare(row, doc, observation, mode):
    code, _, fields = observation
    family = row["family"]
    lookup = family in ("nested", "open")
    if family in ("nested", "array"):
        earlier = row[mode]["comparison"]
        changed = earlier in ("needsBinding", "unsupported")
    elif family == "fixture":
        changed = row["case"] == "t5689"
    elif family == "projection":
        changed = row["source"] in CORRECTIONS
    else:
        require(family == "open", family)
        changed = True
    if changed:
        if lookup:
            nested(doc, observation)
        else:
            require(doc["priorDiagnostic"]["code"] == "parameter_binding" and "sessionParameters" in doc,
                    (row["source"], doc))
            params.compare(doc, observation)
        require(doc["assurance"] == "declarative" and "16.15" in " ".join(doc["externalConditions"]), doc)
        old = dict(assurance="declarative", profile="sqlean-basic-select-v0.37", evidence="none",
                   status="unsupported" if lookup else "invalid", diagnostic=doc["priorDiagnostic"])
        if "staticContract" in doc:
            old["staticContract"] = doc["staticContract"]
        if family == "projection":
            require(code == CORRECTIONS[row["source"]] and projection_change(row["source"], mode) ==
                    (old["status"], old["diagnostic"]["code"], doc["status"], doc.get("diagnostic", {}).get("code", "")),
                    ("unexpected projection correction", mode, row["source"], old, doc))
    else:
        old = doc
        if "sessionParameters" in doc:
            params.compare(doc, observation)
    if family in ("nested", "array"):
        require(fingerprint(old) == row[mode]["reportSha256"], ("prior report changed", row["source"], mode, old))
    elif family == "fixture":
        require(old == row["after"], ("fixture drift", row["case"], old))
    require(doc["status"] == ("valid" if code == "00000" else "invalid"), (row["source"], doc, observation))
    if code == "00000":
        require([(c["name"], c["type"]) for c in doc["outputColumns"]] ==
                [(n, params.LABELS[t]) for n, t in fields] and doc["outputCollations"] == collations(row, fields),
                ("output description", row["source"], doc, observation))
    elif doc["diagnostic"]["code"] != "postgresql." + code:
        require(not changed and row[mode]["comparison"] == "otherDiagnostic" and code == "42883"
                and doc["diagnostic"]["code"] == row[mode]["diagnostic"], ("wrong diagnostic", row["source"], doc))
    return old, changed


def evidence(row, observation):
    record = {key: row[key] for key in ("source", "canonical", "statementSha256", "ast", "family")}
    record["native"] = observation
    if "case" in row:
        record["case"] = row["case"]
    if observation[0] == "00000":
        record["expectedCollations"] = collations(row, observation[2])
    return record


def judgment(old, doc, changed):
    code = doc.get("diagnostic", {}).get("code")
    comparison = "valid" if doc["status"] == "valid" else (
        "sqlstate" if code.startswith("postgresql.") else "otherDiagnostic")
    return dict(status=doc["status"], diagnostic=code, comparison=comparison, profile=doc["profile"],
                changed=changed, priorSha256=fingerprint(old), reportSha256=fingerprint(doc))


def application_reports(binary, path, rows, observations):
    # The stock session rule cannot assume an empty environment when a
    # variable or application relation is supplied. Keep these calls open.
    unsupported = dict(assurance="declarative", profile="sqlean-basic-select-v0.37",
                       status="unsupported", evidence="none", diagnostic=SIGNATURE)
    rejected = dict(assurance="executable", profile="sqlean-expanded-v0", status="rejected", evidence="none",
                    diagnostic=dict(code="expanded.rejected", message="unsupported scalar function/conditional signature"))
    current, prior = {}, {}
    checks = 0
    for mode, schema in RICHER.items():
        docs = replay(binary, path, rows, schema)
        current[mode] = docs
        prior[mode] = docs.copy()
        for i in sorted(REWORDED):
            state, inputs, fields = observations[2*i]
            require(state == "00000" and not inputs and fields and all(t == 25 for _, t in fields)
                    and docs[2*i] == unsupported, (mode, rows[i]["source"], fields, docs[2*i]))
            for sql in forms([rows[i]]):
                require(params.direct(binary, path, sql, "contract") == unsupported
                        and params.direct(binary, path, sql, "checked") == rejected, (mode, sql))
                checks += 2
            prior[mode][2*i:2*i+2] = [dict(unsupported, diagnostic=PRIOR_SIGNATURE)] * 2
    require(fingerprint(current) == RICH and fingerprint(prior) == PRIOR_RICH, "application context changed")
    return sum(map(len, current.values())), checks


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows = inputs(binary, path)
    require(fingerprint(rows) == PAIRS, "changed session input, AST or rendering")
    observations, fixed = native(args.local_bin, rows)
    require(fingerprint([observations, fixed]) == NATIVE, "native session outcome changed")
    controls = supplied(binary, path, rows, fixed)
    richer_count, checks = application_reports(binary, path, rows, observations)
    historical, decisions, prior_decisions, profiles = {}, {}, {}, {}
    records = [evidence(row, obs) for row, obs in zip(rows, observations[::2], strict=True)]
    prior_records = [r.copy() for r in records]
    for mode, schema in PROFILES.items():
        docs = replay(binary, path, rows, schema)
        decisions[mode] = docs
        prior_decisions[mode] = docs.copy()
        historical[mode] = []
        states = {family: Counter() for family in ("nested", "array", "projection", "fixture", "open")}
        for i, (r, a, obs) in enumerate(zip(rows, docs[::2], observations[::2], strict=True)):
            archived_report = a
            if i in REWORDED:
                require(a["priorDiagnostic"] == SIGNATURE, (mode, r["source"], a))
                archived_report = dict(a, priorDiagnostic=PRIOR_SIGNATURE)
                prior_decisions[mode][2*i:2*i+2] = [archived_report] * 2
            old, changed = compare(r, archived_report, obs, mode)
            # replay verified that both spellings have the same complete report.
            historical[mode].extend([old, old])
            records[i][mode] = judgment(old, a, changed)
            prior_records[i][mode] = judgment(old, archived_report, changed)
            if changed:
                states[r["family"]][obs[0]] += 1
            if i in FOCUS or i in REWORDED or r["family"] in ("projection", "open", "fixture"):
                for sql in forms([r]):
                    params.tiers(binary, path if schema else None, sql, a)
                    checks += 2
        require(states == dict(nested={"00000": 45, "42883": 13},
                               array={"00000": 48, "42883": 15, "42P18": 18, "42846": 3},
                               projection={"00000": 6, "42883": 2, "42P18": 1, "42846": 1},
                               open={"00000": 1}, fixture={"00000": 1}), (mode, states))
        profiles[mode] = dict(changes=states, unchangedBoundaries=47, retainedGenericErrors=9,
                              boundaryStates=Counter(r[mode]["status"] for r in records[:189]))
    summary = {mode: Counter(r[mode]["comparison"] for r in records[:189]) for mode in PROFILES}
    require(all(s == dict(valid=120, sqlstate=60, otherDiagnostic=9) for s in summary.values()), summary)
    require(fingerprint(historical) == PRIOR and digest(binary) == before, "prior reports or executable changed")
    attempts = observations + [result for _, _, _, pair in fixed for result in pair]
    # Preserve the session-arrays checkpoint after restoring only the reviewed
    # diagnostic text. The changed flags remain relative to catalog-parameters.
    require(digest(CHECKPOINT) == CHECKPOINT_SHA, "changed session-arrays archive")
    checkpoint = json.loads(CHECKPOINT.read_bytes())
    require(checkpoint["binarySha256"] == CHECKPOINT_BINARY and checkpoint["declaredSha256"] == FIXED
            and checkpoint["decisionsSha256"] == fingerprint(prior_decisions)
            and checkpoint["richerSha256"] == PRIOR_RICH
            and fingerprint(checkpoint["records"] + checkpoint["additionalRecords"]) == fingerprint(prior_records),
            "unexpected session-arrays report change")
    return dict(binarySha256=before, priorBinarySha256=CHECKPOINT_BINARY, driverSha256=digest(Path(__file__)),
                discoveryBinarySha256=PRIOR_BINARY, checkpointSha256=CHECKPOINT_SHA,
                postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                archiveSha256=ARCHIVE, pairsSha256=PAIRS, nativeSha256=NATIVE, previousSha256=PRIOR,
                projectionCorrectionsSha256=CORRECTIONS_SHA,
                richerSha256=RICH, priorRicherSha256=PRIOR_RICH, decisionsSha256=fingerprint(decisions),
                priorDecisionsSha256=checkpoint["decisionsSha256"], rewordedQueries=len(REWORDED),
                queries=189, nested=69, array=120, openQueries=1, fixtureControls=3, projections=len(EXTRA),
                pairs=len(rows), nativeParseAttempts=len(attempts),
                nativeDescriptions=sum(code == "00000" for code, _, _ in attempts),
                completeVectors=len(fixed)-1, truncatedVectors=1, **controls,
                richerReports=richer_count, assuranceChecks=checks, profiles=profiles,
                summary=summary, records=records[:189], additionalRecords=records[189:])


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(parents=True, exist_ok=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "session query pairs,", report["assuranceChecks"], "direct checks,",
          report["correctedDeclaredChecks"], "corrected declared checks,",
          report["preservedDeclaredChecks"], "unchanged declared checks,",
          report["richerReports"], "application reports,", report["rewordedQueries"], "reworded diagnostics")
