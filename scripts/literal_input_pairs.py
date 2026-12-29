"""Shared PostgreSQL oracle and public assurance checks for typed literals."""
from collections import Counter
from pathlib import Path

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct, observe


def inspect(binary, bins, path, queries):
    require(len(set(queries)) == len(queries), "duplicate literal source")
    original = typed(binary, path, queries, None)
    rendered = [row["canonical"] for row in original]
    for sql, a, b in zip(queries, original, typed(binary, path, rendered, None), strict=True):
        require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                and a["static"] == b["static"], ("changed spelling", sql))
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        native = [observe(db, q) for q in queries]
        require(native == [observe(db, q) for q in rendered], "native observations changed on rendering")
    return original, native


def verify(name, oid, sql, report, native):
    state, params, fields = native
    require(not params and report["assurance"] == "declarative", (name, sql))
    if state == "00000":
        require(fields == [("v", oid)] and report["status"] == "valid"
                and report["catalogUnchanged"] and report["evidence"] == "declarative-derivation"
                and report["typePrecision"] == "exact" and report["outputCollations"] == [None]
                and report["outputColumns"] == [dict(name="v", type=name, nullable=False)],
                (sql, report, native))
    else:
        require(not fields and report["status"] == "invalid" and report["evidence"] == "none"
                and "outputColumns" not in report and report["diagnostic"]["code"] == "postgresql." + state,
                (sql, report, native))


def replay(args, path, *, driver, prior, items, expected, earlier, transitions, group):
    """Check all typed statements and one direct CLI witness per operation/type/state."""
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    src, oracle, baseline = expected
    require(fingerprint(items) == src, "literal sources changed")
    rows, native = inspect(binary, bins, path, [q for _, _, q in items])
    require(fingerprint(native) == oracle, "native literal observations changed")
    reports = [row["static"] for row in rows]
    before = [earlier(i, sql, doc) for i, ((_, _, sql), doc) in enumerate(zip(items, reports, strict=True))]
    require(fingerprint(before) == baseline, "prior literal reports changed")
    states, changes, indices = Counter(), Counter(), {}
    for i, ((name, oid, sql), result, doc, old) in enumerate(zip(items, native, reports, before, strict=True)):
        verify(name, oid, sql, doc, result)
        state = result[0]
        states[name + "/" + state] += 1
        require(doc == old or old["status"] == "unsupported", (sql, old, doc))
        changes["unchanged" if doc == old else "unsupported/" + doc["status"]] += 1
        indices.setdefault((name, state, group(name, sql)), i)
    require(changes == transitions, changes)
    checked_rows = []
    outcomes = {"fresh": Counter(), "explicit": Counter()}
    for spelling in ("source", "canonical"):
        forms = [row[spelling] for row in rows]
        other = typed(binary, path, forms, dict(tables=[]))
        require(reports == [r["static"] for r in other], ("explicit report mismatch", spelling))
        for i in indices.values():
            for schema in (None, path):
                doc = reports[i]
                require(direct(binary, schema, forms[i], "contract") == doc, (i, spelling))
                checked = direct(binary, schema, forms[i], "checked")
                outcomes["explicit" if schema else "fresh"][doc["status"] + "/" + checked["status"]] += 1
                if doc["status"] == "valid":
                    require(checked["status"] == "checked" and checked["evidence"] == "checker-acceptance"
                            and checked["outputColumns"] == doc["outputColumns"], (forms[i], checked))
                else:
                    require(checked["status"] == "rejected" and checked["evidence"] == "none"
                            and "outputColumns" not in checked
                            and checked["diagnostic"]["code"] == doc["diagnostic"]["code"], (forms[i], checked, doc))
                checked_rows.append(checked)
    require(start == digest(binary), "parser changed during replay")
    return dict(binarySha256=start, priorBinarySha256=prior, serverVersion=160015,
                postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(driver)),
                helperSha256=digest(Path(__file__)), pairs=len(items), sourcesSha256=src,
                nativeSha256=oracle, priorReportsSha256=baseline, reportsSha256=fingerprint(reports),
                nativeParseAttempts=2 * len(items), states=states, transitionsPerProfile=changes,
                assuranceChecks=2 * len(checked_rows), executableOutcomes=outcomes,
                executableSha256=fingerprint(checked_rows))
