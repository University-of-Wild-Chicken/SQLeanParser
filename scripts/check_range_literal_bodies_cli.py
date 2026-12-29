#!/usr/bin/env python3
"""Compare literal input in SQL and PL/pgSQL definitions, calls and DO blocks."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def literals():
    for target, values in (
        ("numeric", ("0x_1f", "0o80", "0b1_0", "1_0.25e+1_0", "0e-16_384", "1e1__0")),
        ("numrange", ("[0x10,1_6]", "[0b111,0o6]", "[0x_,2)", "[,1e131_072)")),
        ("nummultirange", ("{[-0b100,-0o4],empty}", "{[0x20,1_0]}")),
        ("daterange", ("[2024.060,2024-03-01)", "[20240229,2024/2/28]", "[2023-2-29,)")),
        ("datemultirange", ("{[2024/2/29,20240301)}", "{[2024.061,2024.060]}")),
        ("tsrange", ("[2024-2-29,2024-3-1]", "[2024-1-1 25:00:00+16,)", "[2024-1-1 23:59 :00.9999999,)")),
        ("tsmultirange", ("{[2024-2-29T1200,2024-03-01]}", "{[2024/2/30,)}")),
        ("tstzrange", ("[2024-2-29 00:00:00+00:00:01,2024-2-29 00:00:00Z]", "[2024-2-29 00:00:00+16,)")),
        ("tstzmultirange", ("{[2024.060 12:00 UTC,2024.061 12:00 UTC]}", "{[2024-2-1 00:00:00Z+,)}")),
    ):
        for literal in values:
            yield target, literal


def cases():
    for target, literal in literals():
        value = f"'{literal}'::{target}"
        function = f"CREATE FUNCTION f() RETURNS {target}"
        procedure = "CREATE PROCEDURE f()"
        yield "sql-string", f"{function} LANGUAGE SQL AS $$SELECT {value}$$"
        yield "sql-return", f"{function} LANGUAGE SQL RETURN {value}"
        yield "sql-procedure", f"{procedure} LANGUAGE SQL AS $$SELECT {value}$$"
        yield "sql-atomic-procedure", f"{procedure} LANGUAGE SQL BEGIN ATOMIC SELECT {value}; END"
        yield "plpgsql-function", f"{function} LANGUAGE plpgsql AS $$BEGIN RETURN {value}; END$$"
        yield "plpgsql-procedure", f"{procedure} LANGUAGE plpgsql AS $$BEGIN PERFORM {value}; END$$"
        yield "do", f"DO $$BEGIN PERFORM {value}; END$$"


def native(db, kind, sql):
    import psycopg
    # Only the constant programs above enter this throwaway cluster.
    created = False
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            if kind == "do":
                return "00000", None
            created = True
            db.execute("CALL public.f()" if kind.endswith("procedure") else "SELECT public.f()")
            return "00000", "00000"
    except psycopg.Error as error:
        require(error.sqlstate, str(error))
        return ("00000", error.sqlstate) if created else (error.sqlstate, None)


PRIOR = "c8e02279e8c654f785adde3fea7a03bfe57234f0e4244cc6e9ae1ed69323e206"
BEFORE = {
    "fresh": "7be96efd0c7e39547f07b859e33a77bb47391239236446f7c0fbfa88bdf60c46",
    "explicit": "f3ed689d8b459bdfa4d7b7265fa08ba2b4eb68a80e5bbf467eacd0e4b030f4f6",
}
SOURCES = "61a7c417e8399f9ead079361e1b5ba3d820f1ae3d10f5e5c4a4543459805f123"
NATIVE = "d23e481c499b0c1f44bee6ef6d4eaff395d4a32c58de86bfac3eb842ed6470e1"
RENDERED = "efbd944d2153623cb79a74712de8c5cd37059c098d8e2dbcd1dc5cbc2369bd45"


def decision(report, state, sql):
    require(report["assurance"] == "declarative", (sql, report))
    if state == "00000":
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation", (sql, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none" and
                report["diagnostic"]["code"] == "postgresql." + state, (sql, state, report))


def check(kind, row, obs, mode):
    statement, call = obs
    sql, doc = row["source"], row["static"]
    decision(doc, statement, sql)
    if kind == "do":
        inline = doc["inlineCompilation"]
        require(inline["stage"] == "plpgsql-inline-compilation" and inline["status"] == "valid", sql)
    elif kind.startswith("plpgsql"):
        require(doc["stage"] == "plpgsql-creation", sql)
        if mode == "fresh":
            proc = doc["outputRoutine"]
        else:
            contract = doc["staticContract"]
            require(contract["resolution"] == "conditional-installation" and contract["status"] == "valid"
                    and contract["obligations"] and contract["effect"]["kind"] == "insertRoutine", sql)
            proc = contract["effect"]["registration"]
        require(proc["schema"] == "public" and proc["name"] == "f" and
                proc["kind"] == ("p" if kind.endswith("procedure") else "f"), sql)
        # Creation validates PL/pgSQL syntax. The expression is prepared on first use.
        require(statement == "00000" and call and doc["bodyAssurance"]["stage"] == "plpgsql-body", sql)
        decision(doc["bodyAssurance"], call, sql)
    elif kind.startswith("sql") and statement == "00000":
        require(call == "00000", sql)


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    items = list(cases())
    sources = [sql for _, sql in items]
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items), "body programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED, "rendered programs changed")
        if mode == "fresh":
            with local_cluster(bins) as db:
                require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
                observations = [native(db, *item) for item in items]
                require(fingerprint(observations) == NATIVE, "native routine observations changed")
                require(observations == [native(db, kind, sql) for (kind, _), sql in zip(items, rendered, strict=True)],
                        "native spelling mismatch")
        states = Counter()
        alternate = typed(binary, path, rendered, schema)
        for (kind, sql), a, b, obs in zip(items, rows, alternate, observations, strict=True):
            require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
            check(kind, a, obs, mode)
            check(kind, b, obs, mode)
            states[kind + "/" + (obs[1] if kind.startswith("plpgsql") else obs[0])] += 1
        profiles[mode] = dict(priorReportsSha256=BEFORE[mode], reportsSha256=fingerprint([r["static"] for r in rows]),
                              renderedSha256=fingerprint([r["static"] for r in alternate]), stages=states)
    require(digest(binary) == start, "parser changed during replay")
    return dict(binarySha256=start, driverSha256=digest(Path(__file__)), priorBinarySha256=PRIOR,
                postgresSha256=digest(bins / "postgres"), serverVersion=160015, pairs=len(items),
                sourcesSha256=SOURCES, nativeSha256=NATIVE, profiles=profiles,
                callsPerSpelling=sum(call is not None for _, call in observations))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "routine and DO programs,", report["callsPerSpelling"], "calls per spelling")
