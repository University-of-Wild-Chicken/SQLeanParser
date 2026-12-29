#!/usr/bin/env python3
"""Compare standalone EXCLUDE registrations with actual PostgreSQL 16.15 indexes."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_copy_requirements_cli import arguments, native, upstream as selected
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_standalone_placement_cli import native_pair, registration

IDS = (288, 375, 457, 1708, 1719, 1818, 3391, 3456)
PAIRS = "145614c10286a6fd34f93d46516839232a811dd5e715270476b3aed63125a816"
BEFORE = "73aa149b1d2ed3f3fa91eddb17ab7d4b75af313966615cea1bba56b82bc9384b"
AFTER = "01dabe4758dbbebb8317282a8bd07e614fddfcf7601334d9b45deb11148d4187"
NATIVE = "d6e2f4b4e984e991952cb32ff8d251ad8c1ab9404507d8206431e5ae4e84e19c"


def upstream():
    return selected(IDS)


def changed():
    return {q: ("valid", None) for q in upstream()}


def main():
    args = arguments()
    sources = upstream()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "env.json"
        env = {"tables": []}
        forms, reports = paired(args.binary, path, env, sources)
        pairs = list(zip(IDS, sources, forms, strict=True))
        require(digest(pairs) == PAIRS and digest(reports) == AFTER, "changed exclusion pair or registration")
        if args.baseline:
            before_forms, old = paired(args.baseline, path, env, sources)
            require(before_forms == forms and digest(old) == BEFORE and
                    all(code(row) == "ddl_shape" for row in old), "changed prior EXCLUDE reports")
        direct(args.binary, path, pairs, reports)
        observed = []
        for (i, sql, form), report in zip(pairs, reports, strict=True):
            reg = registration(report, None)
            indexes = [c["name"] for c in reg["properties"]["constraints"] if c["kind"] == "x"]
            require(indexes and not set(indexes).intersection(reg["table"]["namedKeys"]) and
                    all(reg["relations"].count(n) == 1 for n in indexes), (i, reg))
            observed.append(native_pair(db, report, sql, form, None))
        require(digest(observed) == NATIVE, ("native placement", digest(observed)))
        controls = ["CREATE TABLE e(i int, EXCLUDE USING gist (i WITH &&))",
                    "CREATE TABLE e(i int, EXCLUDE USING btree(i WITH <>))",
                    "CREATE TABLE e(i int, CONSTRAINT e EXCLUDE (i WITH =))"]
        _, refused = paired(args.binary, path, env, controls)
        states = [native(db, q) for q in controls]
        require(states == ["42704", "42809", "42P07"], "negative controls changed")
        require(all(row["status"] != "valid" and "tableRegistration" not in row for row in refused), refused)
        if args.report_json:
            args.report_json.write_text(json.dumps(dict(
                serverVersion=db.info.server_version, pairs=pairs, reports=reports, native=observed,
                controls=controls, refused=refused, observedSQLStates=states),
                indent=2, sort_keys=True) + "\n")
    print("EXCLUDE PostgreSQL 16.15: 8 new placements, both spellings, 3 rejection controls")


if __name__ == "__main__":
    main()
