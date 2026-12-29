#!/usr/bin/env python3
"""Check PostgreSQL 16.15 text search registration, initialization, token mappings and rollback."""
from hashlib import sha256
from pathlib import Path

from check_collation_search_definitions_cli import decode, snapshot
from check_definition_prerequisites_cli import paired
from check_initial_objects_cli import check_samples
from check_postgresql_grammar_cli import require
from check_text_search_cli import CONFIGS, DEPS, DICTS, options
from transition_replay import changed_inputs, execute, replay

INDICES = [*range(2079, 2096), *range(2105, 2119), *range(7483, 7521), *range(28575, 28579)]
GENERATED = [44, 266, 4808, 4810]
ERRORS = {"22023": [2079, 2082, 2085, 2106, 7512], "23505": [2080, 2094],
          "42601": [2110, 7516, 7520], "42704": [7489, 7494, 7495, 28575, 28576],
          "F0000": [7500, 7501, 7502]}
PAIRS = "fb3e11dcb2ee970eac22e9fae7d3c91fecedc7cc5df906efb58c4f729e5ef349"
TREES = "8c6c0fe2d34a76c96a5865506b953f9601b228f8c560e7be2074c7104947aa78"
PRIOR = "6fe052f3d7db30acba27772b4fbb8e9b1d39b3a6c8a93b7e18ae11af15b3fccd"
NATIVE = "4fea5ec56c529348c3f5d58845ab15162bc7585c6e45e021e34c2eae6dddf039"
XSYN = "25346fa2b510399e4f30548067ef76b0b61aee884b301a7fa55db4781aa1d84e"
HELPERS = ["ispell", "hunspell", "hunspell_long", "hunspell_num", "synonym", "thesaurus"]


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if row["profile"] == "sqlean-pg16-text-search-ddl-v0.1":
        reason = dict(code="textsearch.catalog", message="Supply text search parsers, dictionaries and token mappings")
    else:
        reason = dict(code="create_text_search.catalog", message="Supply searchDefinitionState")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def registered(db, cmd):
    schema, name = (["public"] + cmd["name"])[-2:]
    rows = decode(db.execute(snapshot(False, {name})).fetchone()[0], False)["rows"]
    found = [r for r in rows if r["schema"] == schema and r["name"] == name and r["kind"] == cmd["kind"]]
    if not found:
        return None
    row, = found
    require(row["oid"] >= 16384, row)
    return dict(row, oid=16384)


def install(db, name, config):
    from psycopg import sql
    if config:
        db.execute(sql.SQL("CREATE TEXT SEARCH CONFIGURATION {} (COPY=pg_catalog.english)").format(sql.Identifier(name)))
        for helper in HELPERS:
            db.execute(sql.SQL("CREATE TEXT SEARCH DICTIONARY {} (TEMPLATE=pg_catalog.simple)").format(
                sql.Identifier(helper)))
        db.execute(sql.SQL("ALTER TEXT SEARCH CONFIGURATION {} ALTER MAPPING FOR hword_part "
                           "WITH ispell, hunspell, hunspell_long").format(sql.Identifier(name)))
    elif name == "synonym":
        db.execute("CREATE TEXT SEARCH DICTIONARY synonym (template=synonym,synonyms=synonym_sample)")
    else:
        extension = {"intdict": "dict_int", "xsyn": "dict_xsyn"}[name]
        db.execute(sql.SQL("CREATE EXTENSION {} VERSION '1.0'").format(sql.Identifier(extension)))


def capture(db, name, config):
    if config:
        row, = [c for c in db.execute(CONFIGS).fetchone()[0] if c["id"] == ["public", name]]
        deps = db.execute(DEPS.replace("'app.cfg'", "%s"), ("public." + name,)).fetchone()[0]
        user_refs = {tuple(d) for _, ids in row["mappings"] for d in ids if d[0] == "public"}
        require(user_refs == set(map(tuple, deps)), (name, user_refs, deps))
        return row
    entry, = [d for d in db.execute(DICTS).fetchone()[0] if d["id"] == ["public", name]]
    raw = entry.pop("raw")
    if raw and raw.startswith("maxlen = ") and "." in raw:
        values = [["maxlen", {"numeric": {"lexeme": raw.split(" = ")[1]}}]]
    else:
        values = options(raw)
    return dict(entry, options=values)


def observe(db, ast, query):
    with db.transaction(force_rollback=True):
        if "searchDefinition" in ast:
            cmd = ast["searchDefinition"]["command"]
            if len(cmd["name"]) == 2 and cmd["name"][0] == "alter1":
                db.execute("CREATE SCHEMA alter1")
            require(registered(db, cmd) is None, cmd)
            state = execute(db, query)
            row = registered(db, cmd)
            require((row is None) == (state != "00000"), (query, state, row))
            return dict(state=state, row=row, schema=(["public"] + cmd["name"])[-2])
        cmd = ast["textSearch"]["cmd"]
        config = "configuration" in cmd
        name = cmd["configuration" if config else "dictionary"]["target"]["name"]
        require(execute(db, query) == "42704", ("absent target", name))
        install(db, name, config)
        before = capture(db, name, config)
        state = execute(db, query)
        after = capture(db, name, config)
        require(state == "00000" or before == after, (query, "failed mutation"))
        return dict(state=state, before=before, after=after)


def inspect(row, native):
    binding = row["searchBinding"]
    require((binding["sqlstate"] or "00000") == native["state"], (binding, native))
    if "row" in native:
        require(binding["row"] == native["row"] and binding["schema"] == native["schema"], (binding, native))
        return
    for phase in ("before", "after"):
        predicted = binding[phase]
        stored = native[phase]
        if "dictionary" in binding:
            require(stored["owned"] and stored["id"] == ["public", binding["dictionary"]], binding)
            stored = stored["options"]
        elif "mappings" in stored:
            config, = predicted["configurations"]
            predicted = dict(config, mappings=sorted(config["mappings"]))
        else:
            predicted, = predicted["dictionaries"]
        require(predicted == stored, (phase, predicted, stored))


def controls(args, db, path):
    check_samples(db)
    share, = db.execute("SELECT setting FROM pg_config WHERE name='SHAREDIR'").fetchone()
    require(sha256((Path(share) / "tsearch_data/xsyn_sample.rules").read_bytes()).hexdigest() == XSYN,
            "changed xsyn rules")
    # The ADD conflict depends on the preexisting token map.
    q = "ALTER TEXT SEARCH CONFIGURATION demo ADD MAPPING FOR word WITH simple"
    with db.transaction(force_rollback=True):
        db.execute('CREATE TEXT SEARCH CONFIGURATION demo (parser=pg_catalog."default")')
        require(execute(db, q) == "00000" and execute(db, q) == "23505", "mapping conflict")
    if args.baseline:
        return
    for field, text in [("textSearchState", q), ("searchDefinitionState",
                        "CREATE TEXT SEARCH DICTIONARY test (template=simple)")]:
        row, = paired(args.binary, path, {"tables": [], field: {}}, [text])[1]
        require("searchBinding" not in row and row["status"] == "invalid", (field, row))
    # A missing target precedes dictionary options and mapping lookup.
    from check_definition_lookup_cli import refusal
    # An unrepresented parser or stop file cannot supply a positive derivation.
    for text in ["CREATE TEXT SEARCH DICTIONARY test (template=simple,stopwords=custom)",
                 "ALTER TEXT SEARCH DICTIONARY intdict (maxlen='unknown')",
                 "ALTER TEXT SEARCH CONFIGURATION demo ADD MAPPING FOR word WITH custom"]:
        row, = paired(args.binary, path, {"tables": []}, [text])[1]
        if text.startswith("ALTER"):
            kind = "dictionary" if "DICTIONARY" in text else "configuration"
            require(execute(db, text) == "42704" and "searchBinding" not in row, text)
            row = refusal(row, kind, "42704")
        else:
            # Only the stock installation rules out a user-supplied stop file.
            require(execute(db, text) == "F0000" and row["status"] == "invalid"
                    and row["diagnostic"]["code"] == "postgresql.F0000" and "searchBinding" not in row,
                    (text, row))
            state = row["utilityState"]
            row, = paired(args.binary, path, {"tables": [], "rawModeVariables": ["v"]}, [text])[1]
            require(state == dict(kind="missing-stop-list", file="custom.stop", sqlstate="F0000",
                                  priorDiagnostic=row["diagnostic"]) and "utilityState" not in row,
                    (text, state, row))
        require(row["status"] == "unsupported" and "searchBinding" not in row, (text, row))


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, (PAIRS, TREES, PRIOR, NATIVE), previous, changed(), observe, inspect, controls)
