#!/usr/bin/env python3
"""Compare the validator and first compilation of the same stored PL/pgSQL source."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require


PL = "src/test/regress/sql/plpgsql.sql"
DOM = "src/test/regress/sql/domain.sql"
CASES = {
    (PL, 337): ("42601", "INSERT INTO compilation_driver VALUES (1)"),
    (DOM, 666): ("42704", "SELECT array_elem_check(1::numeric)"),
    (DOM, 679): ("42704", "SELECT array_elem_check(1::numeric)"),
    (DOM, 709): ("42704", "SELECT array_elem_check(2)"),
    (PL, 2192): ("42P01", "SELECT * FROM execute_into_test('target') AS t(i int,y int)"),
    (PL, 3025): ("42601", "SELECT forc_bad()"),
    (PL, 3199): ("42704", "SELECT compos()"),
    (PL, 4058): ("42704", "SELECT foreach_test(ARRAY[1,2])"),
}
PIN = "4cc593de6031b834b1db263c8c33e70408d3e8044e8e57aae674a2ccae3c7e2b"


def status(key):
    return "invalid" if key in CASES else "unsupported"


def prior_entry(key, body, tier="contract"):
    """Validate the compiler result before examining the independent conditional rule."""
    if key not in CASES:
        require("compileFailure" not in body and "conditionalEntry" not in body, key)
        return body
    expected = "postgresql." + CASES[key][0]
    require(body["status"] == ("invalid" if tier == "contract" else "rejected")
            and body["diagnostic"]["code"] == expected and body["evidence"] == "none"
            and body["stage"] == "plpgsql-body" and body["externalConditions"]
            and body["compileFailure"] == dict(stage="compilation", deferredRegistration="valid",
                                               validator=expected, firstCompilation=expected)
            and "staticContract" not in body and "entryFlow" not in body, (key, body))
    prior = body["conditionalEntry"]
    require(prior["status"] == "unsupported" and prior["stage"] == "plpgsql-body"
            and "creationAssurance" not in prior and "independentBody" not in prior, (key, prior))
    return dict(prior, independentBody=body["independentBody"])


def verify_row(key, row):
    from plpgsql_body_context import symbolic_body
    explicit = symbolic_body(row["emptyCatalogContract"])
    state = CASES[key][0]
    for form in ("source", "canonical"):
        body = row["initialBodyContract"][form]
        prior = prior_entry(key, body)
        require(row["nativeDefinition"][form+"Sqlstate"] == state
                and body["creationAssurance"]["status"] == "invalid"
                and prior["diagnostic"] == explicit["diagnostic"]
                and "initialBodyReplay" not in row, (key, form))


def native(db, text, key, mode):
    import psycopg
    state, call = CASES[key]
    deferred = mode != "validator"
    with db.transaction(force_rollback=True):
        if deferred:
            db.execute("SET LOCAL check_function_bodies = off")
            db.execute(text)
            if mode == "restored":
                db.execute("SET LOCAL check_function_bodies = on")
            if key == (PL, 337):
                db.execute("CREATE TABLE compilation_driver(i integer)")
                db.execute("CREATE TRIGGER test BEFORE INSERT ON compilation_driver "
                           "FOR EACH ROW EXECUTE FUNCTION tg_hslot_biu()")
        expected = "off" if mode == "deferred" else "on"
        require(db.execute("SHOW check_function_bodies").fetchone() == (expected,), (key, mode))
        try:
            with db.transaction():
                db.execute(call if deferred else text)
        except psycopg.Error as error:
            require(error.sqlstate == state and (not deferred or
                    "compilation of PL/pgSQL function" in (error.diag.context or "")),
                    (key, mode, error))
        else:
            raise AssertionError((key, mode, "compiler accepted a defective definition"))


def check(binary, db, path, baseline):
    from check_domain_production_pairs_cli import digest, typed
    from check_plpgsql_source_bodies import complete_definitions
    from check_sql_polymorphic_families_cli import assurance
    texts = {(f, n): q for (f, _, n, q), *_ in complete_definitions([])[2] if (f, n) in CASES}
    source = [texts[key] for key in CASES]
    items = typed(binary, path, source, None)
    rows = [(key[1], q, item["canonical"]) for key, q, item in zip(CASES, source, items, strict=True)]
    require(digest(rows) == PIN, "unreviewed source or canonical form")
    rendered = typed(binary, path, [r[2] for r in rows], None)
    path.write_text('{"tables":[]}')
    counts = Counter()
    for key, (_, q, canonical), a, b in zip(CASES, rows, items, rendered, strict=True):
        require(a["ast"] == b["ast"] and a["static"] == b["static"], key)
        top = a["static"]
        code = "postgresql." + CASES[key][0]
        require(top["status"] == "invalid" and top["diagnostic"]["code"] == code, (key, top))
        for sql in (q, canonical):
            for mode in ("validator", "deferred", "restored"):
                native(db, sql, key, mode)
            if baseline:
                require(top["bodyAssurance"]["status"] == "unsupported", key)
                continue
            proof = prior_entry(key, top["bodyAssurance"])["staticContract"]
            require(proof["obligations"] and proof["conditions"], (key, proof))
            for tier in ("contract", "checked"):
                direct = assurance(binary, sql, tier)
                require(direct.pop("creationAssurance")["diagnostic"]["code"] == code, (key, direct))
                old = prior_entry(key, direct, tier)
                explicit = assurance(binary, sql, tier, path)
                from check_plpgsql_signature_actions_cli import inspect_action
                registration = explicit["creationAssurance"]
                inspect_action(registration)
                require(registration["plpgsqlSignatureAction"]["stockDiagnostic"] == code, (key, registration))
                from plpgsql_body_context import symbolic_body
                require(explicit["bodyContext"]["site"] == "compilation"
                        and explicit["bodyContext"]["facts"] == top["bodyAssurance"]["compileFailure"]
                        and explicit["diagnostic"]["code"] == code, (key, explicit))
                explicit = symbolic_body(explicit)
                require(explicit["status"] == "unsupported"
                        and explicit["diagnostic"] == old["diagnostic"] and "compileFailure" not in explicit, key)
        counts[CASES[key][0]] += 1
    require(counts == {"42704": 5, "42601": 2, "42P01": 1}, counts)
    print("PL/pgSQL validator and deferred compilation", counts)


def main():
    from check_initial_database_transitions_cli import local_cluster
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", default=EXE, type=Path)
    p.add_argument("--local-bin", required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, db.info.server_version)
        check(args.binary, db, Path(tmp)/"schema.json", args.baseline)


if __name__ == "__main__":
    main()
