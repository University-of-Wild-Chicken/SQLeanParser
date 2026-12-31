#!/usr/bin/env python3
"""Check PostgreSQL 16.15 inline compiler failures separately from DO execution."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_pl_bodies_cli import INLINE_LOCAL_TYPES, command, sha
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from plpgsql_installed_context import installed_caller
from check_prepared_materialization_cli import canon
from check_procedure_call_cli import native


STAGE = "plpgsql-inline-compilation"
# Direct PL/pgSQL body replay renders without the final statement terminator.
# These blocks declare absent extension, composite, domain and array-domain types.
REVIEWED = {
    "686596d912b6796b6acafab3cbd8a338377e8f774dd946cc5f61e976b9105443":
        "175bef61fde541953ed3127e75af52585b879bb2c4562d4188dd059f653a490a",
    "60392a413ebcd9181e3274ee25b7d1491972ac3fb5e1c3e7903fb4e3aa37e0aa":
        "fc50d71be54b76428a78a8a11be16805ecd86ed47b94d91c5dabb3fdcefab980",
    "ac7489b9e9cdd7886568fa43d1469c49e84f88220e5b432278f8cb8ff16f7350":
        "5fead7b0b8d3549acd360ecf01c205c5b0c6a871060f9d45800788104a2b603f",
    "b0043a6c4b94bff03ee92fbac67ccf058820ee7555ac7300e58d184df1f4f1a1":
        "f2fba99a1c14e8cf7822a1a2dc92c207bcc11172413a9822d4e5558ac3daeede",
    "a207b44da9803b8a6761ec89c1e32b6e6bd0ab8942cfc02e304ad13132356923":
        "de24832940c56da981ba3ba894ea6e450956a9eac99b58d7a38a7429608ed8ef",
    "6a8a75289923f7883f756ff0d3d64a0411ed71e72d34f5582417bf9c73f3826b":
        "64c382755dac5aca95960a13319362159cdfe308a32c3fa6734b523a8836a380",
    "ac7e029f61c768877a8de8d062db45794232cdfe0732f625572d476c5758d7f5":
        "a828db5b580f110248e4f77cb69952239febd04b096d74fabe59000dc9b0038f",
}


def direct_body(text, reported):
    """Check the typed-only entry obligation before comparing direct results."""
    if "installedBody" in reported:
        installed_caller(reported)
        return reported.copy()
    body = reported.copy()
    if "independentBody" in body:
        contract = body.pop("staticContract", {})
        require(contract.get("kind") == "local-entry" and contract.get("stage") == "inline-entry"
                and contract.get("obligations") and contract.get("invocation") == "unresolved",
                (text, contract))
    return body


def rejection(binary, text, direct, *, declaration_state=None):
    """Match public command and typed compilation, retaining the prior body."""
    typed = command(binary, text, ["--postgres-typed"])
    inline = typed.pop("inlineCompilation")
    typed["bodyAssurance"] = direct_body(text, typed["bodyAssurance"])
    require(typed == direct and direct["status"] == inline["status"] == "invalid" and
            direct["stage"] == inline["stage"] == STAGE and direct["externalConditions"] and
            direct["diagnostic"] == inline["diagnostic"] and direct["evidence"] == "none", (text, direct, typed, inline))
    body = installed_caller(direct["bodyAssurance"])
    if declaration_state is None:
        require(body["status"] == "unsupported", (text, body))
    else:
        analysis = body["routineAnalysis"]
        require(body["status"] == "invalid" and body["stage"] == analysis["stage"] == STAGE and
                body["diagnostic"]["code"] == "postgresql." + declaration_state and
                analysis["rule"] == "local-declaration" and analysis["facts"]["position"] == 1 and
                analysis["sqlstate"] == analysis["facts"]["sqlstate"] == declaration_state, (text, body))
    return {"stage": STAGE, "status": "invalid", "diagnostic": inline["diagnostic"],
            "bodySha256": sha(inline["source"])}


def check_replay(rows):
    """Tie each decision to that spelling's isolated compiler-only observation."""
    seen = set()
    for row in rows:
        key = row["sqlSha256"]
        if key not in REVIEWED:
            require("initialInlineRejection" not in row, ("unreviewed compilation", key))
            continue
        native_entry = row["nativeDefinition"]
        forms = row["initialInlineRejection"]
        require(key not in seen and native_entry["stage"] == "compileInline" and
                native_entry["canonicalSha256"] == REVIEWED[key] and set(forms) == {"source", "canonical"},
                ("changed inline replay", key))
        seen.add(key)
        for form, report in forms.items():
            body = installed_caller(row["initialBodyContract"][form], compact=True)
            previous = row["inlineCompilation"][form]
            require(report == {**previous, "stage": STAGE, "bodySha256": native_entry[form + "BodySha256"]} and
                    report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql.42704" and
                    native_entry[form + "Sqlstate"] == "42704" and body["status"] == "unsupported" and
                    body["diagnostic"]["code"] == "plpgsql_local_type", (key, form, report, body))
    require(seen == REVIEWED.keys(), "missing initial inline compiler decisions")
    return len(seen)


def controls(binary, pg, empty):
    # An absent declaration must fail before either the body or its handler runs.
    for block, state in [
            ("DECLARE v absent_t; BEGIN RAISE EXCEPTION 'not reached'; END", "42704"),
            ("DECLARE v absent_t := 1; BEGIN PERFORM missing(1); END", "42704"),
            ("DECLARE v absent_t; BEGIN RETURN 1; END", "42704"),
            ("DECLARE v absent_table%ROWTYPE; BEGIN NULL; END", "42P01")]:
        src = "DO LANGUAGE plpgsql $$ " + block + " $$"
        for text in (src, canon(binary, src)):
            direct = command(binary, text, ["--assurance", "contract"])
            receipt = rejection(binary, text, direct, declaration_state=state)
            require(receipt["diagnostic"]["code"] == "postgresql." + state, receipt)
            checked = command(binary, text, ["--assurance", "checked"])
            body = direct["bodyAssurance"]
            require(checked["status"] == "rejected" and checked["diagnostic"] == receipt["diagnostic"] and
                    checked["stage"] == STAGE and
                    checked["bodyAssurance"] == dict(body, status="rejected", assurance="executable"), checked)
            native(pg, "BEGIN READ ONLY; " + text + "; ROLLBACK;", state)
            # Empty-schema analysis resolves the missing declaration. A depth
            # override still exposes the earlier unresolved body diagnostic.
            opened = command(binary, text, ["--assurance", "contract", "--schema", empty])
            static = command(binary, text, ["--postgres-typed", "--schema", empty])
            inline = static.pop("inlineCompilation")
            require(opened == static == body and inline["status"] == "invalid" and
                    inline["diagnostic"] == receipt["diagnostic"], (text, opened, static, inline))
            prior = command(binary, text, ["--assurance", "contract", "--max-depth", "1024"])
            static = command(binary, text, ["--postgres-typed", "--max-depth", "1024"])
            require(static.pop("inlineCompilation")["status"] == "unsupported" and static == prior and
                    prior["status"] == "unsupported" and prior["diagnostic"] == body["priorDiagnostic"],
                    (text, prior, static))
    # A valid block and a successful compilation followed by a first-use error.
    for body, state in [("NULL", None), ("PERFORM missing(1)", "42883")]:
        src = "DO $$ DECLARE v int; BEGIN " + body + "; END $$"
        for text in (src, canon(binary, src)):
            static = command(binary, text, ["--postgres-typed"])
            require(static["inlineCompilation"]["status"] == "valid" and "bodyAssurance" not in static,
                    (text, static))
            if state:
                require(static["diagnostic"]["code"] == "postgresql." + state, static)
            else:
                require(static["status"] == "valid", static)
            native(pg, "BEGIN READ ONLY; " + text + "; ROLLBACK;", state)


def main():
    from check_inline_types_cli import previous
    from check_plpgsql_source_bodies import complete_definitions
    from check_plpgsql_catalog_bodies_cli import INDEPENDENT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    _, _, selected = complete_definitions([])
    inputs = {sha(item[-1]): item for item, *_ in selected if sha(item[-1]) in REVIEWED}
    require(inputs.keys() == REVIEWED.keys(), "missing source DO block")
    with connection(args) as pg, TemporaryDirectory() as folder:
        require(native(pg, "SHOW server_version_num") == "160015", "requires PostgreSQL 16.15")
        empty = Path(folder) / "open.json"
        empty.write_text('{"tables":[]}')
        for key, (path, _, line, source) in inputs.items():
            proof = INDEPENDENT[path, line]
            require(proof["stage"] == "inline-entry", (key, proof))
            canonical = canon(args.binary, source)
            require(sha(canonical) == REVIEWED[key], ("changed DO rendering", key))
            for text in (source, canonical):
                result = command(args.binary, text, ["--assurance", "contract"])
                receipt = rejection(args.binary, text, result)
                require(receipt["diagnostic"]["code"] == "postgresql.42704", receipt)
                explicit = command(args.binary, text, ["--assurance", "contract", "--schema", empty])
                code = INLINE_LOCAL_TYPES[key]
                require(explicit["status"] == ("invalid" if code else "valid") and
                        (not code or explicit["diagnostic"]["code"] == "postgresql." + code) and
                        explicit["externalConditions"], explicit)
                typed = command(args.binary, text, ["--postgres-typed", "--schema", empty])
                compilation = typed.pop("inlineCompilation")
                require(typed == explicit and compilation["status"] == "valid", (typed, compilation))
                explicit = previous(dict(typed, inlineCompilation=compilation))
                del explicit["inlineCompilation"]
                contract = explicit.pop("staticContract")
                require(contract["kind"] == "local-type" and contract["stage"] == "inline-entry" and
                        contract["invocation"] == "unresolved" and contract["obligations"] and
                        contract["conditions"] and contract["type"] in text and
                        "independentBody" not in explicit and
                        "installedBody" in result["bodyAssurance"] and
                        installed_caller(result["bodyAssurance"], direct=True) == {**explicit, "independentBody": proof},
                        (key, result, explicit, contract))
                native(pg, "BEGIN READ ONLY; " + text + "; ROLLBACK;", "42704")
        controls(args.binary, pg, empty)
    print("Matched 7 initial inline rejections and 6 controls on both spellings with PostgreSQL 16.15.")


if __name__ == "__main__":
    main()
