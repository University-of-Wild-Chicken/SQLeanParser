#!/usr/bin/env python3
"""Check conditional definition judgments and guarded operator lookup on PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_additional_statement_inputs import candidates
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

# Source digest, native SQLSTATE, newly specialized rule, contexts.
# The last five cover prefix lookup, absent operands and qualification order.
PINS = [
    ("7aa291d376592de166163f2fd72a0fe29419d463a7d56b5601fc6e8a589cd636", "0A000", "domain-lookup", "F"),
    ("187f507124d738fbab2143fcad48ef96c844560c90281d04d4b23671faf48598", "42809", "domain-lookup", "F"),
    ("21d38a2e6f0897ab086975e94488e9c48f85c7bf14ec753ee468fba0e7229d9b", "42704", "domain-lookup", "F"),
    ("74b12224c79267e85e0f0c0400fd4a959f373490ef8dfacd364125b87c8adea0", "42601", "base-qualification", "F"),
    ("94c182b895d6c8c8d19cd6b80dfbae1691e79cdb2ef4852675571550fb03d907", "3F000", "type-lookup", "C"),
    ("7e3c8d5f6de216751c31dfb589102ceeb7a5ffd54e0f16a9b1191340fe07c3bc", "3F000", "type-lookup", "C"),
    ("9b624acbeb4ef95f5e0905d5146c4cc0a25bdec1f9e692975cdc5d0cf5e22311", "3F000", "type-lookup", "C"),
    ("068368e2b060d799c1017bcd99494bd63dc07d80ba2912e79fc84042870bbff2", "3F000", "type-lookup", "C"),
    ("9a0e8b0efab290ec39fe31f563383fb6ba5314896731bf6d9a50f1fe767c121b", "3F000", "type-lookup", "C"),
    ("919742b13d13216ba898186d193f281ab7433ac226fbf147bfccfdc5c3dd0fb2", "3F000", "type-lookup", "C"),
    ("73ead3530714731722e31efc57408566128434333a7d9b677b0a28029836f3dd", "3F000", "type-lookup", "C"),
    ("ce1e33c8bdea0d0d4a38babd0e1ec7959488edbc97e248b0f0eb3b90f08ae172", "42P01", "type-lookup", "C"),
    ("2825ca01b029af945e3dca611745900ba26a84367cc5f52bfda496a9af0b633c", "42P01", "type-lookup", "C"),
    ("6f1e058cec02885a15e8a0f564f97e9dc8541d2fb30f30a50af8ac1284f9bc40", "42P01", "type-lookup", "C"),
    ("2f2394c9a012621163a895566fda87e3b2cce5937b7c121a80be64de9e0e1aff", "42P01", "type-lookup", "C"),
    ("89794f8aa60d4a624d3c3c5ae84efadb0c0a087862c6a943f55921b25f1a6ec2", "00000", "domain-expression", "FC"),
    ("e9ed5a09d5147605e47c00b230773c3407e10764062072c8a3293fa1e756ada5", "42601", "search-options", "F"),
    ("9b171227fac03b9e9004ac7217f4d4ebb09ae4d5e182ac1b7395e4eacd5ba1b9", "42601", "search-options", "F"),
    ("7d2f8d68ce8b3344f554af9f71c51299232109ec6042665279b03168e81d8e0c", "3F000", "parser-namespace", "C"),
    ("fd1665d9fe23135614af4dc11e65e3d20f51454545d1eb28362e974a3f08bf93", "42P17", "search-options", "F"),
    ("887026bf82b5afc8a4dbb5fd118cca24d31984fffa1d20428b5096362241e899", "42P17", "search-options", "F"),
    ("816862dd015bc14d12b593c2fba30a9aac042ff907c8c67154af534c5042e636", "42601", "base-qualification", "F"),
    ("c389d969e02507731a424de721a27d46f5b533cf4e755a314075bb254e249526", "00000", "base-qualification", "F"),
    ("5af5f6e440cdce3fad19b180169755694056dcac7e1f05ab55731baae9efd319", "42601", "range-option", "F"),
    ("17a483e723990f0a69781a7cc708ecb352d7078ad4b826139b5fb728e5da2538", "42701", "duplicate-attribute", "F"),
    ("c2a62076ccb5fa546120af298a2f72420841bd70703c66440e27f5334e519935", "00000", "range-subtype", "FC"),
    ("eb6969485f576ddaf69da0ddf78e005e7c5837d4c9e8ffc824d16980194fa5a2", "00000", "guarded-aggregate", "C"),
    ("44c365d9dd73fcff208e8274ab3e901101e8a92d4f1de9afab179b883cfbf0d1", "00000", "guarded-aggregate", "C"),
    ("b25e0cbb732958eeb255b37ee3a51d2dcd095b127de3a7346d8ce7f7e5d764e1", "00000", "guarded-aggregate", "C"),
    ("86aebb7b05edbe2d11b72c1c22bb4e6ba82880dacf9ef93dbafe55e4e90cd9a0", "00000", "guarded-aggregate", "C"),
    ("19e7da0a61f34f5b7c56aae55977ad340ef054de284cd2e7bab83b7ccfc2c603", "00000", "guarded-aggregate", "C"),
    ("110c5c4b8cbdad641339ec04bfd85d9338459215fde06e3642f19b4af4263ce8", "00000", "guarded-aggregate", "C"),
    ("9ebb765a174aea07bb7cc4ef9e01b2b1d6c968e9755dc24a086d14fb022716e5", "42809", "aggregate-kind", "FC"),
    ("30121d4e85fe2d9e7388b11eb0f452685f0873d4f371a15696c09123d75aa72c", "00000", "guarded-aggregate", "C"),
    ("a35e19baa5b16e58936d63960b8786f05dd65a1bda1764e93f4c0ac55ca50ea2", "22023", "operator-lookup", ""),
    ("98a176f8d1332f232f13b390776990f8c49f036a4f3c734ee5a5b4334e916391", "2BP01", "operator-lookup", ""),
    ("3a53eef50dbae6c84f53dd32d660d50747db6c554a395fae48b7767bd50e08f7", "2BP01", "operator-lookup", ""),
    ("cf58ef96dde7a3318538c8a4c76344474e8352be69736d1f3298a8bc163e3e90", "00000", "retained", ""),
    ("3190274496a915ccbfdd669caaa31a314f0094d0f0cb9db075cdd0faeaf0747a", "00000", "retained", ""),
    ("753d856c663b625f6f779d3cbf931dc6556126aeac64f900d797e1c8409ce76e", "0A000", "operator-namespace", ""),
]
REVIEWED = "0094bf11d1b408880754ce82031fa08108cf4d9f2b36d0f1b73d3b9230ab6814"
AST = "a052532d183131c6ea4f564e592f5bfd142e6cc3a1b3aaa078e59c8b82ec2fba"
RICH = "b14fe1c6f4b693f291015efa25c8adbcd2620357d6975d772504f0e7e871e6c9"
UNCHANGED = {"F": "edc168fbac551388a87baeb674a6813b28a7bde8d51e2fb3a863a7ae07533abf",
             "C": "e63238de455751f4fd0516c1723aafc709e76a540459d79753af8c80101a548a"}
PENDING = {"F": "4806bf28e58aff3b2a6b5eb2990ad3f6f960bd379f8d94325ae53d7323d56a0e",
           "C": "3d009bff1964a5cc2a0d529de6ac7d6ad0f9ff7e4ec64f79dc178a972e1e7d18"}
OPERATORS = "4ce5bb8e7f1fef8b1559194e427decf9a977241e46f4bc13ad3b30bc36b2ba7f"
NATIVE = "b8f818e899ca33a7c9eb8d542349fc3d181557b75207e3e8976853727e67df14"


def review(binary, path):
    available = {sha(q): q for q in candidates()}
    texts = [available[key] for key, *_ in PINS]
    require(len(set(texts)) == 40, "missing reviewed definition")
    docs = typed(binary, path, texts, None)
    canonical = [r["canonical"] for r in docs]
    forms = list(zip(texts, canonical, strict=True))
    require(fingerprint(forms) == REVIEWED, ("review definition pairs", fingerprint(forms)))
    for records in (docs, typed(binary, path, canonical, None)):
        require(fingerprint([r["ast"] for r in records]) == AST and
                [r["canonical"] for r in records] == canonical, "definition AST drift")
    return forms


def inventory(db):
    require(db.execute("""
        SELECT (typname,typcategory,typalign,typstorage,typelem,typarray,typsubscript::oid,
                typinput::oid,typoutput::oid,typreceive::oid,typsend::oid) =
               ('int2vector'::name,'A'::"char",'i'::"char",'p'::"char",21,1006,6179,40,41,2410,2411)
        FROM pg_type WHERE oid=22""").fetchone() == (True,), "int2vector layout")
    require(db.execute("""
        SELECT oid,opcname,opcintype FROM pg_opclass WHERE opcmethod=403
        AND opcdefault AND opcintype IN (22,2277)""").fetchall() == [(10000, "array_ops", 2277)],
            "btree default")
    require(db.execute("""
        SELECT oid,proname,proargtypes::text,prorettype,prokind FROM pg_proc
        WHERE proname IN ('int4um','cardinality') ORDER BY oid""").fetchall() ==
            [(212, "int4um", "23", 23, "f"), (3179, "cardinality", "2277", 23, "f")], "function signatures")
    require(db.execute("""
        SELECT oid < 12000,oprname FROM pg_operator WHERE oprleft=0 AND oprright=23
        AND oprname IN ('+','~') ORDER BY oprname COLLATE "C" """).fetchall() ==
            [(True, "+"), (True, "~")], "protected unary operators")


def effect(db, rule):
    if rule == "domain-expression":
        row, = db.execute("""
            SELECT t.typname, pg_get_userbyid(t.typowner), t.typbasetype, t.typtypmod, t.typndims,
                   t.typnotnull, a.typname, c.conname, c.convalidated, pg_get_expr(c.conbin,0)
            FROM pg_type t JOIN pg_type a ON a.oid=t.typarray JOIN pg_constraint c ON c.contypid=t.oid
            WHERE t.typnamespace='public'::regnamespace AND t.typtype='d'""").fetchall()
        n, owner, oid, modifier, dims, nn, array, check, valid, expr = row
        require(oid == 1007 and dims == 1 and valid and expr == "(cardinality(VALUE) < 4)", row)
        entry = dict(id=dict(schema="public", name=n), owner=owner, base=dict(schema="pg_catalog", name="_int4"),
                     modifier=modifier, dimensions=dims, collation=None, defaultValue=None, notNull=nn,
                     constraints=[], expressionChecks=[dict(name=check, expression=expr, validated=valid,
                                                            dropClear=True)], values=[])
        return dict(domain=entry, array=array, functionOid=3179, baseOid=oid)
    if rule == "base-qualification":
        row, = db.execute("""
            SELECT typname, pg_get_userbyid(typowner), typisdefined, typtype, typinput::oid, typoutput::oid
            FROM pg_type WHERE typnamespace='public'::regnamespace""").fetchall()
        n, owner, defined, kind, inp, out = row
        shell = dict(name=n, schema="public", owner=owner, defined=defined, kind=kind, input=inp, output=out)
        return dict(effect=dict(shell=shell), sqlstate=None)
    if rule == "range-subtype":
        row, = db.execute("""
            SELECT t.typname,a.typname,m.typname,b.typname,r.rngsubtype,r.rngsubopc
            FROM pg_range r JOIN pg_type t ON t.oid=r.rngtypid JOIN pg_type m ON m.oid=r.rngmultitypid
            JOIN pg_type a ON a.oid=t.typarray JOIN pg_type b ON b.oid=m.typarray
            JOIN pg_cast c ON c.castsource=t.oid AND c.casttarget=m.oid
            WHERE t.typnamespace='public'::regnamespace AND r.rngcollation=0
              AND r.rngcanonical=0 AND r.rngsubdiff=0""").fetchall()
        names = db.execute("""
            SELECT prosrc FROM pg_proc WHERE pronamespace='public'::regnamespace ORDER BY oid""").fetchall()
        n, array, multi, ma, sub, cls = row
        return dict(name=n, array=array, multirange=multi, multiArray=ma, subtype=sub, opclass=cls,
                    constructors=[s for s, in names])
    return None


def native(bins, forms):
    import psycopg
    records = []
    with local_cluster(bins.resolve()) as db:
        inventory(db)
        for pair, (_, state, rule, _) in zip(forms, PINS, strict=True):
            observations = []
            for sql in pair:
                try:
                    with db.transaction(force_rollback=True):
                        tag = db.execute(sql, prepare=True).statusmessage
                        obs = dict(state="00000", tag=tag, effect=effect(db, rule))
                        if tag.startswith("DROP "):
                            inventory(db)
                except psycopg.Error as err:
                    obs = dict(state=err.sqlstate, tag=None)
                require(obs["state"] == state, (sql, obs, state))
                observations.append(obs)
            a, b = observations
            require(a == b, ("canonical definition", pair, a, b))
            records.append(a)
        require(db.execute("SELECT count(*) FROM pg_type WHERE typnamespace='public'::regnamespace")
                .fetchone() == (0,), "rollback failed")
    return records


def proof(result, mode, pin, observed):
    key, state, rule, contexts = pin
    valid = state == "00000"
    require(result["assurance"] == "declarative" and result["status"] == ("valid" if valid else "invalid"),
            (key, result))
    if valid:
        require(result["evidence"] == "declarative-derivation" and result["typePrecision"] == "exact"
                and result["outputColumns"] == result["outputCollations"] == []
                and result.get("catalogUnchanged", False) == observed["tag"].startswith("DROP "), result)
    else:
        # Existing compact refutations deliberately do not claim to know
        # which error occurs first. The fresh checker resolves that order.
        require(result["evidence"] == "none", result)
        if mode in contexts or result["diagnostic"]["code"].startswith("postgresql."):
            require(result["diagnostic"]["code"] == "postgresql." + state, (key, result))
    if mode in contexts:
        effect_row = observed.get("effect")
        if rule == "aggregate-kind":
            effect_row = dict(functionOid=212, inputOids=[23])
        if rule == "base-qualification" and not valid:
            effect_row = dict(effect=None, sqlstate=state)
        require(result["controlDefinition"] == dict(rule=rule, sqlstate=None if valid else state, effect=effect_row)
                and result["profile"] == "sqlean-pg16-control-definitions-v0.1"
                and result["externalConditions"], (key, result, observed))
    elif rule == "operator-lookup" and mode == "C":
        step = result["operatorTransition"]
        require(step["sqlstate"] == state and step["fresh"] and step["before"] == step["after"], step)


def stock(binary, path, pairs, records, mode):
    schema = dict(tables=[]) if mode == "C" else None
    source, canonical = (typed(binary, path, list(form), schema) for form in zip(*pairs, strict=True))
    retained, prior, operators = [], [], []
    for pin, a, b, observed in zip(PINS, source, canonical, records, strict=True):
        result = a["static"]
        require(result == b["static"] and a["ast"] == b["ast"] and a["canonical"] == b["canonical"],
                ("round trip", pin))
        proof(result, mode, pin, observed)
        if mode in pin[3]:
            prior.append([result["priorDiagnostic"], result.get("staticContract")])
        elif pin[2] == "operator-lookup":
            operators.append(result.get("staticContract"))
        elif pin[2] == "operator-namespace" and mode == "F":
            require(result["diagnostic"]["code"] == "postgresql.0A000", result)
        else:
            retained.append(result)
    require(fingerprint([a["ast"] for a in source]) == AST, "context changed type definitions")
    require(fingerprint(retained) == UNCHANGED[mode], ("decisions", mode, fingerprint(retained)))
    require(fingerprint(prior) == PENDING[mode], ("old obligations", mode, fingerprint(prior)))
    if mode == "C":
        require(fingerprint(operators) == OPERATORS, "operator prerequisites lost")
    for pair, doc in zip(pairs, source, strict=True):
        result = doc["static"]
        valid = result["status"] == "valid"
        checked = dict(result, assurance="executable", status="checked" if valid else "rejected")
        if valid:
            checked.update(evidence="checker-acceptance", typePrecision="family")
        for sql in pair:
            for tier, target in (("contract", result), ("checked", checked)):
                answer = assurance(binary, sql, tier, path if schema else None)
                require(answer == target, (sql, mode, tier, answer, target))
    return fingerprint([a["static"] for a in source])


def run(binary, bins, path):
    before = digest(binary)
    pairs = review(binary, path)
    records = native(bins, pairs)
    require(fingerprint(records) == NATIVE, ("native transition drift", fingerprint(records)))
    rich = dict(tables=[dict(name="u", columns=[dict(name="x", type="int")])])
    for form in zip(*pairs, strict=True):
        supplied = [r["static"] for r in typed(binary, path, list(form), rich)]
        require(fingerprint(supplied) == RICH, ("richer input changed", fingerprint(supplied)))
    outcomes = {mode: stock(binary, path, pairs, records, mode) for mode in ("F", "C")}
    require(before == digest(binary), "parser changed during checks")
    details = [dict(sourceSha256=pin[0], canonicalSha256=sha(pair[1]), rule=pin[2], sqlstate=pin[1],
                    nativeSha256=fingerprint(obs)) for pin, pair, obs in zip(PINS, pairs, records, strict=True)]
    return dict(driverSha256=digest(Path(__file__)), binarySha256=before, postgresSha256=digest(bins / "postgres"),
                reviewedSha256=REVIEWED, astSha256=AST, nativeSha256=NATIVE, priorSha256=PENDING,
                unchangedSha256=UNCHANGED, richSha256=RICH, resultsSha256=outcomes, serverVersion=160015,
                pairs=len(pairs), nativeChecks=2 * len(pairs), richChecks=2 * len(pairs),
                assuranceChecks=8 * len(pairs), rules=Counter(r[2] for r in PINS),
                states=Counter(r["state"] for r in records), details=details)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Stock definition checks passed", json.dumps({k: v for k, v in result.items() if k != "details"},
                                                       sort_keys=True))


if __name__ == "__main__":
    main()
