#!/usr/bin/env python3
"""Verify conditional DDL, materialization and row-lock decisions on PostgreSQL 16.15.

Only the reviewed statements and renderings run, in private rollback-only
transactions. The survey itself never executes the driver literals.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_additional_statement_inputs import candidates
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

# Source hash, first native SQLSTATE, expected derivation.
PINS = (
    ("28e860439d1f8490bf84484a4a9180e7930a86f4dafa5a603c3e68b079d2fee5", "42601", "heap"),
    ("b7d9591a5462e93bb1c622fc272ed8f41af1ad755565420ec9b5aaf29d2e03fd", "3F000", "like-schema"),
    ("97409237e587d355e74e2e22e6243f7396f86d0a57b4f34e4e9d8db2aad8b031", "00000", "heap"),
    ("e0fa5ad5312b2d18a869ea4ffccde53a4c44d83accda47e538b351006685431f", "3F000", "like-schema"),
    ("549fab5df03272d1c840b5be886f60ac5c9f8004e9f921e49bdc8138b8faebc3", "3F000", "like-schema"),
    ("9f1da3b0612ccd0d3b5ed7b44d09a8efa41b5b5878a37864c6b7cb00282d1778", "00000", "ordered-reference"),
    ("4e052d0dde47396d16e1d680cd054996067dabc8e9ee3683c1c8454c5140cac7", "00000", "ordered-reference"),
    ("5444301c29ef6816dede6294b0adee77110728004f473089ff56e165f6848e6f", "3F000", "reference-schema"),
    ("b15103d6d8c792e7c7959aea2ca0b79c46d7845c1778aa8c33b3ca804830cb06", "42P17", "generated-partition-key"),
    ("4c6f4507f33f727712f5c860c7b443966cb558785d59ddb4238b5dc2670c3d04", "00000", "tableoid-check"),
    ("e84ef6fc2d5c9341ac162b670c066a231fe53aa1e4ecf6277c5059168e582c21", "00000", "attribute-storage"),
    ("a9d9c638ef32e71e67c47e2dacc7264ce7ae2848969f64c3df052fedca430432", "00000", "field-projection"),
    ("2e9df634c6db48850c53cb8675a0f85b21a787c197e61af8300982fe35a28d2f", "00000", "tableoid-generation"),
    ("518c913767afdd5dad0e2b42d2cf0c074915c6a3fc5de92398c8d6e552029a63", "42710", "constraint-name"),
    ("1c86fe69208d8bc2ad6f4c2a4719c6f15d3d2ed84748d153d0a047258724a795", "42703", "row-field"),
    ("3ff9cbb1cdf284c24821dc51fff6b7f1a05688f55ec1c7681339aab5ea82f45e", "42704", "partition-opclass"),
    ("7ec9a2af967278fd6bf6ea640171ef4e9a49ac628836128dd4d8f37cd1a80de9", "42703", "partition-column"),
    ("7515e87c34d435aabc93f6ae3ad33d6efc795d330e35fee3931e834870d6cc49", "22023", "heap-fillfactor"),
    ("794b28b2dd42478b48279ac7299a8f91ab225dfe2d3cb50b1cf2b201d04223c2", "42P16", "partition-inheritance"),
    ("a012532b53a749c915d2a10b9ce686e0487ffece94e42d73befa4e5db0524746", "0A000", "expression-unique"),
    ("a8958893ed3c216b945d802075ccc0016801d518672948eb7b35bbff48b457c3", "0A000", "partition-key-coverage"),
    ("34210d8c1e46b9f64fccf85e9aa6ab1c9aff7d3ed098a87d1be816d8a4c25750", "00000", "ordered-reference"),
    ("9af7cdfcb3f396d12f7917e4269e19e699f5a8fdb0a747d331fe2b74ca543c7b", "00000", "named-check"),
    ("4ae9325cb69246d65e1412ba7c60936a3e58c694b218707a9ebfb51dcb02127d", "3F000", "like-schema"),
    ("5749ff5e829ed417f7bf3f7d113a9e1551f4b364f7bb5a9f41535abb58a0be2c", "3F000", "like-schema"),
    ("45371b492bcdba96b2ee6da081a7257fd6f6ad2cdbb3ece6370ad1cb3d14bb7f", "42P16", "on-commit"),
    ("0bd0aa77fca0411becf392267c75b713f87aebd4268f547b1ae14f6da03ac3b8", "22023", "heap-option"),
    ("812afbf11a3cf90ce8d300ed8ea6cdda06624f08d0f673192dafde51c006cf47", "00000", "plan-only"),
    ("f5034d526312fc30b9f25452d9556fdaea5ce9c779c8e42c60b033d31e83c5b2", "00000", "plan-only"),
    ("5a1ec28258f51c1dce26f7f47b31df3facf63fb8eca922aa053ecfd1bf90ec29", "00000", "plan-only"),
    ("2ad07753f20ee73b91a2c829fc62eb5459569e1085c8a5c280aa81b621f1b1e8", "00000", "plan-only"),
    ("6f15d948f6d4b6380182bfd4331e4c5607e953ad67ca4deedaefbb7d1ca5cbfd", "42P01", "source-relation"),
    ("05fe72c6e7ef6209d2be8830ca954a49de0e1bb89f3f11b3feff08d26c7999c7", "42601", "where-default"),
    ("6a1a6c3cb5d566d2ea45a0368b33474fc2ce070ab05666a8cf2c685d878986e8", "42703", "target-column"),
    ("c3dc01be5b025361e9fdf737a5e35b792edba7c6c21d15d21d2dc75540dbd11e", "42712", "duplicate-cte"),
    ("c3f78c1c39c40402034da78dc26ea90022297f31f50be1f1bfd3b0bfabca9df1", "42P10", "cte-alias-count"),
    ("ea28aace6ba0f1aa7c87650c154484d60371d9b6a1c530ec8fdbb26879edb9b4", "00000", "derived-lock"),
    ("1e7e5223a1253225e1927da000c879d95727a6f849b5afc217d35576aca0878d", "00000", "derived-lock"),
    ("4f0bf8ea146b2edce0165f997881bf47f73ccb2ccbaa71d0707034b39b3c8bfc", "00000", "derived-lock"),
    ("2277be990a20e33e7cca352a580422851c9a5f5a532dbafb0e6e9ea02c98b193", "00000", "derived-lock"),
    ("01501ce0ffceb53a0761424dc7b6a75ce1593c53745d79668d984bcc421d0d10", "42601", "reindex-option"),
    ("99201469a789900b070e4960911f30860d5ddc0c98c69b3a57ec5e08e5477b2e", "42601", "reindex-option"),
    ("f6574e1b1136c8b5fdd187ab8e8a81c1c6d7604558c3973acbf49478042caa80", "42601", "reindex-option"),
    ("9f8667bf5253b9f09738bade3571408366795139b26038ac58e884bde5a7c8d1", "42501", "system-catalog"),
)
PAIRS = "7c237a9221fbf09087d4e61a7f94c299e01cbe14a2c41213c81d6ea44d6d123e"
TREES = "dceea4d26ba299b7a8ffb05d8d665f3baece86e86f0896e8289152251a615ff1"
EARLIER = {
    "fresh": ({0, 2, 43}, "6fe7e57a1d9e5eac6b501ea45fea0d97d709f27df2020485c037ec17c496f195"),
    "explicit": ({8, 16, 17, 18, 19, 20, 25, 26, 31, 36, 37, 38, 39, 40, 41},
                 "c0669f6720fdd3d16e4fe4c8fd8b464a8eec429e3325d68473b3512b4604c7c6"),
}
RICH = "8b49b346d49cc6959bffb3f398e590e06b0866ab164878a83ce5751548b5b376"


def catalog(db):
    tables = db.execute("""SELECT c.relname,c.relkind,a.attname,a.atttypid,a.attstorage,a.attgenerated
        FROM pg_class c JOIN pg_attribute a ON a.attrelid=c.oid
        WHERE c.relnamespace='public'::regnamespace AND c.relkind IN ('r','p') AND a.attnum>0
        ORDER BY c.relname,a.attnum""").fetchall()
    order = db.execute("""SELECT idx.relname FROM pg_index i JOIN pg_class idx ON idx.oid=i.indexrelid
        WHERE idx.relnamespace='public'::regnamespace AND i.indisunique AND i.indisvalid
        ORDER BY i.indexrelid""").fetchall()
    keys = db.execute("""SELECT c.conname,i.relname FROM pg_constraint c JOIN pg_class i ON i.oid=c.conindid
        WHERE c.connamespace='public'::regnamespace AND c.contype='f' ORDER BY c.oid""").fetchall()
    sequences = db.execute("""SELECT relname FROM pg_class WHERE relkind='S'
        AND relnamespace='public'::regnamespace ORDER BY relname""").fetchall()
    return dict(columns=tables, indexOrder=[k for k, in order],
                references=[dict(constraint=k, index=n) for k, n in keys], sequences=[k for k, in sequences])


def observe(db, sql, rule):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            cursor = db.execute(sql)
            if cursor.description:
                columns = [(col.name, col.type_code) for col in cursor.description]
                require(rule in ("plan-only", "derived-lock") and cursor.fetchall(), (rule, columns))
                require(not any(catalog(db).values()), "plan unexpectedly created a relation")
                return dict(sqlstate="00000", output=columns)
            require(cursor.statusmessage == "CREATE TABLE", (sql, cursor.statusmessage))
            return dict(sqlstate="00000", registration=catalog(db))
    except psycopg.Error as err:
        return dict(sqlstate=err.sqlstate)


def native(bins, pairs):
    observations = []
    with local_cluster(bins) as db:
        require(not any(catalog(db).values()), "expected an empty public schema")
        for pair, (_, state, rule) in zip(pairs, PINS, strict=True):
            a, b = (observe(db, sql, rule) for sql in pair)
            require(a == b and a["sqlstate"] == state, (pair, state, a, b))
            observations.append(a)
        require(not any(catalog(db).values()), "declaration escaped rollback")
    return observations


def verify(result, rule, observation):
    state = observation["sqlstate"]
    valid = state == "00000"
    require(result["status"] == ("valid" if valid else "invalid") and result["externalConditions"],
            (rule, result))
    require(result["priorDiagnostic"]["code"] in {
        "ddl_shape", "derived_locking", "index_environment", "index_maintenance.state",
        "query_materialization.coverage", "materialization.catalog"}, (rule, result))
    if not valid:
        require(result["diagnostic"]["code"] == "postgresql." + state, (rule, result))
    if rule == "derived-lock":
        require(result["derivedLock"] is True, result)
    else:
        proof = result.get("controlTable", result.get("controlQuery"))
        require(proof and proof["rule"] == rule and proof["sqlstate"] == (None if valid else state), (rule, result))
    if "output" in observation:
        names = {"text": 25, "int32": 23}
        require([(x["name"], names[x["type"]]) for x in result["outputColumns"]] == observation["output"]
                and result["catalogUnchanged"], result)
        if rule == "plan-only":
            require(result["explainedDestination"] is None, result)
    if "registration" in observation:
        row = observation["registration"]
        columns = row["columns"]
        require(columns and all(col[0] == proof["table"] for col in columns), (rule, row))
        if rule in ("heap", "ordered-reference"):
            require(proof["columns"] == [col[2] for col in columns] and
                    all(proof[k] == row[k] for k in ("indexOrder", "references", "sequences")), (proof, row))
        if rule == "field-projection":
            require(columns[0][1:4] == ("p", proof["attribute"], 23), row)
        if rule in ("field-projection", "tableoid-generation"):
            require(columns[1][-1] == "s", row)
        if rule == "attribute-storage":
            require([col[4] for col in columns] == ["p", "x"], row)


def run(binary, bins, path):
    before = digest(binary)
    by_hash = {sha(sql): sql for sql in candidates()}
    texts = [by_hash[h] for h, _, _ in PINS]
    docs = typed(binary, path, texts, None)
    pairs = [(q, doc["canonical"]) for q, doc in zip(texts, docs, strict=True)]
    require(len(set(texts)) == 44 and fingerprint(pairs) == PAIRS and
            fingerprint([doc["ast"] for doc in docs]) == TREES, "unreviewed inputs, spelling or AST")
    observations = native(bins, pairs)
    summary = {}
    tiers = 0
    for mode, schema in [("fresh", None), ("explicit", {"tables": []}),
                         ("rich", {"tables": [{"name": "context", "columns": [{"name": "id", "type": "int"}]}]})]:
        left = typed(binary, path, texts, schema)
        right = typed(binary, path, [sql for _, sql in pairs], schema)
        require(fingerprint([a["ast"] for a in left]) == TREES, mode)
        for i, (a, b) in enumerate(zip(left, right, strict=True)):
            require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("round trip", mode, i))
        if mode == "rich":
            require(fingerprint([a["static"] for a in left]) == RICH, "a supplied schema changed")
            continue
        earlier, pin = EARLIER[mode]
        require(fingerprint([left[i]["static"] for i in sorted(earlier)]) == pin, ("earlier decision", mode))
        counts = Counter()
        for i, (doc, observation) in enumerate(zip(left, observations, strict=True)):
            if i in earlier:
                continue
            static = doc["static"]
            verify(static, PINS[i][2], observation)
            counts[static["status"]] += 1
            for text in pairs[i]:
                for tier in ("contract", "checked"):
                    direct = assurance(binary, text, tier, path if schema else None)
                    expected = dict(static)
                    if tier == "checked":
                        expected.update(assurance="executable",
                                        status="checked" if static["status"] == "valid" else "rejected")
                        if expected["status"] == "checked":
                            expected.update(typePrecision="family", evidence="checker-acceptance")
                    require(direct == expected, (mode, i, tier, direct, expected))
                    tiers += 1
        summary[mode] = counts
    require(tiers == 280 and before == digest(binary), "assurance count or parser changed")
    return dict(binarySha256=before, postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                serverVersion=160015, pairs=len(pairs), pairsSha256=PAIRS, astSha256=TREES,
                nativeSha256=fingerprint(observations), resolved=summary, assuranceChecks=tiers,
                nativeCounts=Counter(row["sqlstate"] for row in observations), richSha256=RICH,
                records=[dict(sourceSha256=h, rule=rule, **row)
                         for (h, _, rule), row in zip(PINS, observations, strict=True)])


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp) / "context.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("44 PostgreSQL table and query pairs,", result["resolved"], result["assuranceChecks"], "assurance checks")


if __name__ == "__main__":
    main()
