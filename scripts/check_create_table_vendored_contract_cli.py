#!/usr/bin/env python3
"""Execute vendored CREATE TABLE ddl_shape cases on an isolated PostgreSQL 16.15 catalog."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES
from check_create_population_cli import INITIAL, compare, connection, observe, pg
from check_postgresql_raw_actions_cli import digest
from check_vendored_postgresql_cli import collect

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / 'fixtures/statement_families/create-table-contract-baseline.tsv'
COLLATIONS = """SELECT json_agg(json_build_array(nspname,collname) ORDER BY nspname,collname)
  FROM (SELECT DISTINCT nspname,collname FROM pg_collation JOIN pg_namespace ON pg_namespace.oid=collnamespace
        WHERE collencoding IN (-1,pg_char_to_encoding(current_setting('server_encoding')))) c"""
FIXTURES = {
    "primaryKey": "CREATE TABLE pgss_a (id integer PRIMARY KEY);",
    "int4Partition": "CREATE TABLE btree_part (id int4) PARTITION BY RANGE (id);",
    "missingType": "CREATE TEMP TABLE try (\n   name citext PRIMARY KEY\n);",
    "literalDefault": "CREATE TABLE T(pk INT NOT NULL PRIMARY KEY, c_int INT DEFAULT 1);",
    "checkExpression": "create table loct1 (a int check (a in (1)), b text);",
}


def report(binary, sql, schema_path=None, tier='contract'):
    args = [binary, '--assurance', tier]
    if schema_path is not None:
        args.extend(['--schema', schema_path])
    result = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=90)
    assert result.stdout.strip(), (sql, result.stderr)
    record = json.loads(result.stdout)
    assert result.returncode == EXIT_CODES[record['status']], (sql, record)
    return record


def outcome(record):
    return {'status': record['status'], 'code': record.get('diagnostic', {}).get('code')}


def baseline_outcomes():
    with BASELINE.open() as stream:
        rows = list(csv.DictReader((line for line in stream if not line.startswith('#')), delimiter='\t'))
    outcomes = {r['sourceSha256']: (r['nativeSqlstate'], r['staticStatus']) for r in rows}
    assert len(outcomes) == len(rows) == 2638
    assert Counter(status for _, status in outcomes.values()) == {'valid': 785, 'invalid': 1509, 'unsupported': 344}
    return outcomes


def preserved_case(row, baseline):
    expected = baseline.get(row['sourceSha256'])
    if expected is None:
        return True
    state, status = expected
    if state != row['nativeSqlstate']:
        return False
    if status == 'unsupported':
        return True
    return row['withCatalog'] == {'status': status, 'code': None if status == 'valid' else 'postgresql.' + state}


def native_states(db, sources):
    # The helper catches PostgreSQL execution errors; the ROLLBACK after each
    # source also removes successful DDL. Do not replay surrounding fixture setup.
    commands = [INITIAL.removeprefix('BEGIN;')]
    for sql in sources:
        encoded = sql.encode().hex()
        commands.append("BEGIN; SET LOCAL statement_timeout='10s'; SELECT pg_temp.observe_create("
                        f"convert_from(decode('{encoded}','hex'),'UTF8')); ROLLBACK;")
    run = subprocess.run([*db, '-XqAt', '-v', 'ON_ERROR_STOP=1'], input='\n'.join(commands),
                         text=True, capture_output=True, timeout=300, check=True)
    states = run.stdout.splitlines()
    assert len(states) == len(sources) and all(len(s) == 5 and s != '57014' for s in states)
    return dict(zip(sources, states, strict=True))


def fixture_details(db, binary, schema_path, results):
    by_sql = {row['sql']: row for row in results}
    observations = {}
    for label, sql in FIXTURES.items():
        row = by_sql[sql]
        _, native, relations, namespace = observe(db, sql)
        assert native == row['nativeSqlstate']
        evidence = {'source': row['source'], 'sql': sql, 'nativeSqlstate': native,
                    'static': row['withCatalog']}
        for tier in ('contract', 'checked'):
            result = report(binary, sql, schema_path, tier)
            if label in ('primaryKey', 'literalDefault', 'int4Partition'):
                assert result['status'] == ('valid' if tier == 'contract' else 'checked'), (sql, result)
                compare(result['outputCatalog'], relations, namespace)
                if label == 'int4Partition':
                    # Follow the actual key's attribute number and operator class from pg_partitioned_table.
                    key = pg(db, INITIAL + sql + """
                        SELECT a.attname, a.atttypid, opc.opcname, opc.opcintype, am.amname
                        FROM pg_partitioned_table p
                        JOIN pg_attribute a ON (a.attrelid, a.attnum) = (p.partrelid, p.partattrs[0])
                        JOIN pg_opclass opc ON opc.oid = p.partclass[0]
                        JOIN pg_am am ON am.oid = opc.opcmethod
                        WHERE p.partrelid = 'ddl.btree_part'::regclass AND p.partstrat = 'r'; ROLLBACK;""")
                    assert key == ['id|23|int4_ops|23|btree'], key
                    evidence['partitionKey'] = dict(column='id', typeOid=23, operatorClass='int4_ops',
                                                    operatorClassInputOid=23, accessMethod='btree')
                if label == 'literalDefault':
                    dest = result['outputCatalog']['tables'][0]
                    field = next(c for c in dest['columns'] if c['name'] == 'c_int')
                    observed = pg(db, INITIAL + sql +
                                  "SELECT pg_get_expr(adbin,adrelid) FROM pg_attrdef"
                                  " WHERE adrelid='t'::regclass; ROLLBACK;")
                    assert observed == [field['default']] == ['1'], (field, observed)
                    evidence['columnDefault'] = observed[0]
            elif label == 'missingType':
                assert result['status'] == ('invalid' if tier == 'contract' else 'rejected')
                assert result['diagnostic']['code'] == 'postgresql.42704' and native == '42704'
            elif label == 'checkExpression':
                assert native == '00000'
                actual = pg(db, INITIAL + sql + 'SELECT pg_get_constraintdef(oid) FROM pg_constraint'
                            " WHERE conrelid='loct1'::regclass; ROLLBACK;")
                assert actual == ['CHECK ((a = 1))'], actual
                assert result['status'] == ('valid' if tier == 'contract' else 'checked'), (sql, result)
                compare(result['outputCatalog'], relations, namespace)
                evidence['constraint'] = actual[0]
        observations[label] = evidence
    return observations


def check_column_predicates(db, binary, schema_path):
    predicates = ("v = 3", "v <> 3", "v < 3", "v <= 3", "v > 3", "v >= 3",
                  "2 < v", "v IN (2)", "v IS NULL", "v IS NOT NULL")
    for predicate in predicates:
        sql = f"CREATE TABLE predicate_test (v integer, CONSTRAINT keep CHECK ({predicate}))"
        canonical = subprocess.run([binary, '--postgres'], input=sql, text=True,
                                   capture_output=True, check=True).stdout
        for form in (sql, canonical):
            _, native, relations, namespace = observe(db, form)
            assert native == '00000', (form, native)
            for tier, expected in [('checked', 'checked'), ('contract', 'valid')]:
                result = report(binary, form, schema_path, tier)
                assert result['status'] == expected, (form, result)
                compare(result['outputCatalog'], relations, namespace)
    return 4 * len(predicates)



def check_generated_expressions(db, binary, schema_path):
    declarations = (
        "a integer, g integer GENERATED ALWAYS AS (a * 2) STORED",
        "g integer GENERATED ALWAYS AS ((a + 2) * (a - 3)) STORED, a integer",
        "a integer, h integer GENERATED ALWAYS AS (a / 0) STORED",
        "a integer, g integer GENERATED ALWAYS AS (a % -7) STORED",
        "a integer, g integer GENERATED ALWAYS AS (a + ((-9 / 2) % 3)) STORED",
        "g integer GENERATED ALWAYS AS (55) STORED",
        "g integer GENERATED ALWAYS AS (NULL) STORED",
        "a integer, g integer GENERATED ALWAYS AS (a) STORED",
        "a integer, b integer GENERATED ALWAYS AS (a + 1) STORED, c integer GENERATED ALWAYS AS (a - 1) STORED",
    )
    refusals = (
        ("a integer, g integer GENERATED ALWAYS AS (a + (1 / 0)) STORED", "22012"),
        ("a integer, g integer GENERATED ALWAYS AS (2147483647 + 1) STORED", "22003"),
        ("a integer, g integer GENERATED ALWAYS AS (g + 1) STORED", "42P17"),
        ("a integer, g integer GENERATED ALWAYS AS (a) STORED, h integer GENERATED ALWAYS AS (g + a) STORED", "42P17"),
    )
    for definition, expected in [(d, "00000") for d in declarations] + list(refusals):
        sql = f"CREATE TABLE gen_expr ({definition})"
        canonical = subprocess.run([binary, '--postgres'], input=sql, text=True,
                                   capture_output=True, check=True).stdout
        for form in (sql, canonical):
            _, state, relations, namespace = observe(db, form)
            assert state == expected, (form, state)
            for tier, positive in [('checked', 'checked'), ('contract', 'valid')]:
                result = report(binary, form, schema_path, tier)
                if expected == "00000":
                    assert result['status'] == positive, (form, result)
                    compare(result['outputCatalog'], relations, namespace)
                else:
                    assert result['status'] == 'unsupported' or result['diagnostic']['code'] == 'postgresql.' + expected, (form, result)
    return {"comparedCatalogs": 4 * len(declarations), "checkedRefusals": 4 * len(refusals)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin', type=Path, required=True)
    parser.add_argument('--binary', type=Path, default=ROOT / '.lake/build/bin/sqlean')
    parser.add_argument('--vendored-report', type=Path, required=True,
                        help='JSON produced by check_vendored_postgresql_cli.py with the pinned native raw parser')
    parser.add_argument('--report-json', type=Path)
    parser.add_argument('--jobs', type=int, default=8)
    args = parser.parse_args()
    binary = args.binary.resolve()
    binary_digest = digest(binary)
    vendored_digest = digest(args.vendored_report)
    corpus = json.loads(args.vendored_report.read_text())
    commit, files, sources, _ = collect()
    assert corpus['sourceCommit'] == commit and corpus['files'] == files
    accepted = [row for row in corpus['rows'] if row['native'] == 'accepted']
    assert len(accepted) == 37385 and corpus['nativeVersion'].split('|')[0] == '160015'
    rows = [row for row in accepted if row['nativeNodeOrState'] == 'CreateStmt']
    assert len(rows) == len({r['sql'] for r in rows}) == 3514
    assert all([list(span) for span in sources[r['sql']]] == r['locations'] for r in rows)
    baseline = baseline_outcomes()
    with connection(args) as db, TemporaryDirectory() as tmp:
        version = pg(db, "SELECT current_setting('server_version_num')")[0]
        assert version == '160015'
        pg(db, 'CREATE SCHEMA ddl')
        state, _, _, _ = observe(db, 'CREATE TABLE probe ()')
        state['tableStorage']['collations'] = json.loads(pg(db, COLLATIONS)[0])
        schema_path = Path(tmp) / 'catalog.json'
        schema_path.write_text(json.dumps(state))
        def inspect(row):
            sql = row['sql']
            source_id = hashlib.sha256(sql.encode('utf-8')).hexdigest()
            empty = outcome(report(binary, sql))
            result = {'source': row['locations'][0][:2], 'sourceSha256': source_id, 'sql': sql, 'emptyCatalog': empty}
            if source_id in baseline or empty == {'status': 'unsupported', 'code': 'ddl_shape'}:
                result['withCatalog'] = outcome(report(binary, sql, schema_path))
            return result
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            records = list(pool.map(inspect, rows))
        selected = [r for r in records if 'withCatalog' in r]
        missing = baseline.keys() - {r['sourceSha256'] for r in selected}
        assert not missing, sorted(missing)
        native = native_states(db, [r['sql'] for r in selected])
        counts = Counter()
        mismatch = []
        for row in selected:
            state = row['nativeSqlstate'] = native[row['sql']]
            disposition = row['withCatalog']
            if disposition['status'] == 'unsupported':
                key = 'unsupportedNativeValid' if state == '00000' else 'unsupportedNativeInvalid'
            elif disposition == {'status': 'valid', 'code': None} and state == '00000':
                key = 'certifiedNativeValid'
            elif disposition == {'status': 'invalid', 'code': 'postgresql.' + state} and state != '00000':
                key = 'matchingNativeRejection'
            else:
                key = 'mismatch'
                mismatch.append(row)
            counts[key] += 1
            row['disposition'] = key
        regressions = [row for row in selected if not preserved_case(row, baseline)]
        assert not regressions, [(r['source'], r['sql'], baseline[r['sourceSha256']],
                                  r['nativeSqlstate'], r['withCatalog']) for r in regressions[:10]]
        observations = fixture_details(db, binary, schema_path, selected)
        predicate_checks = check_column_predicates(db, binary, schema_path)
        generated_checks = check_generated_expressions(db, binary, schema_path)
        empty_ddl_shape = sum(r['emptyCatalog'] == {'status': 'unsupported', 'code': 'ddl_shape'} for r in records)
        out = {'sourceCommit': commit, 'serverVersion': version, 'binarySha256': binary_digest,
               'vendoredReportSha256': vendored_digest, 'inputCatalogSha256': digest(schema_path),
               'scenario': 'fresh ddl schema, ddl/pg_catalog search path, no fixture setup, rollback after each input',
               'allNativeAccepted': len(accepted), 'nativeCreateStmt': len(rows), 'emptyCatalogDdlShape': empty_ddl_shape,
               'catalogInputs': len(selected), 'baselineSha256': digest(BASELINE), 'baselineInputs': len(baseline),
               'preservedDecisions': sum(status != 'unsupported' for _, status in baseline.values()),
               'allCreateEmptyCatalog': dict(Counter(r['emptyCatalog']['code'] or r['emptyCatalog']['status'] for r in records)),
               'dispositions': counts, 'nativeCatalogExamples': observations, 'columnPredicateComparisons': predicate_checks,
               'generatedIntegerExpressions': generated_checks,
               'rows': selected}
    assert digest(binary) == binary_digest and digest(args.vendored_report) == vendored_digest
    if args.report_json:
        args.report_json.write_text(json.dumps(out, separators=(',', ':')) + '\n')
    print(f"{len(accepted)} native-accepted sources, {len(rows)} CreateStmt, {empty_ddl_shape} ddl_shape with empty catalog. "
          f"Preserved {out['preservedDecisions']} prior decisions across {len(baseline)} frozen sources. "
          f"Catalog-bound outcomes {dict(counts)}; {len(observations)} native catalog examples.")
    assert not mismatch, mismatch[:10]


if __name__ == '__main__':
    main()
