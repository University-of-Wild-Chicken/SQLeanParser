#!/usr/bin/env python3
"""Compare PostgreSQL's constraint keys and physical indexes on every source and canonical form."""
import argparse
import json
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_base_types_cli import invoke
from check_create_population_cli import compare, observe, pg
from check_postgresql_cli import connection
from check_postgresql_raw_actions_cli import compile_oracle, oracle, typed
from check_vendored_postgresql_cli import compare_trees


CASES = {
    "a int CONSTRAINT named PRIMARY KEY": "00000",
    "a int, b text, CONSTRAINT named PRIMARY KEY (a) INCLUDE (b)": "00000",
    "a int, b text, c text, UNIQUE (a) INCLUDE (b,c) DEFERRABLE INITIALLY DEFERRED": "00000",
    "a int, b text, UNIQUE (a) INCLUDE (a,b,b)": "00000",
    "a int UNIQUE NULLS NOT DISTINCT, b text NOT NULL": "00000",
    "a int, b int, CONSTRAINT named UNIQUE NULLS DISTINCT (a,b) INCLUDE (b)": "00000",
    "a int, b text, CONSTRAINT named UNIQUE (a) INCLUDE (b) WITH (fillfactor=70, deduplicate_items=off)": "00000",
    "a int CONSTRAINT named UNIQUE USING INDEX TABLESPACE pg_default": "00000",
    'a text COLLATE "C" PRIMARY KEY': "00000",
    'a text COLLATE "C" NOT NULL': "00000",
    'a int COLLATE "C" PRIMARY KEY': "42804",
    "a int, UNIQUE (a) INCLUDE (missing_column)": "42703",
    "a int, UNIQUE (absent_key) INCLUDE (a)": "42703",
    "a int, UNIQUE USING INDEX missing_index": "0A000",
    "a int, UNIQUE (a) USING INDEX TABLESPACE no_space": "42704",
    "a int, UNIQUE (a) WITH (fillfactor=9)": "22023",
    "a int CONSTRAINT target_table PRIMARY KEY": "42P07",
    "a int, UNIQUE (a) NO INHERIT": "0A000",
    "a int, UNIQUE (a) INITIALLY IMMEDIATE INITIALLY DEFERRED": "42601",
    "a int UNIQUE,b int REFERENCES target_table(a) ON DELETE SET NULL(b,b)": "00000",
    "a int,b int,PRIMARY KEY(a,b), CONSTRAINT fk FOREIGN KEY (a,b) REFERENCES target_table MATCH FULL ON UPDATE CASCADE ON DELETE SET DEFAULT(b,b)": "00000",
    "a int UNIQUE,b int,c int,CONSTRAINT fk FOREIGN KEY (b) REFERENCES target_table(a) ON DELETE SET NULL(c)": "42P10",
    "a int UNIQUE,b int REFERENCES target_table(a) ON DELETE SET DEFAULT(z)": "42703",
    "a int REFERENCES target_table(a) ON UPDATE SET NULL(a)": "0A000",
    "a int REFERENCES target_table(a) ON UPDATE SET DEFAULT(a)": "0A000",
}
HEAP_CASES = {
    "CREATE TABLE h(x int) WITH (fillfactor=-30.1)": "22023",
    "CREATE TABLE h(x int) WITH (fillfactor='string')": "22023",
    "CREATE TABLE h(x int) WITH (autovacuum_enabled='string')": "22023",
    "CREATE TABLE h(x int) WITH (autovacuum_analyze_scale_factor='string')": "22023",
    "CREATE TABLE h(x int) WITH (autovacuum_analyze_scale_factor=-10.0)": "22023",
    "CREATE TABLE h(x int) WITH (bogus.fillfactor=24)": "22023",
    "CREATE TABLE h(x int) WITH (toast.not_existing_option=24)": "22023",
    "CREATE TABLE h(x int) WITH (toast.fillfactor=80)": "22023",
    "CREATE TABLE h(x text) WITH (toast.autovacuum_vacuum_cost_delay=101)": "22023",
    "CREATE TABLE h(x int) WITH (autovacuum_enabled='false')": "00000",
    "CREATE TABLE h(x int) WITH (autovacuum_enabled='TrUe')": "00000",
    "CREATE TABLE h(x int) WITH (autovacuum_analyze_scale_factor=12.5)": "00000",
    "CREATE TABLE h(x varchar) WITH (toast.autovacuum_vacuum_cost_delay=23)": "00000",
    "CREATE TABLE h(x int) WITH (toast.autovacuum_vacuum_cost_delay=23)": "00000",
    "CREATE TABLE h(x text) WITH (toast.autovacuum_vacuum_cost_delay=23,autovacuum_vacuum_cost_delay=24,fillfactor=40)": "00000",
    "CREATE TEMP TABLE h(i int NOT NULL,j text) WITH (vacuum_truncate=false,toast.vacuum_truncate=false,autovacuum_enabled=false)": "00000",
}
RAW_ONLY = [
    "CREATE TABLE t(a int,b int, EXCLUDE USING btree (a WITH =) INCLUDE (b))",
    "ALTER TABLE t ADD CONSTRAINT n UNIQUE(a) INCLUDE(b) USING INDEX TABLESPACE pg_default",
    "ALTER TABLE t ADD FOREIGN KEY (a,b) REFERENCES p ON DELETE SET DEFAULT (b)",
    "ALTER TABLE t SET UNLOGGED, ALTER COLUMN a ADD GENERATED ALWAYS AS IDENTITY",
    "CREATE TABLE t PARTITION OF parent (a PRIMARY KEY) FOR VALUES IN (1)",
    "CREATE TABLE t OF pair (a WITH OPTIONS PRIMARY KEY, UNIQUE (b))",
    "CREATE DOMAIN d AS int CHECK (value > 0) NOT NULL",
]


ORDER_CONTROLS = [
    "CREATE TABLE p(a int UNIQUE NOT NULL,b text)",
    "CREATE TABLE p(a int DEFAULT 0 NOT NULL,b text)",
    "CREATE TABLE p(a int,b text,UNIQUE(a),c int)",
    "ALTER TABLE p ADD COLUMN x int DEFAULT 42 NOT NULL",
    "CREATE TABLE p(a int) WITH (autovacuum_enabled=true)",
    "ALTER VIEW v SET (security_invoker=true)",
    'ALTER TABLE p SET (autovacuum_enabled="true")',
    "ALTER FOREIGN TABLE t OPTIONS (ADD delimiter ',', SET quote '~')",
    "ALTER FOREIGN TABLE t OPTIONS (delimiter ',')",
    "CREATE TABLE p(a int,b text,EXCLUDE USING btree (a WITH =) INCLUDE(b))",
    "CREATE TABLE p(a int,b int,EXCLUDE USING btree ((a) WITH =, b WITH OPERATOR(pg_catalog.=)))",
    "ALTER TABLE p ADD EXCLUDE USING btree (a WITH =)",
    "ALTER TABLE p ADD EXCLUDE USING btree ((a) WITH pg_catalog.=)",
    "ALTER TABLE p ADD EXCLUDE USING btree (a pg_catalog.int4_ops DESC NULLS FIRST WITH =)",
    'ALTER TABLE p ADD EXCLUDE USING btree (a COLLATE "C" pg_catalog.text_ops WITH =)',
    "ALTER TABLE p ADD EXCLUDE USING btree (a WITH =) INCLUDE (b) WITH (fillfactor=80) USING INDEX TABLESPACE pg_default",
]


def column_orders():
    for ordering in permutations(('NOT NULL', 'DEFAULT 7', 'PRIMARY KEY', 'UNIQUE')):
        column = 'x int ' + ' '.join(ordering)
        yield f'CREATE TABLE p({column})'
        yield f'ALTER TABLE p ADD COLUMN {column}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin', type=Path, required=True)
    parser.add_argument('--exe', type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as db, TemporaryDirectory() as temp:
        pg(db, 'CREATE SCHEMA ddl')
        library = compile_oracle(args.local_bin.resolve(), Path(temp))
        comparisons = [*ORDER_CONTROLS, *column_orders()]
        pairs = [(sql, typed(args.exe,sql)) for sql in comparisons]
        assert all(canonical and typed(args.exe,canonical)==canonical for _,canonical in pairs), pairs
        for source in (ORDER_CONTROLS[0], ORDER_CONTROLS[1], ORDER_CONTROLS[2]):
            for sql in (source, dict(pairs)[source]):
                result = invoke(args.exe, ['--assurance', 'checked'], sql)
                assert result.returncode == 0 and json.loads(result.stdout)['status'] == 'checked', (sql, result.stdout)
        existing = 'ALTER TABLE users ADD COLUMN x int DEFAULT 42 NOT NULL'
        schema_path = Path(__file__).resolve().parents[1] / 'fixtures/advanced/schema.json'
        for sql in (existing, typed(args.exe, existing)):
            result = invoke(args.exe, ['--assurance', 'checked', '--schema', str(schema_path)], sql)
            assert result.returncode == 0 and json.loads(result.stdout)['status'] == 'checked', (sql, result.stdout)
        equality = compare_trees(db, library, pairs)
        assert all(equality.values()), [(q,c) for q,c in pairs if not equality[q]]
        path = Path(temp) / 'snapshot.json'
        for source in (ORDER_CONTROLS[0], ORDER_CONTROLS[2]):
            for sql in (source, dict(pairs)[source]):
                schema, state, _, namespace = observe(db, sql)
                assert state == '00000', (sql, state)
                del schema['tableStorage']
                path.write_text(json.dumps(schema))
                for tier, expected in (('contract', 'valid'), ('checked', 'checked')):
                    result = invoke(args.exe, ['--assurance', tier, '--schema', str(path)], sql)
                    report = json.loads(result.stdout)
                    assert (result.returncode, report['status']) == (0, expected), (sql, report)
                    actual = report['outputCatalog']['tableNamespace']
                    for key, expected_value in namespace.items():
                        observed = actual[key]
                        if key in ('relations', 'types'):
                            expected_value, observed = sorted(expected_value), sorted(observed)
                        assert observed == expected_value, (sql, key)
        spellings = []
        catalog = []
        for source, state in [(f'CREATE TABLE target_table({body})', state) for body, state in CASES.items()] + list(HEAP_CASES.items()) + [
                (s, None) for s in RAW_ONLY]:
            canonical = typed(args.exe, source)
            assert canonical and typed(args.exe, canonical) == canonical, (source, canonical)
            for sql in (source, canonical):
                spellings.append((sql, state if state in {'42601','0A000'} and
                                  ('INITIALLY IMMEDIATE INITIALLY DEFERRED' in sql or 'NO INHERIT' in sql or
                                   'ON UPDATE' in sql) else '00000'))
                if state:
                    catalog.append((sql, state))
        version, rows = oracle(db, library, [sql for sql, _ in spellings])
        for sql, expected in spellings:
            assert rows[sql] == expected, (sql, rows[sql], expected)
        for sql, state in catalog:
            schema, native, relations, namespace = observe(db, sql)
            assert native == state, (sql, native, state)
            path.write_text(json.dumps(schema))
            for tier in ('contract', 'checked'):
                proc = invoke(args.exe, ['--assurance', tier, '--schema', str(path)], sql)
                report = json.loads(proc.stdout)
                status = ('valid' if tier == 'contract' else 'checked') if native == '00000' else (
                    'invalid' if tier == 'contract' else 'rejected')
                assert (report['status'], proc.returncode) == (status, EXIT_CODES[status]), (sql, report)
                if native == '00000':
                    compare(report['outputCatalog'], relations, namespace)
                else:
                    assert report['diagnostic']['code'] == 'postgresql.' + native, (sql, report)
    print(f'PostgreSQL {version}: {len(spellings)} typed source/canonical raw comparisons; '
          f'{len(catalog)} physical-catalog or SQLSTATE observations in each assurance tier, and '
          f'{len(comparisons)} source/canonical native tree equalities.')


if __name__ == '__main__':
    main()
