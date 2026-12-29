#!/usr/bin/env python3
"""Compare character field assignments in ordinary row triggers with PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING
from check_plpgsql_trigger_transfer_cli import PINS, sources, verify
from check_procedure_call_cli import canonical

# Each definition appends a 12-character suffix to the indicated NEW field.
SOURCES = {
    1462: ('"S 1".f_brtrig', 'c3', '_trig_update'),
    1915: ('trig_row_before_insupdate', 'f2', ' triggered !'),
    2444: ('br_insert_trigfunc', 'b', ' triggered !'),
}


def cases(suffix):
    # Type, input, operation, timing, expected error, returned field.
    yield 'int', None, 'insert', 'before', None, None
    yield 'int', 23, 'update', 'before', '22P02', None
    yield 'int', -2147483648, 'insert', 'before', '22P02', None
    yield 'int', 2147483647, 'update', 'after', '22P02', None
    yield 'varchar(15)', 'abc', 'insert', 'before', None, 'abc' + suffix
    yield 'varchar(14)', 'abc', 'insert', 'before', '22001', None
    yield 'varchar', 'a ', 'update', 'before', None, 'a ' + suffix
    yield 'varchar(13)', 'a ', 'update', 'before', '22001', None
    yield 'varchar(1)', None, 'insert', 'before', None, None
    yield 'varchar(14)', '界é', 'insert', 'before', None, '界é' + suffix
    yield 'varchar(13)', 'e\u0301', 'update', 'before', '22001', None
    yield 'char(13)', 'a ', 'update', 'before', None, 'a' + suffix
    yield 'char(16)', 'abc', 'insert', 'before', None, 'abc' + suffix + ' '
    yield 'char(12)', '', 'insert', 'before', None, suffix
    yield 'char(13)', '界', 'insert', 'before', None, '界' + suffix
    yield 'char(13)', 'a\u00a0', 'insert', 'before', '22001', None
    yield 'char(1)', None, 'update', 'before', None, None
    yield 'char(15)', ' ab', 'update', 'after', None, ' ab' + suffix
    yield 'char(14)', 'abc', 'update', 'after', '22001', None


def observe(db, sql, name, field, typ, value, operation, timing, error, result, *, notice=None):
    with db.transaction(force_rollback=True):
        db.execute('CREATE SCHEMA "S 1"')
        db.execute(f'CREATE TABLE probe(f1 int, {field} {typ})')
        db.execute(sql)
        # Derive the input image with the actual typmod. For bpchar the
        # stored padding is part of the image, even before concatenation.
        old = None
        if operation == 'update':
            old, = db.execute("INSERT INTO probe VALUES (1, '1') RETURNING row_to_json(probe)").fetchone()
        entry, = db.execute(f"SELECT row_to_json(p) FROM (SELECT 1 AS f1, %s::{typ} AS {field}) p",
                            (value,)).fetchone()
        db.execute(f"CREATE TRIGGER tg {timing} {operation} ON probe FOR EACH ROW EXECUTE FUNCTION {name}()")
        binding = dict(db.execute(TRIGGER_BINDING).fetchone()[0], arguments=[])
        columns = db.execute("""SELECT attname, atttypid, atttypmod, NOT attnotnull
            FROM pg_attribute WHERE attrelid='public.probe'::regclass AND attnum > 0 ORDER BY attnum""").fetchall()
        family, _, limit = typ.partition('(')
        assert columns == [('f1', 23, -1, True),
                           (field, {'char': 1042, 'pg_catalog.bpchar': 1042, 'varchar': 1043, 'int': 23}[family],
                            int(limit[:-1]) + 4 if limit else -1, True)]
        schema = dict(tables=[dict(schema='public', name='probe', exposeUnqualified=True,
                                   columns=[dict(name='f1', type='int', nullable=True),
                                            dict(name=field, type=typ, nullable=True)])],
                      triggerInvocation=dict(schema='public', table='probe', operation=operation,
                                             timing=timing, rowLevel=True),
                      triggerImages=dict(old=[old['f1'], old[field]] if old else None,
                                         new=[entry['f1'], entry[field]], absentTargets=[]),
                      triggerBinding=binding, triggerDepth=1)
        report = dict(stage='trigger-firing', depth=1, triggerOid=binding['triggerOid'],
                      notices=[], warnings=[], sqlstate=error or '00000')
        action = f'UPDATE probe SET {field}=%s' if old else 'INSERT INTO probe VALUES (1,%s)'
        def capture(diag):
            report['notices'].append(diag.message_primary)

        db.add_notice_handler(capture)
        try:
            effective, = db.execute(action + ' RETURNING row_to_json(probe)', (value,)).fetchone()
        except psycopg.Error as exc:
            assert exc.sqlstate == error and 'at assignment' in exc.diag.context, (sql, typ, value, exc)
        else:
            returned = {'f1': 1, field: result}
            assert not error and effective == (entry if timing == 'after' else returned), (typ, effective)
            report.update(returnedImage='new', returnedRow=returned, effectiveRow=effective)
        finally:
            db.remove_notice_handler(capture)
        assert report['notices'] == ([] if notice is None else [notice]), (typ, value, report)
        return schema, report


# A descriptor can establish a character assignment without knowing its
# value. The I/O conversion back to int4 needs a reached, evaluated string.
INT_ASSIGNMENT = ('unsupported', 'plpgsql_assignment_cast')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin', required=True)
    args = parser.parse_args()
    templates = sources()
    counts = Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / 'trigger.json'
        assert db.execute('SHOW server_encoding').fetchone() == ('UTF8',)
        for line, (name, field, suffix) in SOURCES.items():
            key = ('postgres_fdw', line)
            source = templates[key]
            printed = canonical(source)
            assert hashlib.sha256(printed.encode()).hexdigest() == PINS[key][1]
            for text in (source, printed):
                for case in cases(suffix):
                    schema, report = observe(db, text, name, field, *case)
                    verify(path, key, text, schema, 'firing', report,
                           expected_descriptor=INT_ASSIGNMENT if case[0] == 'int' else None)
                    counts[report['sqlstate']] += 1
                    if case[0] in ('char(16)', 'varchar(15)'):
                        # The image is an existing tuple, not another input
                        # expression that can be padded or truncated to fit.
                        for malformed in ('a' if case[0] == 'char(16)' else 'x' * 16, 3):
                            bad = deepcopy(schema)
                            bad['triggerImages']['new'][1] = malformed
                            verify(path, key, text, bad, 'guard', None)
                            counts['guard'] += 1
        # Discarding excess ASCII spaces succeeds even with a full target.
        name, field, suffix = SOURCES[1462]
        for ending, state in [('  ', None), (' \u00a0', '22001')]:
            source = templates[('postgres_fdw', 1462)].replace(suffix, ending)
            for text in (source, canonical(source)):
                for typ in ('char(2)', 'varchar(2)'):
                    schema, report = observe(db, text, name, field, typ, 'ab', 'insert', 'before', state, 'ab')
                    verify(path, ('derived', 1462), text, schema, 'firing', report)
                    counts[report['sqlstate']] += 1
        # Direct assignment preserves stored bpchar blanks. Converting the
        # same value to text for concatenation drops them even with no suffix.
        for expression, result in [('NEW.c3', 'x  '), ("NEW.c3 || ''", 'x')]:
            source = templates[('postgres_fdw', 1462)].replace(f"NEW.c3 || '{suffix}'", expression)
            for text in (source, canonical(source)):
                schema, report = observe(db, text, name, field, 'pg_catalog.bpchar', 'x  ',
                                         'insert', 'before', None, result)
                verify(path, ('derived', 1462), text, schema, 'firing', report)
                counts[report['sqlstate']] += 1
        # The appended digit is read back through int4 input, including
        # the asymmetric lower and upper boundaries.
        for digit, value, state, result in [('7', 214748364, None, 2147483647),
                                             ('8', 214748364, '22003', None),
                                             ('8', -214748364, None, -2147483648),
                                             ('9', -214748364, '22003', None)]:
            source = templates[('postgres_fdw', 1462)].replace(suffix, digit)
            for text in (source, canonical(source)):
                schema, report = observe(db, text, name, field, 'int', value, 'insert', 'before', state, result)
                verify(path, ('derived', 1462), text, schema, 'firing', report,
                       expected_descriptor=INT_ASSIGNMENT)
                counts[report['sqlstate']] += 1
        # Both comparisons ignore bpchar padding. With varchar, a trailing
        # space is significant. A nonbreaking space also remains significant.
        for line in (607, 630):
            key = ('triggers', line)
            source = templates[key]
            printed = canonical(source)
            assert hashlib.sha256(printed.encode()).hexdigest() == PINS[key][1]
            for text in (source, printed):
                for typ, value, result, changed in [
                    ('pg_catalog.bpchar', '1 ', '1 ', False),
                    ('pg_catalog.bpchar', '1\u00a0', '1\u00a0', True),
                    ('char(3)', '1 ', '1  ', False),
                    ('varchar(3)', '1 ', '1 ', True),
                ]:
                    msg = 'row 1 changed' if changed else 'row 1 not changed'
                    schema, report = observe(db, text, 'mytrigger', 'f2', typ, value, 'update', 'before',
                                             None, result, notice=msg)
                    verify(path, key, text, schema, 'firing', report)
                    counts[report['sqlstate']] += 1
    assert counts == {'00000': 94, '22001': 34, '22P02': 18, '22003': 4, 'guard': 24}, counts
    print('Passed 75 paired trigger firings and 12 paired input guards on PostgreSQL 16.15.')


if __name__ == '__main__':
    main()
