# Identity sequence options in CREATE TABLE

```sql
CREATE TABLE t (
  x integer GENERATED ALWAYS AS IDENTITY
    (SEQUENCE NAME t_s START WITH 4 RESTART WITH 5
     MINVALUE 2 MAXVALUE 6 CACHE 3 CYCLE UNLOGGED)
);
```

PostgreSQL stores a start of 4 and generates 5 on the first insert.
The table owns the sequence through column `x`. Here the table is
permanent and the sequence is unlogged.

## What the parser records

The [typed syntax](../SQLean/AdvancedSyntax.lean) keeps the written
option list in order, including repeated keys. The [parser](../SQLean/AdvancedParser.lean)
distinguishes a missing bound from an explicit `NO MINVALUE` or
`NO MAXVALUE`. It also distinguishes a bare `RESTART` from a numbered
one. Retaining the numeric spelling for a fractional parameter lets
the checker explain an integer conversion error. The renderer quotes
sequence names one component at a time.

## What a positive judgment establishes

The [storage rule](../SQLean/DDLContract/StorageProperties.lean) uses
the identity column's integer width to compute the sequence parameters.
It requires a vacant exact name in the table's schema. A qualified name
must agree with that schema. The internal dependency uses PostgreSQL's
code `i`. The optional `settings` record supplies the first value, cache
size, cycle flag and persistence when a restart changes the first value,
the cache or cycle policy differs from its default, or persistence is
explicit. Otherwise the first value equals the stored start, the cache
size is one, cycling is off and persistence follows the table.

The Lean theorem `identitySequence_parameters` proves that a successful
projection has distinct option keys, legal parameters, the requested
column and internal dependency, and the computed start, increment and
bounds. The [Lean tests](../Tests/IdentitySequenceOptions.lean) and
[native replay](../scripts/check_identity_sequence_options_cli.py)
exercise the parser and stored fields. They do not prove a correspondence
theorem for PostgreSQL's execution of arbitrary sequence operations.

## Error order and limits

For a fresh table with one isolated identity declaration, the
[registration check](../SQLean/DDLContract/TableStorageSpec.lean)
can reject duplicate keys or an explicit `AS` type with `42601`, a
non-integer spelling with `22P02`, a signed 64-bit overflow with `22003`,
and illegal sequence parameters with `22023`. It withholds these answers
when other checks could change which error PostgreSQL reports first.
The three deferred initial cases exercise a missing schema, a named
owner requiring a relation lookup and a sequence name equal to the
table name.

The [84 cases](corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/identity-sequence-options.json)
include 22 accepted options or combinations for each of `smallint`,
`integer` and `bigint`. PostgreSQL runs both spellings as an ordinary
role inside rollback transactions. The test compares ownership,
parameters and the first generated value for the successful commands.

| Catalog supplied | Positive | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| Initial database | 66 | 15 | 3 |
| Empty table list only | 66 | 0 | 18 |

Run with psycopg 3 and PostgreSQL 16.15 binaries in `$PG_BIN`.

```sh
python3 scripts/check_identity_sequence_options_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/identity-sequence-options.json
```
