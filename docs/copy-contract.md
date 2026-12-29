# PostgreSQL 16 COPY

Supply `tables` and `copyState` with the statement schema. The
[contract](../SQLean/CopyContract/Spec.lean) checks the endpoint,
relation or query, ordered columns, privileges, options and any filter.
Both assurance tiers report the transfer descriptor in `copyColumns`
and the normalized format in `copyOptions`. The SQL command itself has
no result columns. Input data, external I/O, triggers and execution-time
constraints remain external.

Each ordinary table in `copyState.relations` needs a matching entry in
`tables`. Supply the generated columns, column privileges, delete access,
row security and positive FREEZE eligibility for this transaction.
The session's database and server read, write and program privileges
determine which endpoints it may request.

## Negative facts

A caller can add `lookup` to `copyState` when it has checked the effective
search path or observed how a heap was created.

```json
{
  "absentNames": ["missing"],
  "notFresh": [["public", "items"]]
}
```

* `absentNames` lists unqualified relation names verified absent along the
  effective search path. The checker rejects duplicates and contradictions
  with visible tables. These facts do not decide qualified names.
* `notFresh` lists ordinary heaps neither created nor truncated in this
  subtransaction. The caller attests there is no earlier snapshot or portal
  conflict. Each pair must match a registered relation with
  `freezeEligible` false. A false flag alone leaves a FREEZE request
  unresolved. A verified non-fresh heap gives `55000` on supported COPY
  FROM FREEZE requests, including valid filters.

Table COPY opens its target before processing format options. For a
direct transfer, filter analysis, requested-column and privilege checks
also precede the option decoder. The checker resolves each requested
column in order. A duplicate can precede an unknown column, including
in a forced-column list. Query COPY processes options before looking
up an unqualified mutation target or a direct SELECT source. Thus a bad
option combined with a known missing relation can give `42P01` for a
table and `42601` for a query. The Lean theorems
`preparation_excludes` and `freeze_excludes` rule out certificates for
the respective failed premises.

## Native comparisons

The [protocol replay](../scripts/check_copy_production_pairs_cli.py)
uses a private PostgreSQL 16.15 cluster, a role without server-file or
program privileges and explicit schema metadata. With only `{"tables":[]}`,
the [compact rules](copy-prerequisites.md#generated-commands) decide all
66 generated statements. Of those, 64 use
the client protocol. The other two name server files and receive
static permission checks only. The replay never opens files or runs
programs through COPY.

| Supplied catalog | Generated protocol valid | Generated protocol invalid | Controls valid | Controls invalid |
|---|---:|---:|---:|---:|
| Existing heap | 14 | 50 | 12 | 37 |
| Truncated in the current transaction | 15 | 49 | 19 | 30 |
| Target absent | 3 | 61 | 2 | 47 |
| INSERT revoked, selected subset | 0 | 7 | 2 | 5 |

The first three rows each use the same 64 generated and 49 control
pairs. The fourth repeats 14 selected pairs. Each pair checks typed
round trips and both assurance tiers. Independent PostgreSQL transactions
compare original and canonical SQLSTATEs, transfer bytes and resulting
table rows. The fixture also checks missing and inconsistent facts.

```sh
python3 scripts/check_copy_production_pairs_cli.py --local-bin /usr/lib/postgresql/16/bin
```

## Written mutations

`COPY ( … ) TO STDOUT` accepts the extended mutation tree used for
grouped assignments, field and array targets, ON CONFLICT and writable
WITH clauses. The typed AST uses `CopySubject.mutation` when the compact
subject cannot represent the command. Older subjects keep their original
shape. A query COPY still checks its options, endpoint and returned
column names. The command itself has an empty SQL result descriptor.

```sql
COPY (
  WITH v(i) AS (VALUES (1))
  INSERT INTO dst(id) SELECT i FROM v WHERE true
  ON CONFLICT(id) DO UPDATE SET (c.x, a[1].x) = (SELECT 2, 3)
  RETURNING (c).x, (a[1]).x
) TO STDOUT;
```

Given `CREATE TYPE cell AS (x int)`, a table
`dst(id int PRIMARY KEY, c cell, a cell[])` and an existing row with
`id = 1`, the transfer has two nullable `int32` fields named `x`. The
client receives `2`, a tab, `3` and a newline. The returned values depend
on the stored data. Without the primary key or a matching unique index,
PostgreSQL cannot infer this conflict arbiter.

The [ordinary rule](../SQLean/CopyContract/Spec.lean) requires a
[mutation derivation](../SQLean/MutationTreeContract/Spec.lean), a bound
physical write target when present and a row-producing outer command.
A modifying CTE without its own RETURNING can still be part of a command
that produces rows. The grant rule for written trees requires complete
SELECT, INSERT, UPDATE and DELETE access to the supplied ordinary tables,
without generated columns or active row security. Incomplete grants
can leave a valid command unsupported. Identity columns, rewrite rules,
cursor position and inheritance expansion require separate facts.

For a named composite, supply `plpgsqlCompositeTypes` alongside `tables`
and `copyState`. The [field rule](../SQLean/CopyContract/FieldSpec.lean)
resolves an unqualified or schema-qualified target, follows field and
array steps in descriptor order, and checks assignment widths, index
expressions and scalar conversions. The supported INSERT input is a single
VALUES row or, for ON CONFLICT, a simple SELECT over literal VALUES
bindings. The conflict rule keeps that input and the original arbiter for
a separate INSERT derivation. It checks the DO UPDATE assignments and
RETURNING against the full destination descriptor. Whole-row writes can
use a row constructor or an array of explicitly cast rows. The checker
retains group boundaries in the typed tree even when it checks the scalar
writes individually.

The field rule handles constant writes and literal array indices. Reads
from `EXCLUDED` or the current row on the right-hand side, additional
UPDATE sources, conditional updates and more general conversions can
remain unsupported. The [checker](../SQLean/CopyContract/FieldChecker.lean)
also requires declared conflict keys to be immediate, unconditional
unique indexes. Omitted descriptors never establish a missing attribute.
The [closed target rule](copy-prerequisites.md#missing-targets-and-query-sources)
can still disprove a transfer when the relation itself is absent.

The [native gate](../scripts/check_copy_mutation_targets_cli.py) replays
all 12 COPY commands from the [grouped assignment probe](corpus/typed-coverage-v0.37/2026-12-22-field-targets/grouped/results.json).
Ten previously lacked typed trees and the two compact controls lacked
descriptor-aware judgments. Both assurance modes check both SQL spellings.
The local PostgreSQL 16.15 cluster rolls back each execution and compares
the exact client bytes or SQLSTATE. The 30 additional inputs exercise
ordinary and composite targets, option errors and unsupported boundaries.
The 69 generated and 267 vendored COPY spellings have separate preservation
checks. They never run on the server in this gate.

```sh
python3 scripts/check_copy_mutation_targets_cli.py --local-bin /usr/lib/postgresql/16/bin
```
