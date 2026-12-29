# PostgreSQL 16.15 catalog and table rules

**5,190 of 5,239 raw-accepted SQL texts now have static decisions in both
profiles.** The parser already produced typed ASTs for all of them.
This pass resolved [144 texts](resolved.tsv) from the
[previous 193](../2026-12-27-control-statements/additional-comparison.tsv).
The [remaining 49](additional-comparison.tsv) include routine and language
lookup, replication, prepared statements, and query expressions.

## How to read the counts

The [survey](../../../../scripts/audit_additional_statement_inputs.py)
extracts 5,557 distinct SQL strings from constants in 243 test drivers.
The [comparison](additional-comparison.json) verifies the same input
and accepted-text hashes as the [previous pass](../2026-12-27-control-statements/README.md).
The survey sends the strings to PostgreSQL's raw parser without executing
the setup steps from their source tests. The four focused drivers below
check the new rules against a running PostgreSQL 16.15 server.

| Profile | Valid | Invalid | Open | Separate bodies valid | Separate bodies invalid | Open bodies |
|---|---:|---:|---:|---:|---:|---:|
| Fresh database | 1,232 | 3,993 | 14 | 55 | 36 | 0 |
| Explicit empty tables | 1,696 | 3,499 | 44 | 46 | 35 | 0 |

Fresh means no schema argument. The explicit profile supplies
`{"tables":[]}`. Nine SQL texts remain open in both, five only in the
fresh database and 35 only with explicit empty tables. A separate body
judgment refers to registration or first use under stated conditions.
The body judgments in this survey are unchanged. General SQL and PL/pgSQL
bodies can still require other catalog facts or argument bindings.

PostgreSQL's raw parser rejected 318 of the 5,557 strings. SQLean built
typed trees for 70 of those, with the corresponding refutations, rejected
245 at the grammar level and reported three as typed-unavailable. All 318
are excluded from the table. The survey measures these particular strings
and catalog assumptions. It cannot establish language-wide completeness.

## New judgments

Each row counts distinct SQL texts once. The other columns count newly
decided profiles. Forty-four texts gained a judgment in both profiles.

| Previous obligation | Texts | Fresh valid | Fresh invalid | Explicit valid | Explicit invalid |
|---|---:|---:|---:|---:|---:|
| Types, domains, operators and text search | 35 | 3 | 12 | 9 | 14 |
| Object lookup, ownership, renames and schema moves | 33 | 5 | 3 | 15 | 17 |
| Roles, privileges, databases, schemas and foreign objects | 32 | 3 | 14 | 8 | 15 |
| Table declarations | 25 | 8 | 15 | 9 | 10 |
| Query destinations, indexes and locking | 19 | 8 | 10 | 4 | 6 |
| **Total** | **144** | **27** | **54** | **45** | **62** |

The [resolved index](resolved.tsv) records prior and current statuses, first
diagnostics, SQL and AST hashes, canonical spelling hashes, and the hashes
of both static reports. The prior diagnostic identifies the obligation that
prompted each new rule. The richer supplied-state paths retain their own
premises.

### Types and operator lookup

The [definition checks](initial-control-definitions.json) cover 40 source
and canonical pairs including controls. They check type visibility, range
operator classes, domain checks using `cardinality`, exact signatures and
the order of operand resolution. The [rules](../../../../SQLean/InitialCatalog/ControlDefinitions.lean)
use a stock type, function and operator inventory.

Four earlier fresh results changed, including two changes in the explicit
profile. These corrections do not count as newly resolved judgments.

| SQL | Previous fresh result | Current fresh result | Explicit profile |
|---|---|---|---|
| `DROP OPERATOR IF EXISTS ~(missing,int)` | Valid | `2BP01` | Same correction |
| `DROP OPERATOR IF EXISTS +(missing.x,int)` | Valid | `2BP01` | Same correction |
| `DROP OPERATOR IF EXISTS ~(missing,numeric(2000))` | Valid | `22023` | Previously open, now `22023` |
| `DROP OPERATOR otherdb.public.~(int,NONE)` | `42601` | `0A000` | Existing structural rejection |

A missing left type can still select a protected prefix operator. The
right type modifier can also fail before a skip. The third text above
counts once in the new explicit decisions. For the last text the explicit
profile still rejects the postfix form with `operator_object.postfix`.
That structural judgment makes no claim about PostgreSQL's first error.

### Catalog identity and roles

The [address checks](initial-control-addresses.json) verify five renames
that preserve object identity, ten guarded skips and 18 errors. The
[role and foreign object checks](initial-control-principals.json) cover
eight native successes and 24 errors. Earlier conditional results can
use different inventories. For example, a supplied handler assumption
can permit a foreign data wrapper whose handler is absent in the fresh
database. The fresh case reports `42883`.

### Table creation, planning and execution

The [table and query checks](initial-control-tables.json) cover 44 pairs,
including 17 native successes and 27 errors. The [table rules](../../../../SQLean/InitialCatalog/ControlTables.lean)
check guarded creation, missing schemas, partition conditions, generated
columns, storage and self-referencing foreign keys. When several unique
indexes could support a reference, the report gives the assumed order of
their OIDs. Relative ranks suffice. The replay compares the chosen index
with PostgreSQL for four foreign keys on three tables.

The [query rules](../../../../SQLean/InitialCatalog/ControlQueries.lean)
distinguish plain `EXPLAIN`, which plans the query, from `EXPLAIN ANALYZE`,
which executes it and can reject a storage option or an `ON COMMIT` clause.
They also check source errors during table creation, index option syntax
and protection of the system catalog. The replay compares output columns
for derived queries with locking clauses.

## Native observations for the remaining 49

The [native observations](remaining-native.json) give the original SQL,
canonical spelling, SQLSTATE and available output descriptors for each
open text. PostgreSQL accepted 17 and rejected 32 in the initial catalog.
These observations supply expected results for future rules. The 49
remain open in the static counts above.

I repeated the comparison in two isolated PostgreSQL 16.15 clusters
using the [private cluster helper](../../../../scripts/check_initial_database_transitions_cli.py).
Each spelling ran in its own transaction with forced rollback, with
prepared statements cleared before each run. Both spellings agreed on
the recorded fields in both clusters. The 40 previously decided judgments
for these inputs agreed on success or failure. First-error order matters.
For example, both forms of `EXPLAIN CREATE TABLE AS EXECUTE` fail with
`26000` because the prepared statement is absent. The division by zero
in the argument is never evaluated.

## Verification and reproduction

The [verification record](verification.json) identifies the executable,
source changes, PostgreSQL version, Lean toolchain and driver hashes.
The [fixed catalog sample](catalog-comparison.json) retains decisions on
2,801 typed inputs and 27 separate body checks in each profile. The
[utility sample](utility-coverage.json) retains all 169 decisions per profile.
The [explicit empty-table comparison](supplied-statements.json) covers
37,385 raw-accepted upstream statements. These samples can overlap.

From the repository root, set `PG_BIN` to the PostgreSQL 16.15 binary
directory and `PRIOR` to the previous executable identified in the record.

```sh
python3 scripts/audit_additional_statement_inputs.py \
  --local-bin "$PG_BIN" --binary .lake/build/bin/sqlean \
  --prior-binary "$PRIOR" --report-json .lake/additional-comparison.json \
  --index .lake/additional-comparison.tsv --resolved-index .lake/resolved.tsv
for group in addresses definitions principals tables; do
  python3 "scripts/check_initial_control_${group}_cli.py" \
    --local-bin "$PG_BIN" --binary .lake/build/bin/sqlean \
    --report-json ".lake/initial-control-${group}.json"
done
```
