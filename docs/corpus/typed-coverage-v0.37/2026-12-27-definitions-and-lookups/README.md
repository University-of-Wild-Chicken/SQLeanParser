# PostgreSQL 16.15 definitions, expressions and catalog lookups

The local parser `aad5966d` gives a static decision for **all 37,385
distinct upstream statements accepted by PostgreSQL** when given
`{"tables":[]}`. This closes the last 324 deferrals in the
[previous upstream replay](../2026-12-27-catalog-and-privileges/README.md).
It leaves open other programs, catalogs and invocation contexts.

| Upstream statements | Previous parser `8413eb87` | Current parser `aad5966d` | Change |
| --- | ---: | ---: | ---: |
| Valid | 15,786 | 15,881 | +95 |
| Invalid | 21,275 | 21,504 | +229 |
| Deferred | 324 | 0 | −324 |
| Decided | 37,061 | 37,385 | +324 |

A statement can parse successfully and still refer to a missing type or
violate a transaction rule. For example, a standalone
`DECLARE c CURSOR FOR SELECT 1` needs an open transaction on the assumed
idle connection. PostgreSQL reports `25P01`. Each new result lists the
additional assumptions in `externalConditions`. An empty table list
alone cannot establish the contents of a function registry or the
privileges of a role.

The [paired comparison](supplied-statements.json) found no changes to
the status, first diagnostic, result columns or collations of the other
37,061 accepted statements. The [deferred index](remaining-by-node.tsv)
has no data rows. Without a schema argument the independent fresh
database profile still yields 9,570 valid and 27,815 invalid results.
The two profiles agree on status and first error code for each of
the 324 newly decided statements. They differ on other statements.

## Native comparisons

Each row below links to the rule and its replay on PostgreSQL 16.15.
The tests compare original and canonical SQL and check the new
decision against the native outcome under the specified conditions.
The generated columns count a separate set of default-mode scripts.

| Rule | Upstream valid | Upstream invalid | Generated valid | Generated invalid | Native evidence |
| --- | ---: | ---: | ---: | ---: | --- |
| [Expressions and operators](../../../expression-resolution.md) | 27 | 106 | 0 | 0 | [Resolution order](expression-resolution.json) |
| [Standalone definitions](../../../standalone-definitions.md) | 23 | 44 | 3 | 4 | [Aggregates, operators and types](standalone-definitions.json) |
| [Schemas and query destinations](../../../schema-materialization.md) | 36 | 16 | 44 | 11 | [Created objects](schema-materialization.json) |
| [SQL definitions and inline PL/pgSQL](../../../body-lookup.md) | 1 | 28 | 0 | 1 | [Registration and first use](body-lookup.json) |
| [Cursor declarations](../../../cursor-declaration.md) | 5 | 8 | 1 | 29 | [Portal state](cursor-declaration.json) |
| [System catalog protection](../../../system-protection.md) | 0 | 12 | 0 | 0 | [Ownership and identity](system-protection.json) |
| [Object visibility](../../../object-visibility.md) | 0 | 10 | 2 | 25 | [Lookup and warnings](object-visibility.json) |
| [Maintenance lookups](../../../maintenance-lookup.md) | 3 | 5 | 4 | 21 | [Object state](maintenance-lookup.json) |
| Total | 95 | 229 | 54 | 91 | |

## Routine bodies

These counts use source occurrences. Definitions can repeat, and their
outer statements can also appear in the upstream comparison. The two
psql template blocks in the PL/pgSQL report are tracked separately
from the direct definitions below.

| Population and catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL, explicit empty table list | 291 | 143 | 0 |
| 434 SQL, initial database | 163 | 181 | 90 |
| 585 PL/pgSQL, explicit empty table list | 232 | 172 | 181 |
| 585 PL/pgSQL, initial database | 311 | 226 | 48 |

Of the last 27 deferred SQL occurrences, one succeeds and 26 fail.
They include a repeated definition and a psql-expanded statement.
The [194-definition subset](../../../sql-supplied-signatures.md) has
132 valid and 62 invalid results. A successful registration can still
lead to a failure on invocation. For example, validation can accept
a function whose body grants a role that first use cannot find.

Four inline PL/pgSQL blocks now have first-use errors. Their registration
or compilation results did not change. The [181 deferred occurrences](remaining-plpgsql.tsv)
represent 179 distinct SQL texts. The two largest groups concern trigger
control flow (34) and trigger fields (23). The index includes a source
path, character offsets with an exclusive end and the SQL hash.

## Syntax and generated inputs

The pinned PostgreSQL source is `f0595c3d839debdb140903621c1b44a4f4d86256`.
Of 37,807 distinct SQL slices from 286 files, all 37,385 native successes
have typed trees. The raw trees agree for all 34,147 comparable canonical
forms. Generated native successes exercise 3,200 of the 3,283 reachable
source productions. Upstream inputs and additional controls raise that
to 3,273. These observations do not prove coverage of every combination
of productions.

The [six-mode replay](production-pairs.json) contains 18,429 inputs.
With `{"tables":[],"rawModeVariables":[]}`, the 6,204 nonempty accepted
default-mode scripts yield 1,786 valid, 4,153 invalid and
[265 deferred](remaining-generated.tsv). Three further scripts are empty.
The [145 new decisions](generated-scripts.json) leave 6,059 results
unchanged. Of the remaining scripts, 101 require an object address,
34 a security label provider and 32 table facts. The separate type-name
mode still defers 349 of 462 accepted fragments under the supplied
profile. Its stock type namespace gives 106 valid and 356 invalid results.

## Reproduction

The [verification record](verification.json) identifies the local
executables, test sources and report hashes. The checkout includes
uncommitted work. Use both recorded parser builds to compare the
same inputs with the [static audit](../../../../scripts/audit_supplied_statements.py).
Set `PRIOR` to the previous executable, `VENDORED` to the vendored
statement report from this source revision and `PG_BIN` to the
PostgreSQL 16.15 binary directory.

```sh
python3 scripts/audit_supplied_statements.py --binary .lake/build/bin/sqlean \
  --baseline "$PRIOR" --vendored-report "$VENDORED" --report-json supplied.json
python3 scripts/check_postgresql_production_pairs_cli.py --local-bin "$PG_BIN" \
  --report-json production-pairs.json
python3 scripts/check_body_lookup_cli.py --binary "$PRIOR" --baseline --local-bin "$PG_BIN"
python3 scripts/check_body_lookup_cli.py --binary .lake/build/bin/sqlean --local-bin "$PG_BIN"
```

The other seven native tests use the same flags. The
[integration workflow](../../../../.github/workflows/ci.yml) lists the
commands for the current parser.

## Local verification

The warning-as-error build completed 2,945 jobs. Both Lean suites, the
trust audit, 1,577 Python unit tests, 89 fixture and review checks and
156 integration checks passed. Some earlier tests still expected
deferrals. They now check the new decisions and preserve the comparisons
for previously decided cases. The verification record includes superseded
attempts, including a routine replay initially pointed at stale input
reports. The final run used the matching parser and body reports.
The fresh database comparison against the December 11 baseline replayed
21,247 inputs. A second audit of the explicit empty table list produced
a byte-identical report.

Cleanup removed 16,190 ignored Lean intermediates (2,671,331,079 bytes).
A subsequent scan found zero. The four retained executables matched
their recorded hashes. The retained parser passed 252 smoke checks and
reproduced all 324 changed judgments in original and canonical SQL.
