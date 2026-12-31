# SQL procedures, table creation and anonymous PL/pgSQL blocks

The [catalog replay](nonselect.json) adds three valid judgments to the
[previous checkpoint](../2026-12-31-table-as/nonselect.json). Each run
starts from the same [nine public tables](../2026-12-29-installed-targets/pending-tables.json)
without plan or cursor state. The 572 inputs are upstream non-SELECT
statements whose text mentions one of those tables. Positions start at
zero. Only positions 73, 442 and 443 changed in either run.

| Supplied facts | Prior decisions | Decisions | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tables | 428 | 431 | 342 | 89 | 141 |
| Tables and empty public routine registry | 454 | 457 | 342 | 115 | 115 |

## What the certificates cover

**73 · Composite procedure output.** In `create_procedure.sql` line 94,
`ptest4c(INOUT comp int8_tbl)` returns one field called `comp`. Its type
is the public table's row type. The [procedure proof](../../../../SQLean/SuppliedProcedureRow.lean)
checks the single `ROW(1, 2)` result against the two live attributes in
order. It distinguishes assignment from explicit conversion, records
the first bad position and rejects a mismatch with `42846`. The
reported CALL descriptor assumes a compatible argument. Validating
this declaration leaves the supplied routine registry unchanged.

**442 · SQL function with a utility command.** In `select_into.sql`
line 90, `make_table()` stores a quoted `CREATE TABLE AS`. The
[function proof](../../../../SQLean/SuppliedUtilityFunction.lean) binds
the parsed command and query analysis to the SQL validator's stored
text. The utility supplies no scalar result, so declaring an integer
return type fails with `42P13`. For the void version, creation succeeds
even if the destination exists. The invocation judgment applies the
[table creation rule](../../../../SQLean/SuppliedTableAs.lean). Only that
judgment can expose the new table. Supplying the first successful
invocation's exact `outputCatalog` for a second invocation gives
`42P07`. A duplicate column name gives `42701` and too many aliases
give `42601` at invocation.

**443 · Ordered dynamic commands.** In `select_into.sql` line 101, the
anonymous block executes two literal `EXPLAIN ANALYZE` commands. The
[block proof](../../../../SQLean/SuppliedInlinePopulation.lean) checks
each unqualified star projection and threads the resulting table and
namespace through the following commands. A later command can read
a table created earlier in the block. A missing source takes precedence
over a duplicate destination. On failure the report records the command
number, and the rollback theorem excludes a partial output catalog.

These rules assume ordinary public tables, stock PostgreSQL 16.15
language handlers, casts and search path, adequate privileges and a
fresh routine name for definitions. The SQL validator runs with
`check_function_bodies` enabled. Physical placement, data-dependent
execution and concurrent changes remain external. The literal block
rule requires a writable transaction. More general dynamic SQL, other
procedure signatures and richer snapshots retain their existing checks.

## Verification

| PostgreSQL 16.15 replay | Contexts | New valid | New invalid | Retained | Typed checks | Direct checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [SQL procedure](supplied-procedure-row.json) | 57 | 14 | 12 | 31 | 114 | 228 |
| [SQL utility function](supplied-utility-function.json) | 55 | 10 | 11 | 34 | 110 | 220 |
| [PL/pgSQL block](supplied-inline-population.json) | 40 | 12 | 12 | 16 | 80 | 160 |

These 152 contexts include variants and controls. The table counts
the standalone verdict, which can be an invocation failure even when
the script reports valid creation. Each context checks the source and
canonical SQL in the typed parser and both direct assurance tiers.

The [procedure driver](../../../../scripts/check_supplied_procedure_row_cli.py)
compares 26 registrations and 14 successful calls using live row type
OIDs. The [function driver](../../../../scripts/check_supplied_utility_function_cli.py)
checks 38 native cases including repeated calls, stored text, target
columns and seeded rows. The [block driver](../../../../scripts/check_supplied_inline_population_cli.py)
checks 32 native blocks including chained copies, rollback and
`WITH NO DATA`. The drivers also check that richer or incomplete
snapshots preserve their previous behavior.

The [Lean examples](../../../../Tests/SuppliedRelation.lean) exercise
all three proof APIs. The independent [empty table replay](supplied-statements.json)
preserves all 37,385 outcomes. The [verification record](verification.json)
binds the local results to the tested inputs and executable hashes.
