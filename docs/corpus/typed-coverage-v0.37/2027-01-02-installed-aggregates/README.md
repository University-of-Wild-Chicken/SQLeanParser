# Installed user-defined aggregates

The [driver](../../../../scripts/check_installed_aggregate_selects_cli.py)
pairs six SELECTs from `aggregates.sql` with the declarations in
`create_aggregate.sql`. Each case supplies the nine public tables,
one aggregate definition and the supporting function registry.
For `sum2` that registry contains the SQL transition function
`public.sum3`. For the other five calls PostgreSQL supplies the
transition functions.

| Call | Output name | Result OID | Result type |
| --- | --- | ---: | --- |
| `newavg(four)` | avg_1 | 1700 | numeric |
| `newsum(four)` | sum_1500 | 23 | integer |
| `newcnt(four)` | cnt_1000 | 20 | bigint |
| `newcnt(*)` | cnt_1000 | 20 | bigint |
| `oldcnt(*)` | cnt_1000 | 20 | bigint |
| `sum2(q1,q2)` | sum2 | 20 | bigint |

The [Lean contract](../../../../SQLean/SuppliedAggregateSelect.lean)
checks the DDL against the available support functions and resolves
columns in the actual table. A one-input aggregate with the
pseudo-type `"any"` differs from the legacy zero-argument
`BASETYPE = 'ANY'` aggregate. Zero-argument calls require a star.
The `installedAggregate` field records both declared and actual
argument OIDs, state and result types, transition function and final
function. The assigned OID of an application function can vary
across clusters. Its qualified name identifies it in the report.

The [earlier reports](aggregate-before.json) and
[paired results](installed-aggregate-selects.json) cover the source
and printed definitions. All 12 installed cases gain descriptors.
All 35 controls keep their earlier results. In particular, calls
requiring implicit widening or other argument specializations
remain outside this rule.

The driver checks 92 native descriptions and 48 executions on
empty and populated tables. It also checks the two overloads of
`newcnt` together in PostgreSQL. The Lean profile uses one aggregate
at a time. It certifies the descriptor, leaving result values and
possible overflow to execution.

## Verification

All 122 integration checks passed, including the 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 31 repeat
checks passed. All 23 repeated JSON reports matched byte for byte.
The [verification record](verification.json) identifies both parser builds,
Lean trust inventory and check sources. The final scan found no Lean
intermediates.
