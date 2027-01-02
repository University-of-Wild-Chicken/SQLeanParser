# Grouping or counting the row of an aliased join

The [two upstream SELECTs](../../../../fixtures/factor_sources/sources/postgres/src/test/regress/sql/join.sql#L983)
use a LEFT JOIN. Its right side is itself an inner join with the alias
`t23`. The first query groups by a column of the left table and counts
`t23`. The second groups by `t23` and counts all rows.

On PostgreSQL 16.15 both originals fail at Parse with `XX000` in
`add_nullingrels_if_needed` at `var.c:948`. The server reports
`unsupported join alias expression`. The checker leaves these two
queries deferred. The [557-query replay](regression-tables.json)
therefore retains 51 deferrals with the nine tables alone and three
with an explicitly empty public routine registry. The separate
[572 non-SELECTs](nonselect.json) also retain their prior results.

## When the right side is preserved

With INNER or RIGHT in the outer join, the aliased row is always
present. The [Lean contract](../../../../SQLean/SuppliedJoinRecord.lean)
checks both ON clauses, hides both inner aliases and resolves the key
in the resulting scope. It supplies the ordered fields of the anonymous
record. A bare name must resolve to the whole row. An explicit
`count(t23.*)` still refers to that row when a column has the same name.

The result type of COUNT is non-null bigint. The record itself is
non-null even when it contains NULL fields. RIGHT JOIN can still
make the left table's key nullable. The
[comparison driver](../../../../scripts/check_supplied_join_record_cli.py)
checks those facts separately from the wire descriptors. PostgreSQL
reports OID 2249 for a record without describing its fields there.
The driver executes both SQL spellings on data with NULLs and unmatched
keys to compare the grouped results.

## Comparison

The [prior](joined-before.json) and [current](supplied-join-record.json)
reports cover 58 query and catalog pairs. Of these, 18 gain a typed
decision across 11 generated SQL spellings. Twelve LEFT or FULL cases
retain their deferral after PostgreSQL reports an internal error.
The remaining 28 keep their earlier reports. A separate set of seven
catalog controls includes one acceptance with an explicit empty list
of raw variables. The comparison covers 130 typed statements, 260
direct assurance calls and 62 PostgreSQL probes.

The [verification record](verification.json) lists 59 passing integration
checks, including the 21,247-input static replay. After cleanup,
13 repeats passed and all 12 emitted JSON reports matched byte for
byte. The final scan found no Lean intermediates.
