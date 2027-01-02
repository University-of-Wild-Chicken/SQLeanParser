# IN and NOT IN with installed PL/pgSQL functions

The [upstream script](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/expressions.sql#L106)
creates two STABLE identity functions. One accepts an integer and
the other accepts text. Lines 118–133 contain 15 queries that test
the returned values for membership. The
[comparison driver](../../../../scripts/check_identity_membership_cli.py)
supplies the two public definitions to the checker and compares each
result with PostgreSQL 16.15.

The [Lean proof](../../../../SQLean/SuppliedIdentityMembership.lean)
requires an unambiguous public function and checks the routine body
for a direct return of its argument. The function's declared return
type alone gives no value. The argument and each comparison value
must be supported literals of the corresponding type or SQL NULL.
The text rule requires deterministic equality under the default
collation.

A match gives TRUE even when another list element is NULL.
A NULL input or a miss with a NULL in the list gives NULL.
A miss with a complete list of non-NULL elements gives FALSE.
NOT IN inverts only the two Boolean results. The proof relates
each case to the evaluator and derives the exact Boolean column
and its nullability.

## Results

The [prior parser](member-before.json) deferred all 15 queries with
both functions installed. The [current parser](identity-membership.json)
returns four TRUE, three FALSE and eight NULL results. All 13 integer
and two text queries agree with PostgreSQL in source and canonical
SQL. The driver also installs the original definitions, public-qualified
definitions and printed definitions separately. An empty registry
gives a missing function. Replacing the integer function's body with
a constant NULL changes the first query's native result.

Eight additional queries cover signed integer boundaries, repeated
values, text case and whitespace, and explicit casts of NULL.
Repeating queries with reordered, printed or singleton definitions
brings the total to 45 positive query and context pairs. Fifty
controls retain their earlier reports. The comparison includes
230 PostgreSQL query executions and 380 direct assurance checks.

All 48 integration checks passed, including 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 13 repeat
checks passed and all ten repeated JSON reports matched byte for byte.
The repository scan found no remaining Lean intermediates.
