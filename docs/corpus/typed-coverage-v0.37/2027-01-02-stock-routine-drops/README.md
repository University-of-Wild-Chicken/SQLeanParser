# DROP FUNCTION and DROP PROCEDURE with stock input types

PostgreSQL looks up the exact stored input types for DROP.
A built-in with the same name can have a different signature. For example, the built-in `concat` has one
variadic `"any"` parameter, OID 2276. The regression query asks to drop
`concat(text, anyarray)`, whose input vector is [25, 2277]. It gets
`42883`. Dropping the actual built-in fails with `2BP01`.

The [Lean rule](../../../../SQLean/SuppliedStockRemoval.lean) accepts
a single function or procedure with a supported signature, a stock pg_catalog
and an explicitly empty public routine registry. It resolves each type
with two catalogs and requires agreement. The registry proof rules out
a public homonym. The lookup proof rules out an exact built-in match.
With IF EXISTS, the proof carries the unchanged registry forward.
Otherwise it excludes every successful deletion transition.

## Upstream population

The [driver](../../../../scripts/check_supplied_stock_drop_cli.py)
selects all 354 canonical DROP FUNCTION, PROCEDURE and ROUTINE statements
from 37,385 PostgreSQL-accepted vendored statements. The 64 new decisions cover
52 polymorphic signatures, eight other stock signatures and four
additional signatures with explicit argument modes. There are
34 `dropRoutine` and 30 `routineRemoval` ASTs in the group. Each now returns `42883` in both
closed registry contexts. The other 290 static reports in each
context match the [previous executable](drop-before.json).

| Tables with explicitly empty public registry | Valid | Invalid before → after | Deferred before → after |
| --- | ---: | ---: | ---: |
| Empty | 11 | 267 → 331 | 76 → 12 |
| Nine supplied tables | 11 | 268 → 332 | 75 → 11 |

The [prior](prior-sweep.json) and [current](final-sweep.json) full
comparisons also replay every canonical rendering and repeat the
comparison with no routine registry. In that different setting,
all 354 empty-table judgments remain conditional and all 354
nine-table judgments still defer. The table list alone cannot settle
whether a named routine is installed. The separate
[572 non-SELECTs](nonselect.json) retain their judgments.

## Argument modes and additional type facts

Only input arguments enter the stored identity. The explicit
`OUT` in `DROP PROCEDURE ptest10(OUT integer, integer, integer)`
leaves the input vector [23, 23]. An INOUT argument contributes one
type. A VARIADIC integer array contributes OID 1007, regardless
of the number of elements a caller might pass.

A [separate comparison](supplied-drop-lookup.json) uses the existing
`objectOwners.closedNames` contract. It checks four of the newly covered
argument-mode cases and all 12 remaining deferrals with an empty
table list. These 12 need information about types and schemas. The two supplied catalogs are
alternatives to the public routine registry. They say which names
are known to be present or absent.

| Complete names for the 16 queries | Missing types | Missing routines | Successful skips |
| --- | ---: | ---: | ---: |
| Seven public type names absent | 10 | 4 | 2 |
| Seven public type names present | 0 | 14 | 2 |

The [prior lookup](lookup-before.json) and this replay use the same
controlled catalogs. The test creates enums, composite types and domains, including an enum named `hstore`. It does not load
the hstore extension. Removing IF EXISTS exposes `42704` for an
unknown type and `3F000` for an unknown schema. Removing all closed
type and schema names leaves every lookup in this comparison deferred.

## Additional checks

The [native comparison](supplied-stock-drop.json) checks both SQL
spellings and both assurance levels. The 64 generated IF EXISTS
variants skip deletion in both closed registry contexts. The
generated cases are separate from the upstream counts. The closed-name
comparison adds 72 PostgreSQL checks, 216 typed forms and 432 direct
assurance calls, including the two unguarded controls.

The comparison covers 1,226 typed forms, 1,376 direct assurance calls
and 744 PostgreSQL checks. The latter include separate installations
of the overloads described above. PostgreSQL drops only the two-input
procedure when OUT is explicit. Omitting modes with both candidates
present gives `42725`. An installed overload is outside the empty
registry contract.

All 79 [integration checks](verification.json) passed, followed by
14 repeats after cleanup. The four regenerated reports matched
byte for byte. The final scan found no Lean intermediates.
