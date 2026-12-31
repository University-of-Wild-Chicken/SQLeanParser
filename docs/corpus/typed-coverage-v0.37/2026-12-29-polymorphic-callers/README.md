# Calling installed polymorphic routines

PostgreSQL 16.15 can bind the same function at different types in one
SELECT. For example, with the definition of `polyf` from
[polymorphism.sql](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L6),
the two columns below have types `integer` and `numeric`.

```sql
SELECT polyf(42) AS int, polyf(4.5) AS num;
```

Use the SELECT as the input statement and supply this schema with
`--postgres-typed --schema`. The registry contains the installed
definition. The query supplies the two calls.

```json
{
  "tables": [],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.polyf(x anyelement) RETURNS anyelement AS $$ SELECT x + 1 $$ LANGUAGE sql"
    ]
  }
}
```

The [target checker](../../../../SQLean/RoutineContract/RegisteredTargets.lean)
verifies the stored program and the visible candidate at each position.
Each call gets its own concrete input types, null handling and body
judgment. Argument binding precedes body analysis. In
`SELECT polyf(TRUE), polyf(NULL)` the second input lacks a determining
type (42804). Replacing NULL with 2 allows binding to finish and exposes
the missing Boolean addition operator (42883).

The [range checker](../../../../SQLean/RoutineContract/RegisteredRange.lean)
keeps the record descriptor used by the body separate from the names and
ordinality visible to the SELECT. The
[procedure checker](../../../../SQLean/RoutineContract/RegisteredProcedure.lean)
uses all written slots for lookup, passes only inputs into the body and
returns the OUT and INOUT columns in declaration order.

## Standalone statements

The [inventory](registered-caller-population.json) counts each distinct
pair of submitted SQL and complete supplied registry once. Canonical
renderings and assurance levels are cross-checks. All 2,467 pairs were
unsupported by the preceding binary. They cover 1,937 distinct SQL texts.

| Population | Distinct pairs added | Valid | Invalid |
| --- | ---: | ---: | ---: |
| [SQL target lists](registered-sql-targets.json) | 1,343 | 860 | 483 |
| [SQL functions in FROM and record projections](registered-ranges.json) | 935 | 396 | 539 |
| [Unqualified and qualified invocation examples](registered-invocations.json) | 56 | 54 | 2 |
| [Generated SQL and PL/pgSQL callers](registered-polymorphic-callers.json) | 130 | 70 | 60 |
| [Additional upstream PL/pgSQL examples](polymorphic-target-callers.json) | 3 | 3 | 0 |
| **Total** | **2,467** | **1,383** | **1,084** |

Three of the six upstream callers already occur in the SQL target
lists. The invocation examples contain two duplicate occurrences.
The range group includes 489 declared results, 418 anonymous records
and 28 inferred records. Native checks cover both spellings, ordered
column descriptors and error outcomes. Two missing-relation cases
report `relation_binding` and match native 42P01. Two statically valid
PL/pgSQL calls overflow at execution (22003).

## Invocations submitted with CREATE

These checks use a different API input and are reported separately.
[Six upstream pairs](polymorphic-target-callers.json) now pass at
both assurance levels. All three SQL invocations already passed without
a validator snapshot. The three PL/pgSQL invocations used to remain
open after creation. All six now have matching registration and body
evidence when the validator snapshot is provided.

The [generated matrix](registered-polymorphic-callers.json) also
resolves 67 PL/pgSQL invocations, 36 valid and 31 invalid. It retains
all 63 SQL decisions and checks the PL/pgSQL results again without the
validator snapshot. Four controls with competing possible body errors
remain undecided. Fourteen registration controls check missing, stale,
disabled or incompatible caller evidence. The standalone invocation
suite checks 24 further boundaries.

The checker requires a supported program and a unique registry match
for the selected name. Mixed routine names, competing candidates and
unmodeled execution effects still require separate rules. These
populations do not measure every possible PostgreSQL statement.
The [empty-table replay](supplied-statements.json) preserves all 37,385
prior outcomes under its separate catalog assumptions.

## Reproduction

Run the six consecutive commands starting with
`audit_polymorphic_target_callers.py --local-bin ... --require-decisions`
in the [integration workflow](../../../../.github/workflows/ci.yml).
The [population checker](../../../../scripts/check_registered_caller_population.py)
reconstructs the caller keys and checks the overlap, input inventories,
driver versions and PostgreSQL and parser identities before counting.
The [verification record](verification.json) identifies the local
source files, executable hashes, regression checks and cleanup replay.
