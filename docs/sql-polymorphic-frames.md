# SQL array edits, text conversion and indexed records

With an explicit empty table list, the [434-definition replay](sql-declaration-exclusions.md)
now gives a body decision for each of the 90 polymorphic declarations.
The [Lean rule](../SQLean/RoutineContract/SQLPolymorphicFrames.lean)
covers the last 16 under the input conditions below. Both CLI tiers
report `stage = sql-body` and `polymorphicFrames`, which names the scope,
strictness, result mode, input and result shapes, and operations.
Each `invocationAssurance` still records the unresolved caller.
The initial database profile keeps its separate installation judgment
and all 90 conditional invocations.

## Input and result contracts

The proof starts after argument evaluation, type resolution, coercion,
default insertion and variadic packing. It assumes an installed SQL
function, ordinary stock array and element types, unshadowed operations,
compatible collations, and representable sizes and subscripts. It
requires the linked declaration and quoted SELECT to yield a checked
[polymorphic program](../SQLean/RoutineContract/PolymorphicObligation.lean).
The frame retains the dimensions, lower bounds and NULL cells of each
array. The operation determines which parts of that storage it reads.

| Scope | Declarations | Condition and behavior |
| --- | ---: | --- |
| `ordinary-vectors` | 6 | Each array on entry is NULL, empty or one-dimensional. Append and prepend keep an existing lower bound. Creating a vector uses lower bound one. Concatenating two nonempty vectors takes the left bound. |
| `stock-text-conversions` | 8 | The selected output functions and text casts succeed. Joining skips NULL cells in physical row-major order at every rank. Prefixing and quoting use casts to text. |
| `indexed-record` | 2 | The caller supplies exactly two columns, an integer and the resolved element type without modifiers. A scan generates one row per first-dimension subscript. The generated row order is unspecified. |

`Certificate.bypass` derives strict entry from the packed argument
cells. A strict set-returning call with a NULL argument returns no rows.
A strict scalar call returns NULL. An array containing NULL elements
still counts as a present argument. `Certificate.typed` proves that
each emitted row has the resolved result types. `Single.total` gives
the unique row of a SELECT without FROM. For a record scan,
`Records.descriptor` ties the type list to the actual caller.
`Records.atIndex` relates a generated integer and its cell to storage
within int4 bounds. `Records.total` proves the cardinality and column
shapes under any permutation.

## Boundaries observed on PostgreSQL 16.15

- Appending to a matrix can raise `22000`. In the compatible-family
  concatenation, `anyctest(4, ARRAY[[1,2]])` raises `2202E` while
  `anyctest(4, ARRAY[[1],[2]])` returns `{{4},{1},{2}}`. Both lie
  outside the vector input condition.
- Boolean array display uses `t` and `f`. Casting a Boolean to text
  for `quote_nullable` uses `true` and `false`. The logger tests also
  cover doubled apostrophes, escaped backslashes and a NULL argument
  becoming the four characters `NULL` on entry. Omitting the argument
  of `dfunc()` supplies `World`. Supplying `NULL::text` yields NULL.
- The query below returns `(0,NULL)` and `(1,NULL)`. The array has two
  dimensions and the function reads each element with one subscript.
  A missing descriptor produces `42601` and a single column gives
  `42P13`. PostgreSQL can also coerce some wider assignments, such as
  an integer element to text. The proof covers exact descriptors only.

```sql
SELECT *
FROM public.array_to_set('[0:1][2:3]={{1,2},{3,4}}'::int[])
  AS t(i integer, v integer)
ORDER BY i;
```

## Verification

The [gate](../scripts/check_sql_polymorphic_frames_cli.py) lists all
16 zero-based source indices and expected operations in `FRAMES`.
For each source and canonical spelling, it checks both assurance tiers,
the initial and explicit profiles, the typed tree and SQL digests. A
rollback-only native replay checks result type OIDs and cell bytes for
142 successful calls and SQLSTATEs for 11 errors per spelling. The 20
controls cover additional accepted operations, nearby unsupported forms
and richer inputs including resolved argument types. [Lean tests](../Tests/SQLPolymorphicFrames.lean)
exercise the source checks, strict entry, array bounds and escaping.

```sh
python3 scripts/check_sql_polymorphic_frames_cli.py --local-bin /path/to/postgresql-16.15/bin
```

Use `--binary /path/to/candidate` to select a build or
`--baseline --binary /path/to/prior` to verify the prior deferrals.
