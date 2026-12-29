# PL/pgSQL assignments to fields of array elements

Given an existing table `probe_source(id integer, tag text)`, this block
stores one composite value and then updates a single field.

```sql
DO $$
DECLARE
  a public.probe_source[];
BEGIN
  a[1] := ROW(7, 'kept');
  a[1].id := a[1].id + 1;
  ASSERT a[1].id = 8 AND a[1].tag = 'kept';
END $$;
```

## Typed syntax

The [parser](../SQLean/AdvancedParser.lean) keeps the ordered steps of a
mixed target in `PLProgram.assignPath`. The step order distinguishes
`a[1].id` from `r.ids[1]`. Subscripts retain their expressions and both
bounds of a slice. Existing simple variables, record fields and single
subscript groups keep their earlier AST shapes. The [control flow rules](../SQLean/PLpgSQL/Flow.lean)
continue at the next statement after an assignment. The [routine read check](../SQLean/RoutineContract/Spec.lean)
visits the index expressions as well as the right hand side.

## Static contract

The [declaration rule](../SQLean/PLpgSQL/Spec.lean) resolves the element
name of an uninitialized composite array to a row descriptor. The
descriptor must have unique column names and default collations. Each
field can be null even if the underlying table has a column constraint.
The context tracks the constant flag through aliases and hides the
binding when a nested block reuses its name.

* A point assignment checks one to six integer-compatible indices, rules
  out literal null indices and requires a writable binding. A field after
  a slice is invalid because the slice still denotes an array.
* A whole element can be a compatible row, another element, a row
  constructor or null. A field assignment checks the name and the value
  against its column type. An array-valued field can itself be indexed.
* For a scalar expression such as `a[i].id + 1`, the expression checker
  projects the row descriptor to a qualified array of nullable field
  values and checks the same indices. The projection is internal.
  A reference such as `a.id` cannot use it. Rendering preserves the
  written order of subscripts and fields.

The [checker](../SQLean/PLpgSQL/Checker.lean) can defer on explicit
initializers, whole slices, deeper composite paths, nested array reads
and conversions through type-specific input or output routines.
A whole-array `FOREACH … SLICE` destination can also need the invocation
descriptor. The checker distinguishes this from an undeclared variable.
The [supplied catalog replay](../scripts/check_plpgsql_catalog_bodies_cli.py)
includes the upstream `foreach_test(anyarray)` with a `xy_tuple[]`
destination and a matching descriptor.
A positive body judgment does not establish runtime bounds, actual
non-null indices or the truth of an assertion.

## Reproduction

Run `python3 scripts/check_plpgsql_array_fields_cli.py --local-bin "$PG_BIN"`
with the PostgreSQL 16.15 binary directory. The [comparison](../scripts/check_plpgsql_array_fields_cli.py)
checks both source and rendered SQL, both CLI assurance modes and
the original twenty blocks. It also executes twenty combinations of
quoted identifiers, indices and assignment spellings, 22 scope and
error cases, four nested array writes, ten explicit deferrals, two slice loop targets and two
stored routine calls. Routine creation and body validity are scored
separately. Use `--baseline --binary "$PRIOR"` to reproduce the original
eight typed controls and twelve syntax failures.
