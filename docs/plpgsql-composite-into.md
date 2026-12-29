# PL/pgSQL SELECT INTO a composite local

Consider the shape of PostgreSQL's `plpgsql.sql` block at line 2686.

```sql
DO $$
DECLARE
    t test_01;
BEGIN
    SELECT 1, 2 INTO t;
    RAISE NOTICE 'ok';
    SELECT 1, 2, 3 INTO t;
END
$$;
```

The upstream table began with three integer columns. Dropping the first left
physical positions 2 and 3. The following input supplies the physical
description from `pg_attribute` and the active error flag.

```json
{
  "tables": [],
  "plpgsqlLocalBinding": {
    "schema": "public",
    "name": "test_01",
    "attributeOids": [0, 23, 23],
    "typmods": [-1, -1, -1],
    "dropped": [true, false, false],
    "strictMultiAssignment": true
  }
}
```

The first assignment fills the live columns with 1 and 2. The second has
one extra source column, so the report gives `failedWrite` 2 and SQLSTATE
`42804`. Turning off the flag allows both assignments and ignores the extra
column. With a boolean in the last live field, converting 2 fails with
`22P02` on the first assignment. The report gives `failedAttribute` 3.

## Choosing a descriptor

* The physical binding requires the complete OID and typmod arrays. Provide
  `dropped` exactly when the row has dropped fields. A dropped field has a
  zero OID and can retain its previous typmod. The report uses one-based
  physical positions and sets `numbering` to `physical`.
* A row resolved from `tables` or `plpgsqlCompositeTypes` uses the catalog's
  ordered live columns. Supply `plpgsqlStrictMultiAssignment` to enable the
  error flag. Its default is false. The report gives one-based positions
  among the live columns and sets `numbering` to `live`. The same resolution
  applies to a local declared with `%ROWTYPE`. A qualified reference can
  bind a row hidden from unqualified lookup.

The [earlier local rules](plpgsql-local-bindings.md) still handle integer
descriptors where only the width is needed. Existing decisions by the
ordinary row checker remain in place.

## Execution and evidence

The new `compositeInto` judgment assumes successful compilation against the
supplied descriptor. It leaves `inlineCompilation` separate. A missing
type can prevent execution in an initial database. Each item of
`assignments` records FOUND and the ordered row after a completed write.
The trace ends before a failed write. Local values in the trace are
observations during execution and do not survive a failed block.

`INTO STRICT` raises `P0002` when the SELECT yields no row. Otherwise a
missing row assigns NULL to every field without checking the expression
conversions or the width. With a row present, fields convert from left to
right. Only then does `strict_multi_assignment` check for a surplus or
shortage. Permissive assignment pads missing fields with NULL.

The [Lean checker](../SQLean/PLpgSQL/CompositeInto.lean) proves equivalence
between the transfer algorithm and its inductive rules, successful row
width, failure location, skipping dropped fields, precedence of conversion
errors and interruption at the first failure. The fragment covers one
uninitialized local, up to 32 simple statements including plain notices,
and up to 128 expressions per SELECT. Expressions are integer, boolean,
text and NULL literals. A literal boolean or NULL can filter the row.
The live targets are integer types, boolean, text, varchar and supported
fixed-width character types, with widths up to 4,096. A missing binding,
unknown type or unsupported expression yields no new decision.

[Lean tests](../Tests/PLpgSQLCompositeInto.lean) check the transfer and
stopping rules. The [PostgreSQL 16.15 comparison](../scripts/check_plpgsql_composite_into_cli.py)
executes the source and canonical SQL, then adds notices to observe
each completed assignment. On a conversion failure it replaces suffixes
with NULL to locate the first failing field. It checks both assurance
modes and typed script output. The previous binary must defer every new
decision with `--baseline`.

The paired replay covers 732 previously deferred block and binding
combinations. Of these, 96 use the two original blocks at lines 2686 and
2696. The other 636 vary the SELECT list, WHERE predicate, INTO STRICT
or declaration. Source and canonical forms count together.

| Supplied description | Accepted | Rejected |
| --- | ---: | ---: |
| Physical attributes | 163 | 365 |
| Live table or composite columns | 42 | 162 |
| Total | 205 | 527 |

Twelve prior integer descriptor successes remain valid. Fifteen malformed
or incomplete inputs remain unsupported. The replay adds no initial
database assumptions about the existence of `test_01`.
