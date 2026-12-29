# PL/pgSQL destinations in nested blocks

Consider two initialized records with the same name and the same field.
The block label on the destination determines which value changes.

```sql
CREATE FUNCTION scope_probe() RETURNS TABLE (iv int, ov int, ix int, ox int)
LANGUAGE plpgsql AS $$
<<src>>
DECLARE
  v int := 10;
  r record;
  cur SCROLL CURSOR FOR SELECT 104 AS n;
BEGIN
  SELECT 11 AS x INTO r;
  DECLARE
    v int := 20;
    r record;
  BEGIN
    SELECT 21 AS x INTO r;
    SELECT 102 INTO STRICT src.r.x;
    RETURN QUERY SELECT v, src.v, r.x, src.r.x;
  END;
END src
$$;
```

PostgreSQL returns `(20, 10, 21, 102)`. Changing the destination to
`r.x` yields `(20, 10, 102, 11)`. With `{"tables":[]}`, both bodies
are valid. Registration still requires the namespace, signature and
validator state. The typed CLI puts this separate judgment on the
outside and the body result in `static.bodyAssurance`. The direct
assurance API reports the body first and includes `creationAssurance`.

The [parser](../SQLean/AdvancedParser.lean) keeps all three components
of `src.r.x` together before parsing the SQL operand. This matters for
`RETURNING val INTO STRICT src.r.x`. The [previous replay](corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/frontier/README.md)
shows how moving `.x` onto `val` changes the meaning even when the
rendered SQL reproduces the original AST.

## What the body checker proves

The [Lean specification](../SQLean/PLScopedDestinations/Spec.lean)
binds each destination and each final projection to an inner or outer
declaration. The owner, variable name and optional field appear in the
ordered `writes` and `reads` lists in `scopedDestinations`. The example
writes to `{"owner":"outer","name":"r","field":"x"}`. A two-part
reference like `src.v` can instead name an outer scalar.

The certificate checks that these fields belong to the initialized
record on the selected declaration. The checker uses distinct names
for the four storage locations and requires an existing routine
certificate on the resulting program. The proofs show that the plan
is determined by the input, that a qualified field belongs to the
labelled record, and that the missing-relation and missing-field
refutations exclude such a certificate.

To isolate a missing record field, the checker builds a second version
of the projected body. It adds the missing integer field to the
initializer of the record that owns it, keeping the operation and final
reads intact. It requires a routine certificate on that version before
attributing the rejection to the missing field. A separate error that
still prevents certification leaves that judgment open. The extra
initializer exists only in this proof.

The [checker](../SQLean/PLScopedDestinations/Checker.lean) handles one
labelled outer block and one inner declaration scope, each with an
integer scalar and an initialized record. The covered programs perform
a supported operation and return integer columns in a final query.
The examples include assignments, SELECT INTO, EXECUTE, FETCH,
UPDATE RETURNING, a data-modifying CTE, current and stacked diagnostics,
a dynamic FOR and FOREACH.

The result assumes ordinary tables, stock operators and types, sufficient
privileges, fixed record layouts and `plpgsql.variable_conflict=error`.
It leaves actual row counts, STRICT cardinality, triggers, constraints,
data-dependent failures and concurrent changes to execution. The tests
below check the observed results and error order in those examples.

## PostgreSQL 16.15 comparison

The [gate](../scripts/check_plpgsql_scoped_destinations_cli.py)
uses both spellings of each function, both assurance levels and two
catalogs. An ordinary role creates and invokes each function inside
a rollback transaction. The gate checks returned values, stored rows,
creation versus invocation errors and rollback. The matched catalog
has one visible `public.cache(id int NOT NULL, val int NOT NULL)` with
one row `(1, 0)`. The empty catalog removes that table.

| Input set | Matched valid | Matched invalid | Empty valid | Empty invalid |
| --- | ---: | ---: | ---: | ---: |
| Original 40 functions | 40 | 0 | 32 | 8 |
| 20 writes to the correct record | 20 | 0 | 16 | 4 |
| 20 writes to a field on the other record | 0 | 20 | 0 | 20 |
| 4 reads from the wrong record | 0 | 4 | 0 | 4 |
| 8 ordered pairs of destinations | 8 | 0 | 4 | 4 |
| All 92 functions | 68 | 24 | 52 | 40 |

In the controls the outer record has fields `common_f, far_f` and
the inner record has `near_f, common_f`. A write to `rec.far_f` or
`frame.rec.near_f` fails on invocation with `42703`. With no table,
all 20 UPDATE and CTE cases fail with `42P01`, including four where
the destination also refers to a missing field. The other 20 failing
cases in that environment still produce `42703`.

The preceding parser returned 72 typed trees for these 92 inputs.
Ten rendered functions had a different native outcome with the table
present. Eight failed at invocation and two at creation. The gate
preserves the prior reports and separately checks the corrected
trees, body judgments and unchanged registration reports.

```sh
python3 scripts/check_plpgsql_scoped_destinations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_scoped_destinations_cli.py --local-bin "$PG_BIN" --binary "$PRIOR" --baseline
```
