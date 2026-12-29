# Polymorphic PL/pgSQL functions in FROM

With an installed polymorphic PL/pgSQL function, supply the caller in `routineNamedCall` alongside `"tables":[]`. The declaration is the parser input. The [entry certificate](../SQLean/PLpgSQL/PolymorphicEntry.lean) must recognize its signature, properties and program. The caller selects all columns of a single schema-qualified function, with optional aliases, LATERAL, ROWS FROM and WITH ORDINALITY.

For example, consider this declaration.

```sql
CREATE FUNCTION duplic(i anyelement, OUT j anyelement, OUT k anyarray)
LANGUAGE plpgsql AS 'BEGIN j := i; k := ARRAY[j,j]; RETURN; END';
```

A caller can rename the first field while retaining the second OUT name.

```json
{"tables":[],"routineNamedCall":"SELECT * FROM public.duplic(i => NULL::integer) WITH ORDINALITY AS t(first_value)"}
```

The visible columns are `first_value integer`, `k integer[]` and `ordinality bigint`. PostgreSQL returns one row containing NULL, an array of two NULLs and 1. The checker reports the descriptor in `declaredRange.visibleColumns` and keeps the original two fields in `declaredRange.columns`.

## Order of checks

1. [Argument binding](../SQLean/RoutineContract/NamedArguments.lean) uses only the callable inputs. An unknown parameter name fails before PostgreSQL considers a redundant column definition list.
2. [Row resolution](../SQLean/RoutineContract/DeclaredRange.lean) uses the same visible row rules as [SQL functions in FROM](polymorphic-from.md). The body sees declaration order. A descriptor with multiple polymorphic OUT fields can use types observed in written order. If an element seen there lacks an array OID, resolution fails with `42704`. An invalid alias list can fail after this step.
3. A STRICT call with a NULL argument skips the program. For entered programs, `offset_iff` and `offsets_iff` connect the constant integer checks to the scalar and paired addition semantics. A sum outside the selected integer or bigint width raises `22003`. Pushing a scalar into a matrix raises `22000`. A conditional append still needs the first upper bound to be less than the supplied size. A NULL size leaves the array unchanged.
4. `Assigned.returns` uses the program's two OUT assignments to derive a unique row for every admissible frame and family binding. A row whose types disagree with the visible descriptor fails at transfer with `42804`. This diagnosis requires body entry, static body validity and no earlier execution error. A matrix push can therefore fail before a transfer mismatch.

A [WHERE filter](polymorphic-filters.md) can prevent entry into the program. The caller's [ORDER BY and DISTINCT](polymorphic-order.md) must still bind before execution. The contract assumes a single installed candidate, stock PostgreSQL 16.15 types and operations, compatible collations and sufficient resources. It does not simulate general PL/pgSQL execution. The caller must supply the exact invocation. Additional FROM items, unrelated clauses, external type definitions and other programs can require further inputs. An ordinary named SELECT target retains its existing `plpgsql-body` judgment, which leaves runtime values and execution external. The FROM checks include the execution failures above because a transfer error depends on reaching row emission.

## Native comparisons

The [differential test](../scripts/check_plpgsql_range_cli.py) exercises 18 pinned declarations under both original and canonical spellings and both assurance modes. Each pair of declaration and caller counts once. The earlier CLI deferred all 269 pairs with the same supplied input. PostgreSQL 16.15 returned the following results.

| Calls | Accepted | Rejected |
| --- | ---: | ---: |
| 142 named and mixed arguments from the existing invocation tests | 51 | 91 |
| 127 additional calls with explicit range clauses, positional arguments and body checks | 70 | 57 |
| Total | 121 | 148 |

The driver checks planned columns using temporary views for output resolution, transfer and execution failures. It separately checks nine unsupported contexts and two SELECT target controls whose bodies type-check but fail during execution. [Lean tests](../Tests/PLpgSQLRange.lean) cover ordering, width and error precedence. These supplied calls leave the initial-catalog declaration counts unchanged.
