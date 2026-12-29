# WHERE on an installed polymorphic function

The caller uses `routineNamedCall` and a single function in FROM. The
declaration supplies the signature and body. For example, consider
this installed PL/pgSQL function.

```sql
CREATE FUNCTION increment(x anyelement) RETURNS anyelement
LANGUAGE plpgsql AS 'BEGIN RETURN x + 1; END';
```

Supply the call in the schema document.

```json
{"tables":[],"routineNamedCall":"SELECT a FROM public.increment(2147483647) AS t(a) WHERE FALSE"}
```

The integer addition would overflow. The constant false qualification
eliminates this scan before the program runs. The checker returns an
integer column, `rangeFilter.plan = "empty"` and `routineBodySkipped`.
Changing the condition gives the following outcomes.

| WHERE condition | Result | Reason |
| --- | --- | --- |
| `NULL AND a IS NULL` | Empty | Neither possible truth value passes a row |
| `FALSE AND missing` | `42703` | The field must resolve before constant folding |
| `a` | `42804` | WHERE needs a Boolean |
| `a IS NULL` | `22003` | The scan enters the program before testing its row |

## Binding and planning

The [filter contract](../SQLean/RoutineContract/RangeFilters.lean)
uses the same [predicate terms](polymorphic-predicates.md) as the
[SELECT targets](polymorphic-projection.md), including references to
whole rows, fields, aliases and ordinality. It also works with a
[caller-supplied RECORD descriptor](polymorphic-records.md).
The checker resolves the function, binds its descriptor and checks
all targets before WHERE. Target aliases stay out of the input
namespace. A WHERE error takes precedence over the limit of 1,664
projected columns. Both checks precede execution.

A successful WHERE check reports Boolean type and one of three plans.
These describe how the checker handles invocation evidence. The
contract does not predict an exact EXPLAIN tree.

* `scan` applies the invocation checks for an ordinary reference, a
  single test on a reference or a folded TRUE qualification.
* `empty` certifies that no row passes and that the admitted function
  can avoid execution under standard PostgreSQL 16.15 planning. This
  rule covers non-immutable PL/pgSQL programs and volatile SQL functions
  returning a set or anonymous RECORD. A STRICT call with null inputs
  can also skip its body independently of this rule.
* `conditional` checks the body when a more complex qualification or
  potential inlining leaves execution uncertain. A successful invocation
  permits either path. A failure that depends on execution remains
  unsupported.

A volatile scalar SQL function can still be expanded during planning.
For a function returning `anyelement` with body `SELECT true`, calling
it with an integer and `WHERE FALSE` can raise `42P13`. Changing the
return type to `SETOF anyelement` suppresses the error in this example.
The first case stays open. The second is certified empty.
[Ordering and DISTINCT](polymorphic-order.md) still require valid keys
even when WHERE skips the body. General SQL inlining, additional
query clauses, arbitrary expressions, competing
overloads and user-defined types require further evidence.

Lean proves agreement on the parsed term and range namespace, exclusion
of a valid derivation by a refusal, uniqueness of the WHERE failure
code and absence of any earlier target expression failure. The folding
proof covers SQL three-valued operations. It treats a null conjunct
as blocking only where TRUE is required. For every modeled row list,
the `skip_empty` theorem shows that a skipped qualification passes no
rows. The assumptions about PostgreSQL's planner are checked with
native comparisons. The [Lean examples](../Tests/RangeFilters.lean)
also distinguish row null tests from comparisons with NULL.

## PostgreSQL 16.15 comparison

The [replay](../scripts/check_polymorphic_filters_cli.py) checks
distinct declaration and caller pairs at both assurance levels and
under both spellings of each declaration. The previous executable
deferred all 1,938 pairs. The observations include SQLSTATEs, column
names, types and returned rows.

| Declaration source | Declarations | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| Upstream SQL with declared results | 80 | 598 | 878 |
| Upstream PL/pgSQL | 18 | 135 | 195 |
| SQL returning anonymous RECORD | 7 | 49 | 83 |
| Total | 105 | 782 | 1,156 |

The record group includes two upstream declarations and five
additional examples. Of the rejections, 99 arise at function lookup,
109 at range binding, 97 at target resolution, 835 in WHERE and 16
during invocation. These are decisions for supplied callers. They
leave the initial-catalog declaration counts unchanged.
