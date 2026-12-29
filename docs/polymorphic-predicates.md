# Boolean targets over a polymorphic function in FROM

Supply the [function and caller](polymorphic-projection.md) together.
For example, install the following function in the modeled database.

```sql
CREATE FUNCTION flag(x anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1';
```

Pass this caller in the schema document.

```json
{"tables":[],"routineNamedCall":"SELECT a, NOT a AS inverted, t IS UNKNOWN AS missing FROM public.flag(NULL::boolean) AS t(a)"}
```

The function exposes a single Boolean column. Both `a` and the whole
range reference `t` refer to that scalar. The projected columns are

| Name | Type | May be null |
| --- | --- | --- |
| `a` | boolean | Yes |
| `inverted` | boolean | Yes |
| `missing` | boolean | No |

## What the checker establishes

The [predicate judgment](../SQLean/RoutineContract/RangePredicates.lean)
derives a descriptor for each nested operand. Each recognized operand
reconstructs the parsed expression, including its qualifier, negation
and order of arguments.

* `IS NULL`, `IS NOT NULL` and `IS [NOT] DISTINCT FROM` with an
  undecorated NULL on either side return a non-null Boolean for a
  scalar or row. The judgment keeps these tests separate. For a row
  containing both a null and a non-null field, the row can be distinct
  from NULL while failing `IS NOT NULL`.
* `IS [NOT] TRUE`, `IS [NOT] FALSE` and `IS [NOT] UNKNOWN` require a
  Boolean input and always yield a non-null Boolean. A bare NULL can
  take Boolean type here. Alone as an output it resolves to text.
* `NOT`, `AND` and `OR` also require Boolean inputs. The result can
  be nullable when an input is nullable. The checker makes no
  assumptions about runtime short-circuit behavior.

The [projection judgment](../SQLean/RoutineContract/RangeProjection.lean)
checks targets in order. Each logical operator checks the left operand
and its Boolean coercion before the right operand. For example, given
an integer column `k`, `k AND absent IS NULL` fails with `42804`,
while `FALSE AND absent IS NULL` fails with `42703`. An earlier target
alias is invisible in the expression. Range binding precedes both
errors, and target analysis precedes execution of the routine.

Lean proves that each derived descriptor is unique, a refusal excludes
a derivation, and both the first failing target and its SQLSTATE are
unique. The [examples](../Tests/RangePredicates.lean) include nested
predicates, nullable Boolean expressions, duplicate fields and hidden
qualifiers. A qualified miss that might call a function, a typed NULL
in a general DISTINCT comparison, and extra query clauses remain
outside this rule. [WHERE filters](polymorphic-filters.md) and [ORDER BY](polymorphic-order.md)
reuse these terms in the range namespace.

## PostgreSQL 16.15 replay

The [comparison](../scripts/check_polymorphic_predicates_cli.py)
replays 1,672 distinct declaration and caller pairs. It compares
original and canonical declarations against PostgreSQL and checks both
assurance levels. The earlier executable deferred all pairs. The
observations pin SQLSTATEs, fields and returned rows. The contract
reports the projected descriptor or failure phase.

| Declaration source | Declarations | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| Upstream SQL with declared results | 80 | 425 | 879 |
| Upstream PL/pgSQL | 18 | 89 | 193 |
| SQL returning anonymous RECORD | 7 | 27 | 59 |
| Total | 105 | 541 | 1,131 |

The record group includes two upstream functions and five additional
declarations. Rejections include invocation lookup, range binding,
predicate analysis, body and row-transfer failures. They count calls
under supplied inputs. The initial-catalog declaration counts are
unchanged.
