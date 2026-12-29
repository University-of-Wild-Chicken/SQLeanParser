# DISTINCT ON over a polymorphic function in FROM

Supply the installed declaration to the parser and the query in
`routineNamedCall`. For example, consider an identity function.

```sql
CREATE FUNCTION f(a anyelement) RETURNS anyelement
LANGUAGE sql AS 'SELECT $1';
```

```json
{"tables":[],"routineNamedCall":"SELECT DISTINCT ON (k) a FROM public.f(1) WITH ORDINALITY t(a,k) ORDER BY t.k DESC, a"}
```

Only `a` is visible. Sorting adds a hidden target for the ordinality
column. DISTINCT ON reuses it. The `rangeDistinctOn` report gives
`width` 2, `orderTargets` [1, 0] and `distinctTargets` [1]. All indices
are zero-based. Reversing the two sort keys gives SQLSTATE `42P10`.

## Binding and error order

The [Lean contract](../SQLean/RoutineContract/RangeDistinctOn.lean)
checks [ORDER BY](polymorphic-order.md) first. Its visible target
references can resolve bare NULLs to text. All DISTINCT ON expressions
then use that same state. The checker assigns references to these
expressions before testing the ordering constraint.

* An ordinal selects one visible entry. An input expression reuses the
  first equal transformed expression or adds a hidden entry. For example,
  with `SELECT DISTINCT ON (t.a) a,a` sorting by 2 fails even though
  both columns have the same value.
* ORDER BY can use the DISTINCT ON keys in any order and may stop
  after a subset. An unrelated key is allowed only after all the
  requested keys. Repeated references count once during this test.
* The 1,664-column limit applies to the combined list. A key resolution
  error precedes a prefix mismatch, which precedes a width error.
  An empty scan still requires valid references.
* `stage` reports `order` or `distinct` with the first failing
  `keyIndex`, or `prefix`, `width` or `bound` with both reference lists.
  An invocation can still fail after the keys bind.

The proofs establish that the references are in bounds and that
successful binding is equivalent to the existence of a shared
resolution satisfying both the prefix and width constraints. Two
certificates for the same query and range must agree on the SQLSTATE.
These claims assume the supplied installed function, stock operators
and compatible collations. Unresolved compound expression identities,
nonstandard operators and joins can still defer. [Pagination](polymorphic-pagination.md)
follows prefix matching. Row values
and ties remain outside the binding proof.

## PostgreSQL 16.15 comparison

The [native gate](../scripts/check_polymorphic_distinct_on_cli.py)
checks both declaration spellings at both assurance levels. It counts
a declaration and caller pair once. The earlier parser `4d4fb847`
deferred every pair. The comparison includes 100 upstream functions
and five additional RECORD functions. The initial-catalog body counts
are unchanged.

| Function group | Functions | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| SQL with declared results | 80 | 560 | 1,040 |
| PL/pgSQL | 18 | 121 | 229 |
| SQL with anonymous RECORD | 7 | 28 | 108 |
| Total | 105 | 709 | 1,377 |

Of the 1,377 rejections, 208 precede sorting, 97 fail in ORDER BY,
618 in DISTINCT ON key resolution, 442 in prefix matching and 12 in
invocation. Additional controls exercise the width limit, NULL
coercion, explicit stock operators and native row selection for
nullable arrays. See the [Lean examples](../Tests/RangeDistinctOn.lean).
