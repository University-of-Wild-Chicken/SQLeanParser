# Operator and aggregate catalog checks

The [Lean projection](../SQLean/OperatorObjectContract/Transitions.lean)
handles a single operator or aggregate signature with the compact input
`{"tables":[]}`, optionally with `"rawModeVariables":[]`. The result
records `operatorTransition` and `externalConditions`. Explicit
`operatorObjectState` inventories retain their own resolution rules.
[Operator classes and families](family-transitions.md) have a separate
checker.

## Which objects exist

The checker first runs the PostgreSQL 16.15 initial resolver. This detects
missing schemas and operand types, protected stock objects, invalid
settings and guarded skips. If the signature is absent and the checker
can construct an owned application object, it adds that object in
`public` and checks the command against the extended state. Otherwise a
fresh-catalog decision can still apply. The `fresh` flag distinguishes
the cases. A partial list of tables alone never establishes that an
operator or aggregate exists.

For instance, the compact check of
`DROP OPERATOR === (boolean, boolean)` assumes a public binary operator
implemented by `booleq`. Its initial selectivity estimators are `eqsel`
and `eqjoinsel`. The operator disappears from the reported successor.
By contrast, a guarded drop on a missing signature in the fresh catalog
succeeds without a change. The search path is `pg_catalog, public` and
the effective user owns the application object. No other objects depend
on it.

## Checked changes

* DROP OPERATOR resolves left and right types in order, including a
  missing left operand for prefix operators. The operator inventory
  records the implementation, result type and selectivity functions.
* DROP AGGREGATE resolves the input signature, including the supported
  variadic form. The ordinary aggregate row and its `pg_proc` identity
  disappear together. The projection excludes helper functions.
* ALTER OPERATOR checks the setting names before resolving estimators.
  RESTRICT and JOIN can be cleared independently with NONE. A named
  estimator must have a supported signature and return double precision.
  A failed lookup or illegal option preserves both previous estimators.

`before` and `after` include the projected operator, aggregate and
procedure rows. The local application OID stands for the corresponding
physical identity in each independent transaction. The checker uses the
[existing transition judgment](../SQLean/OperatorObjectContract/Spec.lean)
for changes to that inventory. A conditional success cannot authorize
a change to a live cluster.

## Replay

The [native gate](../scripts/check_operator_transitions_cli.py) tests both
spellings with and without the extra object. It reads `pg_operator`,
`pg_proc` and `pg_aggregate` before and after each command. A separate
view dependency forces an unguarded drop to fail with `2BP01` and tests
the CASCADE path.

| Upstream operation | Changes | Skips | Refusals |
| --- | ---: | ---: | ---: |
| DROP OPERATOR or AGGREGATE | 25 | 10 | 7 |
| ALTER OPERATOR | 5 | 0 | 8 |

These 55 statements are distinct from the 37 generated grammar cases.
The latter include ordered signatures, arrays, SETOF and protected stock
objects. Run the gate against the pinned PostgreSQL 16.15 distribution.

```sh
python3 scripts/check_operator_transitions_cli.py --local-bin /usr/lib/postgresql/16/bin
```
