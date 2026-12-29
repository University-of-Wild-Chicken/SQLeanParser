# Conditional registration of aggregates and operators

The compact schema `{"tables":[]}` leaves support routines and operator
signatures open. For a covered declaration the
`sqlean-pg16-callable-actions-v0.1` profile returns the catalog projection
it requires in `staticContract.callableDefinitionState`. The optional
`rawModeVariables` field must be an empty list. Supplying a full
`callableDefinitionState` continues to use the
[ordinary declaration checker](operator-aggregate-ddl.md).

For example, consider an aggregate that accumulates a polymorphic array.

```sql
CREATE AGGREGATE collect_items(anyelement)
  (STYPE = anyarray, SFUNC = push_item, INITCOND = '{}');
```

The input `anyelement` determines the element family of `anyarray`. The
conditional action requires a non-strict ordinary function
`public.push_item(anyarray, anyelement) RETURNS anyarray`. It records the
pseudo-type OIDs that PostgreSQL uses at creation. A future call can
specialize them. On a fresh cluster without this function PostgreSQL
returns `42883`. Changing the aggregate input to `integer` leaves the
polymorphic state undetermined and fails with `42P13` before lookup.

## Reading a result

* A valid result describes one possible installation. Match the projected
  catalogs before using it. To replay the stated assumptions, pass
  `{"tables": [], "callableDefinitionState": ...}` with the returned
  projection. To check a particular database, use its own complete
  snapshot. A conflicting target, missing routine, different overload or
  denied grant can change the result.
* The projection requires the stock PostgreSQL 16.15 system catalog,
  `pg_catalog` followed by `public`, superuser authority, ordinary default
  grants and the indicated application schemas. It specifies existing
  non-system types as standalone composites with array companions. Their
  field layouts play no role in a covered declaration.
* New requirements for support functions specify exact argument and return
  types. The chosen user-defined aggregate helpers preserve the state
  type. A user-defined operator implementation returns Boolean. These are
  explicit hypotheses, including when a larger test script happens to
  install helpers with different signatures. Stock overloads must resolve
  through the existing inventory.
* The target signature must be vacant, including for `OR REPLACE`. For
  linked operators, a non-self companion must also be vacant. The action
  records new shells, reciprocal links and the completed operator.
  `staticContract.effect` contains the changed rows of `pg_proc`,
  `pg_aggregate` or `pg_operator` and direct unpinned type and function
  dependencies. Application and newly allocated OIDs are symbolic slots.
* An invalid result has a PostgreSQL SQLSTATE and a null effect under its
  stated conditions. A different namespace or privilege configuration
  can fail earlier.

Moving, serialized and ordered-set aggregates, non-exact support lookup,
existing replacement targets and many type-input conversions remain
outside this profile. Neither registration nor the result of this test
establishes the behavior of a function body, planner or subsequent call.

## Evidence

The [Lean checker](../SQLean/CallableDefinitionContract/Actions.lean)
constructs a legal pre-state and runs the same transition rules as the
full catalog judgment. `step_iff` proves both directions of that
correspondence. `unique` and `no_success` establish determinism and
exclusion after rejection. `Decision.effect` characterizes the exact
successor, and `Certificate.exact` proves that an ordinary certificate
exists for the indicated projection precisely on acceptance.

The [PostgreSQL comparison](../scripts/check_callable_actions_cli.py)
pins all 188 previously deferred source and canonical pairs in this
diagnostic group. Under the indicated assumptions, 89 aggregates and 40
operators register. Of those 129 successes, 41 also succeed in a fresh
database. The remaining 88 require additional bindings. There are 23
`42P13` and one `42601` refutations. The other 35 declarations use the
[standalone stock projection](standalone-definitions.md). Nine register
and 26 fail under its conditions.

Both spellings of each newly decided case are tested in rollback-only
transactions. The test compares the projected support rows and
strictness, aggregate settings, eight additional operator shells and
141 direct dependencies, with consistent OID renaming. It also feeds all
153 projections back through the public full-state checker and checks
controls for a changed support return type and an occupied signature.
No aggregate or operator is invoked.

```sh
python3 scripts/check_callable_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/callable-actions.json
```

Use `--baseline` with the prior executable to check the same input and
native observations against the earlier deferrals.
