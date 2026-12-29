# Object renames and owner transfers

```sql
ALTER DOMAIN credit RENAME TO available_credit;
ALTER FUNCTION score(integer) OWNER TO reviewer;
```

In the first example the assumed domain is in `public` and its array is
`public._credit`. The transition changes the names to `available_credit`
and `_available_credit`, keeping both type addresses. In the second
example the assumed function has argument OID 23 and belongs to
`sqlean_test`. The transfer changes its owner to the provisioned role
`reviewer`. Both examples fail in a fresh database.

## Catalog assumptions

The [Lean checker](../SQLean/ObjectOwnerContract/Transitions.lean) runs
on an explicit `{"tables":[]}`, optionally with `"rawModeVariables":[]`.
The empty list provides no evidence for the existence of a function,
publication, recipient or any other application object. Each result
therefore exposes `externalConditions` and an `objectTransition`
with the assumed address, its successor and any refusing SQLSTATE.
The top-level `status` applies under those conditions. The older
`staticContract` still records the underlying registration obligation
without them. A supplied `renameState` or `objectOwners` inventory
takes priority.

The model starts with a PostgreSQL 16.15 bootstrap superuser, stock
objects, `pg_catalog` before `public`, and one application object
under the indicated key. It assumes default ACLs, the reported exact
routine inputs, a free destination, and no conflicting overloads.
A generic ROUTINE denotes a function in this projection. An omitted
argument list selects a unique zero-argument declaration. The
ordered-set rule handles the numeric percentile signature and the
shared variadic input of a hypothetical rank aggregate. TYPE renames
use an independent domain. ATTRIBUTE renames use a standalone composite
with no typed dependents. A constraint rename uses an existing domain
check. No event trigger runs and subscriptions stay disconnected.

An ordinary named recipient is provisioned as a nonsuperuser. A name
suggesting that a role is absent or privileged supplies no such fact.
CURRENT_ROLE, CURRENT_USER and SESSION_USER denote the bootstrap actor.
PUBLIC cannot accept ownership. Both foreign data wrappers and event
triggers require a superuser recipient. Extended statistics are absent
under this projection. The stock protection rule applies to attached
objects on `pg_description`.

## Evidence and limits

The checker builds the projected catalogs and reuses the ordinary
[rename](../SQLean/RenameContract/Spec.lean) and
[ownership](../SQLean/ObjectOwnerContract/Spec.lean) certificates.
It checks object and member address equality across the transition.
A refusal preserves the input, and `noRename` and `noTransfer` exclude
a conflicting certificate on the indicated slice. Protection of
`pg_description` uses the separate stock catalog evaluator.
Application OIDs are local witnesses. The report retains the relevant
names, kinds, argument OIDs, owner, access method, wrapper, array name
and member name. A text search template or parser has no owner field
in PostgreSQL, so the report emits a null owner. Missing statistics
and protected catalog checks have null before and after images.

## PostgreSQL comparisons

The [local gate](../scripts/check_object_transitions_cli.py) pins the
typed trees and both spellings before any DDL. Each trial runs in
an isolated database and rolls back. The check reads the same
catalog OID after the operation and compares the projected fields.
For domain arrays, composite attributes and domain constraints it
also checks the linked address. The source and canonical statements
must agree at both assurance levels.

| Previously deferred upstream commands | Valid | Missing object or recipient | Insufficient privilege |
| --- | ---: | ---: | ---: |
| 83 renames | 76 | 5 | 2 |
| 82 owner transfers | 72 | 6 | 4 |

All 165 commands fail without setup. With the stated catalog assumptions,
145 change the address contents and three keep their current owner.
All nine statistics commands succeed in alternate trials supplying a
table and a statistics object. Additional controls exercise occupied
destinations, overloaded routines, a superuser recipient, malformed
inventories and names outside the projection.

Separately, 71 generated grammar probes give 65 valid results, four
missing statistics errors and two privilege errors. Their outcomes
are excluded from the upstream counts.

```sh
python3 scripts/check_object_transitions_cli.py --binary .lake/build/bin/sqlean \
  --local-bin "$PG_BIN" --report-json .lake/object-transitions.json
```

To compare the previous parser on these same catalog trials, use
`--baseline` with its executable.
