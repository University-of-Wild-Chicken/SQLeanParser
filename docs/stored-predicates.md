# PostgreSQL 16 row policies and trigger conditions

A row policy can test a row with USING, WITH CHECK or both. CREATE TRIGGER
can attach a WHEN condition. Neither kind of stored predicate accepts
DEFAULT as an expression operand.

[StoredPredicate](../SQLean/StoredPredicate.lean) recognizes expressions
where the operator, comparison, cast, list or test requires a typed
DEFAULT operand. The rejection proof also covers negation, including
NOT LIKE, NOT ILIKE and NOT IN. It excludes ordinary expression derivations
and both forms of composite-field predicates. It also rules out a policy
or trigger certificate in any catalog under these contracts.

## Rejection and error ordering

In a table-only environment such as `{"tables":[]}`, the parser can
reject those predicates with `policy.default` or `trigger.default`.
These are catalog-independent diagnostics. A PostgreSQL server may stop
before examining the predicate. For example, an ALTER POLICY with
`USING (DEFAULT)` can report a missing target table. If the table
exists and the actor owns it, PostgreSQL transforms the predicate before
checking whether the policy already exists.

To assert that an unqualified relation is absent, supply a complete
`tableNamespace` over the search path. The following example describes
an application namespace named app with no objects. Use an inventory
including all other visible schemas and the temporary schema when applicable.

```json
{
  "tables": [],
  "tableNamespace": {
    "creationSchema": "app",
    "namespaces": ["app"],
    "searchPath": ["app"],
    "createSchemas": ["app"],
    "relations": [],
    "types": []
  }
}
```

For a production snapshot the inventories must cover all visible objects,
including implicit system names. The example illustrates the JSON shape.
The [namespace theorem](../SQLean/StoredPredicate.lean) proves the
target cannot be visible through any schema on a path that passes the
absence test. Qualified or database-qualified names need separate facts.

## Policy catalog

Supply `privilegeState` for role binding and direct target ownership,
`tables` for the target row, and `policyState` for the existing policies.
CREATE rejects incompatible FOR and predicate clauses before role
resolution. For example, INSERT only permits WITH CHECK. Named roles bind
before lookup of the target relation. For ALTER the stored command is
checked after transformation of the replacement predicates. A missing
policy list still permits an earlier expression error. A successful
certificate includes the resolved target and an exact `outputPolicyState`.
The result does not predict which rows will be visible to a query.

The [policy gate](../scripts/check_policy_production_pairs_cli.py) compares
143 production pairs in four states. The relation is either absent or
present with no policy, an ALL policy or an INSERT policy. The tests compare
SQLSTATEs, successful pg_policy rows and canonical rendering. Additional
controls vary role binding, omitted inventories and clause order.

## Trigger catalog

Supply `triggerState` with the target relation, columns, privileges,
zero-argument handler candidates, and existing triggers. A missing target
precedes WHEN transformation. A prohibited quantified subquery fails before
its left operand is transformed. The handler lookup and existing trigger
checks occur after the condition. Successful reports project the trigger
descriptor, including the event mask, attribute numbers, argument bytes,
constraint properties and whether replacement preserves the trigger identity.

The [trigger gate](../scripts/check_trigger_production_pairs_cli.py) compares
111 production pairs with a missing relation, missing handler, different
column, matching table, existing trigger and view. The gate checks pg_trigger
and pg_constraint for successful definitions. [Trigger invocation](plpgsql-trigger-bodies.md)
has separate judgments for the handler and row effects.
