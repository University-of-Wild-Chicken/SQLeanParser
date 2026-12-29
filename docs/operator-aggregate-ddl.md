# Altering operators and dropping operators or aggregates

The `sqlean-pg16-operator-aggregate-ddl-v0.1` contract accepts ALTER OPERATOR SET, DROP OPERATOR and DROP AGGREGATE, with an `operatorObjectState` snapshot. Successful derivations return `outputOperatorObjectState`. The snapshot includes the effective routine/type catalog and search path, operator signatures and reciprocal links, and aggregate entries paired with their pg_proc OIDs.

ALTER OPERATOR binds the exact operand types, checks effective ownership, and resolves the final RESTRICT and JOIN settings independently. NONE clears the estimator. The restriction estimator takes four arguments; a join estimator must resolve unambiguously under the four- and five-argument signatures. This profile checks the result type, EXECUTE privilege and pinned pg_catalog function identity, then enforces the binary and boolean result restrictions. The resulting pg_operator row preserves the operator implementation and both reciprocal links.

DROP OPERATOR and DROP AGGREGATE resolve each target against the original snapshot before applying a joint removal. A missing overload can be skipped with IF EXISTS. DROP checks owner or schema-owner authority. Dropping an operator clears the matching commutator and negator OIDs in surviving operators. Dropping an aggregate removes both its pg_proc signature and its pg_aggregate row. The syntax includes plain, zero-input and ordered-set aggregate signatures using positional types. Type lookup uses the conversion catalog rules, including exact schema and array identity.

Supply complete names, memberships, privileges and dependencies for the objects involved. The model covers ordinary mutable objects. CASCADE with external dependents, custom selectivity code, operator-class registrations with dependent indexes, and protected catalog objects require additional rules. The native gate compares the represented catalog fields and PostgreSQL's SQLSTATEs before and after each original and canonical fixture.

See [ALTER OPERATOR](https://www.postgresql.org/docs/16/sql-alteroperator.html), [DROP OPERATOR](https://www.postgresql.org/docs/16/sql-dropoperator.html), and [DROP AGGREGATE](https://www.postgresql.org/docs/16/sql-dropaggregate.html).

## Creating operators and aggregates

`sqlean-pg16-aggregate-operator-creation-v0.1` accepts a `callableDefinitionState` snapshot with the existing operator and conversion catalogs, the creation namespace and privileges, strict and variadic support-function metadata, binary coercions, aggregate rows and fresh OIDs. The successor records new or replaced `pg_proc`, `pg_aggregate` and `pg_operator` rows. The dependency projection reports the direct unpinned `pg_type` and `pg_proc` references on changed rows. Shell operators, commutators and negators retain their OIDs and reciprocal links.

Both aggregate syntaxes carry argument names, modes, order, definition values and `OR REPLACE`. Checked paths include ordinary and ordered-set aggregates with exact transition, final and combine function signatures. Strict transition functions without an initial value must accept the first input as the transition state. Replacing an existing aggregate checks ownership, return type, aggregate kind, direct-argument count and previously assigned input names. PostgreSQL collapses a duplicated trailing `VARIADIC "any"` in the direct and ordered parts to one catalog parameter. Native controls exercise this rule and an `anyarray` aggregate with an `anyelement` state.

For operators the checker resolves target and companion namespaces, operand and result type USAGE, implementation EXECUTE, estimator signatures, unary/binary restrictions and Boolean-result requirements. Creating a missing linked operator allocates a shell before allocating the new operator. Completing a shell checks its owner.

The [standalone stock projection](standalone-definitions.md) covers selected moving and serialized aggregates. In the general supplied-state contract these forms, sort operators, non-exact support-function overload selection, other polymorphic combinations, type modifiers that require executing type input, and data-dependent initial conditions require additional rules. A checked declaration assumes complete registered catalogs, stock default routine privileges for fresh aggregates, and transaction-local OID allocation in the supplied order. Function bodies, invocation results, extension membership, locks and concurrent DDL remain runtime or environment facts. The differential gate also invokes selected definitions and compares their actual aggregate or operator results.

[Declaration rules](../SQLean/CallableDefinitionContract/Spec.lean) · [Stock PostgreSQL differential tests](../scripts/check_callable_definitions_cli.py)

## Built-in operator implementations in a fresh catalog

The fresh PostgreSQL 16.15 profile includes all 46 binary Boolean procedures
with two inputs drawn from `money`, `timestamp`, `timestamptz`, `tsvector`
and `tsquery`. Operator creation resolves the implementation by its exact
input type OIDs. Mixed timestamp and text-search operators depend on input
order. A named commutator that does not exist can allocate a shell before
the main operator. The two rows carry reciprocal links.

The [native test](../scripts/check_initial_callable_cli.py) verifies all
overloads of these implementation names, then compares both operator rows
with the catalog after each declaration. Supplying an explicit catalog
continues to require its own `callableDefinitionState`.
