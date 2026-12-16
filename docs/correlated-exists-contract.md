# Correlated EXISTS in PostgreSQL 16

A plain SELECT can use a correlated EXISTS or NOT EXISTS in WHERE or as a projected Boolean. The grouped SELECT contract uses the same WHERE judgment before GROUP BY. EXISTS produces a non-null Boolean. Negation preserves that property, and an unaliased projection uses the PostgreSQL label `exists` or `?column?` respectively.

The independent [specification](../SQLean/CorrelatedContract/Spec.lean) retains the inner and outer query levels. Unqualified column lookup selects the nearest level with any matching output name, including all its ambiguous candidates. Qualified lookup selects the nearest matching relation first. A nearer alias can hide an outer basename while its schema-qualified base identity remains visible. The scalar checker receives the visible columns and namespaces only after they agree with the per-reference lexical lookup. JOIN output columns, types, nullability and collations come from the source derivations.

Inner queries can select from an ordinary table, a cross product of tables, or no FROM source. The target list may project columns from an enclosing scope, including scalar combinations of local and outer columns. A wildcard expands only a local input. Their WHERE clauses can combine supported scalar predicates and nested EXISTS through AND, OR and NOT. Correlated scalar or IN sublinks, LATERAL sources and sorting or aggregation inside the correlated child require separate rules.

Each statement combines parameter occurrences in SQL source order, including inner SELECT targets, sources, predicates and pagination bounds. The [native gate](../scripts/check_correlated_exists_cli.py) compares prepared parameter types and result descriptors on PostgreSQL 16.15. It also checks populated queries for shadowing and row selection. The application controls replay the complete extracted BenchBase Q4 and Q21 against the eight original TPC-H tables. The gate checks the vendored PostgreSQL DDL against its registered SHA-256 digest before installation.


## Pagination and alias shadowing

A LIMIT or OFFSET in the EXISTS body may read a numeric column from an
enclosing level. Its value is fixed for that invocation. PostgreSQL rejects
a reference to the current row with 42P10 after checking the assignment
cast to bigint. Incompatible types such as Boolean fail with 42804 first.
The checker analyzes OFFSET before LIMIT even when LIMIT appears first in
the source. A negative evaluated count can fail during execution.

A nearer alias hides an enclosing row of the same name. If a qualified
field is absent from the inner relation, PostgreSQL can still interpret
the name as a function of the whole inner row. The
[supplied-catalog rule](../SQLean/SuppliedSubquery.lean) requires the
complete routineRegistry for public and excludes stock functions,
possible type names and system columns before concluding 42703. A table
list alone leaves that lookup open. The native comparison prepares the
same query with a temporary field on the inner table and, separately,
with a transaction-local function of its composite row type. Both
alternatives resolve the reference.

## Scalar aggregate comparisons

A separate [nested aggregate judgment](../SQLean/NestedAggregateContract/Spec.lean)
checks an outer column compared to a scalar aggregate SELECT. It binds the
outer projection, left operand and inner FROM source before checking
qualifiers in aggregate inputs and predicates. An absent qualifier yields
42P01. An aggregate whose only
argument is a column of the enclosing query belongs to that query. It
cannot occur in the outer WHERE clause. A local alias can change this
ownership. A valid child returning multiple columns yields 42601. Once the
scalar numeric comparison binds, an ungrouped outer column beside a local
aggregate yields 42803. [PostgreSQL comparisons](../scripts/check_nested_aggregate_cli.py)
include competing failures to test this order.
