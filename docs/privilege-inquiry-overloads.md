# Resolving PostgreSQL privilege inquiries

PostgreSQL must choose an overload before it can evaluate a privilege
inquiry. For example, when the catalog supplies the stock signatures,
the following calls both return Boolean.

```sql
SELECT has_table_privilege('alice', 42, 'SELECT');
SELECT has_table_privilege(42, 'orders', 'SELECT');
```

In the first case procedure 1923 takes `name, oid, text`. In the second,
procedure 1924 takes `oid, text, text`. Resolving either call establishes
neither the existence of a role or table nor its privileges.

## The signature judgment

The [rules](../SQLean/PrivilegeCall/Spec.lean) cover all 87 signatures
in 14 PostgreSQL 16.15 inquiry families. For this subset, every viable
candidate has identical target types at the known positions. Consequently
exact matches and preferred types for those positions give all candidates
the same score. At each unknown position PostgreSQL favors the string
category. Both an untyped NULL and a string literal can select `name`
where the alternative is `oid`. An integer argument can implicitly become
`oid`, but cannot implicitly narrow to `int2` for a column number.

`Winner.onlyChoice` proves that any viable alternative with the required
string choices has the same procedure OID. `Resolution.deterministic`
also rules out a simultaneous rejection. A rejection under this contract
requires that the family exist and that every signature fail the input
test. The [checker](../SQLean/PrivilegeCall/Checker.lean) leaves unfamiliar
types, names, arities and competing registries open. The supplied catalog
must contain only tables and optionally an empty raw variable list. The
visible overloads and casts must agree with the stock catalog.

Literal arguments and single casts of literals must also pass input
checks. The same restriction applies to each operand of NULLIF. An
unknown string compared with an OID in NULLIF takes the OID input
function, whichever side of the comparison contains the string.

PostgreSQL reads the numeric token in `1e200000::int` before
casting it or choosing a function. It rejects this input with `22003`.
The checker defers this case, more complex expressions and other numerics
outside its verified range.

## Object identifier inputs

A cast of an unknown string to `pg_catalog.oid` calls the type input
function during analysis. A cast of an expression already typed as text
can fail during execution. The [literal reader](../SQLean/SelectContract/LiteralInput.lean)
checks decimal, leading-zero octal and hexadecimal spellings. For instance,
`'00017'` denotes 15, `'08'` is malformed and `'4294967296'` overflows.
Binary prefixes and input near unsigned machine-word wraparound remain
conditional.

## Native replay

The [comparison](../scripts/check_privilege_calls_cli.py) verifies the
signature and implicit cast inventories. For both source and rendered
SQL it describes the result, creates a temporary view in a rolled-back
transaction and reads the function OID in its stored target expression.
This checks overload choice without running the inquiry. The suite
covers 55 upstream calls, every signature, 12 conversion controls, 24
OID literal cases, four NULLIF controls, seven numeric boundaries
and seven other deferrals.

```sh
python3 scripts/check_privilege_calls_cli.py --local-bin "$PG_BIN"
```
