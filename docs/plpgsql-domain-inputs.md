# Domain assignments in PL/pgSQL calls

A [domain invocation](../SQLean/PLpgSQL/DomainCalls.lean) combines the
[assignment sequence](../SQLean/PLpgSQL/ValueEntry.lean) extracted from
the typed program with a public domain and evaluated arguments. The rule
assumes successful registration. For example, use this schema with the
`testoa` function in `plpgsql.sql`.

```json
{
  "tables": [],
  "plpgsqlLocalBinding": {
    "schema": "public", "layers": ["orderedarray"], "baseOid": 1007,
    "typmod": -1, "notNull": false, "checks": ["VALUE[1] < VALUE[2]"],
    "default": null
  },
  "routineInvocationArguments": [2, 1, 3]
}
```

The initial NULL is allowed. The first assignment creates `[2, 1]` and
fails with 23514 before the following write can produce `[2, 3]`.
Changing the inputs to `[2, null, 3]` permits both writes because the
initial comparison is SQL UNKNOWN. With `notNull` enabled the implicit
initialization fails first with 23502. A direct cast has no implicit local.

## Catalog expressions

The example above supplies one visible public domain, its base OID,
nullability and complete CHECK list. It has no default or type modifier.
Use the expressions returned by `pg_get_expr(conbin, 0)` for the domain’s
rows in `pg_constraint`. Each entry is the expression inside a CHECK.
For example, a nullable integer domain can supply two entries.

```json
["((VALUE >= '-1'::integer) AND (VALUE <= 1))", "(VALUE <> 0)"]
```

The [typed CHECK evaluator](../SQLean/PLpgSQL/DomainChecks.lean) distinguishes
integer, text and integer array values. It accepts integer comparisons,
BETWEEN, integer distinctness, text equality, inequality and distinctness
from a literal, character and byte counts, constant array indices,
cardinality, array dimensions, lengths and bounds. Array inputs are empty
or one-dimensional with lower bound one. A missing cell or dimension yields
SQL NULL. An empty array has zero cardinality and no first dimension.
Predicates can include IS NULL, IS NOT NULL, NOT, AND, OR, IN and the
corresponding ANY and ALL comparisons against array constructors.
[Array predicates](plpgsql-domain-arrays.md) also cover comparisons against
the domain value, containment, overlap and NULL-aware searches.
They also support IS TRUE, IS FALSE, IS UNKNOWN and their negations. All arms must have supported operators and types. An
unrecognized arm keeps the decision conditional even when another arm
would determine the result.

`DomainChecks.split_and` proves that two checks and their conjunction
have the same effect in this fragment. `DomainChecks.returned` requires
every intermediate assignment and the final value to satisfy the domain.
`DomainChecks.refused_at` identifies the first rejected write in a local
trace. SQL UNKNOWN passes a CHECK. A false CHECK fails with 23514 and
a forbidden NULL fails first with 23502.

Domain parameters must already satisfy the supplied constraints at entry.
The checker leaves an inconsistent argument snapshot unresolved. For
integer decrement routines it checks the actual initializer, the first
subtraction, the local assignment, the second subtraction and the return.
Either int4 subtraction can overflow with 22003 before the next constraint
runs. `DomainCalls.decrementOk` gives the conditions for a successful
result. Array equality uses the admitted operands, each empty or
one-dimensional with lower bound one. A NULL array and an array with a
NULL element have different equality behavior.

## Conditional expressions and installed helpers

Integer and Boolean expressions support COALESCE and NULLIF. Integer
GREATEST and LEAST skip null operands. Boolean searched CASE takes the
first true branch, even when its result is NULL. For example, this
constraint accepts NULL and zero, and rejects negative integers.

```sql
CHECK (CASE WHEN VALUE = 0 THEN NULL::boolean
            WHEN VALUE < 1 THEN FALSE ELSE TRUE END)
```

`Choice.allNull`, `Choice.coalesce` and `Choice.extrema` establish the
null, first-value and bound rules for integer choices.
`Test.firstTrue` identifies the selected CASE arm. The checker projects
every arm before evaluation, including any alternative PostgreSQL would
skip at runtime.

For named calls and [local declarations](../SQLean/PLpgSQL/ResolvedLocals.lean),
a CHECK entry can supply an installed IMMUTABLE PL/pgSQL helper definition
in place of a call on VALUE. Each helper must be used in one such CHECK,
with a distinct name and a single Boolean RETURN. Its only parameter has
the domain base type (integer, text or integer array). The body can refer
to that parameter by name or `$1`. A STRICT helper returns UNKNOWN for a
NULL argument. `strict_null` shows that the remaining checks and the
domain NOT NULL constraint still apply. A non-null array with a NULL cell
enters the helper.

A direct array expression can inspect each cell after an append, prepend
or replacement. The `resolvedLocal.failedWrite` position is zero for
implicit NULL initialization. Explicit writes start at one.

## Domains over domains

When the type of a local or a parameter is a domain over another domain,
supply the entire chain in `plpgsqlLocalBinding.layers`. Start with the
type named by the routine. Each following entry describes its immediate
parent and the last entry is a domain over `baseOid`. All entries must be
distinct public types. Each supplies its own nullability, complete CHECK
list and null default marker. The original single-domain descriptor above
also remains valid.

For example, the following binding describes `di` over `positive_int`.
The upper bound uses the spelling PostgreSQL can emit for a CHECK that
unwraps the parent domain to its base integer type.

```json
{
  "schema": "public", "baseOid": 23, "typmod": -1,
  "layers": [
    {"name": "di", "notNull": false, "checks": ["((VALUE)::integer < 3)"], "default": null},
    {"name": "positive_int", "notNull": false, "checks": ["(VALUE > 0)"], "default": null}
  ]
}
```

Both layers accept NULL because the comparisons are UNKNOWN. A write
of 0 fails the parent's check and a write of 3 fails the child's check.
If any layer has a NOT NULL constraint, a NULL write fails with 23502
even when a CHECK in a different layer would have raised 23514.
[DomainLayers](../SQLean/PLpgSQL/DomainLayers.lean) proves this priority
and proves that each accepted assignment satisfies every layer. The
evaluator runs CHECKs from the base toward the declared type. It reports
the first failing assignment and SQLSTATE where the local trace exposes
a write position. It does not resolve constraint names.

The base must match the typed operation on integer, text or integer
array values. Missing or conflicting layer facts, unsupported checks,
nonempty defaults and repeated helper definitions leave the obligation
open. The descriptor assumes the stated chain is installed with no
shadowing. Invocation arguments of domain type must already satisfy it.


## Calls without argument values

[Domain planning](plpgsql-domain-planning.md) can establish a common
SQLSTATE before the caller supplies values. For integer domains the
checker compares all relevant regions of the int4 range, including
changes in behavior after each subtraction. A mixture of successful and
failing argument values leaves the call open.

## Verification

A table-only snapshot leaves a `domain-input` obligation on the nine
domain routines. When the supplied facts discharge it, `domainInvocation`
records the operation, base OID, SQLSTATE and successful result.
The [original comparison](../scripts/check_plpgsql_domain_calls_cli.py)
checks 328 PostgreSQL calls and 162 input guards across both spellings.

The [expression comparison](../scripts/check_plpgsql_domain_expressions_cli.py)
checks 344 distinct combinations of input and catalog facts on ten upstream
functions and four DO blocks. It checks the source and canonical spelling
of every case against PostgreSQL 16.15. The preceding parser deferred all
344 combinations, including 222 with unresolved PL/pgSQL arguments, 74
with unresolved signatures and 48 with unresolved local types.

| Inputs | Success | 23514 | 23502 | 22003 |
| --- | ---: | ---: | ---: | ---: |
| Domain calls | 174 | 103 | 17 | 2 |
| Direct local checks | 10 | 20 | 2 | 0 |
| Inline checks with a helper | 5 | 11 | 0 | 0 |

Another 36 input guards cover unsupported operations, incorrect helper
signatures and arguments that cannot have entered the declared domain.
The fresh-database registration and invocation counts are unchanged.

The [conditional expression comparison](../scripts/check_plpgsql_domain_choices_cli.py)
replays 555 additional combinations using the nine named routines and
four DO blocks. The preceding parser deferred all 555. Both spellings
must agree with PostgreSQL 16.15 and with the public typed and assurance
endpoints. Counts include each combination once.

| Supplied checks | Success | 23514 | 22003 |
| --- | ---: | ---: | ---: |
| Domain calls with direct expressions | 250 | 147 | 2 |
| Domain calls with an installed helper | 83 | 53 | 0 |
| DO blocks with direct expressions or a helper | 9 | 11 | 0 |

Twelve controls keep inconsistent helpers, unbound names and unsupported
operands unresolved. The earlier check for an unsupported predicate now
uses `CURRENT_USER IS NOT NULL`. The new comparison checks `FALSE` as
a constraint that rejects even a NULL assignment.

The [inherited domain comparison](../scripts/check_plpgsql_domain_layers_cli.py)
creates two- and three-layer domains in PostgreSQL 16.15 and reads each
parent link, NOT NULL flag and CHECK expression back from the catalog.
It tests both source and canonical SQL through the typed, contract and
checked endpoints. Each row counts distinct combinations of a body,
an installed domain chain and evaluated inputs once.

| Supplied chain | Success | 23514 | 23502 | 22003 |
| --- | ---: | ---: | ---: | ---: |
| Nine domain routine definitions | 216 | 93 | 127 | 6 |
| Array element assignment function | 29 | 20 | 0 | 0 |
| Four DO blocks | 12 | 10 | 6 | 0 |

Revision `9181115c` deferred all 519 cases. Another 83 combinations
fail a domain conversion before the call and 15 controls have malformed
or unsupported facts. These remain unresolved. The new decisions depend
on supplied type facts and do not change fresh-database registration
or open-catalog coverage.
