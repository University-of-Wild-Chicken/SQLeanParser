# Extended scalar contract v0.3

The frozen `sqlean-basic-select-v0.3` increment certifies source-free and
single-base-table SELECT queries using independent declarative rules. Its
certificate retains the exact original catalog, parameter declarations and AST,
and records ordered output names, concrete scalar types and conservative
nullability. Joins, grouping, aggregate queries, CTEs and subqueries remain
outside this full-query validity tier.

The scalar inventory is SMALLINT, INTEGER, BIGINT, NUMERIC, REAL, DOUBLE
PRECISION, TEXT, VARCHAR, CHAR, BOOLEAN, DATE, TIME, TIME WITH TIME ZONE,
TIMESTAMP, TIMESTAMP WITH TIME ZONE, INTERVAL, UUID, JSON, JSONB and BYTEA.
Representable type modifiers are retained. Bare CHAR declarations mean CHAR(1).
Negative NUMERIC scales and INTERVAL field qualifiers are not represented yet.

The normative tables admit explicit PostgreSQL 16 casts, numeric promotions,
selected temporal arithmetic, comparisons, and string/BYTEA LIKE signatures.
They do not infer compatibility merely from a broad numeric or text category.
JSON projection is supported, while JSON equality, DISTINCT and ordering are
rejected; corresponding JSONB operations are admitted. Casting JSONB to a
Boolean or numeric scalar yields a conservatively nullable result because a
JSON null can become SQL NULL.

Pagination is typed outside the local row scope. INTEGER-family widening and
NUMERIC/REAL/DOUBLE assignment conversion to PostgreSQL INT8 are explicit
rules. Successful evaluation, conversion range, and a nonnegative final bound
remain runtime obligations. The separate bounds certificate establishes only
these pagination rules when the query body is outside the basic fragment.
Literal interpretation, arithmetic overflow, cast input validity, collations
and database execution are not proved by a static validity certificate.

The checker returns Invalid, Unsupported or Inconclusive failures separately.
A successful certificate contains a kernel-checked derivation. General
parameter-translation preservation retains its output type, nullability and
labels; renderer certificates additionally check exact parser roundtrip.

At the freeze, the focused suite passed 214 checks, all 50 extended-type
synthetic queries received full certificates, and all 100 pagination corpus
cases passed their declared full-query or bounds-only checks. A temporary
PostgreSQL 16 matrix probe also matched 400 explicit-cast pairs, 400 equality
pairs and 36 numeric arithmetic pairs. That temporary probe was additional
development evidence, not a persisted CI artifact or universal execution proof.

The normative reference is PostgreSQL 16's
[cast catalog](https://github.com/postgres/postgres/blob/REL_16_STABLE/src/include/catalog/pg_cast.dat),
[operator catalog](https://github.com/postgres/postgres/blob/REL_16_STABLE/src/include/catalog/pg_operator.dat)
and [operator type-resolution rules](https://www.postgresql.org/docs/16/typeconv-oper.html).

## Current profile and unknown string input

The current SELECT profile strengthens the frozen cast rule above.
An ordinary cast of a string literal to a modeled scalar or array type
requires an accepted [literal input judgment](../SQLean/SelectContract/LiteralInput.lean)
on the decoded string. PostgreSQL calls the type input function while
analyzing the literal. For example, `SELECT 'x'::integer` fails with
`22P02` at PREPARE. In `SELECT 'x'::text::integer` the outer cast has a
typed TEXT operand and can fail later. A discarded projection or an
unreachable Boolean branch still has to pass analysis.

The rules cover signed decimal and radix integers, Boolean abbreviations,
UUIDs, decimal numbers, conservative floating-point ranges, Gregorian
calendar and clock forms under `ISO, MDY`, selected interval forms, BYTEA,
JSON and JSONB. Array text additionally checks nesting, rectangular extents,
declared bounds, quoted fields, unquoted NULLs and element input.
JSONB checks Unicode surrogate pairs and rejects escaped NUL. The JSON
transition budget is 4,096 steps.

Known input failures report `postgresql.<SQLSTATE>`. Other spellings,
including unrepresented time zones, boundary floating-point rounding,
and extended interval forms, can return `unsupported` with code
`literal_input`. [Set operations](set-operations-contract-v0.30.md) apply the
same input rules to raw constants after choosing a common type.
Other implicit coercions, special catalog types, typmod
rounding, parameter values and expression evaluation have separate rules or
remain outside this guarantee. The [extended-type harness](../scripts/check_extended_types_cli.py)
compares 56 examples in both source and canonical spelling against PostgreSQL
16 PREPARE, without executing them.

## Replay of previously certified SELECTs

The [diagnostic driver](../scripts/check_select_literal_inputs_cli.py) uses
the unchanged, distinct SQL slices from the 286 pinned PostgreSQL files.
It selects lowercased strings starting with `select` that contain a single
quote and at least one of `::`, `cast(`, `date `, `time `, `timestamp `,
`interval `, `jsonb ` or `json `. The trailing ASCII spaces are significant.
This lexical screen found 3,450 candidates. The
[fixed registry](../fixtures/statement_families/select-literal-inputs.tsv)
identifies the 971 that the prior CLI certified under `--assurance contract`
without a supplied catalog or parameter declarations. The optional
`--baseline-exe` argument rechecks that membership against a prior executable.

```sh
python3 scripts/check_select_literal_inputs_cli.py --local-bin /path/to/postgresql/16/bin
```

The driver rechecks every SQLSTATE with PREPARE on an isolated PostgreSQL
16.15 instance. It never executes the prepared queries. The reference run
certified 719 native successes and rejected 91 native failures with exact
SQLSTATEs. It deferred 31 native successes and 130 native failures. The check
allows these deferred cases to gain a correct classification and fails if a
previously classified case loses coverage. The sample also exposed a
hypothetical-set aggregate error. Direct arguments of `rank`, `dense_rank`,
`percent_rank` and `cume_dist` must have compatible collations with their
corresponding ordering keys. A conflicting pair fails with `42P21`.
