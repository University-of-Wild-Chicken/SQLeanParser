# SELECT requirements with multiple supplied catalogs

The `sqlean-pg16-select-requirements-v0.1` profile proves that an
obligation of analysis cannot be met. The CLI reports `invalid` with
`--assurance contract` and `rejected` with `--assurance checked`.
The [rules](../SQLean/SelectContract/Requirements.lean) describe required
bindings and recursive WITH constraints. The [checker](../SQLean/SelectContract/RequirementLookup.lean)
searches typed expressions for a proof. Its diagnostics identify a
failed requirement. PostgreSQL can discover another error first.

## Recursive WITH under an empty table list

With `{"tables":[]}` the following query violates a recursive collation
requirement.

```sql
WITH RECURSIVE f(x) AS (
  SELECT v FROM (VALUES ('a' COLLATE seed_a), ('b')) s(v)
  UNION ALL SELECT x COLLATE seed_b FROM f
)
TABLE f
```

If either collation is absent, lookup fails. If both resolve, their
distinct catalog names preclude a common identity. The anchor projects
the collation of the first explicitly collated VALUES entry through
a single named column. The recursive arm reads the same CTE and supplies
the second explicit collation. Its result must agree with the anchor
descriptor. The checker limits this comparison to distinct unqualified
names within PostgreSQL's identifier length. It reports
`select.recursive_collation`. Even two copies of the same provider
collation can have distinct OIDs.

A separate `select.recursive_write` refutation covers a self-read in
the first binding of an ordinary WITH nested inside a data-modifying
recursive definition. For example, the inner read of `u` in this query
refers to the enclosing CTE.

```sql
WITH RECURSIVE u AS (
  WITH v AS (TABLE u)
  DELETE FROM log RETURNING id
)
TABLE u
```

The body of `u` cannot be a recursive UNION. Adding the target table
leaves this restriction intact. A schema-qualified read of `public.u`
does not supply that self-reference.

## Combined routine and type inventories

Supply the following environment with `--schema` to close both searches.

```json
{
  "tables": [],
  "routineRegistry": {"searchPath": ["public"], "definitions": []},
  "typeCatalog": {
    "searchPath": ["pg_catalog", "public"],
    "closedNamespaces": ["pg_catalog", "public"],
    "enums": [],
    "relations": []
  }
}
```

The effective path puts unmodified pg_catalog before public. List every
participating public routine and every non-stock type in a closed
namespace, including generated and row types. The checker verifies
the supplied catalogs separately and requires agreement on the path.
The `Bound` judgment combines [required cast targets](required-cast-types.md),
[mandatory call inputs](required-calls.md) and additional routine
requirements. A refutation excludes this joint judgment for every
inventory satisfying its stated premises.

| Diagnostic | Required fact |
|---|---|
| `select.required_type` | A mandatory cast needs a visible target type. |
| `select.required_call` | An application needs a routine, conversion or applicable field projection. |
| `select.required_function` | Aggregate decorations or a known non-record input exclude projection. The name needs a routine or conversion. |
| `select.required_procedure` | A regproc name or zero-argument regprocedure literal must identify a visible routine. |
| `select.required_relation` | A unique fixed stock signature requires a regclass argument whose relation must exist. |

Call rules require an empty non-stock type inventory, stock expression
and operator semantics, and no additional conversions or hooks. The
regclass rule additionally requires that only stock relation names can
contribute to lookup, including indexes, temporary objects and sequences.
A supplied routine of the same name prevents the stock-signature proof.

The additional rules cover DISTINCT, ordered aggregate arguments,
VARIADIC, WITHIN GROUP, FILTER and selected window applications. For a
derived VALUES column, every row must supply an integer literal or every
row must supply an array at the uniquely named position. An ARRAY
subquery or a bytea cast also rules out projection. Bare ALL remains
open because `SELECT f1(ALL ROW(1,2))` can project the first field.
A missing field alone is insufficient. A user function `f3(anyelement)`
can make `SELECT (r).f3 FROM (SELECT ROW(1,2) AS r) s` legal.

Routine literals are restricted to simple unqualified ASCII identifiers.
For example, `'DeMo()'::regprocedure` requires a visible routine named
`demo`. Quoted names, numeric OIDs and nonempty parameter lists remain
outside this proof.

## Replay against PostgreSQL 16.15

Run the [gate](../scripts/check_select_requirements_cli.py) with
`--binary /path/to/sqlean --local-bin /path/to/pg16/bin`. Add
`--baseline` with the prior executable to replay the deferrals.
The gate pins typed and canonical SQL, both assurance tiers for each
changed statement, and exact reports for held cases. The private server
receives extended-protocol Parse for each changed spelling. The tested
queries never receive Bind or Execute.

| Supplied schema | Reviewed upstream SELECTs | New invalid decisions | Unchanged |
|---|---:|---:|---:|
| Empty table list | 100 | 3 | 97 |
| Combined inventories | 4,363 | 3,892 | 471 |

The two recursive collation examples produce `42P21` when both objects
exist and `42704` when lookup fails. The gate chooses a pinned outcome
from the live collation OIDs. The recursive write produces `42P19`.
The prior checked tier rejected two of these statements and deferred
the third.

The combined decisions include 2,361 missing calls, 1,394 missing types,
72 missing relations, 44 additional function requirements and 21
routine literals. PostgreSQL reported `42883` for 2,417 cases, `42704`
for 1,385, `42P01` for 88 and `42601` for two. The prior checked tier
rejected 3,880 and deferred 12.

These counts measure changes in each supplied environment. Of the 3,892
joint decisions, 2,439 were already invalid with the routine registry
alone, 1,235 with the type inventory alone and 159 with either inventory.
The remaining 59 had deferred with each single inventory and with the
table list alone. The gate separately pins those 38 function and 21
routine-literal cases across all three narrower contexts. Of the full
3,892, 45 already had a different refutation with the table list alone.
The populations overlap.
