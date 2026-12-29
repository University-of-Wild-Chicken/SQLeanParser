# Projecting the output of a polymorphic function in FROM

Supply an installed function declaration and put the caller query in
`routineNamedCall`. This example names the function range `r`, renames
its first field, adds ordinality and projects the fields in a new order.

```sql
CREATE FUNCTION bounds(x anyrange)
RETURNS TABLE(lo anyelement, hi anyelement)
LANGUAGE sql AS 'SELECT lower(x), upper(x)';
```

```json
{"tables":[],"routineNamedCall":"SELECT r.ordinality AS n, r.*, first FROM public.bounds(int4range(1,4)) WITH ORDINALITY AS r(first)"}
```

The range exposes `first`, `hi` and `ordinality`. The query returns
five columns. The additional `rangeProjection` evidence reads

```json
{
  "columns": [
    {"name":"n","type":"bigint","nullable":false},
    {"name":"first","type":"integer","nullable":true},
    {"name":"hi","type":"integer","nullable":true},
    {"name":"ordinality","type":"bigint","nullable":false},
    {"name":"first","type":"integer","nullable":true}
  ]
}
```

The projection reports base type identities. The function's
[declared row](polymorphic-from.md) or [caller-supplied record
descriptor](polymorphic-records.md) remains separate, including
the types used for assignment to the output fields.

## Resolution order

1. Resolve the installed function, arguments, defaults and result
   descriptor. Check the FROM item, including column aliases and
   ordinality, before resolving the SELECT list.
2. Resolve each target against that same namespace. A preceding
   target alias never changes it. An unqualified column takes
   precedence over a range with the same name. Otherwise a reference
   to the range itself yields its single scalar or a record. An
   anonymous record with a one-column definition list retains its
   record identity.
3. Expand each wildcard in place. Repeated fields and labels are legal.
4. Check [WHERE conditions](polymorphic-filters.md), then
   [ORDER BY and DISTINCT](polymorphic-order.md). Hidden sort keys and
   the expanded row must fit within PostgreSQL's limit of 1,664 columns.
5. Continue with the prior strictness, body and row-transfer checks.
   A name error in the SELECT list takes priority over a later
   failure such as an incompatible assignment in the SQL body.

The [Lean rules](../SQLean/RoutineContract/RangeProjection.lean)
prove uniqueness of each target and of the complete ordered projection.
A missing relation, an unbound plain column or an ambiguous name
precludes a derivation for the whole list. The reported `targetIndex`
counts written targets from zero, including a single position per
wildcard. The first failing position is unique. With the given range
binding, successful certification is equivalent to a derivation
whose expanded width fits the limit.

A qualified name without a matching field can require a separate
function lookup. For example, PostgreSQL 16.15 accepts
`SELECT t.length FROM public.f('value'::text) AS t(a)` when `f`
returns its text argument. These lookups remain deferred.
[Boolean targets](polymorphic-predicates.md) can also refer to the
function range. [WHERE filters](polymorphic-filters.md) follow the
target checks. Other expressions, joins, multiple functions,
additional clauses and competing overloads are outside this projection rule. The supplied
context assumes an installed candidate, stock types and casts.
The existing `SELECT * FROM` path retains its original report.

## Native replay

Both replays pin distinct declaration and caller pairs on PostgreSQL
16.15. Each compares the original and canonical declarations at
both assurance levels and counts a pair once. The previous binary
deferred the full population in this supplied-call context.

| Population | Declarations | Valid | Invalid |
| --- | ---: | ---: | ---: |
| Upstream SQL with declared results | 80 | 810 | 650 |
| Upstream PL/pgSQL | 18 | 172 | 152 |
| Upstream SQL returning anonymous RECORD | 2 | 29 | 31 |
| Additional SQL returning anonymous RECORD | 5 | 61 | 64 |

The [declared result replay](../scripts/check_polymorphic_projection_cli.py)
includes 1,664 and 1,666 projected columns, duplicate aliases, hidden
qualifiers, strict NULL calls and competing error phases. The
[record replay](../scripts/check_polymorphic_record_projection_cli.py)
checks one-column records, renamed members of ROWS FROM, omitted and
duplicate definitions and assignment failures. The
[Lean examples](../Tests/RangeProjection.lean) contrast column
shadowing, scalar ranges and whole records. These calls supply
invocation context and leave the no-caller declaration counts unchanged.
