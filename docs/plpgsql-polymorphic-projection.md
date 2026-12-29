# PL/pgSQL array subscripts and notices

Three PostgreSQL 16.15 regression functions have symbolic body decisions
with `{"tables":[]}`. The contract tier returns `valid` and the checked
tier returns `checked`. The `polymorphicReturn` object names the operation
and its scope. The separate `invocationAssurance` keeps the unresolved
caller contract, including argument types, tokens and obligations.
Registration still has its own unsupported creation judgment.

## Reading a cell into a fresh array

In `aggregates.sql` line 1256, `rwagg_sfunc(x anyarray, y anyarray)` returns
`array_fill(y[1], ARRAY[4])`. Its first argument participates in type
resolution. Only the second supplies the value. At line 1263, the strict
`rwagg_finalfunc(x anyarray)` assigns the same expression over `x` to a
local variable declared with `x%TYPE`, then returns that variable.

| Call | Result |
| --- | --- |
| `rwagg_sfunc(NULL, '[0:1]={3,8}'::int[])` | `{8,8,8,8}` |
| `rwagg_sfunc(NULL, ARRAY[[1,2],[3,4]])` | `{NULL,NULL,NULL,NULL}` |
| `rwagg_sfunc(NULL, ARRAY[]::int[])` | `{NULL,NULL,NULL,NULL}` |
| `rwagg_sfunc(NULL, NULL::int[])` | `{NULL,NULL,NULL,NULL}` |
| `rwagg_finalfunc(NULL::int[])` | SQL NULL, body skipped |
| `rwagg_sfunc(NULL, '0 1'::oidvector)` | `22P02` at return conversion |
| `rwagg_finalfunc('3 4'::int2vector)` | `22P02` at assignment |

The scope `ordinary-array-bindings` requires the resolved inputs and
result to be the ordinary array associated with the selected element.
One subscript reads a single cell at the actual lower bound plus its
offset. It produces NULL for a missing cell or a rank other than one.
The output is a new one-based array. The operation lists a subscript
for each output cell, so the same rule covers `ARRAY[a[0],a[1],a[3]]`.
A NULL cell still occupies one position.

### Why a vector call needs its own judgment

Both stock vectors can bind `anyarray`. Constructing a fresh array over
their elements produces `oid[]` or `smallint[]`. The PL/pgSQL conversion
uses type I/O. The ordinary array text begins with `{`, which cannot
begin the first integer in either vector input syntax. The conversion
therefore fails even when every constructed cell is NULL.

For example, the following context gives the final function a present
vector input.

```json
{"tables":[],"routineInvocationTypes":["int2vector"],"routineInvocationNulls":[false]}
```

The contract rejects this call with `postgresql.22P02`. The
`vectorConversion` field records `assignment` as the site. A true NULL
flag yields `strict-bypass` and `routineBodySkipped`. Without flags a
strict call remains unresolved. All argument slots must specify the
same stock vector type. A non-strict call enters for any NULL flags,
so the flags may be omitted. These judgments assume successful argument
binding and evaluation, stock casts, unshadowed built-ins, and sufficient
resources.

## Formatting a notice before returning a Boolean

At `updatable_views.sql` line 1192, `snoop(anyelement)` issues
`RAISE NOTICE 'snooped value: %', $1` and returns true. The scope
`all-resolved-calls` assumes successful compilation and a total type
output function. Boolean true produces `snooped value: t`. A SQL NULL
produces `snooped value: <NULL>`. A present composite with all NULL
fields uses its own record output. Percent signs in that output are
literal. The judgment describes the message before client filtering.
A strict variant called on NULL produces no message and returns NULL.

## Proof and replay

In the [Lean checker](../SQLean/PLpgSQL/PolymorphicProjection.lean),
`scalarView_exact` proves the scalar read agrees with the original array
at every rank. `ArrayBuild.cell`, `total` and `repeated` establish the
input slot and index of each cell, the unique typed result row and the
pure fill expansion. `Certificate.action`, `determined` and `trace`
account for strict bypass, the constructed result and the notice text.
`VectorType.distinct` separates the resolved descriptors.
`ArrayBuild.incompatible` and `VectorCall.entered` prove the prefix
violation under the modeled stock vector input rule.
`VectorCall.dispatch` connects the supplied flags to entry or bypass.

The [Lean regressions](../Tests/PLPolymorphicProjection.lean) check
subscript bounds, rejected rewrites, strictness and caller metadata.
The [native gate](../scripts/check_plpgsql_polymorphic_projection_cli.py)
compares both spellings and both tiers for the three pinned definitions
and three variants. Its 344 PostgreSQL 16.15 calls comprise 208 ordinary
array calls, 48 vector calls including eight strict bypasses, 16
resolution or compilation failures and 72 notice calls. Run it with
`--local-bin` pointing to the PostgreSQL binaries and `--binary` pointing
to the parser. Add `--baseline` only when checking the earlier binary
that deferred all six definitions.
