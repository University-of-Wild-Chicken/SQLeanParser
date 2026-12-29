# Polymorphic, variadic and defaulted SELECT calls

Consider three positional calls in the declared PostgreSQL 16.15 catalog.

```sql
SELECT f1(2, 4.5) AS pair;
SELECT polyf(int4range(42, 49), 11, 2::smallint);
SELECT polyf(int4range(42, 49), 11, 4.5);
```

The first uses `f1(anycompatible, anycompatible) RETURNS anycompatiblearray`.
Both inputs promote to `numeric`, so the column named `pair` has type
`numeric[]`. The other calls require a declaration with arguments
`(anycompatiblerange, anycompatible, anycompatible)`. The `int4range`
requires an integer element. The small integer widens to integer and
the second call produces `int32[]`. The last call needs a numeric
element, which cannot satisfy the range constraint. With the complete
reported overload list PostgreSQL rejects the call with `42883`.

## Catalog and assumptions

The `sqlean-pg16-call-resolution-v0.1` profile follows the previous
call actions when the diagnostic is still `function_signature`. It
accepts `{"tables":[]}` and an optional empty `rawModeVariables` list.
It leaves the old application obligation in the top-level `application`
field. Supplied routine registries, nonempty tables and richer catalogs
retain their earlier interpretation.

The profile assumes the indicated declarations and named types are
visible with `pg_catalog` before `public`. Several upstream tests redefine
a function name between calls. Each result is conditional on its
specific bindings, including argument types, default count, set mode and
return type. It makes no claim that a fresh cluster contains the test
routines, or that every test file uses the same overloads throughout.

The ordered `staticContract.bindings` list identifies the chosen schema,
name, catalog argument types and declared result at each site. It also
gives the supplied types, the instantiated argument types after
coercion and variadic expansion, and the specialized result.
For example, `myleast(VARIADIC anyarray) RETURNS anyelement` consumes
a homogeneous tail. Its element must also have an array type for
PostgreSQL to pack the variadic arguments. Omitting all arguments is
outside that signature. For `dfunc(int,int,int,int)` with four defaults,
zero through four supplied arguments satisfy the arity bound.

The rule handles closed target lists of unqualified positional calls,
bounded literal casts, arrays, range containment and optional constant
limits. It checks unknown string input when a concrete target is known.
It keeps the same element across traditional polymorphic positions,
and computes a common type for supported compatible numeric positions.
A range and its multirange share a specific catalog identity. Matching
subtypes alone cannot substitute another named range. The ranking rule
prefers exact inputs, then text matches for unknowns, then fixed arity.
It requires a unique preferred choice in this bounded model. The
reported binding remains an explicit premise of the contract.

Rejections concern one outer call with typed inner expressions.
The `unresolved` field lists its actual types, required complete set
of candidate declarations, and SQLSTATE. A verified conflict in arity
or polymorphic constraints gives `42883`. A single unary `anyelement`
candidate with an unknown input and no type witness gives `42804`.
Other unresolved cases, including unmodeled overload ambiguities, can
remain unsupported. The descriptor and status cover analysis only.
Privileges, routine bodies, evaluated defaults, domain checks at
execution and the contents of SQL strings are external.

## Proofs and differential checks

[CallResolution.lean](../SQLean/SelectContract/CallResolution.lean)
proves the chosen candidate is eligible, maximally ranked and unique
for the request. Every supplied position has an accepted concrete
input. The conditional analysis judgment requires the computed descriptor
and a matching resolver at every site. A conflicting binding excludes
that judgment. For a certified failure, no inventory instantiation can
accept all the inputs and no selected site can witness the failed request.

Run the [native gate](../scripts/check_call_resolution_cli.py) with
the PostgreSQL 16.15 installation and its contributed modules.

```sh
python3 scripts/check_call_resolution_cli.py --binary .lake/build/bin/sqlean \
  --local-bin /usr/lib/postgresql/16/bin --report-json /tmp/call-resolution.json
```

The gate pins both spellings, typed trees and previous compact reports
for all 343 SELECTs left at this diagnostic in the previous pass. It
checks 170 decisions and preserves the other 173 reports. All 170 inputs
receive `42883` on a fresh server. The isolated fixture installs
`pgcrypto`, `dblink` and `hstore`, six public ranges, four domain
identities, and inert signatures selected from 63 reviewed upstream
function declarations. It represents the two `sepgsql` catalog
signatures with inert functions. It never loads the security module,
installs source bodies or executes the input SELECTs.

The gate compares 124 inventory entries against `pg_proc`. With that
catalog, 155 successful analyses yield 169 columns. For 249 function
sites across 96 selected declarations, the gate recovers the selected
function OIDs and specialized inputs and results from unread temporary
view definitions. It expands server-packed variadic arrays and compares
domain identities with wire base types. The 15 refusals include 13
signature conflicts and two unknown-element failures. All 170 pairs
also pass through the direct contract and checked CLI modes. Controls
exercise shadowing, changed overloads, incomplete inputs, malformed
casts, extra catalog fields and a variadic element without an array type.

Use `--baseline` with the prior executable to recover the same native
observations alongside the deferred reports. The call-actions and
required-calls gates support `--before-call-resolution` for their
earlier compact snapshots.
