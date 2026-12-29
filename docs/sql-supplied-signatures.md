# SQL definitions with an explicit table list

With an explicit empty table list, the 434 pinned SQL definitions yield
291 valid and 143 invalid results under the indicated
catalog and body assumptions. The
[signature replay](../scripts/check_sql_signature_obligations_cli.py)
checks both spellings of the original 194 conditional cases. Of those,
132 succeed and 62 fail. [Body lookup](body-lookup.md) separates
registration from first invocation. In particular, the definition
of `wrap_do_analyze` requires the [table function](table-source-lookup.md)
`do_analyze()`. With the stock routine namespace it fails with `42883`.
The test also supplies an integer-returning function with that name
and checks successful creation.

A framed window projection,
a [stock setting sequence](sql-session-projection.md),
21 [polymorphic projections](sql-polymorphic-projection.md),
31 [array and range bodies](sql-polymorphic-containers.md), 22
[operator bodies](sql-polymorphic-operators.md) and 16 bodies with
[array edits, text conversion or indexed records](sql-polymorphic-frames.md)
type-check under their respective binding assumptions. All 90 polymorphic
declarations retain their caller obligations in `invocationAssurance`.
The initial profile also keeps all 90 invocation obligations.
Two parameterized result mismatches and two
[declaration errors](sql-declaration-exclusions.md) give 42P13.
For 67 nominal signatures, the checker lists type lookups in declaration
order, including array identity, argument modes and result positions.
The [SQL validator](sql-signature-actions.md) derives 37 successful
registrations under explicit type layouts. It also identifies 25 missing
first relations, one missing sequence and four missing callees when the
corresponding lookup is closed. The independent bootstrap
check finds three absent destination schemas and 64 absent types.
The table list alone cannot establish either absence.

The [procedure checker](procedure-transitions.md#quoted-sql-bodies)
binds two quoted SQL bodies. One registration succeeds and the other
fails with `0A000` because the callee has output parameters.
The [catalog maintenance rule](catalog-maintenance.md#sql-routine-body)
checks registration of `do_analyze()` and resolves its `ANALYZE pg_am`
command under the reported caller assumptions. The
[paired replay](corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/README.md)
includes this definition.

The remaining 27 have a structured conditional judgment.

* 11 require a scalar overload registry,
  2 require visible relation names for a regclass literal and 2 require a
  composite default descriptor.
* 12 identify SQL registration and utility prerequisites. These distinguish
  the fresh registration judgment from the settings, roles, subscriptions
  and privileges required at invocation.

A supplied `routineRegistry` closes application overload lookup. Complete table
descriptors also support named argument fields, filtered SETOF rows and
two-integer composite defaults. For nextval, supply
`languageRoutineState.visibleRelations` with stock search path and
`registerSql=false` for the binding judgment. An existing table, like a
sequence, can bind a regclass literal. Only execution checks sequence kind.
Use `registerSql=true` to request the separate installation judgment.
The signature gate on PostgreSQL 16.15 creates declarations inside rolled-back
transactions and never invokes their bodies.

## SQL callees on an application search path

For the 12 scalar callee definitions, supply `routineRegistry.searchPath`
as an ordered list of usable application schemas after implicit
`pg_catalog`. The registry contains all competing ordinary overloads with
explicit schema names. The multi-schema check covers positional calls to
ordinary IN signatures, including omitted trailing defaults. Temporary
schemas, unresolved path variables,
and explicitly reordered system catalogs require additional session evidence.

For a given number of arguments the first schema offering a particular
input type list hides later copies. Other input types still compete.
A qualified reference to
`public.setter` searches only `public`. When the additional lookup rule
applies, `sqlCallee` reports the path and the selected schema and input types.
Missing and ambiguous calls have no selection. A selected routine can still
fail the result check, including the separate check for a parameter default.

[The PostgreSQL comparison](../scripts/check_sql_callee_paths_cli.py)
uses both spellings of 12 definitions across six inventories plus three
additional overload cases. Of those 75 definition and registry pairs, 50
register successfully. The other 25 include 21 missing signatures, two
result mismatches, one default mismatch and one ambiguity. View dependencies
identify which overload PostgreSQL chose for the two widening cases. The
gate rolls back each installation without invoking the source body.
The 12 declarations still need a registry when only tables are supplied.

## Omitted defaults and callee kind

For a call `f(1)`, a declaration `f(integer, text DEFAULT NULL)` offers
the single integer input. On an `alt, public` path it can hide a later
`public.f(integer)`. Two such candidates in the same schema can give
`42725`. A required second argument makes the first candidate ineligible.
The [Lean selection rules](../SQLean/RoutineContract/SQLCallee.lean) prove
that every omitted position has a default, earlier schemas offer no
equivalent input list, and the selected callee and its diagnostic are
unique. The inventory describes installed overloads with valid defaults.
This check does not execute the default expressions.

The resolver ranks procedures with functions before it checks a literal
conversion. A procedure used as a function raises `42809`. A function that
returns `void` can be used in the checked cursor and FROM sites or by
a caller that discards its result. A text target admits the assignment
by conversion through I/O. An integer parameter default fails with
`42804` and `array_agg` cannot form an array of void (`42704`). In the
additional lookup reports, `sqlCallee.selectedInputs` records the full
signature. For a selected defaulted declaration, procedure or void
function, `selectedKind` and `omittedDefaults` record how the call bound.

The [PostgreSQL 16.15 checks](../scripts/check_sql_default_paths_cli.py)
apply 14 overload inventories and one void inventory to the same 12
upstream callers, then check 14 targeted calls. Of these 194 cases,
the previous parser accepted 11, rejected three and deferred 180. The
new rules accept 96 and reject 84 of the deferred cases. The earlier
14 decisions retain their statuses. A procedure-only registration
now reports `42809` before the literal input error `22P02`. Each check
uses both the source and its rendering. A view with matching input
types identifies the selected overload through `pg_depend`.
The void inventory includes the pinned bodies of `voidtest1`,
`unwanted_grant` and `do_analyze` with the public schema made
explicit. A SQL stub preserves the input and result types of the
external C function `setenv`. All registrations are rolled back and
no callee is invoked.

## Named and mixed calls inside SQL bodies

For a single expression in a quoted SELECT, an SQL-standard RETURN
or either single-statement BEGIN ATOMIC form, the checker looks up
caller parameters independently of the labels on the callee. With a
complete `routineRegistry`, it maps each supplied argument to a formal
position *before* comparing overloads on the search path. For example,
an earlier `f(b text, a integer)` can hide a later `f(a integer, b text)`
for `f(a => 1, b => NULL::text)`. Only the latter can accept
`f(1, b => NULL::text)` since the first already places the positional
argument in `b`.

The `sqlCallee` report lists `argumentNames` in source order with a null
entry for each positional input. For a selected named or mixed call,
`positions` lists the corresponding zero-based declaration indexes and
`defaults` lists the omitted indexes. The
[Lean contract](../SQLean/RoutineContract/SQLCallee.lean) proves that
these indexes account for every formal exactly once, that each omission
has a stored default and that the mapping is unique. A procedure selected
in a function expression fails with `42809` before literal conversion.

Without an overload inventory, the same projection can retain a
conditional lookup. Some errors already follow from the caller alone.
The checker transforms operands from left to right, checks the 100-argument
limit and then checks for duplicate labels and misplaced positional
arguments. An unknown earlier operand keeps a later error open. A proved
early failure reports `before-callee-lookup`. The Lean proof establishes
uniqueness of this first failure. This rule assumes stock operand types
and operators, ordinary IN parameters and a source-free single expression.
It does not evaluate the selected body, defaults or access privileges.

The [PostgreSQL 16.15 test](../scripts/check_sql_named_projection_cli.py)
compares four SQL body forms for each of 62 constructed calls and
environments. With a supplied registry, 208 formerly unsupported
source and canonical pairs give 96 successful registrations and
112 errors. With only an empty table list, 40 more pairs fail before
lookup. The test checks both assurance levels and uses `pg_depend`
on a SQL-standard projection to identify selected functions, including
ones whose result failed the original return assignment. The 248
pairs are additional tests, separate from the 434 upstream definitions.

## Refusing SQL declarations from a namespace inventory

A schema containing `"tables":[]` and `tableNamespace` provides the effective
creation schema, CREATE privileges, search path and complete relation and
type names for the listed namespaces. This profile assumes ordinary SQL
language privileges, accessible stock types and an unmodified `pg_catalog`
at the start of the type path. An empty `rawModeVariables` is optional.

For a registered destination, CREATE denial precedes type lookup
(`42501`). Otherwise the checker looks for the first non-stock type of
the declaration. A missing base name along the effective path rules
out the corresponding scalar or array, with `42704`. A declaration with
a known name still needs its OID and type metadata. The checker also
leaves unlisted destinations open, because the namespace list can
cover just the search path. A `signatureRefusal` names the destination
and either the missing privilege or the position and spelling of the
missing type.

[Refusal.excludes](../SQLean/RoutineContract/NamespaceSignature.lean)
proves that no language catalog extending the namespace registration
can supply a complete signature binding in these cases. The [native
comparison](../scripts/check_sql_namespace_signatures_cli.py) uses 67
SQL definitions from PostgreSQL 16.15. With the ordinary public search
path 64 fail type lookup and three name unlisted destinations. Adding
the two other destination schemas to the path makes all 67 type misses
decidable. A role with USAGE and no CREATE gets 67 permission failures.
Installing each first required type leaves all 67 open. Both SQL
spellings and assurance levels are checked separately.

The same proof applies to the PL/pgSQL declaration header before body
validation. The [PL/pgSQL comparison](../scripts/check_pl_namespace_signatures_cli.py)
uses the 15 upstream functions with open signature obligations. A caller
with CREATE receives 15 type failures and a caller who lacks it receives
15 permission failures. For a typed statement, the main result is the
creation judgment and `bodyAssurance` records the conditional body. For
direct assurance checks, the main result remains the body judgment and
`creationAssurance` records the refusal.
