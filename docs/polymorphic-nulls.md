# Mixed argument types and untyped NULL in SQL and PL/pgSQL calls

A JSON null in `routineInvocationTypes` denotes a supplied, untyped SQL NULL.
Every input position still needs an entry. A null in `routineInvocationArguments`
instead supplies a value of an already known type.

For a declaration with `anyarray` and `anyelement` parameters the following
snapshot provides the missing element type through the array.

```json
{"tables": [], "routineInvocationTypes": ["integer[]", null]}
```

The [Lean judgment](../SQLean/RoutineContract/UnknownArguments.lean) separates
the simple family from the compatible family and proves uniqueness of each
choice. Here it produces `["integer[]", "integer"]`. An entirely unknown
simple family fails with SQLSTATE 42804. A compatible family with no known
members defaults to text, unless a range or multirange still lacks an identity.
A known subtype alone cannot identify a range. For a single `anyenum`
argument, the unknown input eliminates the candidate during lookup with 42883.

Known elements in the simple family must agree. The compatible family
widens scalar and array elements by the ordinary directional common-type
rule. An observed range or multirange fixes its subtype. For the input
signature `(anycompatiblerange, anycompatible, anycompatible)` the results are

| Supplied types | Resolution |
| --- | --- |
| `["int8range", "integer", null]` | `["int8range", "bigint", "bigint"]` |
| `["int4range", "bigint", null]` | 42883 at lookup because the range cannot widen |
| `[null, "integer", "bigint"]` | 42804 because the range identity is missing |

The Lean checker proves that every selected element accepts every known
member of its family. It rules out a family by checking every stock target,
or rules out a candidate from a known shape mismatch such as a scalar in an
array position. Lookup precedes resolution of unknown inputs.

The report stores the phase and SQLSTATE for untyped inputs in
`polymorphicNulls`. Additional lookup and array-identity refutations for
fully typed inputs use `polymorphicBinding`. On success the checker sends the resolved vector
to the existing specialization and body checks. PL/pgSQL reports registration
separately. The rule assumes one installed candidate with stock type
identities, arguments in input order and a packed array for a variadic
parameter. The admitted elements include boolean, the six ordinary
numeric types, text, name, character, varchar, bit, varbit, date, time and
timestamp with and without time zone, interval, UUID, JSON, JSONB, bytea,
the built-in range and multirange types and the arrays of those 35
identities. Competing overloads, domain identities and conversion of
unknown string literals remain outside this rule.

The [native comparison](../scripts/check_polymorphic_nulls_cli.py) checks
every nonempty subset of unknown positions in a representative input vector
for 90 SQL and 18 PL/pgSQL declarations. On each spelling, the SQL calls
yield 112 successes and 116 type failures. The PL/pgSQL calls yield 25
successes, 24 type failures and one lookup failure. Successful calls are
also checked with all inferred types written explicitly.

The [mixed argument replay](../scripts/check_polymorphic_mixed_cli.py)
derives 944 distinct declaration and input pairs from 66 SQL and 12 PL/pgSQL
declarations in that population. It substitutes argument types in both orders
within a family and optionally leaves another position untyped. It also
probes container and nonarray shape conflicts.
Both spellings are registered and invoked in separate PostgreSQL 16.15
transactions. The test compares both assurance levels to the server, and
reruns every successful inferred call with the resolved types written
explicitly. Counts below are per spelling.

| Calls | SQL | PL/pgSQL |
| --- | ---: | ---: |
| Additional fully typed lookup refusals | 322 | 67 |
| Mixed inputs with untyped NULL accepted | 36 | 18 |
| Mixed inputs with untyped NULL refused at lookup | 201 | 71 |
| Missing range identity after widening | 12 | 6 |
| Previously decided controls | 176 | 35 |

Before this extension 389 fully typed calls returned `unsupported` and 344
calls with untyped inputs returned `environment.routineInvocationTypes`.
The controls include two SQL bodies whose argument types resolve before
timestamp addition fails with 42883. The replay distinguishes this operator
error from rejection of the routine candidate.

## Fixed positions and enum lookup

A fixed position accepts an untyped NULL or an implicit conversion to the
declared parameter type. For example, `smallint[]` can fill an `integer[]`
slot, but a `bigint[]` argument requires narrowing. PostgreSQL rejects
that candidate with `42883` even when another argument is an untyped NULL.
The checker validates modifiers before comparing type identities. A
`varchar(9)` can fill a `text` slot. Built-in scalar, array, range and
multirange inputs in the closed profile cannot identify an `anyenum`
argument. A named user enum still needs the nominal catalog.

`Assignment.no_fixed_conflict` proves that any completed assignment passes
every fixed-position test. The [fixed-position comparison](../scripts/check_polymorphic_positions_cli.py)
uses the reviewed input slots of 12 SQL and two PL/pgSQL declarations.
Both SQL spellings and assurance levels are checked on each vector.

| Supplied types | Accepted | Lookup failed (42883) | Indeterminate (42804) |
| --- | ---: | ---: | ---: |
| Fully typed | 45 | 683 | 0 |
| One untyped NULL | 4 | 631 | 41 |

Of these 1,404 vectors, the prior parser deferred 678, treated 663 as
malformed type vectors and decided 63.

Ten separate checks exercise array bounds with typed and untyped NULLs.
PostgreSQL accepts `varchar(9)[2147483647]` and its `ARRAY` spelling.
The next integer exceeds the grammar's `Iconst` limit. PostgreSQL reports
`42601` in SQL and the checker rejects the malformed invocation metadata
before resolving the array's type.

## Ranges as elements and strict scalar functions

A range in an `anyrange` slot supplies the range's subtype. In an
`anyelement` slot it supplies its own identity. For example, given
`(anyelement, anyarray)`, the vector `["int4range", null]` resolves to
`["int4range", "int4range[]"]`. With `(anyelement, anyrange)`, the
vector `[null, "int4range"]` resolves to `["integer", "int4range"]`.

Once type resolution succeeds, a STRICT scalar SQL function with an
untyped NULL argument returns NULL even when evaluation of its body on
non-null arguments would encounter a missing or ambiguous operator.
`Skips.all_images` proves that changing the nullness of the other inputs
cannot make the call enter the body. For a skipped operator failure,
`routineBodySkipped` records the actual call and `nonNullBodyDiagnostic`
preserves the separate body analysis. A fully supplied type vector alone
gives no evidence that an argument value is null.

The [element comparison](../scripts/check_polymorphic_elements_cli.py)
covers 47 SQL and six PL/pgSQL declarations. Their 473 argument vectors
give 348 successes, 75 indeterminate types, 30 lookup refusals, 12 missing
MIN overloads for ranges or multiranges and eight return type mismatches.
The prior parser classified 455 of these vectors as malformed input and
decided 18. Separate STRICT controls compare ten non-null calls with 30
calls where one operand is NULL. Six of the latter also occur in the 473
vectors. In the other 24 cases the prior result incorrectly applied the
non-null operator error to a skipped call.

## Arrays as element types

An `anyelement` or `anycompatible` input can itself be an array. For
`(anyelement, anyelement)`, the supplied types `["integer[]", null]`
resolve both arguments to `integer[]`. The same inputs for
`(anyelement, anyarray)` require an array whose element is `integer[]`.
There is no such catalog entry. Writing `integer[][]` still denotes the
same OID as `integer[]`, with `integer` as the element.

| Formal inputs | Supplied types | Result |
| --- | --- | --- |
| `anyelement, anyarray` | `["integer[]", "integer[][]"]` | The known element identities disagree at lookup (42883) |
| `anyelement, anyarray` | `["integer[]", null]` | The inferred array OID is missing (42704) |
| `anycompatible, anycompatible` | `["time", "interval"]` | The scalar type categories differ (42883) |
| `anycompatible, anycompatible` | `["time[]", "interval[]"]` | Both arrays can widen to `interval[]`. A return type of `anycompatiblearray` would then require a missing OID (42704) |

The [Lean resolver](../SQLean/RoutineContract/UnknownArguments.lean)
proves in `array_forced` that every admissible binding for an observed
array element must itself be an array. The theorem `no_array_oid`
excludes every candidate array OID from providing such an element.
A compatible array input or scalar return requires that lookup before a
missing compatible range can be diagnosed. A failure to find a routine
still precedes either error.

For PL/pgSQL functions that return their input plus a constant or an array
starting with such an addition, [`MissingOffset.enters`](../SQLean/PLpgSQL/PolymorphicOperator.lean)
proves that a non-strict call enters the operation even with a null input.
The body can therefore raise 42883 for the addition after argument
resolution succeeds. STRICT SQL calls with an untyped NULL bypass the
body. Fully typed controls exercise their body with non-null operands.

The [array replay](../scripts/check_polymorphic_arrays_cli.py) tests both
SQL spellings and both assurance levels against PostgreSQL 16.15. The
2,168 distinct declaration and argument pairs cover 90 SQL and 17 PL/pgSQL
declarations. The preceding parser deferred 1,096 of them and treated 760
as malformed metadata. The other 312 are prior decisions, including 35
generic operator failures that now report a SQLSTATE.

| Invocation outcome | SQL | PL/pgSQL |
| --- | ---: | ---: |
| Success | 592 | 75 |
| No matching routine (42883) | 937 | 196 |
| Missing array OID (42704) | 182 | 71 |
| Undetermined range or multirange (42804) | 40 | 5 |
| Missing addition operator (42883) | 25 | 15 |
| Missing MIN overload (42883) | 6 | 0 |
| Output assignment mismatch (42P13) | 24 | 0 |

Separately, 15 parameterized SELECT pairs check exact output types and
collations. In particular, `quote_nullable(name)` selects the text
overload and retains C collation. `LEAST` and `GREATEST` retain the
leading name type and C collation when combined with its text aggregate.
The prior parser deferred ten of these pairs.

Another 19 calls test competing errors. When an array-valued element
would need its own array type, PostgreSQL can report a missing type
(`42704`) or an unresolved range (`42804`) depending on which argument
it substitutes first. The checks include both argument orders, simple
and compatible families in one call, and nonarray return constraints.
A single OUT or TABLE column determines the scalar result type. Multiple
OUT fields are resolved later, when PostgreSQL constructs the record.

## Positional SQL calls before packing

For an ordinary call to one installed SQL function or procedure, supply
`routinePositionalTypes` in call order. For example, given
`cleast_accum(anycompatible, VARIADIC anycompatiblearray)`, the call
`cleast_accum(1, 2::bigint, NULL)` has this input.

```json
{"tables":[],"routinePositionalTypes":["integer","bigint",null]}
```

The compatible family selects `bigint`. The last two arguments become a
non-null `bigint[]`. The report's `positionalCall` field records the
supplied count, the element type, the number of packed elements and the
input vector sent to the body checker. A `packed` or `positional` stage
means that the call has reached that checker. The checker may still
reject the call or its body.

Use this field for ordinary positional arguments. Use
`routineInvocationTypes` for inputs already in declaration order with the
final array supplied explicitly by `VARIADIC`. Omit trailing defaulted
arguments by shortening the positional list. A null slot is an untyped
SQL NULL and consumes a position. Functions omit pure OUT positions.
CALL requires a null placeholder for each such position. For an anonymous
record result, include the caller's `plpgsqlExpectedRecord` descriptor.

The [Lean rules](../SQLean/RoutineContract/PositionalArguments.lean)
check the 100-argument limit before arity. The admitted defaults are
polymorphic NULL, a text literal cast to text and fixed Boolean literals.
The expanded form requires at least one element. It covers one
polymorphic family, with optional fixed arguments or leading elements of
that family. Candidate lookup precedes type inference. A selected array
element that is already an array has no further array OID. The packing
proof preserves the original declaration for body specialization.
For [named calls](#named-and-mixed-calls) supply the call text. Competing
overloads, variadic defaults and user-defined casts need additional evidence.

The [PostgreSQL 16.15 comparison](../scripts/check_polymorphic_positional_cli.py)
uses both spellings and both assurance levels on 712 calls across 90
upstream declaration occurrences. Repeated declarations account for 58
duplicates, leaving 654 distinct SQL and argument combinations. The
preceding parser deferred all 712 under this input. The arity tests,
omitted defaults, NULLs and variadic calls give these results.

| Outcome | Calls |
| --- | ---: |
| Accepted | 294 |
| Argument limit exceeded (54023) | 7 |
| Arity mismatch (42883) | 232 |
| Expanded candidate mismatch (42883) | 89 |
| Other candidate mismatches (42883) | 2 |
| Undetermined type (42804) | 16 |
| Missing array type (42704) | 36 |
| Missing MIN overload in the body (42883) | 36 |

## Typed NULLs and STRICT functions

With `routineInvocationTypes`, supply `routineInvocationNulls` as one
Boolean per input to indicate which evaluated values are NULL. After
successful type resolution, a STRICT scalar SQL function returns NULL
when any flag is true. For a variadic parameter this flag describes the
whole array. A non-null array containing only NULL elements still
enters the body. For example, `myleast(VARIADIC NULL::bytea[])` returns
NULL, while `myleast(VARIADIC ARRAY[NULL::bytea])` reaches the missing
`min(bytea)` overload. The report retains that non-null body diagnostic
separately when it proves a skip.

On 94 typed calls the earlier checker rejected 65 that PostgreSQL skipped
and deferred two. PostgreSQL skips 74, accepts two additional non-null
calls, rejects 17 for missing operations and one for an ambiguous addition.
A separate packed comparison covers 58 calls. Four previously deferred
bytea aggregates now fail with 42883, and two procedure output mismatches
fail with 42P13. The remaining 52 SQL and PL/pgSQL calls now report 42883
for adding an integer to bytea, a range or a multirange.

## Named and mixed calls

Use the declaration as the SQL input. Supply a schema with an empty table
list and a `routineNamedCall` string containing one schema-qualified
`SELECT` target or `CALL`. For example, with the following installed
declaration

```sql
CREATE FUNCTION dfunc(a anyelement, b anyelement = NULL, flag bool = true)
RETURNS anyelement AS $$
  SELECT CASE WHEN $3 THEN $1 ELSE $2 END
$$ LANGUAGE sql;
```

the caller can skip the middle argument and name the last one.

```json
{"tables":[],"routineNamedCall":"SELECT public.dfunc(1, flag := false)"}
```

The [named argument checker](../SQLean/RoutineContract/NamedArguments.lean)
parses the caller with the PostgreSQL grammar and typed parser.
It records zero-based positions `[0,2]`, default `[1]`, and input
types `["integer","integer","boolean"]` in `namedCall`. The untyped
NULL default acquires its type from argument `a`. The `nullInputs`
flags describe all inputs in declaration order. The report covers
invocation and body checking under the stated installation assumptions.
Registration remains a separate judgment.

[Ordinary positional SQL targets](polymorphic-targets.md) can omit
a suffix of defaulted inputs. For the declaration above,
`SELECT public.dfunc(1)` uses both defaults and contributes a single
integer column to the SELECT list.

For [anonymous SQL records](polymorphic-records.md), the same
`routineNamedCall` field can also supply a positional call or a single
`SELECT * FROM` range item with a caller-defined row. For a
[declared SQL result](polymorphic-from.md), the specialized declaration
supplies the fields. This includes OUT parameters and RETURNS TABLE.

Both `=>` and `:=` label arguments. Positional arguments can precede
the labels. Labels are unique, and a name cannot reuse an earlier
positional argument. Each omitted parameter must have a stored default.
For functions, OUT and TABLE fields do not take call slots. For
procedures, a typed OUT placeholder participates in type resolution and
is removed before the body receives its inputs.
[Positional SQL procedures](polymorphic-procedures.md) also report
the positions passed to the body and the projected OUT and INOUT fields.

The checker selects a common type in *call order*. For a pair of
`anycompatible` parameters, `y => NULL::text, x => NULL::varchar` selects
text. Reversing those arguments selects varchar. The proof shows that
the completed positions cover each slot exactly once and that successful
bindings give unique body input types. Stored defaults participate after
candidate selection. A conflicting explicit argument can rule out the
candidate with `42883`. A conflicting polymorphic default can produce
`42804` after lookup.

The profile assumes one installed candidate, PostgreSQL 16.15 built-in
types and casts, and a public schema for unqualified declarations.
Argument expressions can be NULL, NULL cast to a supported type without
modifiers, booleans, signed int4 and int8 literals, or the [literal casts
and arrays](#typed-literals-in-named-calls) below. Other expressions,
extra query clauses and mixed context inputs
remain outside this contract. An ordinary named call cannot expand a
variadic parameter. For [variadic SQL calls](#variadic-sql-calls), an explicit VARIADIC argument can use named notation.

The [native comparison](../scripts/check_polymorphic_named_cli.py)
runs both spellings of 90 SQL and 18 PL/pgSQL declaration occurrences.
The preceding checker deferred all 594 cases under the supplied calls.
There are 444 distinct SQL declaration and call pairs and 142 distinct
PL/pgSQL pairs. The counts include repeated upstream occurrences.

| Outcome | SQL | PL/pgSQL |
| --- | ---: | ---: |
| Accepted | 202 | 73 |
| Name, argument or candidate mismatch (42883) | 143 | 30 |
| Duplicate name or late positional argument (42601) | 80 | 30 |
| Unresolved polymorphic type (42804) | 25 | 9 |
| Missing array type (42704) | 1 | 0 |
| Too many arguments (54023) | 1 | 0 |

Eight separate calls exercise default conflicts, OUT slots and variadic
expansion. Fourteen guards check unsupported syntax and contexts.
A former guard now verifies both defaults and the result type of the
positional call above.
[Lean checks](../Tests/PolymorphicNamed.lean) exercise reordering,
defaults, typed output arguments and error precedence.


### Typed literals in named calls

A named call can supply a non-null array even if none of its cells has
a value. For the upstream strict PL/pgSQL function `rwagg_finalfunc`,
the following call enters the body and returns four NULL elements.

```json
{"tables":[],"routineNamedCall":"SELECT public.rwagg_finalfunc(x=>ARRAY[NULL::integer])"}
```

With `x=>NULL::integer[]`, the argument itself is NULL and the body is
skipped. Both calls bind the same input type. The [Lean rules](../SQLean/RoutineContract/NamedLiterals.lean)
derive type and nullness for each written argument before reordering.
The rule for a one-dimensional constructor selects a unique element type
and checks every cell against it. A nonempty constructor uses common-type
selection unless an explicit array cast supplies the element type. An
empty constructor requires the cast. An unknown string inside the
constructor can become text or varchar. Other input conversions stay
deferred.

The scalar rules cover Boolean, text and varchar literals with matching
casts and signed whole numbers in the int8 range cast to smallint,
integer, bigint or numeric without modifiers. Each integer cast must
fit its target at the point where it occurs. For example,
`(-32768)::smallint` fits, and `-32768::smallint` defers because
PostgreSQL casts the positive token first.

For a bare string in a function call, the checker first resolves the
argument type without assigning an OID to the string. It checks that
the corresponding input in declaration order has type text or varchar
and records the argument as non-null. For instance, with two anyelement
arguments, `b=>'q',a=>'v'::text` binds both to text. The checker
leaves other string conversions, out-of-range casts, ragged arrays
and unresolved string inputs open.

A [two-dimensional constructor](polymorphic-from.md) such as
`ARRAY[ARRAY[1], ARRAY[2]]` requires nonempty rows with equal widths
and the same element type. It binds `integer[]`. The extra matrix
control and its ragged counterpart are outside the following table.

The [PostgreSQL 16.15 comparison](../scripts/check_polymorphic_literals_cli.py)
runs both declaration spellings in contract and checked modes. The earlier
binary deferred all 81 declaration and call pairs.

| Declarations | Accepted | Rejected with 42883 | Rejected with 42601 |
| --- | ---: | ---: | ---: |
| Four focused SQL functions | 52 | 6 | 1 |
| Vendored SQL function with defaults | 5 | 1 | 0 |
| Vendored PL/pgSQL functions | 14 | 2 | 0 |

The comparison checks the native result type and strict behavior on the
focused functions, and checks the native rows for the upstream calls.
The [Lean tests](../Tests/PolymorphicLiterals.lean) cover type selection,
integer limits and refusal boundaries. These are judgments about supplied
calls. A declaration in isolation still has a conditional body contract.

## Variadic SQL calls

For a single installed SQL function with a final polymorphic array
parameter, `routineNamedCall` accepts both positional expansion and a
packed array. Given a strict function
`f(a anyelement, VARIADIC b anyarray)`, these calls bind identical input
types but reach different execution paths.

| Call | Input null flags | Action |
| --- | --- | --- |
| `SELECT public.f(1, NULL::integer)` | false, false | Check the body |
| `SELECT public.f(a=>1, VARIADIC b=>ARRAY[NULL::integer])` | false, false | Check the body |
| `SELECT public.f(1, VARIADIC NULL::integer[])` | false, true | Skip the body |

[The binding rules](../SQLean/RoutineContract/NamedArguments.lean)
check the grammar and typed AST, then resolve literal types in written
order. An expanded tail must be nonempty. `Expansion.unique` proves that
the input vector is unique, and `Expansion.shape` proves that its final
null flag is false. With explicit VARIADIC, `Layout.marked` proves that
the marked argument occupies the declared variadic slot. The checker
passes the resulting type vector to the SQL body checker in declaration
order. The `namedCall` report distinguishes `explicit` and `expanded`.

The profile covers the anyarray and anycompatiblearray families. Fixed
inputs can be ordinary types or elements of the same family. It assumes a
sole installed candidate in the named schema, stock casts and no defaults.
Unknown strings requiring array input conversion, additional query
clauses and mixed registration contexts remain outside this contract.

[Lean tests](../Tests/VariadicCall.lean) exercise packing, name order,
type promotion and strictness. The [PostgreSQL 16.15 comparison](../scripts/check_polymorphic_variadic_cli.py)
replays both declaration spellings in both assurance modes. The earlier
binary deferred all 214 pairs. Six upstream declarations account for
138 pairs with 83 successes and 55 errors. Two additional named
declarations account for 76 pairs with 39 successes and 37 errors.
Ten separate controls retain their unresolved contexts.
