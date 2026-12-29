# Cast and transform DDL

The `sqlean-pg16-conversion-ddl-v0.1` profile checks CREATE/DROP CAST and CREATE [OR REPLACE]/DROP TRANSFORM in PostgreSQL 16. Run the public CLI with `--assurance contract --schema catalog.json`. The full schema carries a separate `conversionState`. Accepted commands return `outputConversionState`. A [small working inventory](../fixtures/statement_families/conversion-state.json) shows its fields.

The inventory records effective type ownership and USAGE, language USAGE, function ownership and EXECUTE, ordinary or special function kinds, argument/result OIDs, volatility, set-returning status, type storage layout, and pinned objects. It supplies the current registered casts, language transforms and their normal outgoing dependencies. Drop clearance separately identifies incoming dependencies and extension membership. Registered type and procedure names must be complete in the search path, which starts with `pg_catalog` for this profile.

Cast registration checks type ownership and USAGE on both types according to PostgreSQL's rule that the actor owns at least one endpoint. Pseudo-types are excluded. WITH INOUT, WITHOUT FUNCTION, and WITH FUNCTION produce the native method and implicit, assignment or explicit context codes. The binary method additionally checks superuser, length, alignment, passing convention and prohibited type classes. A cast function takes one input, an optional integer typmod and an optional Boolean explicitness flag. It must return one scalar result. A same-type cast requires at least two input arguments.

For each side of a function cast, the checker accepts an exact OID match or a direct implicit binary cast. The input check goes from the source type to the first argument type. The output check goes from the function result to the target. Supply all relevant `pg_cast` rows between the projected concrete types. An absent row in that closed inventory rules out a direct binary coercion. A missing type row, domain-specific coercion or polymorphic cast can leave the check unsupported.

Transform registration checks ownership and USAGE of the type, language USAGE, and ownership and EXECUTE of each handler. Both directions require a nonvolatile ordinary function taking a single `internal` argument. FROM SQL returns `internal` and TO SQL returns the target SQL type. OR REPLACE recomputes the outgoing handler dependencies and preserves extension membership and incoming dependents. An extension member cannot be dropped individually, even with CASCADE. DROP checks the relevant type ownership, pinned or extension-managed objects and dependent-object restrictions. A closed one-level cast cascade can remove all its dependent leaf casts. Cascades involving other objects or additional levels require further transitions. IF EXISTS covers a missing conversion, a missing language, or an absent endpoint type when the named lookup domain is closed and accessible.

The catalog projection does not allocate native OIDs for newly registered casts or transforms. Matching storage layout and handler signatures describe acceptance of the DDL, without proving the behavior of function code or binary representations. Shell types, extension-specific modifier input, concurrent DDL and event triggers lie outside the positive profile. The [native gate](../scripts/check_conversion_cli.py) uses PostgreSQL's packaged hstore/PL-Python handlers. It also executes a Python function receiving a transformed hstore and checks that its dependency blocks RESTRICT.

## Type and handler identity

Cast endpoints, transform types and handler arguments retain the PostgreSQL type spelling, including SETOF, typed modifiers, array bounds and the ARRAY keyword. Catalog lookup chooses the type OID or its array OID. The modifier is checked before PostgreSQL discards it for the stored identity. The stock modifier rules are shared with routine removal.

A bare function name must have a unique visible input signature. Search-path lookup masks later copies of a signature before filtering procedures. An explicit signature drops OUT-only arguments and resolves every input type in order. The written names, IN, INOUT, VARIADIC and SETOF are retained for rendering.

The optional `conversionState.identityScope` contains `database` and an `anchors` list. Each anchor records `schema`, `relation`, `column`, `typeOid` and `visible` from a live pg_attribute row and its relation. These observations allow current-database qualification and relation.column%TYPE handler arguments. An absent anchor or a missing snapshot leaves that lookup unsupported.

The identity regression runs all 200 fixed generated inputs for CREATE and DROP CAST and TRANSFORM. It compares every source and canonical SQLSTATE with PostgreSQL. For the 177 rejected inputs it also constructs independent Lean refutations that exclude every proposed successor catalog. The other 23 are guarded drops, for which it checks the complete catalog remains identical. Authored cases compare actual pg_cast rows and dependencies, handler overloads, omitted signatures and incomplete snapshots. [Identity regression](../scripts/check_conversion_identities_cli.py) · [Independent rules](../SQLean/ConversionContract/Spec.lean)

## Compact catalog checks

A descriptor such as `{"tables":[],"rawModeVariables":[]}` does not close
the conversion catalog. The [prerequisite rules](../SQLean/ConversionContract/Prerequisites.lean)
can still exclude every successor of a typed statement. The report
`staticContract.kind` is `conversion-prerequisites`. The report carries
the command, endpoint types, language, routine paths and input signatures.
An omitted signature has a null input list. An explicit empty signature
has an empty list. OUT parameters never contribute input OIDs.

| Diagnostic | Sufficient reason for refusal |
| --- | --- |
| `conversion.self_cast` | Equal named endpoint identities without a possible length coercion |
| `conversion.binary_array` | A binary cast has a written array endpoint |
| `conversion.cast_arity` | The explicit routine identity has zero or more than three inputs |
| `conversion.transform_arity` | A transform arm has an explicit input count other than one |
| `conversion.shared_handler` | Both transform arms use one path and need different result OIDs |

The [binding proof](../SQLean/ConversionContract/Spec.lean) shows that
successful bare and explicit lookups on one path with the same input
OIDs select the same visible function. Both transform arms would have
to select its one-`internal` signature. A valid transform type cannot
itself be `internal`.

The compact refutations make no claim about the first server error.
For example, a missing function and an incorrect argument count can
both rule out registration. The full inventory selects a PostgreSQL
SQLSTATE when the required lookups are covered. CREATE TRANSFORM checks
type ownership and USAGE before looking up the language. An unsupported
compact report lists `conversionState` under `obligations`. Omitting
the schema entirely preserves the initial-catalog checks.

For some commands the checker can also build an explicit
[conditional inventory](conversion-transitions.md). In this case
`conversionTransition` carries the assumption, successor or failure
and the earlier `staticContract` records the requirements for another
inventory. The dedicated replay checks 48 upstream statements and
59 generated witnesses in this mode.

## Supporting cast dependencies

A non-pinned binary prerequisite needs its observed `pg_cast.oid` in
the optional `oid` field of the corresponding cast row. The checker
records the dependency of a new function cast and updates the incoming
dependency flag. For deletion, also supply `dependentCount` for each
referenced cast, counting all incoming `pg_depend` rows. A count must
agree with the flag and cover every observed dependent. A missing count
leaves the post-drop state unresolved.

For example, after a user registers a binary implicit cast from
`regclass` to `regtype`, a cast from `regclass` to `integer[]` may use
a function accepting `regtype`. Dropping that supporting cast with
RESTRICT then fails with `2BP01`. CASCADE can remove both registrations
if that function cast is the only dependent and has no dependents of
its own. Refresh the snapshot before relying on a newly assigned OID.

## Production pairs

The [pair regression](../scripts/check_conversion_pairs_cli.py) pins
86 source/canonical pairs from the PostgreSQL 16.15 grammar probes. The
compact descriptor refutes 27. Each of the remaining 59 has a successful
registration or drop in one PostgreSQL fixture and a refusal in another.
The gate compares all 86 against 14 rollback-only contexts. It checks
typed AST and report equality on reparse, exact first SQLSTATEs, and
the complete projected catalog after each success. It also verifies
the initial-catalog outcomes on these same pairs.

The 1,370 pair/context comparisons include 1,204 production comparisons,
54 controls in three contexts, and four dependent-cast comparisons. The
last four reuse a function cast and add three DROP forms, for 57 distinct
control pairs in total. The fixtures use installed hstore PL/Python
adapters and stock support functions to exercise both transform arms.
They register the candidate handlers without invoking them.

## Comments on conversions

A single `conversionState` with an empty table list can resolve
`COMMENT ON CAST` and `COMMENT ON TRANSFORM`. Supply complete language and
conversion inventories for the registered endpoint types. The
[Lean checker](../SQLean/CatalogObjectContract/Conversion.lean) resolves
the written types in order. A cast requires ownership of either endpoint.
A transform requires ownership of the type. Superusers qualify for both.

The optional `oid` in a transform or cast row identifies the conversion
itself. A missing pair yields `42704`. A present pair can establish an
ownership failure (`42501`) even without an OID. A successful comment
requires the row's OID and reports the [description change](address-lookup.md).
Replacing an existing transform retains its observed OID. A newly
created transform requires a fresh observation before commenting on it.

The [PostgreSQL 16.15 comparison](../scripts/check_conversion_comments_cli.py)
uses 19 grammar pairs, nine additional targets and three forms of comment
in empty, superuser, type-owner and unrelated-role contexts. The 298 cases
also include omitted IDs, duplicate OIDs, mixed inventories and open type
names. Parser `0426e277` deferred all 298. The checker accepts 43, rejects
179 and leaves 76 unsupported. Each successful address is verified with
a temporary description even if the original command deleted an absent row.
