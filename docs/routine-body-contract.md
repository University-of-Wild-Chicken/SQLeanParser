# Built-in SQL and PL/pgSQL routine definitions

Use `sqlean --assurance contract --schema catalog.json` with a single `CREATE FUNCTION`, `CREATE OR REPLACE FUNCTION`, or `CREATE PROCEDURE` statement. The body profile is `sqlean-pg16-routine-body-v0.1`. With a language creation snapshot the top-level profile is `sqlean-pg16-language-routines-v0.1`. PostgreSQL uses the same definition syntax for procedures with `OR REPLACE`.

```sql
CREATE FUNCTION next_age(x integer) RETURNS bigint
LANGUAGE sql BEGIN ATOMIC
  SELECT 0;
  RETURN x + 1;
END
```

`Advanced.Routine` contains the qualified name, input argument declarations, scalar, composite, SETOF or void result (or a procedure), replacement flag, and parsed body. The parser checks the outer PostgreSQL grammar. In a string- or dollar-quoted SQL definition it decodes the literal, checks the inner SQL grammar, and builds typed commands for queries, mutations and supported utilities. In a PL/pgSQL definition it parses the decoded body as a procedural block. Canonical rendering uses these structured bodies.

When a SQL-standard body contains a utility that the ordinary routine command list cannot represent, `Advanced.Statement.atomicRoutine` retains the typed children. The parser uses the grammar's statement boundaries, so a semicolon inside a string or a nested `BEGIN ATOMIC` block stays with its command. Each `RETURN` keeps its position. The checker can lower supported commands to the routine judgment. For simple signatures it can also reject a missing result type (`42P13`) or a prohibited leading utility (`0A000`). Earlier raw parser errors take precedence. These checks do not execute the utility. [Native examples](../scripts/check_routine_commands_cli.py)

The [session-command examples](plpgsql-dynamic-sql.md#session-commands) show how to supply a query and optional second argument for PREPARE and temporary-view wrappers. The [extension entry checks](corpus/typed-coverage-v0.37/2026-12-16-sessions/README.md) make the catalog and evaluation-order assumptions for 13 DO blocks explicit.

The [per-body replay](corpus/typed-coverage-v0.37/2026-12-16-scope/README.md) checks 51 previously deferred cases. It records invocation assumptions separately from definition acceptance, including variadic aggregate bindings, temporary helper lookup, and SQL functions with caller-provided record descriptors.

## Supplied table bodies

Consider a supplied public table `src(x integer, y bigint)` and an
unoccupied name `dst`. The following examples use the default search
path and the stock SQL validator with body checking enabled.

```sql
CREATE PROCEDURE sample(INOUT comp src)
LANGUAGE SQL AS $$SELECT ROW(1, 2)$$;

CREATE FUNCTION make_copy() RETURNS void
LANGUAGE SQL AS $$CREATE TABLE dst AS SELECT * FROM src$$;
```

For the procedure, `procedureSignature` identifies the row type and
`rowConstructor` describes conversion of each literal. A successful
declaration reports a single composite field in `routineOutputColumns`.
The compact contract assumes a caller that can supply that type or NULL.

For the function, the validator analyzes the query when registering
the function. Only invocation attempts to create `dst`. The typed script
reports registration with a nested `bodyAssurance`. Standalone assurance
reports invocation with a nested `creationAssurance`. If `dst` already
exists, creation is valid and invocation reports `42P07`. Changing the
return type to integer fails registration with `42P13` because the
utility command has no result row.

A `DO` block containing literal `EXECUTE` commands for `EXPLAIN ANALYZE`
of star copies can also produce a table catalog. `explainedPopulation`
counts successful commands and identifies the first failure. A failed
block rolls back all its copies. The [PostgreSQL replay](corpus/typed-coverage-v0.37/2026-12-31-utility-bodies/README.md)
documents the snapshot assumptions and tested boundaries.

### Calling a registered projection from a SQL wrapper

Given `int8_tbl(q1 bigint, q2 bigint)` and an installed
`public.extractq2(t int8_tbl)` whose SQL body selects `t.q2`,
the validator can check a wrapper such as

```sql
CREATE FUNCTION project(t int8_tbl) RETURNS TABLE(ret1 bigint)
LANGUAGE SQL AS $$ SELECT extractq2(t) OFFSET 0 $$;
```

The [wrapper certificate](../SQLean/SuppliedRowWrapper.lean) uses a
public `routineRegistry` containing the single installed SQL definition.
It resolves both arguments to the same named table row, checks the
projection and matches its integer type to the wrapper's sole output.
The call may use the argument name or `$1`. The optional offset must
be literal zero. The `compositeCall` field identifies the chosen helper,
row, field and output. This is a body judgment. Installing or invoking
the wrapper requires separate evidence. Another table with identical
columns has a different row type.

The [failure replay](corpus/typed-coverage-v0.37/2027-01-02-body-failures/README.md)
checks lookup before assignment. If the sole candidate requires
a different named row, the wrapper reports `42883`. With matching
rows, a checked result mismatch gives `42P13`. The assignment uses
the helper's declared result type. For example, a helper projecting
a bigint field can still declare a text result. The checker leaves
unmodeled conversions open.

### Using the installed helper as a range function

After installation the [caller certificate](corpus/typed-coverage-v0.37/2027-01-02-lateral-projections/README.md)
can check a scalar field projection or a one-column wrapper in FROM.
The table supplying the argument appears to the left. The rule
requires a unique public definition and verifies every wrapper
against the sole scalar projection. For `extractq2_2(int8_tbl) f(x)`,
`x` names the result in the outer query. If an input column also
has that name, the unqualified reference needs a separate judgment.
A non-executing EXPLAIN carries the child profile in `explainedProfile`.

### Parallel declarations on scalar calls

The [parallel call contract](corpus/typed-coverage-v0.37/2027-01-02-parallel-functions/README.md)
requires a single installed public PL/pgSQL function on int4.
It checks a return of the formal argument or that argument plus a
bounded integer literal. The caller's `parallelCall` field identifies
the function, argument and result OIDs, safety declaration, addend
and query shape. The certificate describes the caller's output.
Whether the planner starts parallel workers remains external.

### Plan filters in PL/pgSQL

For the [installed filters](corpus/typed-coverage-v0.37/2027-01-02-explain-filters/README.md),
`explainFilter.embedded` is the exact SQL string the cursor opens.
The caller certificate checks the selected declaration, loop and
return shape. It handles text output, a Boolean-controlled filter
and a JSONB accumulator. An `executionSqlstate` of `22023` records
an incompatible pair of EXPLAIN options at cursor open. The SELECT
itself still has a valid result descriptor. No other execution
success or particular plan contents are implied.

### Stock nextval on temporary sequences

The [sequence binding contract](corpus/typed-coverage-v0.37/2027-01-02-temporary-sequences/README.md)
requires the active temporary schema, an installed standalone sequence
and an explicitly empty public routine registry. It records OID 1574,
the relation and the call site. The static report makes no prediction
about the next sequence value or successor state.

### SQL transition functions for aggregates

The [installed aggregate contract](corpus/typed-coverage-v0.37/2027-01-02-installed-aggregates/README.md)
checks the strict immutable SQL function used by `sum2` against
three bigint arguments, the incoming state and two inputs.
The declared aggregate and the caller must agree on argument,
state and result types. Stock transition and final functions
are identified by PostgreSQL OIDs.

## Deferred invocation contracts

For [polymorphic SQL entry](sql-entry-family.md), `polymorphicEntry`
identifies the installation assumptions and either an ordered type
partition or the relation missing at first use. A successful body
contract covers only the admitted calls. Supplying
`routineInvocationTypes` checks a concrete invocation independently.
The original caller obligation stays in `invocationAssurance`.

For a [conditional PL/pgSQL command family](plpgsql-dynamic-entry.md), read `commandContext.bindings` as the exact list of checked environments. An actual caller's unresolved argument stays under `invocationAssurance`. Use `plpgsqlCommandBindings` to supply another list, or `plpgsqlCommandText` for one invocation.

When an implicit `--postgres-typed` request reports an unsupported invocation, inspect `bodyAssurance.staticContract` for a separate conditional result. The field identifies the checked stage, prerequisites and remaining obligations. The [polymorphic judgment](../SQLean/RoutineContract/PolymorphicObligation.lean) specializes a typed program at the resolved argument types. The [missing-signature judgment](../SQLean/InitialCatalog/SignatureObligation.lean) can retain a registration rejection together with a conditional result on entry. The [dynamic SQL contract](plpgsql-dynamic-sql.md) records which part of an EXECUTE body is independent of its command. Replaying with caller data uses the ordinary assurance rules. Each report keeps its own status and diagnostic.

The [information schema and procedure catalog checks](../scripts/check_information_sql_bodies_cli.py) also exercise polymorphic functions whose declarations succeed and whose bodies fail after binding. The checker distinguishes an unbound subscript column (`42703`), an unavailable argument number (`42P02`) and an absent function or operator (`42883`). The replay specializes each failure across integer, bigint, numeric, Boolean, text, JSON and date inputs or their arrays.

For PL/pgSQL, the [entry replay](corpus/typed-coverage-v0.37/2026-12-16-entries/plpgsql-entry-contracts.json) records a separate contract for each of 56 declarations whose initial registration or compilation failed. For example, a row return can require a positional match, a typed assignment or an explicit cast. The [row judgment](../SQLean/PLpgSQL/RowEntry.lean) distinguishes those conversions. The [value judgment](../SQLean/PLpgSQL/ValueEntry.lean) checks domain constraints at initialization and each subsequent write, stopping at the first failure. A `DO` block retains `inlineCompilation` alongside any conditional entry contract.

The [SQL helper checks](../scripts/check_information_sql_bodies_cli.py) exercise the information schema routines and four bodies from `pg_proc.dat` as public copies. For a polymorphic declaration, supply `routineInvocationTypes` in declaration order to request a concrete signature. The script checks 35 such bindings against PostgreSQL descriptors. Explicit snapshots select their own rules and do not inherit a stock installation.

## What a certificate establishes

`RoutineContract.Certificate` includes the table and parameter environment judgments, signature restrictions, and `BodyValid` for the exact AST. Every command in an SQL function is checked, including commands before the final result. An SQL-standard `RETURN` carries expression and collation derivations in the routine argument scope. In a scalar function the final query must produce one column, or the final `RETURN` must produce a single value. The profile admits exact types and the implicit conversions of the SELECT profile. A numeric output of a `RETURNS TABLE` function can also use a numeric assignment conversion. Overflow can occur at invocation. PostgreSQL accepts additional assignment conversions. Those cases may report `unsupported`. Untyped projected literals and untyped `NULL` resolve to text before the function return coercion.

SQL forms include `RETURN expression`, `BEGIN ATOMIC ... END` with a sequence of SQL commands and an optional final `RETURN`, and `AS '...'` with a sequence of SQL commands. INSERT, UPDATE and DELETE check positional arguments and can use RETURNING to supply the final result. In a routine with named arguments, INSERT VALUES expressions see the arguments. Single-target UPDATE and DELETE expressions and RETURNING also see the target relation. A table column takes priority over a same-named argument. The function qualifier permits an explicit reference to the argument. Star items expand actual input relations, including when mixed with scalar expressions. Whole-row qualifier collisions and named-argument upserts need additional binding rules. The SQL-standard body can omit `LANGUAGE SQL`. Built-in typed arguments can be positional, named, or explicitly marked `IN`. Numbered references use the routine signature. Source-free target expressions and direct return expressions also see named arguments as `x` or `routine_name.x`. Plain table-backed SELECT and WHERE expressions also resolve named arguments after the input columns. An unmodeled free reference in a nested query requires broader routine scoping. PostgreSQL stores routine signatures without type modifiers. This profile excludes explicit modifiers, `CHAR` with its implicit width, and interval field restrictions. Input values are nullable. Routine calls may supply different input collations at execution.

An SQL body returning named output columns must supply a final descriptor. For a closed literal projection, the [projection check](../SQLean/RoutineContract/FinalProjection.lean) distinguishes the absence of a final statement, an incorrect number of columns and a rejected column assignment. A final `SELECT 1, 2 WHERE false` still has two columns.

A quoted SQL function returning void or a procedure can contain a sequence of role membership commands. Supply a complete `roleCatalog` with memberships and `schemaState` for the role that executes the body. A SECURITY DEFINER invocation also needs the matching `routineOwner`. The [sequence judgment](../SQLean/RoutineContract/MembershipExecution.lean) passes the graph after each GRANT or REVOKE to the next command. On success, `membershipAfter` describes the state inside the calling transaction. On failure, `membershipCompleted` counts the earlier successful commands and no successor is published. The [native comparisons](../scripts/check_sql_membership_bodies_cli.py) cover both pinned grants, cycles, dependent revocations and changes of effective role. Registration, invocation privileges and transaction completion are separate assumptions.

A quoted SQL body can run a [sequence of session commands](../SQLean/RoutineContract/SessionExecution.lean), optionally followed by a simple SELECT. On a fresh database the checker combines the required stock settings before the first command. A supplied `sessionSettings` must describe an active transaction with a snapshot already taken. The routine must use the supported input and volatility profile. A scalar function ending in SHOW lacks a qualifying result statement. The validator reports `42P13` before running any SET or looking up the SHOW name.

```sql
CREATE FUNCTION session_example() RETURNS int LANGUAGE SQL AS $$
  SET work_mem = '2MB';
  SET LOCAL work_mem = '8MB';
  SHOW work_mem;
  SELECT 7
$$
```

Here the call returns 7 and SHOW observes 8MB. On commit the value becomes 2MB. Rollback restores the entry value. The [paired tests](../scripts/check_sql_session_commands_cli.py) check `sessionCommands` and `changedSettings` against both transaction endings. A failure during execution reports the one-based `failedStatement`, retains the preceding observations and publishes no successor state.

For PL/pgSQL procedures, void functions and scalar functions, the certificate includes `PLpgSQL.ValidProgram` in a context derived from the signature. Local declarations can shadow named arguments, while the implicit function label keeps the outer argument available as `routine_name.x`. The automatic boolean `FOUND` shadows a same-named argument; the positional alias still denotes that argument. Positional argument references participate in PL/pgSQL lexical lookup, including shadowing by a quoted local named `"$1"`. Arguments can be assignment targets. This profile excludes formal names beginning with `$` to avoid collisions with positional aliases.

A scalar PL/pgSQL function must return an expression compatible with the declared result and must exclude normal fallthrough under the applicable control-flow rule. An explicit RAISE EXCEPTION ends that path with an exception. RAISE at a lower message level continues to the next statement. The checker counts format arguments, treats %% as a literal percent and checks the type of every argument. A potentially falling-through function reports `unsupported`. A void function or procedure accepts a bare `RETURN`. The procedural language includes `WHILE` and unconditional `LOOP`, `ELSIF`/`ELSEIF`, and conditional or unconditional `EXIT` and `CONTINUE`. A jump resolves to the innermost matching loop label. A loop may carry a matching closing label. Canonical rendering uses nested conditional statements for `ELSIF`. The finite control-path judgment `PLpgSQL.Reaches` models repeated iterations and the propagation of jumps across nested blocks and loops. The structural rule requires a proof that normal completion is unreachable. For a known first failure, the selected-handler rule can instead exclude normal completion of the chosen action. Termination and feasibility of individual conditions are outside the judgment. Each branch and each statement following an explicit return is still type-checked. PostgreSQL defers many PL/pgSQL expression checks until invocation, so the native gate records both creation and call outcomes when the two stages differ. The body can use the declarations, assignments, scalar expressions and control statements of the block checker. Later sections describe parameter defaults, routine attributes, selected polymorphic signatures and the catalog contract for external languages. General overloaded calls and additional body commands still require rules.

Integer `FOR i IN [REVERSE] lo..hi [BY step]` checks each bound in the enclosing scope and introduces a writable integer variable inside the loop. A matching label qualifies the iteration variable through nested scopes. The return-path check includes zero iterations. Bounds and steps can still raise errors at execution. Scalar PL expressions bind variables and positional aliases inside CASE arms, array constructors and subscripts, function calls and comparisons. [PostgreSQL integer loops](https://www.postgresql.org/docs/16/plpgsql-control-structures.html#PLPGSQL-INTEGER-FOR)

A source-free `SELECT ... INTO [STRICT] x, y [WHERE ...]` checks expressions against the variables visible before the assignment. Each destination must be declared and writable. PostgreSQL assigns NULL to surplus destination variables and evaluates surplus projection expressions without assigning them. A non-STRICT statement that receives zero rows assigns NULL to every destination. STRICT raises NO_DATA_FOUND in that case. Each destination that may receive NULL must accept it. With the compiled `strict_multi_assignment` error check enabled, the [width rules](../SQLean/PLpgSQL/AssignmentEntry.lean) require matching lengths. A proved mismatch at a reached assignment raises `42804`. A strict query that returns zero or multiple rows can fail the row-count check first. Source-free projections of integer constants and certain queries with complete input rows in `materializationState` establish the order of these checks. An unresolved row count, expression or earlier operation can still defer the decision. Supply the Boolean `plpgsqlStrictMultiAssignment` in the CLI catalog or `PLpgSQL.Caller.strictMultiAssignment` in Lean. The default is PostgreSQL’s disabled error setting. The warning setting permits the same assignments. The native regression checks both original upstream DO blocks under their respective warning/error settings and checks actual assigned values. [Native cases](../scripts/check_plpgsql_locals_cli.py)

A block can declare ordered exception handlers for named SQLSTATE conditions, classes and OTHERS. A handler binds SQLSTATE and SQLERRM. A bare RAISE rethrows the active exception. The control-flow proof includes handler completion and propagation, with conservative handling of failures in SQL expressions. [Exception matching and handler scope](plpgsql-exception-contract.md)

SETOF functions declare a scalar element type. SQL body queries return every row of their final command. A direct UNNEST target can expand an array parameter. In PL/pgSQL, RETURN NEXT appends one assignment-compatible value and continues, while RETURN QUERY SELECT appends all rows of a source-free or single-table projection. Its projected type must have the declared type identity. A bare RETURN or normal block completion finishes the set. Native checks read pg_proc.proretset and invoke each certified definition.

FOREACH assigns each array element to a writable variable. A positive SLICE assigns a subarray. The static rules check the assignment type and include the empty-array control path. The native gate exercises NULL arrays, NULL elements, empty arrays, slice bounds, labeled CONTINUE and FOUND. GET [CURRENT] DIAGNOSTICS and GET STACKED DIAGNOSTICS distinguish PostgreSQL's current and exception items, resolve each destination and check assignment compatibility. Stacked diagnostics use the enclosing exception handler.

Table-backed SELECT INTO, query FOR loops and RETURN QUERY derive the relation namespace, bind lexical PL variables and check query output types and NULL assignment against the destinations. [PL/pgSQL queries over tables](plpgsql-relational-queries.md)

For bigint results, [FETCH and SELECT INTO](corpus/typed-coverage-v0.37/2027-01-02-query-assignments/README.md)
can use assignment casts to smallint and integer. The proof checks
one or two distinct nullable variables. The runtime conversion
can raise `22003` for an out-of-range datum. A missing row supplies
NULL, so a required variable needs a stronger premise.

Bound PL cursors capture a checked query descriptor. FETCH, MOVE and FOR use that descriptor and the portal's execution-time position. [PL/pgSQL cursors](plpgsql-cursors.md)

PL routines can return a concrete table row type or anonymous record, including SETOF and NULL. A caller-supplied descriptor for anonymous records must match the returned columns. [PL/pgSQL row variables and composite results](plpgsql-records.md)

## Catalog and execution conditions

The supplied schema describes base tables used by body queries. When supplied together, routineCreation and routineRegistry also derive the successor registry for CREATE and CREATE OR REPLACE. The rules check schema CREATE privileges, existing input signatures, the function or procedure kind, return type, set-returning flag and existing input parameter names. With a standalone body certificate, creation assumes an available schema, privileges, the installed built-in language, enabled `check_function_bodies`, and an available signature or a legal, compatible replacement. Routine registry mutation, dependency recording, search-path changes, concurrent DDL and invocation behavior are external. The CLI returns outputRoutineRegistry when the creation snapshot is supplied. A body-only certificate reports its external creation conditions. The executable and declarative assurance tiers have distinct feature coverage.

`Tests/RoutineContract.lean` checks direct constructions of the query and body rules, exact AST round trips, and rejection boundaries. `scripts/check_routine_cli.py` checks authored definitions and canonical renderings against PostgreSQL 16. For each certified case it inspects the installed `pg_proc` kind, input types, return type and language, then invokes the function or procedure. Each case runs in a rolled-back savepoint.

A PL/pgSQL VALUES query can read arguments by position and variables by name. The rules check row type agreement and bind aliases on VALUES in FROM. A variable and a column with the same unqualified name can produce `42702`. Dynamic VALUES uses the template’s USING positions. Ordered VALUES queries still require additional rules. A `bpchar` or `bit` argument, including an array element, carries no implicit one-character limit when passed through a PL variable. GET DIAGNOSTICS reads ROW_COUNT as bigint. Assigning it to integer or smallint can overflow at execution. [Invocation checks](../scripts/check_plpgsql_query_value_cli.py)

Literal PL dynamic SQL checks INSERT, UPDATE, DELETE, SELECT or VALUES with positional USING bindings and typed result handling. A local text initializer or an explicit `plpgsqlCommandText` can also determine the first command. The result records which binding was used. [Dynamic command templates and supplied command text](plpgsql-dynamic-sql.md)

The [entry checks](../scripts/check_initial_pl_entry_flow_cli.py) distinguish successful registration from a particular first use. For example, an empty array can witness a path that ends without RETURN, even when every nonempty input returns an element. The argument or trigger assumptions travel with the `entryFlow` field. A missing signature can still block the call.

The [extension checks](../scripts/check_extension_sql_definitions_cli.py) separately type SQL wrappers under precise callee bindings. A stock 42883 result with `requiredSqlBindings` describes missing routines. To evaluate the body under those assumptions, supply a schema file containing exactly `tables` set to an empty array and `sqlBodyBindings` set to that list. The list includes ordered argument OIDs and output fields. The checker derives the result OIDs under those assumptions. No installation, loading or invocation follows from this judgment.

OUT and INOUT parameters and RETURNS TABLE define typed output variables and result descriptors. [Routine output declarations](routine-output-parameters.md)

MERGE and writable WITH participate in SQL-language command sequences. Unquoted SQL bodies reject utility commands, and quoted bodies can send checked NOTIFY payloads and execute supported CREATE, ALTER and DROP TABLE sequences. Statement analysis uses the original catalog. Table operations then use the catalog left by the previous operation. [SQL routine commands](sql-routine-commands.md)

Data and event triggers have distinct predeclared variables, result forms and firing contexts. [PL/pgSQL trigger invocation contexts](plpgsql-trigger-bodies.md)

Procedural CASE checks each searched condition or simple-case IN list and each action. A missing ELSE raises SQLSTATE 20000 when no WHEN matches. An explicit empty ELSE can fall through. Nested DO starts with its own variables and RETURN exits the nested block. Positional CALL uses the supplied routineRegistry and the top-level procedure resolver. OUT and INOUT destinations must be writable, nullable scalar variables with a supported return conversion. Callee execution, privileges and effects remain external.

PL/pgSQL COMMIT and ROLLBACK accept AND CHAIN or AND NO CHAIN. Their static context requires an uninterrupted non-atomic procedure or DO invocation, outside an explicit transaction and any active exception subtransaction. Pass the existing transaction-state file to check an atomic caller. A handler runs after its own protected subtransaction has rolled back, while an enclosing protected block still forbids termination. An SQL-language procedure with an unquoted BEGIN ATOMIC transaction command fails at creation with 0A000. PostgreSQL accepts a quoted definition containing the command and raises 0A000 at invocation. [Stock PostgreSQL native cases](../scripts/check_plpgsql_calls_case_cli.py)

## Language lookup and anonymous execution

The `languageRoutineState` entry in the schema JSON supplies the creation namespace,
effective privileges, type and overload bindings, and installed language OIDs. The
declaration checker resolves the two `AS` strings of a C function to its library
and link symbol. The stock internal and C validators check their symbols even when
`check_function_bodies` is off. A language with a zero validator may accept a
declaration whose body fails when called. The native gate reads the resulting
`pg_proc` row and calls functions with the declared signatures.
[Language declaration rules](../SQLean/LanguageRoutineContract/Spec.lean) · [Native checks](../scripts/check_language_routines_cli.py)

`DO` checks its ordered LANGUAGE and body options. For an installed language it
checks USAGE or superuser access before looking up the inline handler. A language
sharing the installed PL/pgSQL inline handler can use the same typed block
derivation. Each successful built-in body check covers the represented statements
in that block under its supplied caller context.
[Anonymous block checker](../SQLean/LanguageRoutineContract/Checker.lean)

## CREATE FUNCTION volatility and NULL input

The body checker handles volatility, null-input behavior, SECURITY DEFINER and INVOKER, PARALLEL safety, and positive integral COST and ROWS estimates up to 16,777,216. ROWS requires a set-returning function. SECURITY DEFINER procedures run in an atomic invocation context, including when called at the top level. A quoted body can precede or follow these options and LANGUAGE. An unquoted RETURN or BEGIN ATOMIC body follows the options. The typed declaration keeps each explicit property, including repeated options, so the contract can report PostgreSQL's duplicate-option error 42601. A procedure accepts the security attribute. Function-only attributes produce 42P13.

The declaration and replacement defaults are VOLATILE and CALLED ON NULL INPUT. A successful contract for an explicitly annotated declaration reports `functionVolatility` and `strictOnNullInput`. In Lean, `RoutineContract.nullInputAction?` takes one nullness flag per input or INOUT argument. When any flag is true, a strict scalar function returns NULL and a strict set-returning function produces zero rows. A non-strict function enters the body, as does a strict function with zero arguments.

PostgreSQL checks read-only restrictions when a STABLE or IMMUTABLE function executes. For a supported scalar function the [read-only checker](../SQLean/RoutineContract/ReadOnly.lean) first requires an ordinary body derivation with the volatility annotation removed. It then uses the original declaration to decide whether the call enters the body. A first write or a row-locking SELECT on a base table fails with `0A000` when reached. The check distinguishes a locking CTE read by the main query from an unreferenced CTE beside a literal projection. A locking clause on a SELECT without a base relation does not acquire a row lock.

For a STRICT function with two input arguments, supply `"routineInvocationNulls": [false, true]` in the schema object to indicate that the second evaluated argument is SQL NULL. A skipped call returns NULL and reports `routineBodySkipped`. Supplying both flags as false instead checks the read or write. An absent vector leaves the two alternatives in `strictCallOutcomes` and the call unresolved. An explicit vector must contain one Boolean per input. This refinement covers the represented first actions, including certain nested SELECTs. It makes no prediction for a write hidden in a later PL/pgSQL branch, effects of nested function calls or the truth of the author's volatility promise. [Invocation checks](../scripts/check_readonly_invocations_cli.py) · [Function properties](../scripts/check_plpgsql_function_attributes_cli.py)

## Evaluated arguments

The [polymorphic NULL checker](polymorphic-nulls.md) resolves unknown argument types before the ordinary SQL and PL/pgSQL invocation checks. Once types are known, PL/pgSQL can check [composite arguments](plpgsql-composite-inputs.md) in physical field order and [domain assignments](plpgsql-domain-inputs.md) in execution order. These body checks assume the declaration is installed.

The optional schema field `routineInvocationArguments` is a JSON array in input order. For example, an integer, Boolean and integer-array invocation can supply `[2, true, [5, null, 7]]`. A JSON null means SQL NULL. A null array, an empty array and an array containing a null are distinct. If `routineInvocationNulls` is also present its flags must agree. No SQL expressions are evaluated while decoding the array.

The [PL/pgSQL control-flow checker](../SQLean/PLpgSQL/InvocationFlow.lean) first checks the full compiled program. It then follows supported IF, CASE, loop and labeled jump paths under a particular input vector. A path can return, raise an error or fall through. The certificate recovers the earlier entry result wherever both judgments apply. Missing input values, unsupported expressions and exhausted evaluation bounds leave the invocation open. A successful registration alone says nothing about which path will run.

For a compiled scalar function with possible fallthrough, `IntegerFault` identifies the error in a reached int4 expression. Its recovery theorem shows that the checker finds each derivable arithmetic fault. The determinism theorem excludes two distinct faults for the same expression and bound values. The rules cover RETURN values, integer comparisons, IS NULL tests, NOT, CASE subjects and reached WHEN arms. Integer FOR loops evaluate and check the lower bound, upper bound and BY expression in that order.

PostgreSQL truncates integer division toward zero. For example, `-7 / 3` gives `-2` and `-7 % 3` gives `-1`. With non-NULL operands, dividing or taking the remainder by zero raises `22012`. The minimum int4 divided by `-1` overflows with `22003`, while its remainder is zero. A NULL operand yields NULL when both operands evaluate successfully. A nested fault requires a known non-NULL sibling. This leaves the result open when two operands can fail or a strict operator could skip an operand.

With argument `2147483647`, `IF x>0 THEN RETURN x+1; END IF;` overflows. With `2147483646` the same body returns `2147483647`. A NULL argument skips that arm and reaches the end without a return. Addition, subtraction, multiplication, division and unary negation check each intermediate result for overflow.

The [mutable variable rules](../SQLean/PLpgSQL/InvocationFlow.lean) follow assignments to named integer and Boolean arguments and locals. A write changes the named, positional and function-qualified references to the same argument. Initializers run in declaration order. A variable without an initializer starts as SQL NULL. Constants retain their initial values. A NOT NULL declaration requires the compiler to establish non-nullability. For a zero-argument call, supply `"routineInvocationArguments":[]` explicitly to request this evaluation.

Boolean AND, OR and NOT preserve SQL's three truth values. IF, WHILE, EXIT WHEN, CONTINUE WHEN and searched CASE take a branch only on TRUE. A simple Boolean CASE never matches a NULL subject. AND and OR require two known values. The checker leaves the call open if an operand could raise an error because PostgreSQL may reorder evaluation.

A scalar PERFORM with no FROM sets FOUND even when its value is NULL. A SELECT INTO with one integer or Boolean expression, one target and no FROM reads the old values, including FOUND, before applying its optional WHERE. A selected row sets FOUND and writes the value. A missing row clears FOUND and assigns NULL, or raises `P0002` for INTO STRICT. If the projection could fail for a filtered row, or both the predicate and projection could fail, the checker leaves the outcome open.

For example, given `x = 4`, this block returns 10. With zero it falls through and raises `2F005`. A null upper bound raises `22004`.

```sql
DECLARE n int := 0;
BEGIN
  FOR i IN 1..x LOOP
    n := n + i;
  END LOOP;
  IF n > 0 THEN RETURN n; END IF;
END
```

An integer FOR index has its own scope. Assigning to the index changes its current value in the body. The next iteration follows the progression fixed on entry. FOREACH writes an existing variable, so its final value survives the loop. Both forms set FOUND on exit according to whether an iteration ran. WHILE rechecks its condition after each completed iteration and after CONTINUE.

Lean proves that assignment updates the nearest local or the corresponding argument slot, that leaving an index scope restores its outer binding, and that finite traces have a unique outcome. The store also proves the Boolean truth tables, rejects writes to the nearest constant and relates a successful SELECT INTO to its predicate, FOUND and destination value. `Store.run_iff` relates the search at some finite budget to a terminating trace. The public checker uses up to 2,048 steps for this rule. Exhaustion leaves the outcome conditional.

The [invocation checks](../scripts/check_plpgsql_invocation_flow_cli.py) compare both spellings of 176 functions with PostgreSQL 16.15 across 707 argument vectors. They check function creation separately. For a simple Boolean CASE, a reached WHEN with one expression evaluates it even when the subject is null. A proven arithmetic error passes through NOT, a null test or a comparison with a known non-null Boolean. Wider operands, competing faults and errors within a multi-value CASE comparison remain outside these rules.

The scalar checker also follows protected blocks with ordered exception handlers. For example, this body returns `0` for `x = -1`. The prior assignment survives the division error. At `x = 0` the protected statements complete and this scalar function reaches its end without a return, producing `2F005`.

```sql
BEGIN
  x := x + 1;
  PERFORM 1 / x;
EXCEPTION
  WHEN division_by_zero THEN RETURN x;
END
```

A declaration initializer runs before its own block installs the handlers. A fault at that point can reach a surrounding block. Once inside the protected body, the first matching condition wins, including a class name or a category SQLSTATE. Both `OTHERS` and `WHEN SQLSTATE '00000'` skip query cancellation and assertion failures and catch all other errors. A bare `RAISE` rethrows the nearest active exception. A new error in a handler bypasses its siblings. The Lean theorems `Store.chooses_iff`, `Store.signal_selected`, `Store.signal_unmatched` and `Store.rethrow_nearest` relate these rules to execution with the current local variables and FOUND.

An aborted counted loop skips its final FOUND update. A strict SELECT with zero rows clears FOUND before raising `P0002`, leaving its target unchanged. RAISE evaluates supported scalar message arguments in order before using a named, literal or default error code. The checker observes the SQLSTATE, including equality and inequality tests against a literal five-character code in an IF. It leaves localized SQLERRM, dynamic option values, table writes and their rollback, and conflicting diagnostic bindings outside this fragment.

The [exception replay](../scripts/check_plpgsql_invocation_handlers_cli.py) compares both spellings of 70 functions under 243 argument vectors. On the preceding parser, 239 vectors required a fallthrough decision. Of those, 85 return integers, four return null, 135 reach the end of the function and 15 propagate other errors. The remaining four vectors exercise earlier loop outcomes. Nine guards cover unsupported operations and missing, inconsistent or out-of-range inputs.

The [RAISE checker](../SQLean/PLpgSQL/RaiseInvocation.lean) accepts text or null inputs for the first RAISE USING. It resolves named, numbered and qualified inputs before checking the options in order. A null option can fail before a duplicate, and assigning SQLSTATE `00000` can leave the code unset. An otherwise well-formed RAISE EXCEPTION still raises an exception when reached.

For SQL bodies, [composite inputs](../SQLean/RoutineContract/CompositeArguments.lean) preserve their row identity and descriptor. An argument can contain null fields even if the corresponding table has NOT NULL constraints. When a target alias matches the function name, [argument lookup](../SQLean/RoutineContract/AliasProjection.lean) preserves a matching column or a visible function that could accept the row. To resolve an otherwise absent field as a qualified argument, supply a complete `routineRegistry` for that scope.

For supported nonvolatile functions the vector also determines whether STRICT skips the body. Supplying contradictory null flags or a value outside the supported argument type fails input validation. The [dynamic SQL rules](plpgsql-dynamic-sql.md#command-values-on-first-use) bind a vector to command strings, including session helpers, and check the resulting SQL.

### Qualified arguments and whole-row functions

In a SQL function called `f`, the expression `f.n` can refer to the column
`n` of a relation aliased as `f`. PostgreSQL tries that field first. If it
does not exist, the next interpretation applies a visible function called
`n` to the whole row. The named routine input is a fallback. A bare `n`
has no function-on-row lookup.

For a single ordinary table, supply its columns in `tables` and a complete
`routineRegistry` with `searchPath` set to `["public"]` and schema-qualified
function declarations in `definitions`. The stock catalog precedes public.
An empty definition list still permits stock functions. The check assumes
ordinary noninherited tables, stable type identities and no user-defined
implicit conversions. A function taking integer cannot accept the users
row. A function taking users can, including when trailing arguments all
have defaults. A required second argument rules that overload out. Multiple
applicable overloads, variadic calls and missing registries can remain
unsupported.

When the checker resolves a qualified reference through this rule, the
routine report includes `argumentQualifier`, `qualifiedField` and
`qualifiedBinding`. The last field distinguishes `argument-fallback`,
`table-row-function` and `builtin-row-function`. The checker uses a nullable
value of the chosen return type to validate the surrounding expressions.
It preserves the original syntax and makes no claim about the value or
side effects of a stored function. For example, if the argument is named
`to_json`, the stock function on the whole row produces JSON. Declaring
that SQL function to return integer fails with 42P13.

The [single-field SELECT checker](../SQLean/SuppliedField.lean) also treats
a derived relation as a record. With a complete registry, it checks the
stock whole-row functions or reports 42703 for an absent field with no
applicable function. On a schema-qualified table, a single registered
public function taking that exact named row and returning integer can take
precedence over a stock polymorphic function. The
[lookup checks](../scripts/check_routine_row_lookup_cli.py) compare both
SQL body forms, installed signatures, assignment casts, descriptors and
invocation results in a private PostgreSQL 16.15 instance.

## Function-local settings and type identity

The [local settings checker](../SQLean/RoutineContract/LocalSettings.lean) uses the ordered `SET` options on supported scalar SQL and PL/pgSQL declarations. It compares the stored `proconfig` list to the settings applied at entry. A function can observe the normalized display of `work_mem` and `client_min_messages` through `current_setting`. A successful return restores the caller's values. A role or text search configuration also needs registration metadata. A SECURITY DEFINER function may register successfully yet fail to set its role on entry.

A PL/pgSQL identity function can bind an input and its result to the [same OID](../SQLean/LanguageRoutineContract/PLBindings.lean) even when a user type shadows a built-in name. The rule requires actual type identity. The spelling alone does not establish that a domain accepts the value. A domain named `void` needs separate domain assignment evidence.

## Procedural conditions and entry checks

A PL/pgSQL IF, WHILE, EXIT WHEN, CONTINUE WHEN, searched CASE or ASSERT can convert a text or integer literal to Boolean. For example, `'yes'` and `1` convert successfully, while `'o'` and `2` fail Boolean input with `22P02`. Embedded SQL predicates keep SQL's own Boolean requirements. A false ASSERT is well typed and can fail with `P0004`. Static checking examines the expression even when assertions are disabled or the branch is unreachable. In an anonymous block the name `$1` can resolve to a quoted local of that name. Without such a binding the block has no positional argument. [Block controls](../scripts/check_plpgsql_cli.py)

The [entry checks](../SQLean/PLpgSQL/ControlEntry.lean) distinguish declaration, first execution and trigger firing. Examples include an empty cursor with a constant false predicate, a positioned modification referring to a different relation, and an EXIT that reaches the end of a scalar function. When a refcursor is rebound by name, `plpgsqlOpenPortals` supplies the complete set of live portal names at entry. An explicit empty list means that no portals are open. Omitting the list supplies no such information. Trigger cases use the supplied event, timing and row or statement site. [Native entry comparisons](../scripts/check_plpgsql_control_entry_cli.py)

## Variadic input

A VARIADIC declaration binds one concrete array parameter inside the routine. Its input array type participates in the stored signature, and pg_proc records the unmodified element type in provariadic. A function can have trailing OUT parameters after its variadic argument. In a procedure the variadic parameter must be last. An attempt to use a scalar type, duplicate VARIADIC, or put another input after it receives PostgreSQL's 42P13 diagnostic. Polymorphic element declarations require additional inference rules.

The contract reports the element in `variadicElementType`. In ordinary call notation one or more trailing actual values are collected into a non-NULL array; a lone NULL is an element of that array. An explicit VARIADIC argument can pass an empty array or a NULL array. A strict function skips its body only for the latter or a NULL fixed input. `RoutineContract.variadicNullAction?` expresses this distinction in Lean. Array lower and upper bounds have nullable integer results when the array is empty or its requested dimension is absent.

A procedure call with a single visible, input-only variadic declaration receives a resolution certificate for either expanded elements or an explicitly packed array. Ambiguous name sets, variadics combined with output positions, and further coercions require additional rules. Compatible CREATE OR REPLACE can change an ordinary array input into a variadic one while preserving the input OID signature. [PostgreSQL 16 catalog, invocation and replacement checks](../scripts/check_variadic_routine_cli.py)


## Column-referenced signatures

Built-in SQL and PL/pgSQL routines accept `relation.column%TYPE` and `schema.relation.column%TYPE` in input, INOUT and OUT arguments, scalar and SETOF results, and RETURNS TABLE columns. The syntax and canonical renderer retain each reference. At creation PostgreSQL uses the column's type OID and discards the attribute's length, precision, collation and constraints. For example, an input anchored to a `varchar(3)` column accepts longer strings. The checker follows each selector in the supplied visible catalog and requires an exact representable unmodified type. A missing relation yields `42P01` and a missing attribute yields `42703`.

`RoutineContract.checkDeclared` returns the original signature's resolution proof and a certificate for the resulting concrete routine. Installation compares and stores the resolved signature. A later change to the column cannot change that stored input or result type. The stock native tests use both upstream functions over a real partitioned table, compare pg_proc argument and return OIDs, and check that compatible replacement preserves the function OID. [PostgreSQL routine signature checks](../scripts/check_routine_type_refs_cli.py)

## Defaults and SQL-standard RETURN statements

The routine AST retains each parameter default and its argument position. The
checker resolves default expressions in an empty variable scope, checks their
types and collations, and checks assignment to the declared input type. An OUT
parameter of a function can follow a defaulted parameter. PostgreSQL includes
OUT parameters in a procedure's CALL signature and rejects that ordering for a
procedure. For a sole visible procedure, the CALL checker resolves omitted
trailing inputs against its declared defaults. Replacement checks the stored
default count. The native gate compares `pg_proc.pronargdefaults`, explicit and
omitted calls, and PL/pgSQL INOUT writeback.

A SQL-standard `BEGIN ATOMIC` body may contain several RETURN statements.
The checker types each expression in position and uses the final command for
the result descriptor. The gate executes routines with intervening empty
statements and with an ordinary SELECT following RETURN.
[Native routine-default and RETURN checks](../scripts/check_routine_defaults_cli.py)

Window aggregates can use named SQL function arguments as frame offsets. An input relation column with the same name takes precedence and produces SQLSTATE `42P10`. [Window rules and controls](window-frames.md)

## Written types and indexed writes in SQL bodies

SQL and PL/pgSQL declarations retain array bounds, the ARRAY keyword and type
modifiers in their typed syntax. For built-in types the signature checker
validates the declaration and resolves a stored argument or result type. A
parameter declared `varchar(3)` has the varchar OID in `pg_proc` and can receive
a longer string. A multidimensional integer declaration uses the same array OID
as `integer[]`. A SETOF input or RETURNS TABLE column causes SQLSTATE `42P13`.
Types with user-defined modifier handlers require additional catalog evidence.

Temporal SQL value expressions retain their default column labels and fractional
precision. The PostgreSQL replay checks native type OIDs and typmods, including
the server's precision limit of six. For MERGE, array-element and array-slice
writes resolve the base column in the target relation. Each index expression
resolves in its branch's namespace. The native gate executes PostgreSQL's
original `merge_sf_test` function and compares the affected array values.
[Signature, temporal and MERGE comparisons](../scripts/check_routine_signature_types_cli.py)

## Calls inside SQL and PL/pgSQL bodies

A supplied `routineRegistry` gives the visible candidates and their schema search order. Ordinary input-only function calls with concrete signatures use the same overload rules as CALL. The checker recursively resolves nested expressions in PL/pgSQL, including a void function used by PERFORM. The SQL checker handles scalar return calls in SQL-standard and quoted bodies. PostgreSQL reports a procedure in a function position with SQLSTATE `42809`. Registry completeness includes competing built-in functions. Callee execution and privileges are external conditions. [Native binding checks](../scripts/check_routine_function_bindings_cli.py)

## Polymorphic bodies

For a chosen declaration, set `routineInvocationTypes` in the schema JSON to the actual positional input types, for example `["int4range", "integer", "smallint"]`. PostgreSQL's simple polymorphic family binds equal element OIDs. Its compatible family selects a common element type and checks that any range has that subtype. The checker specializes the declared inputs, OUT columns and return type together and checks the source body at that signature. The certificate retains the declaration and the selected instantiation. An unbounded range can produce a null endpoint.

The profile covers concrete scalar, array, range and multirange inputs in both families. A range or multirange result needs a determining input from its family. The checker binds both forms to the same stock range and requires its subtype to agree with the resolved element. A compatible scalar can widen to that subtype. For example, an `int4multirange` and a `smallint` can choose `integer`. A `bigint` in the same call would require changing the range identity. For the selected declaration this conflict yields 42883. The checker also rules out unequal numeric element OIDs in a simple family, a range supplied in a multirange position and a numeric argument to `anyenum`. A failed search for a common type alone leaves the binding unresolved. User-defined ranges need additional catalog evidence.

For a variadic declaration, supply one packed array in the last input slot. The checker requires an actual type for each argument. It checks the order of defaults on the declaration. A fully supplied call can use an integer for `anyelement` even if the stored default is a text literal cast to `text`. The argument replaces the default. Omitted arguments and untyped actuals remain outside this invocation rule.

A quoted SQL function that returns anonymous `record` or `SETOF record` can use the same `plpgsqlExpectedRecord` array as a PL/pgSQL caller. Its field names come from the caller. The final query must match their number, position, type, modifier and collation. PostgreSQL can also accept some assignment conversions. The checker leaves these cases open.

For a single anonymous `anyenum` argument, provide a scalar enum identity in `routineInvocationTypes` and a matching entry in `typeCatalog.enums`. The supported PL/pgSQL form is one text-valued return, with each parameter reference converted explicitly to text. For example, `RETURN $1::text || 'omg'` is in scope. Calling `upper($1)` directly on the enum does not acquire a text overload. The checker validates the catalog and resolves the enum before checking the text expression.

The body contract carries decimal `COST` and `ROWS` coefficients and scales within the [planner estimate rules](../SQLean/LanguageRoutineContract/Spec.lean). A `LEAKPROOF` body certificate assumes the author's declaration. The creation checker separately requires superuser status. No test of particular input values can establish that a routine never leaks information.

[Specialization rules](../SQLean/RoutineContract/Polymorphic.lean) · [Native calls and boundary cases](../scripts/check_polymorphic_routine_bodies_cli.py)

With the default initial catalog, SQLean can register all 90 polymorphic SQL declarations in the upstream replay. The 86 distinct commands include names that also occur in `pg_catalog`. Registration checks the exact overloads of `unnest` and `concat` against [the initial inventory](../scripts/check_initial_creation_cli.py). For `--postgres-typed`, the statement has `stage = sql-creation` with a valid result. The nested `bodyAssurance` carries the [conditional body judgment](sql-family-context.md) and `familyContext`. Direct assurance returns that body judgment alongside `creationAssurance`. In both interfaces the unbound call remains under `invocationAssurance` with diagnostic `routine_polymorphic_invocation`.

The [concrete replay](../scripts/check_polymorphic_source_calls.py) fixes the original 108 polymorphic declarations, including bodies now decidable without a caller descriptor. It checks both spellings of 104 functions and four procedures in separate rolled-back transactions. All 90 SQL and 18 PL/pgSQL invocations received certificates. The [per-call results](corpus/typed-coverage-v0.37/2026-12-16-execution/polymorphic-source-calls.json) preserve 70 earlier observations and add 38. For two older observations, a column named `t` shadowed the table alias in the result collector. The replay now checks the original projection and the full row independently. These comparisons apply to the chosen arguments, values and catalog.

The [extended SQL replay](corpus/typed-coverage-v0.37/2026-12-16-execution/sql-extended-invocations.json) tests 48 more calls across 14 source occurrences, outside the finite family vectors. PostgreSQL accepts 18. Of the other 30, 24 lack an applicable overload, five have an incompatible return type and one has an ambiguous operator. The 17 separate assignment controls distinguish an explicit cast or array constructor from an implicit scalar-to-array conversion. [Checker](../scripts/check_sql_extended_invocations_cli.py)

The [additional invocation replay](../scripts/check_sql_additional_invocations_cli.py) checks 237 more argument combinations for the same 108 source occurrences. It covers 108 wide, 107 decimal and 22 mixed cases, with 198 SQL and 39 PL/pgSQL calls. The [results](corpus/typed-coverage-v0.37/2026-12-16-execution/sql-additional-invocations.json) bring the total to 345 concrete invocation contexts. Each result depends on its supplied types and values. The default body counts stay unchanged.

### Conditional SQL invocation families

The [family witness](../SQLean/RoutineContract/PolymorphicFamily.lean) certifies each vector in a nonempty list generated from the declaration. For these registered definitions the implicit initial catalog exposes it under `bodyAssurance.invocationAssurance.polymorphicFamily` in a script and `invocationAssurance.polymorphicFamily` in direct assurance. The [registration and partition certificate](../SQLean/RoutineContract/InitialFamily.lean) restricts the positive result to the listed admitted inputs with the stated entry conditions. A `partitioned` result also has concrete type failures. Each vector fixes fully supplied input types in declaration order, packed variadic arguments and any required caller record descriptor. The simple and compatible families can choose different element types. The rules preserve the associated array, range and multirange shapes.

Of 90 source occurrences, 68 admit the broader finite domain and 22 admit the arithmetic domain of integer, bigint and numeric. The [paired replay](corpus/typed-coverage-v0.37/2026-12-16-execution/sql-polymorphic-families.json) confirms all 601 vectors in the positive families. It also resolves all 77 wider probes, with 20 successes and 57 rejections. Of those rejections, 43 involve addition, eight involve MIN, three involve assignment to the declared result, two involve ordering and one involves equality. The public JSON lists the positive family in `vectors`, the full ordered domain in `broadVectors` and each successful call in `broadDecisions.accepted`, including all 20 wider successes. The `broadDecisions.refutations` list identifies each failure by call, cause and SQLSTATE.

### Polymorphic SQL row semantics

The reviewed PostgreSQL 16.15 population has **90 SQL-language definitions** with deferred polymorphic arguments. Each original and canonical definition now has a typed symbolic value program. It describes a body after legal binding and entry. Creation checks, concrete caller admissibility and strict-call behavior remain separate. The initial body still reports `unsupported` when the caller types are absent.

| Lean judgment | Definitions | Applicable calls | Scope |
| --- | ---: | ---: | --- |
| [SymbolicBody](../SQLean/RoutineContract/SymbolicBody.lean) | 29 | 238 | Input projections, literals, array constructors, Boolean CASE, literal defaults and discarded SELECT results |
| [ContainerBody](../SQLean/RoutineContract/ContainerBody.lean) | 34 | 262 | Bound endpoints, multirange construction and hulls, array indexing and operations, text conversion and quoting |
| [GuardedBody](../SQLean/RoutineContract/GuardedBody.lean) | 27 | 121 | Typed addition, offsets, order and equality, minimum, generated subscripts and procedure result assignment |
| Total | **90** | **621** | **601** certified family members and **20** additional applicable substitutions |

The independent replay derives input positions, operations and outputs from the registered PostgreSQL body and its argument descriptor. It checks the symbolic value result against every applicable source invocation. The original 678-call receipt remains intact. All **57** rejected broad vectors retain their first failing operation and SQLSTATE, including 54 undefined operators or functions and three assignment failures. The `symbolicBodyCalls` count excludes those rejected vectors. Replays use the fixed literal domain and caller descriptors in the gate. The supplementary controls vary argument order, NULLs, lower bounds, disjoint ranges, escaping and generator dimensions.

Read `symbolicBody.scope` with the accompanying `outputShape`. A guarded action requires the corresponding type predicate and successful value operations. The arithmetic and ordering laws are parameterized by the bound operations. They leave overflow, conversion failures, collation and extension-specific behavior outside their conclusions. Operators and built-ins must resolve as specified. The array laws use empty or one-dimensional arrays with actual lower bounds and representable sizes. The two-generator case uses the supplied rectangular matrix. Generated row order is unspecified. Range inputs carry already-normalized bounds, including inclusivity, and multiranges carry the canonical sequence of nonempty components. NULL, empty and unbounded inputs have distinct semantics. Text conversion and element output are separate inputs, since their PostgreSQL spellings can differ. Explicit NULL never counts as omission.

This closes the reviewed population for conditional symbolic value derivations. It leaves arbitrary SQL programs, unbound caller environments and unrelated catalog dependencies open.

### Conditional output types


For 16 direct projections, `parametricProjection` identifies input positions whose substituted types agree with the declared outputs for every legal argument binding. The Lean proof preserves exact type equality in output order. It assumes binding has succeeded. A finite family can include both successes and failures, so the caller-independent status stays open.

For 62 bodies, including the 16 direct projections, [OutputShape.Witness](../SQLean/RoutineContract/OutputShape.lean) derives each output in SELECT order from the bound inputs. The judgment handles homogeneous array construction, constant subscripts, range and multirange operations, ordinary scalar constants and a Boolean CASE with equal branch types. It also checks homogeneous array concatenation, append and prepend operations, text concatenation, explicit text casts, `array_to_string`, `coalesce` and `quote_nullable`. It keeps the simple and compatible families independent. Scalar elements must have ordinary array types. Range, multirange and subtype identities must agree. These are conditions after argument binding and coercion with stock overloads and compatible collations. The proof does not establish that an arbitrary invocation binds or that its execution succeeds. The [replay](../scripts/check_sql_polymorphic_families_cli.py) reconstructs the shapes from the registered command text and pg_proc argument and result OIDs, and compares the concrete result descriptors on both spellings.

[GuardedOutput.Witness](../SQLean/RoutineContract/GuardedOutput.lean) derives the other 28 results. It checks integer generators and rejects ambiguous aliases. For SETOF record it requires a caller row matching the index and element types. For procedures it separates the SELECT result from the OUT slots and checks assignment to them. A procedure with no OUT slots discards the SELECT result.

The operation predicates distinguish addition of equal types, integer offsets, ordering, MIN, equality and assignment from integer. For example, `date + integer` returns a date, while `date + date` fails. The theorem `Need.test_iff` connects each executable predicate to the premise used in the proof. The replay independently reconstructs each predicate from the registered SQL and compares `broadApplies` in vector order. All 90 occurrences now have symbolic output evidence, with 621 matching successful descriptors and 57 matching first failures over the stated vectors. No finite set of vectors covers every legal call.

## Definition-time body checks

PostgreSQL can create a PL/pgSQL function that references a missing table. It checks the syntax of the embedded query while compiling the function and may wait until the first call to resolve the table. For instance, `BEGIN PERFORM 1 FROM missing_table; RETURN 7; END` can pass creation and fail on invocation with `42P01`. Creating the table before the call lets the same function return 7.

For a typed PL/pgSQL routine, the public interfaces identify the stage being checked.

| Input | Result |
| --- | --- |
| `--assurance contract` or `--assurance checked` with no context options | The result and exit code cover `plpgsql-body`. The nested `creationAssurance` checks registration in the initial catalog. |
| `--postgres-typed` with no context options | The statement's `static` result checks `plpgsql-creation` and includes an independent `bodyAssurance`. A successful registration includes `outputRoutine`. |
| An explicit `{"tables":[]}` schema | A successful ordinary-role compilation can yield a [conditional insertion](plpgsql-creation-actions.md). The direct command checks the body, and the typed script reports registration with a nested body result. |
| An explicit application namespace and routine registry | [Fresh registration](plpgsql-fresh-registration.md) checks the name, privileges and compiler result in the supplied environment. |
| Other explicit schemas without a creation context | Registration remains unsupported with `plpgsql.creation_catalog`. The body check stays independent. |
| A `languageRoutineState` snapshot | Both interfaces report `plpgsql-creation`. A successful registration includes `outputRoutine`. With the validator enabled, `bodyAssurance` records the body check independently. |
| A `routineCreation` context without a language snapshot | The ordinary installation profile reports `plpgsql-installation` and checks the registry and caller assumptions required by that profile. |

The [initial registration catalog](../SQLean/InitialCatalog/Creation.lean) uses the bootstrap superuser, an empty public schema and the default search path. The [native inventory check](../scripts/check_initial_creation_cli.py) binds 465 visible types, the stock languages, validators, transform identities and visible relation names to the pinned cluster. A name that may compete with an existing routine, an explicit temporary namespace or a nonstandard installation can require a supplied snapshot. The replay covers 494 distinct PL/pgSQL declarations at 505 source locations. For a definition in `pg_temp`, the observer checks the actual namespace allocated by PostgreSQL before using its logical name. The procedure and function bodies keep their separate verdicts, even when creation fails.

The [language registration replay](../scripts/check_initial_language_creation_cli.py) checks 78 other declarations. It compares missing languages and input types, support functions and type modifiers, then compares the stored rows for successful internal aliases. When a return type is a newly created shell, the observer follows the actual `pg_proc` reference to the undefined `pg_type` row. These observations end at registration. Five C declarations still need a library and symbol resolution contract.

With the implicit initial catalog, the [SQL invocation checks](../scripts/check_initial_sql_bodies_cli.py) cover session settings, utility statements and an array-valued window query. The native replay verifies successful registration before observing the result, setting change or SQLSTATE of each call. For example, creating a function that grants a privilege can succeed even when the named role is absent. The first call then fails with `42704`.

The [PL/pgSQL first-use rules](../SQLean/PLpgSQL/Initial.lean) follow declarations and the initial executable statements in lexical scope. They account for local scalar names and the newly registered routine itself. They require successful creation or inline compilation before assigning an execution error. The [first-use controls](../scripts/check_initial_pl_bodies_cli.py) compare the original and rendered programs, including the primary diagnostic, and check that earlier uncertain operations stop the analysis. Supplying an explicit schema disables this fallback.

For a protected block, an early return prevents a later missing
call from running. An earlier division by zero can escape if no
handler matches `22012`. After a missing call, the selected handler
can return a checked quotient, raise a fresh exception or rethrow
the original failure after a notice. The
[comparison](corpus/typed-coverage-v0.37/2027-01-02-body-failures/README.md)
records the first observable exit separately from registration.

A [second comparison](corpus/typed-coverage-v0.37/2027-01-02-trigger-rows/README.md)
checks a handler inside another handler, propagation to an enclosing
block and failures while binding arguments. In `missing(1/0)`, lookup
of the missing function fails before evaluation of the division.
A newly declared local can also hide a trigger variable. An uninitialized
text local named `tg_op` starts as NULL, so comparing it to 'INSERT'
does not select the true branch. See the [firing inputs](plpgsql-trigger-bodies.md#row-trigger-firings-with-supplied-images)
for the difference between the fixed example and an actual caller's row.

The [first-use replay](../scripts/check_initial_pl_bodies_cli.py) preserves 157 earlier observations and adds 25 judgments. It covers 182 occurrences at 180 distinct commands. Each judgment records its call or firing conditions. Trigger checks specify the event, table fields and active trigger state. Six cases assume valid regular expressions and results that fit PostgreSQL text. A changed caller, row, dynamic string or catalog can change the result. These are checks of particular execution paths.

Of the 25 additions, 24 succeed and one DO block fails with 42883. The [polymorphic proofs](../SQLean/PLpgSQL/InitialPolymorphic.lean) cover 35 calls across 18 declarations. Seventeen declarations use two independent substitutions with bigint and numeric families. The last uses an explicitly installed enum. The other seven additions cover two ordinary definitions and five DO blocks. The public inline compilation report retains the same initial catalog through a successful compilation and its first-use decision.

The logical slot wrapper illustrates the distinction between a typed body and an executable call. With an explicit empty relation snapshot, the query has a valid result descriptor while registration still needs a creation catalog. On first invocation under the pinned fresh server settings, logical decoding requires a different WAL level and fails with SQLSTATE `55000`. The [replay](../scripts/check_initial_pl_bodies_cli.py) checks both outcomes separately.

All 509 direct programs with successful registration or compilation have an initial body judgment. Of the [48 still open](corpus/typed-coverage-v0.37/2026-12-21-compilation/open-obligations.tsv), 41 fail registration and seven fail inline compilation. Another 28 programs have independent body results despite unsuccessful registration or compilation. These include [eight failures at first compilation](plpgsql-delayed-compilation.md). A failed definition by itself supplies no execution certificate.

The [supplied-catalog replay](corpus/typed-coverage-v0.37/2026-12-21-compilation/plpgsql-catalog-bodies.json) matches the original 56 locations and SQL hashes across three groups. Each group checks both spellings. The counts below use one occurrence per definition.

| Supplied conditions | Entries | Registered or compiled | First use succeeded | First use failed | Compiler refused |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Declaration, scalar and composite types](../scripts/check_plpgsql_catalog_bodies_cli.py) | 42 | 42 | 34 | 8 | 0 |
| [Inline blocks](../scripts/check_plpgsql_inline_catalog.py) | 7 | 7 | 3 | 4 | 0 |
| [Callable and session dependencies](../scripts/check_plpgsql_late_catalog.py) | 7 | 5 | 4 | 1 | 2 |

[CatalogInvocation](../SQLean/PLpgSQL/CatalogInvocation.lean) requires the original registration and checks the supplied type, cast and domain facts before checking a simplified program. The ordinary PL/pgSQL certificate applies to that program under the stated assumptions. Runtime values can still violate domain checks. The tests use a local trigger table for the postgres_fdw example, an integer stand-in for the `int_custom` identity function and the installed hstore 1.8 handler. The inline compiler and the execution probe run in separate sessions.

[CatalogUse](../SQLean/PLpgSQL/CatalogUse.lean) checks callable signatures, privileges and visible sequences. The dynamic SQL replay binds the relation argument to exactly `eifoo`. The duplicate-extension probe assumes seg is installed and stops on 42710. The unbound cursor and composite GET DIAGNOSTICS bodies both stop at 42601 during compilation. No call is recorded for either. The initial catalog results stay unchanged.

The [trigger checks](../scripts/check_plpgsql_trigger_bodies_cli.py) supply firing tables for 45 source bodies. The nine UPDATE cases exercise both a changed key and an unchanged key. A changed key can require a relation that the unchanged path never reads. The [FOREACH checks](../scripts/check_plpgsql_foreach_rows_cli.py) supply explicit integer and composite array types and compare the elements and slices observed in both spellings. Each of these comparisons applies to the supplied context.

The supplied language catalog must cover the types visible along the effective search path. For example, a domain named `text` can shadow the built-in when its schema precedes an explicitly listed `pg_catalog`. The registration check resolves the unqualified name and its array through that path. Explicit `pg_catalog.text` and SQL type syntax such as `integer` still refer to the system types. [Shadowing comparisons](../scripts/check_language_routines_cli.py)

The PL/pgSQL witness ties the decoded `AS` source to the routine's parsed program, its declaration scope and the SQL operands checked in each raw parser mode. It checks declarations and defaults, argument aliases, assignments, record and cursor targets, loops, nested blocks, exception handlers, diagnostics, formatted `RAISE` arguments and the return form required by the signature. The exception scope introduces read-only `SQLSTATE` and `SQLERRM`. An integer loop variable can hide a cursor with the same name. A dynamic command is an expression at compilation time. The SQL it produces may still fail on execution. [PL compiler rules](../SQLean/PostgresScript/PLDefinition.lean) · [Native compiler comparisons](../scripts/check_plpgsql_compilation_cli.py)

For a PL/pgSQL `DO` statement, inspect `static.inlineCompilation` in `--postgres-typed`. It records the decoded source, stage, status and diagnostic separately from the execution check. The replay takes the source from PostgreSQL's own raw `DoStmt`, compares its hash with the input to the Lean rules and calls the pinned inline compiler without invoking the program. A block that unconditionally raises an exception is a control for this separation. [Inline replay](../scripts/check_plpgsql_source_bodies.py)

In the implicit initial catalog, the [inline checks](../scripts/check_initial_pl_inline_cli.py) can reject a block before execution when a declaration refers to a missing type. Seven additional anonymous blocks now report `plpgsql-inline-compilation` with `42704`. Each retains the previous execution obligation under `bodyAssurance`. The compiler checks the declaration before considering any later exception handler.

### First-use PL/pgSQL errors

The rules distinguish an unconditional bare RAISE or GET STACKED DIAGNOSTICS outside an exception handler (`0Z002`) from uses within a handler. The checker also follows the first matching handler for closed failures such as `PERFORM 1 / 0`. A bare rethrow outside a handler may be protected by a matching arm or excluded by a literal condition. The rule continues checking the other statements. A proven fallthrough at the end of a scalar function raises `2F005`. Conditional control flow can still leave completion unresolved. A query can reach relation lookup before the checker needs a more complex projection, grouping rule or MERGE binding. Restoring the relation in the caller's catalog can expose those remaining obligations. [Binding and invocation checks](../scripts/check_plpgsql_query_value_cli.py) · [Exception controls](../scripts/check_pl_handlers_cli.py)

For a no-argument integer function whose first protected PERFORM
calls a provably absent function, the [initial invocation checker](../SQLean/PLpgSQL/Initial.lean)
can also establish which error escapes. No matching arm or a selected
bare `RAISE` leaves `42883` in effect. A selected RETURN or PERFORM
that divides an integer literal by zero raises `22012`. The remaining
arms of that same block cannot catch the new error. Dynamic operands,
unknown preceding operations and enclosing handlers need more evidence.

### SQL creation and the catalog snapshot

If no schema or other execution context was supplied, the CLI can resolve certain SQL routine headers against the [initial type inventory](../SQLean/InitialCatalog/Types.lean). The lookup checks the creation namespace and declared types in order. An unresolved earlier type or modifier blocks a later negative conclusion. An explicit schema snapshot, even `{"tables":[]}`, leaves missing type and namespace information open. [Initial lookup rules](../SQLean/RoutineContract/InitialCatalog.lean)

The [SQL definition rules](../SQLean/RoutineContract/SQLDefinition.lean) can refute a missing first call, a missing regclass input to `nextval`, or a missing cast type in an argument default. A recursive call can resolve to the new routine itself. A single-argument call can denote a type conversion. Both prevent a simple absent-function conclusion.

A quoted body with multiple named OUT parameters can return one ROW expression. The independent call check compares its arity and each field's type with the declared tuple. The three `rngfuncbar` definitions in `rangefuncs.sql` all register. The first returns the expected row on invocation, while the other two fail with `42804`. For two functions with scoped configuration, the replay compares `pg_proc.proconfig` before checking actual return values, including `report_guc('work_mem')` returning `1MB`. [Native checks](../scripts/check_postgresql_static_progress.py)

For a quoted SQL body with a named row result, supply its fields in `tables` for a table row type or `plpgsqlCompositeTypes` for a standalone composite. An anonymous `record` result without OUT fields can instead use `plpgsqlExpectedRecord`. The checker compares the number of fields and each field's base type and collation in order. A declared result supplies the field names. A missing relation in a query can fail before an anonymous result needs a descriptor. Eleven upstream definitions with missing types in a fresh cluster pass with supplied field descriptors and match native calls. [Signature and row result checks](../scripts/check_routine_signature_types_cli.py)

Set `languageRoutineState.registerSql` to `true` to request SQL registration with the declaration snapshot. For ordinary typed routines the report then distinguishes `sql-creation` from `bodyAssurance.stage = sql-body`. A successful registration includes the modeled `outputRoutine` fields. These cover the identity, owner, language, argument OIDs, names and modes, return OID and set flag, source and binary fields, configuration and execution attributes. The comparison omits server-internal expression trees such as `prosqlbody` and `proargdefaults`.

The snapshot supplies namespace privileges, the effective search path, type identities, visible relations, overloads, languages and validator settings. A missing object justifies a negative decision only when the relevant inventory is closed. `closedTypes`, `visibleRelations` and `closedRoutines` record these assumptions. A visible relation name alone cannot establish its column types. Supply referenced relation descriptors in `tables`. The source replay reads the referenced fields of six system relations from `pg_attribute` and `pg_type` in the same backend as the rolled-back creations. Its separate empty-catalog results use no such descriptors. [SQL replay and snapshot construction](../scripts/check_sql_source_bodies.py) · [Declaration rules](../SQLean/RoutineContract/SQLDefinition.lean)

A SQL function's result uses assignment coercion. For instance, `RETURN 1::bigint` can provide an `integer` result, and the same rule applies to corresponding numeric array elements. The declaration check does not guarantee that a value will fit at execution. A conversion that requires an explicit cast, such as Boolean to integer, still needs that cast in the body.

For example, `CREATE FUNCTION f() RETURNS int LANGUAGE SQL RETURN COALESCE(1, 'abc')` fails with `22P02`. PostgreSQL converts the second argument to integer during analysis, even though the first argument guarantees the result at execution. The same analysis checks input functions for arrays, JSONB, row fields and subquery comparisons. The conversion tests use 23 pairs of rejected and accepted expressions, each in a quoted command, a direct return and an atomic body. PostgreSQL and SQLean agree on 138 original and 138 canonical declarations. [Conversion comparisons](../scripts/check_sql_registration_conversions.py)

For a declaration qualified with `pg_temp`, supply `languageRoutineState.temporarySchema` as the namespace name resolved from `pg_my_temp_schema()` in the same backend. Without that binding the checker leaves creation unsupported because PostgreSQL may allocate the namespace.

A PostgreSQL SQL function with a polymorphic input receives a raw syntax check at creation. PostgreSQL postpones relation lookup, expression analysis and final result checking until it has actual argument types. For a quoted body, `--postgres-typed` can report `definitionBody.stage = polymorphic-raw-body`. The witness links the declaration to its decoded AS literal, parses every top-level command and checks the modeled raw actions. An integer identity function, a missing relation and an incompatible result type exercise the difference between creation and invocation. [Lean witnesses](../SQLean/PostgresScript.lean) · [Native checks](../scripts/check_polymorphic_routine_bodies_cli.py) · [PostgreSQL 16 validator](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/catalog/pg_proc.c#L919-L970)

With `languageRoutineState.checkFunctionBodies` set to false, a quoted SQL or PL/pgSQL function can be created with a malformed body. The creation contract still checks the schema, privileges, declared types, language, attributes and available overloads. For PL/pgSQL the snapshot includes `plpgsqlValidator`, the OID of `pg_catalog.plpgsql_validator(oid)`. Native comparisons check the newly stored `pg_proc` row and the later invocation separately. [Language catalog contract](../SQLean/LanguageRoutineContract/Spec.lean) · [Definition and invocation checks](../scripts/check_language_routines_cli.py)

### Conditional PL/pgSQL body facts

The direct upstream replay covers **585 PL/pgSQL inputs**. The default
body judgment gives 339 valid under stated conditions, 246 invalid and
**zero unsupported**. In the original 56-program comparison, CREATE fails
for 49 named functions. Eight have a [compiler refusal](plpgsql-delayed-compilation.md)
independent of validation timing. Three have a [conditional entry](plpgsql-signature-entry.md)
after installing the same declaration with a supplied domain. Another
18 have a [checked composite return](plpgsql-composite-return.md)
with five successful calls and 13 execution errors. A further 16 have
[checked argument installations](plpgsql-argument-entry.md), covering nine
domains, four composites and three scalar or enum cases. The [installation checks](plpgsql-installed-bodies.md)
cover the last four named functions and seven inline blocks. One named
trigger and three blocks succeed under their stated conditions. Seven
other bodies fail. The fresh database still rejects all eleven programs
before their first instruction. All 56 occurrences
retain an `independentBody` fact in both spellings. Each pair counts once.
The supplied-catalog replay checks PostgreSQL under its own stated setup.

| Stage and outcome | Occurrences | What the fact establishes |
| --- | ---: | --- |
| Compilation defect | 2 | The unbound cursor in `forc_bad` and a composite `GET DIAGNOSTICS` destination each fail with `42601` when the compiler reaches the check. The latter requires `wslot` to be composite. |
| Fixed failure on entry | 9 | A trigger reaches the end without returning, three returns mismatch a composite descriptor, one conversion to integer fails, one column reference is ambiguous, two domain initializers fail and an extension already exists. |
| Other function transfers | 38 | Conditional value, row stream, domain, trigger, aggregate state, array, external call and dynamic SQL consequences. A transfer can include a data-dependent error. |
| Inline transfers | 7 | Two assignment-width checks with `plpgsql.extra_errors` including `strict_multi_assignment`, four positive-domain writes and one `hstore` write followed by a lookup. |

Read the `stage`, `conditions`, `scope` and operand fields together. The named rules apply to functions with the matched input modes and properties. They exclude procedures, output arguments, configuration clauses and conflicting volatility declarations. A fact assumes the specified phase is reached under the stock handler, with the indicated type and relation bindings, unshadowed built-ins, no interfering hooks and default settings except where specified. Execution rules require suitable callers, privileges and sufficient resources. Input values, visible scan streams, sequence results and the behavior of external functions remain premises. Two scans may observe different rows or orders. Trigger claims apply only to the indicated firing context. The proofs concern the matched AST and its stated transfer law. They leave registration, invocation, satisfaction of catalog assumptions and general execution open.

For `execute_into_test`, the full rule specializes the non-NULL identifier, reparses the three generated commands and checks both two-integer row descriptors. Under the specified ordinary-table assumptions one row is inserted. Each `LIMIT 1` can select any visible row after the insertion. The reported three notices assume the table was empty. The final literal assignment returns `(1, 2)` after successful earlier commands regardless of those choices. Its nested suffix proof is counted once within the full fact. No inventory case relies solely on a suffix. A changed dynamic prefix may retain just the conditional suffix without proving any earlier effect.

The typed coverage summary reports these counts under `explicitCatalogBodies.independentBody`. The catalog gate compares the emitted facts for both spellings, checks the corresponding native outcomes and rejects changed operands or unsupported headers. They retain the conditional results even when the fresh database independently rules out compilation. The assumptions limit each result to the specified environment.

### Routine options and prepared signatures

Thirty additional default-mode grammar witnesses now have a static decision. The fresh PostgreSQL 16.15 environment supplies the bootstrap superuser, an empty public schema, the four stock languages, enabled function validation and no interfering hooks. An explicit catalog or session context bypasses the fresh-cluster fallback.

The 23 language and option failures separate option processing, language selection and anonymous-block handling. A nonpositive bounded estimate, absent support function or malformed parallel option can fail before the language lookup. The default handler for an anonymous block is PL/pgSQL. When an explicit language is absent, the lookup fails first. A separate SQL-standard routine with an empty atomic body cannot satisfy its declared table result. These 24 failures establish the first rejection at the stated stage. They imply no successful invocation or registration.

The six PREPARE witnesses succeed. PostgreSQL's `PrepareQuery` resolves each parameter through `typenameTypeId`. A written `SETOF` marker is retained in the source AST and has no effect on the stored parameter OID. Integer and integer-array OIDs remain 23 and 1007. The prepared signature checks applicable modifiers before removing their type modifiers from the stored OID. The rule is local to prepared parameters.

The independent `check_initial_routine_options_cli.py` comparison pins 44 cases in both spellings and checks early SQLSTATEs, prepared parameter and output OIDs, and the distinction between fresh and explicit catalogs. The additional cases exercise mixed option precedence, installed languages without inline handlers, nonempty prepared descriptors and valid and invalid modifiers.

### Supplied PL/pgSQL invocations

`scripts/check_plpgsql_concrete_entry_cli.py --local-bin PATH` checks 23 source locations from the pinned PostgreSQL 16.15 regression inputs. Two repeated pairs of definitions give 21 distinct SQL hashes. These are caller-specific results. The bare `{"tables":[]}` cases stay unsupported, and `creationAssurance` retains its own verdict. The gate covers 93 source/canonical pairs (112 successful invocations and 74 exact SQLSTATE rejections across the two forms) plus 60 unsupported caller controls. The SQL is installed in isolated rolled-back transactions and called with transaction_read_only enabled. The negative lookup probes verify the named helpers and possible coercion types are absent in the native cluster.

The public body result includes `concreteInvocation` for a single supplied call after successful installation. All inputs require an explicit positional `routineInvocationArguments` array, even when it is empty. Optional `routineInvocationNulls` must agree with it. The evidence covers the following paths.

- `date-input` checks compact integer dates through the PL/pgSQL assignment I/O fallback under ISO, MDY with stock casts.
- `record-return` derives selected fields and type OIDs. `routineResultContext` set to `"target-list"` supplies an expression context. A set-returning anonymous record needs a materialization descriptor there and raises 0A000. The FROM form supplies `plpgsqlExpectedRecord` for a positional descriptor comparison.
- `countdown` proves the return value of a bounded recursive integer countdown. `json-descent` proves an ordered depth-first search, with first-match termination, strict SQL NULL handling and 22023 on a reached non-array. Inputs are canonical compact ASCII JSON text or SQL NULL. Recursive steps require the installed self-definition under `routineRegistry` with pg_catalog and public in that order.
- `composite-comparison` takes two non-null anonymous records represented by nested arrays. `plpgsqlRecordArgumentTypes` provides parallel ordered lists of smallint, integer or bigint names. The certificate compares only reached fields, sorts NULL fields last and detects 42804 for reached descriptor mismatches.
- `closed-callee-lookup` requires the installed self-definition plus `plpgsqlRoutineAbsence` with the callee name, `complete` and `publicUsage` true, and `visibleType` false. The checker excludes stock routine and type names and self-calls. It derives 42883 only after a total prefix, then checks the selected exception arm and its return obligations, including stacked diagnostics. An unrelated handler propagates the error. The no-lookup branch of `float8-branch` can return its integer-valued float8 input or SQL NULL without that registry. The other branch requires the same closed lookup witness.

These bounded call proofs do not certify all arguments, arbitrary extensions, changes to the search path, table contents or operations after an earlier failure. Unknown calls and malformed caller evidence retain the underlying diagnostic. The gate checks both direct assurance levels and the nested typed-script envelope.

### PL/pgSQL first use with supplied arguments and type bindings

Two gates cover 26 pinned source definitions and inline blocks. The supplied contexts were unsupported by the preceding parser build. They preserve the bare tables-only verdicts, separate creation and inline compilation results, and external caller obligations. In total, 119 source/canonical pairs cover 128 successful calls or blocks and 110 SQLSTATE rejections across the two forms. Another 47 caller controls remain unsupported.

**Dynamic SQL.** Run `scripts/check_plpgsql_cursor_entry_cli.py --local-bin PATH` for 15 source definitions. It checks 76 pairs of PostgreSQL 16.15 invocations plus 27 deferrals. After argument binding, the checker reconstructs the first command, reparses it in its own SQL namespace, and requires a typed SELECT descriptor and, where applicable, a separate EXPLAIN certificate. A bounded integer calculation distinguishes division by zero and overflow. A zero-row cursor and a row containing NULL have different effects on text filters and the JSON accumulator. The consumer judgment accounts for individual constant Result lines, the leaf JSON traversal, row-count captures, strict INTO, discarded results and RETURN QUERY type checks. The `dynamicInvocation` field records the selected invocation and any projected output. JSON EXPLAIN exposes only its node type for the GIN helper.

The optional `plpgsqlPlannerSettings` projection supplies a stock active transaction with enable_seqscan and enable_bitmapscan initially on. The two SET certificates use the same session, with the second command starting from the first command's successor. The fixed DROP INDEX case requires an explicitly absent relation in `plpgsqlIndexLookup`, including the temporary namespace, with no event triggers. The gate tests IF EXISTS, removal of that modifier, and contradictory visibility. No existing index is removed. Arbitrary SQL, unrelated queries and unrecognized regular expressions stay outside this consumer judgment.

**Local types.** Run `scripts/check_plpgsql_resolved_locals_cli.py --local-bin PATH` for 11 source programs and the two pinned immutable CHECK helpers. It checks 43 execution pairs plus 20 deferrals. The caller supplies `plpgsqlLocalBinding`. Domain layers run from the named outermost domain inward. Their effective terminal base OID and typmod, nullable status, absence of defaults, and complete CHECK list describe the domain chain. A supplied predicate definition denotes a direct CHECK call on VALUE. The checker validates its immutable body before applying the existing transfer rule. Composite inputs give ordered live attribute OIDs, typmods and the PL/pgSQL strict_multi_assignment flag.

The `resolvedLocal` result identifies the selected conversion and its first failing write or returned scalar. Decimal inputs are JSON numbers or NULL. Numeric array cells round signed decimal magnitudes to the declared scale with ties away from zero, then check precision. This fragment supports positive precision through 18 and nonnegative scale no greater than precision. The ordered pair and positive-domain rules distinguish NULL from a failed comparison. The two record returns retain the composite-to-int4 input error despite successful row assignment or cast. These are execution judgments conditioned on successful installation or inline compilation with the supplied type visible.

For all 285 contexts, the previous executable `91d297b12edce03e585b79b618f2f2ff0ce704bf453d601ebf329f8f15c37f5d` gave the same unsupported diagnostic at both direct assurance levels and in the typed-script envelope.

| Earlier diagnostic | Successful | SQLSTATE | Still unsupported |
| --- | ---: | ---: | ---: |
| `plpgsql_dynamic_sql` | 68 | 58 | 22 |
| `plpgsql_setting` | 6 | 20 | 5 |
| `plpgsql_local_type` | 54 | 30 | 19 |
| `cast_type` | 0 | 2 | 1 |
| Total | 128 | 110 | 47 |

### Relation-free PL/pgSQL entry

The first-use rule applies only to previously unsupported anonymous blocks and
zero-input integer functions under an explicit empty table snapshot. Compilation
and registration retain their own reports. The rule checks the original query's
one-column int4 descriptor and derives cardinality and null placement from typed
literal SELECT, VALUES, derived VALUES, and UNION ALL inputs. Literal LIMIT,
OFFSET, and single-key integer ordering are included. A zero-row scalar FOR
assigns NULL before its continuation. An implicit cursor record can hold a NULL
field. The report records `closedEntry` with the stage, action, SQLSTATE and, when
the query completes, row and null counts. It makes no claim about integer order
within a non-null group or the actual return value.

An unordered mixed bag stays open when different first rows affect the result.
Successive FETCH commands exceeding the available non-null rows necessarily fail
on a NOT NULL target. An unordered proper slice of a mixed bag and multirow
non-strict INTO are deliberately deferred. The latter can depend on
`plpgsql.extra_errors`. The rule leaves caller tables and trigger sites untouched.

At `select_parallel.sql` line 200, an exception arm catches `invalid_parameter_value`
if PostgreSQL lacks prefetch support. The checker proves ordinary completion
both when the USERSET integer passes and when its check hook rejects it. The
final setting remains unspecified. The native prefetch-enabled probe checks the
observed setting separately and uses an out-of-range control to exercise `22023`.
This one source changes the 585 explicit empty-table reports to 200 valid, 157
invalid and 228 unsupported. At that checkpoint the initial catalog gave 311 valid, 218
invalid and 56 unsupported for each spelling.

Run `scripts/check_plpgsql_closed_query_cli.py` with `--local-bin` pointing to the
private PostgreSQL 16.15 binaries. It compares 96 source and canonical pairs
with PostgreSQL, checks both assurance tiers and the public typed script, and
keeps 14 additional pairs as scope guards. There are 78 successful and 114
rejected spellings among the 192 decisions. These controls overlap one upstream
input and do not add distinct upstream definitions.

### PL/pgSQL polymorphic calls with open arguments

The original cohort contains 18 polymorphic PL/pgSQL definitions among
585 source bodies. With `{"tables":[]}`, four have
[direct return proofs](plpgsql-polymorphic-return.md) and seven have
[constructor proofs](plpgsql-polymorphic-construction.md).
Three more have [subscript or notice proofs](plpgsql-polymorphic-projection.md).
The two subscript constructors cover ordinary array bindings at any rank.
The notice covers resolved calls with total type output. These three keep
their caller obligations in `invocationAssurance`. Explicit stock vector
arguments can instead determine a strict bypass or a `22P02` conversion
failure. Four bodies still return `routine_polymorphic_invocation` and a
`plpgsql-polymorphic` contract with input and output types, strictness,
and expression tokens. The typed script exposes the same body result
under the creation report's `bodyAssurance`.

For twelve straight-line programs, Lean checks the written arguments and
outputs, lowers pure target expressions, and proves a unique row and the
declared output shape for every admissible binding and input frame. It
preserves numbered input slots, OUT assignment order, and local `%TYPE`
references. A constant-size `array_fill` expansion accepts only pure reads and
constant subscripts. The two polymorphic families retain independent element
carriers. Ranges use normalized endpoints. Arrays are empty or one-dimensional
and retain actual lower bounds and NULL cells. For the separate subscript
proof, a scalar read of any other rank yields NULL while the containing
array remains present for strict dispatch.

Six additional programs carry typed operations for integer or bigint addition,
enum labels, Boolean returns with or without a notice, and a conditional append
based on `array_upper`. Lean checks the declared output and proves the exact
overflow criterion for addition and the two-cell constructor. `STRICT` bypasses
the body on NULL inputs before these operations run. Invocation obligations
include ordinary built-in semantics, visible enum labels or ordinary output
text as applicable, and representable dimensions and sizes. Value
interpretation assumes successful binding and body entry. A different overload,
rank, or actual argument can invalidate these premises.

`Witness.invoke` derives positional nullness from the actual typed frame. Its
strict branch skips body evaluation, including any notices. Twelve Lean
examples run the interpreter with present and NULL inputs, covering both
families, normalized ranges, actual array bounds and overflow.

Run `scripts/check_plpgsql_polymorphic_entry_cli.py --local-bin` with the
private PostgreSQL 16.15 binary directory. The gate pins all 18 source and
canonical hash pairs, checks symbolic tokens and output order, and compares 106
native calls, including ten outside the stated premises. A further 72
spelling-level guards cover AST mutations and supplied metadata.

### Metadata on the first INSERT firing

The initial trigger witness uses a BEFORE INSERT row trigger with
no trigger arguments on a fresh `public.probe(i integer)` and a NEW
row containing 2. The checker follows the selected branch and stops
at a return, a proven failure or a statement it cannot establish.
Calling the stock `array_append` with a `text[]` and a whole NEW or
OLD record, an integer argument count or a relation OID fails lookup
with `42883`. The same applies to a direct `regclass` value. An
explicit conversion to text or a supported `format` call can supply
the required element type. Registration is checked separately from
the [first firing](../scripts/check_initial_pl_bodies_cli.py).

### Row triggers with supplied OLD and NEW values

An installed row trigger can skip a statement that would fail if planned.
The [branch checker](../SQLean/PLpgSQL/TriggerBranch.lean) handles a leading
IF on scalar fields of OLD and NEW followed by a direct row return.
Supply the ordinary `tables`, `triggerInvocation` and `triggerBinding` snapshot
plus an object such as

```json
{"triggerImages":{"old":["a"],"new":[null],"absentTargets":["wslot"]}}
```

Each array follows physical column order. A missing OLD on INSERT or NEW on
DELETE is JSON null in place of the array. The profile checks integer and text
fields, stock comparison operators and deterministic equality. An absent name
must be absent from every visible namespace. The binding must match the handler,
event, timing and table. Contradictory inputs cannot supply a path certificate.

For a condition such as `NEW.roomno <> OLD.roomno`, the example makes
`ifCondition` null. Both false and null skip the arm. The contract records
`returnedImage` on a direct return. On a true condition it can instead refute
a reached UPDATE or DELETE with `42P01`, including after a same-type field
copy. The report retains `wholeBodyDiagnostic` and labels the conclusion
`trigger-firing`. That result applies only to the supplied invocation.
Registration and other paths have their own obligations.

The [native comparison](../scripts/check_plpgsql_trigger_branch_cli.py)
pins 12 upstream trigger functions, compares BEFORE and AFTER firings of
both spellings and checks 84 incomplete or inconsistent metadata inputs.

### PL/pgSQL FOREACH with evaluated arrays

Six of the seven upstream `foreach_test(anyarray)` functions expose a
`foreach-array` contract for the empty snapshot `{"tables":[]}`.
The [seventh](plpgsql-foreach-rejection.md) always fails before iteration
because it requests a slice into an integer. The argument determines
which error occurs first. A declared record previously
triggered the undeclared-variable error even after selecting an array type.
The descriptor alone now yields `plpgsql_foreach_record`. A genuinely missing
loop variable still yields `plpgsql_foreach_target`.

For a concrete integer-array call, pass an explicit schema like this one.

```json
{
  "tables": [],
  "routineInvocationTypes": ["integer[]"],
  "plpgsqlForeachArray": {
    "dimensions": [2, 2],
    "lowerBounds": [0, 3],
    "cells": [1, null, 3, 4]
  }
}
```

Cells are in PostgreSQL storage order, with the final dimension varying
fastest. Slice 1 here yields two NOTICE values, `[3:4]={1,NULL}` and
`[3:4]={3,4}`. For an empty array supply three empty lists. An explicit
`"plpgsqlForeachArray": null` denotes a NULL array. The current decoder
limits inputs to six dimensions and 2,048 cells.

For a named two-integer composite array, replace `routineInvocationTypes`
with the existing catalog-derived `plpgsqlArrayInvocation` descriptor. The
visible type must be in public. Each cell is either null or a two-element
list of nullable integers. A present row of two NULL fields retains the
row type. An absent row may change the type cached by a record NOTICE
during that same first call. The invocation report records notices up to
the first failure, the rank and SQLSTATE. Separate integer targets avoid
that cached-record mismatch.

Lean proves indexed slice order, the NULL and rank checks before the target
test, zero iterations on an empty record input, and the record plan's exact
type-stability condition. Calls assume a fresh session, ordinary stock
operations, the supplied input value and type descriptor, and an installed
function. Registration remains a separate judgment.

Run `scripts/check_plpgsql_foreach_entry_cli.py --local-bin` with a private
PostgreSQL 16.15 binary directory. The gate pins seven original and canonical
pairs. It checks 80 fresh calls plus 110 declaration-only or malformed snapshots through
both assurance tiers and the public typed script. The previous fresh
`slice-entry` proof for plpgsql.sql line 4058 remains separate from the
empty-snapshot contract.

### Dynamic cursor consumers and catalog-derived DO commands

For an explicit `{"tables":[]}` snapshot, fourteen PL/pgSQL routines now
carry `staticContract.kind = "cursor-consumer"`. Eleven still require a
runtime SQL string and three require planner state. The contract follows
the parsed command expression, loop target and assignments. It distinguishes
a direct parameter, concatenation and `format('%s', ...)`, including their
different behavior on SQL NULL.

For a one-argument routine, a concrete call can supply
`{"tables":[],"routineInvocationArguments":["VALUES (8),(-4),(NULL::integer),(3)"]}`.
The memoize helper also needs a Boolean flag. The three SET helpers require
`plpgsqlPlannerSettings`. A lookup failure in the hash plan helper additionally
requires a matching `routineRegistry` and a closed `plpgsqlRoutineAbsence`
observation including same-name type visibility. An empty table list alone
cannot establish that a function is missing.

The checked command has one typed output column. The covered scans use
literal SELECT or at most 64 single-column VALUES rows of integer, Boolean or
short printable ASCII text, optionally nullable and sorted by the first
column. Consumer rules cover the reviewed number, path and timing filters,
SQL NULL propagation, a restricted JSON conversion and selected EXPLAIN
projections under the stated stock serial planner conditions. A sorted plan
whose memory usage remains visible needs more evidence. The JSON plan
projection reports only the checked root node. Existing
`dynamicCommandBinding` verdicts describe binding. Read
`cursorTransfer.sqlstate` to see a later conversion error, including
`22P02` on a text projection with invalid JSON. Function creation stays
separate.

Four DO blocks have `staticContract.kind = "database-locale"`. The supplied
`plpgsqlDatabaseLocale` row describes the current UTF8 database, and
`collationDefinitionState` gives the namespace, privileges, provider facts,
complete target-name inventory and allocator. The derivation follows the
provider branch of CASE, quotes restricted locale strings, checks the
generated CREATE COLLATION command and returns
`outputCollationDefinitionState` on success. The duplicate state yields
`42710` during execution. Both paths retain successful inline compilation.
The ICU probe obtains the locale and version on an independent object.
The native comparison checks all catalog fields except the backend OID and
checks the model OID against its supplied allocator.

Run both `scripts/check_plpgsql_cursor_transfer_cli.py` and
`scripts/check_plpgsql_database_locale_cli.py` with `--local-bin` pointing
at PostgreSQL 16.15. Their source and canonical probes cover 84 routine
calls, 16 inline outcomes and 150 open or excluded cases. Each input checks
the declarative, executable and typed script surfaces. These comparisons do
not establish execution for arbitrary SQL, planner configurations or
catalogs.

At the [contexts checkpoint](corpus/typed-coverage-v0.37/2026-12-16-contexts/README.md), the explicit table-only replay attached a static contract to 72 of the 228
deferred PL/pgSQL inputs. The additions are seven array loops, fourteen cursor
consumers and four inline collation commands. The table-only schema still lacks
the values or catalog rows required by those contracts.

### Settings written inside a routine

A function declaration such as `SET work_mem = '1MB'` saves the caller's
work_mem at entry. [SettingStack](../SQLean/RoutineContract/SettingStack.lean)
checks sequences of literal SET, SET SESSION and SET LOCAL commands on the
same parameter, followed by a scalar `current_setting` read. The supported
entry parameters are `work_mem` and `client_min_messages`. The body can be
quoted SQL or a PL/pgSQL block. The declaration and stripped return expression
reuse the local-setting contract, and each body assignment carries an input
and display derivation.

For example, suppose the caller has a current value of 10MB and would commit
9MB. A SET LOCAL to 2MB in the function returns 2MB and restores 10MB on
return. A SET SESSION to 2MB followed by SET LOCAL to 3MB returns 3MB, leaves
3MB visible in the transaction and commits 2MB. In both cases rolling back
the outer transaction preserves the caller's rollback value.

The `routineSettings` report records `entry`, `result`, `afterReturn`,
`onCommit` and `onRollback`. A caller reference denotes the corresponding
pre-call value. With `routineInvocationArguments`, the PL/pgSQL checker
also evaluates a single `PERFORM 1/$1` between the final setting assignment
and RETURN for an anonymous integer input. Zero rejects that invocation
with SQLSTATE 22012. NULL propagates through division and reaches RETURN.
Without evaluated inputs, the reported values describe normal completion.

The [comparison](../scripts/check_routine_setting_stack_cli.py) includes
three pinned guc.sql definitions and 32 additional functions. It checks
stored proconfig, normalized display values and both transaction outcomes.

### Trigger firings with supplied rows

The [row trigger checker](plpgsql-trigger-bodies.md#row-trigger-firings-with-supplied-images)
checks one firing against the installed binding, relation descriptor, event,
depth and OLD and NEW images. A trigger function may have a valid definition
and still fail on a particular row. A conditional report lists the firing facts
that remain unknown.

### Dynamic PL/pgSQL commands and the supplied catalog

Nine PostgreSQL 16.15 source bodies gain conditional derivations. The explicit empty schema keeps its original `unsupported` status and `plpgsql_dynamic_sql` diagnostic, adding a `staticContract`. An actual verdict requires the stated input below. The new rules leave the separate initial-cluster, installation and inline compilation judgments intact. Both original and canonical SQL are checked through the contract, checked and typed-script interfaces.

| Source | Contract | Inputs | Decisions under those inputs |
| --- | --- | --- | --- |
| `contrib/dblink/sql/dblink.sql:459`, `contrib/postgres_fdw/sql/postgres_fdw.sql:8,228,3192` | `server-commands` | Empty `tables`, complete `foreignState`, and `plpgsqlServerSession` with database name and port | CREATE or ALTER SERVER, including the first missing object or option (42704), duplicate server (42710), or privilege failure (42501) |
| `src/test/regress/sql/select_into.sql:101` | `explained-population` | Empty `tables`, `materializationState` and `executeIntoState` | EXPLAIN ANALYZE table creation with physical placement and exact row bags, missing source (42P01), or occupied destination (42P07) |
| `src/test/regress/sql/privileges.sql:1479` | `current-database-owner` | Empty `tables`, `schemaState` and `roleCatalog` including `settings.databaseInfo` | Missing role (42704) or assigning the database to its existing owner |
| `src/test/regress/sql/truncate.sql:136` | `truncate-log` | Firing table, statement-level `triggerInvocation`, `triggerBinding`, `triggerDepth` 1 and `triggerTruncate` | A BEFORE or AFTER TRUNCATE firing appends one audit row or encounters a missing log (42P01) |
| `src/test/regress/sql/plpgsql.sql:4393,4430` | `transition-plan` | Table with `triggerInvocation`, plus `triggerBinding`, `triggerDepth` 1 and `triggerTransition` for a firing | A typed one-column EXPLAIN, a missing transition relation (42P01), or a missing FULL JOIN key (42703) |

The server rule extracts text fragments and typed session slots from a sequence of EXECUTEs. Two probe substitutions infer a candidate shape. Each attempted command must independently reparse with the real session values to the expected foreign DDL before any transition can be used. A Lean proof connects the derivation to first-error interpretation, including determinism and the impossibility of returning a successful catalog for a failed sequence. The port may be null if it is never read. Database names use a safe ASCII subset for unescaped SQL string concatenation. Wrapper validators, unmodeled privilege inheritance and concurrent DDL are outside this rule. The private regression cluster creates only transaction-local wrappers with no handlers or validators. No extension or connection to a foreign server is required.

The population rule parses literal EXPLAIN ANALYZE commands selecting all columns of one unqualified table. The utility certificate and its physical storage certificate must agree on the encoded successor. This rule requires a closed public inventory of ordinary integer heaps, exact canonical integer text and nulls, a superuser, and the supported heap defaults. Each failed storage precondition excludes the corresponding creation certificate. The first source fixture copies a row bag into one table and creates the second table WITH NO DATA. Tests include bigint extrema, repeated and null values, an empty source, and duplicate failures at both commands. Another paired control reads the table created by the first command to populate the second. On failure neither a successor nor placements are reported.

The current database rule reparses the actual identifier produced for `format('%I',current_catalog)` under stock identifier quoting. The missing-role theorem rules out both a transfer and a no-op using the existing database contract. A no-op requires an actual certificate with output equal to the input. A different existing recipient remains unresolved. Native tests verify the absent recipient or the identity of the current owner before issuing any SQL in a rolled-back transaction.

The logger rule checks the supplied `pg_trigger` identity, type bits, argument bytes, ordinary heap descriptor and complete data. `triggerTruncate.beforeRows` holds the source before the TRUNCATE, `name` identifies the audit log, `complete` must be true, and `log` is its descriptor and rows or null for an explicitly absent log. A reparsed count query must have a checked bigint aggregate descriptor. BEFORE observes the original bag, AFTER observes zero. A missing TG_ARGV element becomes SQL NULL. The audit successor covers only the firing itself, with complete writable nullable columns, no interference, and no other triggers. Descriptor status and execution are reported separately. No registration, row images or transaction outcome are inferred.

The transition rule reparses the literal dynamic EXPLAIN and checks its exact options and query tree. A normalized FOR EXPLAIN loop with the same locals and continuation must type-check on success. Both source queries return one non-null text column named `QUERY PLAN`. The trigger descriptor supplies OLD and NEW aliases on an ordinary heap with int4 or text attributes. A missing alias defers unless the firing additionally closes ordinary relation lookup with a matching ordered `triggerTransition.absent` list. The first absent relation takes precedence over the FULL JOIN key. When all aliases are available, the descriptor alone suffices for checking the key. A separate installed-trigger record, including the transition names and exact event bits, binds each firing. The optional `triggerTransition.planLines` field is either null or the observed plan rows in order. A Lean induction justifies the INFO text for any such rows, retaining every space and trailing newline. Without the rows the check returns only the descriptor and INFO level. This judgment neither predicts optimizer output nor executes the child SELECT. The gate checks both Hash and Merge Full Join plans, statement triggers that fire on zero changed rows, and the separate CREATE TRIGGER rejection for OLD TABLE on INSERT (42P17).

The five gates use a private PostgreSQL 16.15 cluster and pinned SQL. They cover 96 native observations across both renderings and 400 guards or additional contracts, spanning 1,488 public-interface replies. These counts include repeated forms, data and error variants. They are separate from the nine source bodies and from the 88 Lean guards.
