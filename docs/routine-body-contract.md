# Built-in SQL and PL/pgSQL routine definitions

Use `sqlean --assurance contract --schema catalog.json` with a single `CREATE FUNCTION`, `CREATE OR REPLACE FUNCTION`, or `CREATE PROCEDURE` statement. The report names the `sqlean-pg16-routine-body-v0.1` profile. PostgreSQL uses the same definition syntax for procedures with `OR REPLACE`.

```sql
CREATE FUNCTION next_age(x integer) RETURNS bigint
LANGUAGE sql BEGIN ATOMIC
  SELECT 0;
  RETURN x + 1;
END
```

`Advanced.Routine` contains the qualified name, input argument declarations, scalar, composite, SETOF or void result (or a procedure), replacement flag, and parsed body. The parser checks the outer PostgreSQL grammar. In a string- or dollar-quoted SQL definition it decodes the literal, checks the inner SQL grammar, and parses each SELECT, INSERT, UPDATE or DELETE into a typed body command. In a PL/pgSQL definition it parses the decoded body as a procedural block. Canonical rendering uses these structured bodies.

## What a certificate establishes

`RoutineContract.Certificate` includes the table and parameter environment judgments, signature restrictions, and `BodyValid` for the exact AST. Every command in an SQL function is checked, including commands before the final result. An SQL-standard `RETURN` carries expression and collation derivations in the routine argument scope. In a scalar function the final query must produce one column, or the final `RETURN` must produce a single value. The profile admits exact types and the implicit conversions of the SELECT profile. A numeric output of a `RETURNS TABLE` function can also use a numeric assignment conversion. Overflow can occur at invocation. PostgreSQL accepts additional assignment conversions. Those cases may report `unsupported`. Untyped projected literals and untyped `NULL` resolve to text before the function return coercion.

SQL forms include `RETURN expression`, `BEGIN ATOMIC ... END` with a sequence of SQL commands and an optional final `RETURN`, and `AS '...'` with a sequence of SQL commands. INSERT, UPDATE and DELETE check positional arguments and can use RETURNING to supply the final result. In a routine with named arguments, INSERT VALUES expressions see the arguments. Single-target UPDATE and DELETE expressions and RETURNING also see the target relation. A table column takes priority over a same-named argument. The function qualifier permits an explicit reference to the argument. Star items expand actual input relations, including when mixed with scalar expressions. Whole-row qualifier collisions and named-argument upserts need additional binding rules. The SQL-standard body can omit `LANGUAGE SQL`. Built-in typed arguments can be positional, named, or explicitly marked `IN`. Numbered references use the routine signature. Source-free target expressions and direct return expressions also see named arguments as `x` or `routine_name.x`. Plain table-backed SELECT and WHERE expressions also resolve named arguments after the input columns. An unmodeled free reference in a nested query requires broader routine scoping. PostgreSQL stores routine signatures without type modifiers. This profile excludes explicit modifiers, `CHAR` with its implicit width, and interval field restrictions. Input values are nullable. Routine calls may supply different input collations at execution.

For PL/pgSQL procedures, void functions and scalar functions, the certificate includes `PLpgSQL.ValidProgram` in a context derived from the signature. Local declarations can shadow named arguments, while the implicit function label keeps the outer argument available as `routine_name.x`. The automatic boolean `FOUND` shadows a same-named argument; the positional alias still denotes that argument. Positional argument references participate in PL/pgSQL lexical lookup, including shadowing by a quoted local named `"$1"`. Arguments can be assignment targets. This profile excludes formal names beginning with `$` to avoid collisions with positional aliases.

A scalar PL/pgSQL function must return an expression compatible with the declared result and must exclude normal fallthrough on every structural control-flow path. An explicit RAISE EXCEPTION ends that path with an exception. RAISE at a lower message level continues to the next statement. The checker counts format arguments, treats %% as a literal percent and checks the type of every argument. A potentially falling-through function reports `unsupported`. A void function or procedure accepts a bare `RETURN`. The procedural language includes `WHILE` and unconditional `LOOP`, `ELSIF`/`ELSEIF`, and conditional or unconditional `EXIT` and `CONTINUE`. A jump resolves to the innermost matching loop label. A loop may carry a matching closing label. Canonical rendering uses nested conditional statements for `ELSIF`. The finite control-path judgment `PLpgSQL.Reaches` models repeated iterations and the propagation of jumps across nested blocks and loops. An accepted scalar body has no derivation reaching normal completion. Termination and feasibility of individual conditions are outside the judgment. Each branch and each statement following an explicit return is still type-checked. PostgreSQL defers many PL/pgSQL expression checks until invocation, so the native gate records both creation and call outcomes when the two stages differ. The body can use the declarations, assignments, scalar expressions and control statements of the block checker. Later sections describe parameter defaults, routine attributes, selected polymorphic signatures and the catalog contract for external languages. General overloaded calls and additional body commands still require rules.

Integer `FOR i IN [REVERSE] lo..hi [BY step]` checks each bound in the enclosing scope and introduces a writable integer variable inside the loop. A matching label qualifies the iteration variable through nested scopes. The return-path check includes zero iterations. Bounds and steps can still raise errors at execution. Scalar PL expressions bind variables and positional aliases inside CASE arms, array constructors and subscripts, function calls and comparisons. [PostgreSQL integer loops](https://www.postgresql.org/docs/16/plpgsql-control-structures.html#PLPGSQL-INTEGER-FOR)

A source-free `SELECT ... INTO [STRICT] x, y [WHERE ...]` checks expressions against the variables visible before the assignment. Each destination must be declared and writable. PostgreSQL assigns NULL to surplus destination variables and evaluates surplus projection expressions without assigning them. A non-STRICT statement that receives zero rows assigns NULL to every destination. STRICT raises NO_DATA_FOUND in that case. Each destination that may receive NULL must accept it. With the compiled `strict_multi_assignment` error check enabled, unequal widths return `unsupported` because row assignment may raise SQLSTATE 42804. Supply the Boolean `plpgsqlStrictMultiAssignment` in the CLI catalog or `PLpgSQL.Caller.strictMultiAssignment` in Lean. The default is PostgreSQL’s disabled error setting. The warning setting permits the same assignments. The native regression checks both original upstream DO blocks under their respective warning/error settings and checks actual assigned values. [Native cases](../scripts/check_plpgsql_locals_cli.py)

A block can declare ordered exception handlers for named SQLSTATE conditions, classes and OTHERS. A handler binds SQLSTATE and SQLERRM. A bare RAISE rethrows the active exception. The control-flow proof includes handler completion and propagation, with conservative handling of failures in SQL expressions. [Exception matching and handler scope](plpgsql-exception-contract.md)

SETOF functions declare a scalar element type. SQL body queries return every row of their final command. A direct UNNEST target can expand an array parameter. In PL/pgSQL, RETURN NEXT appends one assignment-compatible value and continues, while RETURN QUERY SELECT appends all rows of a source-free or single-table projection. Its projected type must have the declared type identity. A bare RETURN or normal block completion finishes the set. Native checks read pg_proc.proretset and invoke each certified definition.

FOREACH assigns each array element to a writable variable. A positive SLICE assigns a subarray. The static rules check the assignment type and include the empty-array control path. The native gate exercises NULL arrays, NULL elements, empty arrays, slice bounds, labeled CONTINUE and FOUND. GET [CURRENT] DIAGNOSTICS and GET STACKED DIAGNOSTICS distinguish PostgreSQL's current and exception items, resolve each destination and check assignment compatibility. Stacked diagnostics use the enclosing exception handler.

Table-backed SELECT INTO, query FOR loops and RETURN QUERY derive the relation namespace, bind lexical PL variables and check query output types and NULL assignment against the destinations. [PL/pgSQL queries over tables](plpgsql-relational-queries.md)

Bound PL cursors capture a checked query descriptor. FETCH, MOVE and FOR use that descriptor and the portal's execution-time position. [PL/pgSQL cursors](plpgsql-cursors.md)

PL routines can return a concrete table row type or anonymous record, including SETOF and NULL. A caller-supplied descriptor for anonymous records must match the returned columns. [PL/pgSQL row variables and composite results](plpgsql-records.md)

## Catalog and execution conditions

The supplied schema describes base tables used by body queries. When supplied together, routineCreation and routineRegistry also derive the successor registry for CREATE and CREATE OR REPLACE. The rules check schema CREATE privileges, existing input signatures, the function or procedure kind, return type, set-returning flag and existing input parameter names. With a standalone body certificate, creation assumes an available schema, privileges, the installed built-in language, enabled `check_function_bodies`, and an available signature or a legal, compatible replacement. Routine registry mutation, dependency recording, search-path changes, concurrent DDL and invocation behavior are external. The CLI returns outputRoutineRegistry when the creation snapshot is supplied. A body-only certificate reports its external creation conditions. The executable and declarative assurance tiers have distinct feature coverage.

`Tests/RoutineContract.lean` checks direct constructions of the query and body rules, exact AST round trips, and rejection boundaries. `scripts/check_routine_cli.py` checks authored definitions and canonical renderings against PostgreSQL 16. For each certified case it inspects the installed `pg_proc` kind, input types, return type and language, then invokes the function or procedure. Each case runs in a rolled-back savepoint.

Literal PL dynamic SQL checks INSERT, UPDATE, DELETE or SELECT with positional USING bindings and typed result handling. [Dynamic command templates](plpgsql-dynamic-sql.md)

OUT and INOUT parameters and RETURNS TABLE define typed output variables and result descriptors. [Routine output declarations](routine-output-parameters.md)

MERGE and writable WITH participate in SQL-language command sequences. Unquoted SQL bodies reject utility commands, and quoted bodies can send checked NOTIFY payloads. [SQL routine commands](sql-routine-commands.md)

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

PostgreSQL checks read-only SPI restrictions when a STABLE or IMMUTABLE function executes. The contract has read-only rules for scalar expressions, plain table and function-source queries, local declarations, assignments, branches, ordinary loops and returns. Broader statement shapes, including writes, get `unsupported` under those declarations. PostgreSQL can accept such a definition and later raise 0A000 when executing a write or locking SELECT. The declared volatility promise, optimizer treatment, nested function side effects and snapshot contents remain external. The native gate reads `pg_proc.provolatile` and `proisstrict`, calls original and rendered functions, and exercises replacement of a strict immutable function with a default volatile non-strict one. [PostgreSQL 16 checks](../scripts/check_plpgsql_function_attributes_cli.py)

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

The profile covers concrete scalar, array and built-in range inputs in quoted SQL and PL/pgSQL routines. A polymorphic range result requires a range or multirange input from the same family. Invalid declarations and unquoted polymorphic SQL function bodies produce SQLSTATE `42P13`. User-defined range descriptors, enum and multirange invocation binding, unknown actual types, default expansion and polymorphic variadics require additional rules. [Specialization rules](../SQLean/RoutineContract/Polymorphic.lean) · [Upstream routines and native invocation tests](../scripts/check_polymorphic_routine_bodies_cli.py)


## Definition-time body checks

A PostgreSQL SQL function with a polymorphic input receives a raw syntax check at creation. PostgreSQL postpones relation lookup, expression analysis and final result checking until it has actual argument types. For a quoted body, `--postgres-typed` can report `definitionBody.stage = polymorphic-raw-body`. The witness links the declaration to its decoded AS literal, parses every top-level command and checks the modeled raw actions. An integer identity function, a missing relation and an incompatible result type exercise the difference between creation and invocation. [Lean witnesses](../SQLean/PostgresScript.lean) · [Native checks](../scripts/check_polymorphic_routine_bodies_cli.py) · [PostgreSQL 16 validator](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/catalog/pg_proc.c#L919-L970)

With `languageRoutineState.checkFunctionBodies` set to false, a quoted SQL or PL/pgSQL function can be created with a malformed body. The creation contract still checks the schema, privileges, declared types, language, attributes and available overloads. For PL/pgSQL the snapshot includes `plpgsqlValidator`, the OID of `pg_catalog.plpgsql_validator(oid)`. Native comparisons check the newly stored `pg_proc` row and the later invocation separately. [Language catalog contract](../SQLean/LanguageRoutineContract/Spec.lean) · [Definition and invocation checks](../scripts/check_language_routines_cli.py)
