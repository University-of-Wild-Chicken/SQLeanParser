# PL/pgSQL dynamic SQL

The typed parser supports EXECUTE, RETURN QUERY EXECUTE and FOR ... IN EXECUTE. For an EXECUTE statement, INTO [STRICT] may appear before or after USING. A literal command string uses PostgreSQL statement boundaries. Empty statements are discarded. Two or more supported commands produce a typed batch that retains the first, intermediate and final commands. The renderer quotes the complete SQL text. Other commands retain their PL expression until a first-use binding supplies the command value. [Parser](../SQLean/AdvancedParser.lean) · [Template validity](../SQLean/PLpgSQL/Spec.lean)

The checker analyzes every batch member with the same USING parameters. EXECUTE INTO takes the last result. RETURN QUERY EXECUTE checks every returned row descriptor. A cursor needs one plan, so dynamic FOR and OPEN reject multiple commands with `42P11` after command analysis. A preceding missing column can take priority. The grammar also distinguishes a quoted semicolon from a command boundary and treats `?` inside SQL text as PostgreSQL syntax. [Batch tests](../scripts/check_plpgsql_dynamic_cli.py) · [Lean checks](../Tests/PLDynamic.lean)

```sql
CREATE FUNCTION above(k integer) RETURNS SETOF integer LANGUAGE plpgsql AS $$
BEGIN
    RETURN QUERY EXECUTE 'SELECT id FROM samples WHERE id > $1 ORDER BY id' USING k;
END
$$;
```

USING expressions are checked in the PL caller's scope. Inside the template, each SQL parameter refers to the USING position with that number. Column references resolve against SQL relations. A PL local with the same name is invisible inside the command text. Additional unused USING expressions are allowed and checked. Each parameter carries its value's type OID, nullable flag, and the default collation for that type. A local variable's length modifier is lost at this boundary. For example, `SELECT $1` over a `varchar(3)` local produces a `varchar` descriptor. A cast inside the template can restore the required width. Untyped strings and NULL use text. Data-modifying templates check targets, assignments and RETURNING against the supplied catalog. [Child statement rules](../SQLean/WithContract/Spec.lean) · [Checker](../SQLean/PLpgSQL/Checker.lean)

A literal containing only whitespace, empty statements and complete comments is an empty command. Plain EXECUTE accepts it and still evaluates USING expressions. An empty command with INTO or RETURN QUERY raises `42601`. A dynamic FOR loop or OPEN needs a cursor and raises `42P11` in this case. A NULL command string raises `22004`. An unterminated comment or malformed SQL literal raises a syntax error when the command is prepared. [Empty command tests](../scripts/check_plpgsql_dynamic_cli.py)

A literal SQL `SELECT ... INTO table` would create a table. In the supported dynamic cases PostgreSQL rejects ordinary EXECUTE with `0A000`, a query cursor with `42P11` and RETURN QUERY with `42601`. An INTO written outside the SQL string assigns PL variables.

INTO and query loops use the SQL output descriptor to check writable scalar targets or establish the descriptor of a record. RETURN QUERY checks the descriptor against the declared SETOF element. A command with no RETURNING cannot populate a target list or a result set. FOR loops may receive zero rows, so an ordinary scalar function still needs a return path after such a loop. [Row assignment](plpgsql-records.md) · [Fallthrough rules](../SQLean/PLpgSQL/Flow.lean)

## Checking a body before a command is supplied

For supported frames, the implicit `--postgres-typed` report has a `bodyAssurance.staticContract` even when invocation is unresolved. The [instantiation theorem](../SQLean/PLpgSQL/DynamicObligation.lean) specifies what a new command must prove. The parser checks the enclosing program, including fixed continuations and handlers. Supplying an arbitrary string does not discharge the residual obligations.

The [collation inspection rule](../SQLean/PLpgSQL/CollationInspection.lean) uses `plpgsqlCommandText` for the query and `plpgsqlCommandSecondArgument` for the search path. Under the stated empty-session assumptions a successful `--assurance contract` request describes each output attribute and its collation, in view-column order. The rule checks the PREPARE and CREATE TEMP VIEW expansions and the cleanup sequence. It assumes the specified system catalog metadata and privileges.

The [handler checks](../scripts/check_collation_inspection_cli.py) distinguish a missing relation during preparation (`42P01`) from duplicate attribute names during temporary view creation (`42701`). In the latter case preparation succeeded and the handler deallocates the prepared statement. The rule requires the matching exception block and checks the phase at which the error arises. It does not classify arbitrary failures as handled.

## Binding the first command

Consider a function whose first instruction uses a text argument.

```sql
CREATE FUNCTION f(src text) RETURNS SETOF int LANGUAGE plpgsql AS $$
BEGIN
    RETURN QUERY EXECUTE src;
END
$$;
```

Save `{"tables":[],"plpgsqlCommandText":"SELECT 3 AS a"}` in `catalog.json` and pass the definition to `sqlean --assurance contract --schema catalog.json`. The result binds the argument to that text for one invocation. The result has `dynamicCommandBinding` set to `argument`. The positional spelling `EXECUTE $1` has the same meaning. A parameter inside the supplied SQL still needs its own USING position. In this example `SELECT $1` raises 42P02, a boolean output raises 42804, and an empty string raises 42601. Leaving out the argument value keeps the invocation unresolved.

A parameterless function may instead read a local text variable initialized with a string literal. This gives an `initializer` binding. No intervening statement can assign to it. The [binding rules](../SQLean/PLpgSQL/CommandBinding.lean) only specialize the initial EXECUTE, RETURN QUERY EXECUTE or FOR IN EXECUTE. The ordinary checker checks the substituted command, its destination, USING arguments and continuation. The supplied string is limited to 4,096 UTF-8 bytes. Two record loops also have a rule for accumulating query rows into JSONB.

Two further probes can use `{"tables":[],"plpgsqlCommandText":"SELECT 3 AS a","plpgsqlInitialCatalog":true}` for the example command. The flag assumes the stock catalog, including the absence of user event triggers and foreign tables. One handler catches 42704. The other projects a JSONB aggregate over correlated catalog queries. [Paired first-use checks](../scripts/check_plpgsql_command_binding_cli.py) compare nineteen standalone declarations and two declarations extracted from larger scripts in original and canonical form under rollback. The creation judgment remains separate.

## Session commands

The [session contract](../SQLean/PLpgSQL/SessionCommand.lean) checks ten PREPARE wrappers and five temporary view wrappers. The supplied command is a single query. The checker parses the completed command and requires its query to agree with the supplied one. For example, the following input selects the branch controlled by a Boolean second parameter.

```json
{"tables":[],"plpgsqlInitialCatalog":true,"plpgsqlCommandText":"SELECT 3 AS a","plpgsqlCommandSecondArgument":true}
```

Omit the last key for a one-argument wrapper. A text second argument can supply the declared PREPARE parameter list. A prepared statement must start from an empty registry, acquire a specific name and output, use the same name for any EXECUTE, and leave the registry empty on normal completion. The EXPLAIN wrappers also require a derivation for the underlying query. Temporary views use their projected column names after applying explicit aliases. Metadata queries and DROP must refer to that view. A scan ordered by `id` and aggregating `val` requires both fields in that order.

The [paired session tests](../scripts/check_plpgsql_session_commands_cli.py) check 18 argument environments and 21 changes to the inputs or program. Each native call uses a reviewed constant query under rollback. The contract assumes an empty temporary schema, default search path, stock resolution and permission to create temporary objects. A body judgment under these inputs leaves the separate creation judgment unchanged. Planner behavior and cleanup after an unexpected exception remain external.

## Execution conditions

Execution depends on the actual parameter values, data, permissions, constraints and exceptions. In particular, INTO STRICT raises P0002 for zero rows and P0003 for multiple rows. Ordinary EXECUTE leaves FOUND unchanged and records the processed row count for GET DIAGNOSTICS. The PostgreSQL 16 gate checks those outcomes on invocation, as well as discarded results, multirow DML RETURNING, table reads, scoped parameters and deferred errors. [Native comparisons](../scripts/check_plpgsql_dynamic_cli.py) · [Lean regressions](../Tests/PLDynamic.lean)

## Command values on first use

The [command checker](../SQLean/PLpgSQL/CommandArguments.lean) can bind a straight sequence of local literal assignments before the first EXECUTE, RETURN QUERY EXECUTE, FOR IN EXECUTE or OPEN FOR EXECUTE. The last assignment determines the string. The checker preserves the preceding assignments, USING list, destination, cursor options, loop body and continuation. A nonconstant assignment or an ambiguous reference leaves the command unresolved.

For example, supply `{"tables":[],"routineInvocationArguments":["SELECT $1 + $1",7]}` to check the following invocation.

```sql
CREATE FUNCTION f(src text, n int) RETURNS SETOF int LANGUAGE plpgsql AS $$
BEGIN
    RETURN QUERY EXECUTE src USING n;
END
$$;
```

The dynamic query uses the first USING value twice. The second routine argument supplies that value. Changing the query to `SELECT $2` leaves a missing parameter. A null command string raises `22004`. Concatenation propagates NULL. Stock `format` instead converts a null argument of `%s` to an empty string. The checker accepts text and int4 values for `%s`, `%I` and `%L`. A percent pair `%%` consumes no argument. A position such as `%2$s` consumes the second value and moves the next implicit position to three. Repeated references retain their original values. The completed SQL must fit 4,096 UTF-8 bytes.

The identifier conversion `%I` quotes reserved words, mixed case and embedded quotes. A null identifier raises `22004`. The literal conversion `%L` emits the SQL token `NULL` for a null argument and escapes quotes and backslashes in text. These rules assume the stock `format` function, `quote_all_identifiers` off and `standard_conforming_strings` on. At an unhandled first command the argument checker can report a conversion failure before parsing the command, including `22023` for a zero position, a missing value or an incomplete conversion. Unrepresented argument conversions leave the body conditional.

A fixed width such as `%8s` counts characters. A star consumes a width argument before the value. For example, `%2$*1$s` takes the width from argument one and the value from argument two. A negative width requests left alignment. The checker validates the int4 input for the width and checks the byte budget before allocating padding. A malformed integer can produce `22P02`, and a width outside the integer range can produce `22003`.

The checker reports `locals` or `invocation` for these bindings. Previously supported direct initializers and the named command field retain their tags. The session and collation helpers also accept a positional vector with the required `plpgsqlInitialCatalog` fact. An explicit command field or nullness flag that contradicts the vector cannot supply a successful binding. See the [invocation checks](../scripts/check_plpgsql_command_arguments_cli.py) and [first-use checks](../scripts/check_plpgsql_command_binding_cli.py).
