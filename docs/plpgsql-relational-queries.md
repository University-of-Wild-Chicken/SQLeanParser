# PL/pgSQL queries over tables

A PL/pgSQL block in an anonymous DO, function or procedure can read a catalog table using PERFORM, RETURN QUERY, a query FOR loop, or SELECT INTO. Supply the table's columns, exact types, nullability and namespace visibility through the usual schema input. For example, this scalar function sums the non-null readings returned by the query.

```sql
CREATE FUNCTION tally(min_id integer) RETURNS integer LANGUAGE plpgsql AS $$
DECLARE
    value integer;
    total integer := 0;
BEGIN
    FOR value IN SELECT s.reading FROM samples AS s WHERE s.id >= tally.min_id LOOP
        IF value IS NOT NULL THEN total := total + value; END IF;
    END LOOP;
    RETURN total;
END
$$;
```

The typed AST keeps the query, destinations, loop labels and STRICT flag. The independent `RowsValid` judgment derives the SQL source namespace from the supplied catalog. It checks how each procedural reference maps to a typed bind parameter and requires a complete SELECT derivation with the resulting ordered output columns. Wildcards, explicit aliases, predicates, DISTINCT, ORDER BY, LIMIT and OFFSET use the SELECT profile rules. The embedded query can read an ordinary table with its relation and column aliases. Joins with ordinary relation operands can be checked when their ON predicates have no procedural bindings. Procedural captures in nested queries, locking and aggregate expressions outside the grouped query rules need further analysis. Simple source-free SELECT INTO and RETURN QUERY retain their existing expression judgments. [Syntax](../SQLean/AdvancedSyntax.lean) · [Typing rules](../SQLean/PLpgSQL/Spec.lean)

PL variables follow lexical scope. A named routine parameter is also visible through its function label, and the numbered alias may itself be shadowed by a local named `"$1"`. Query expressions distinguish the SQL input name from the nearest visible PL variable. Under PostgreSQL's default `plpgsql.variable_conflict = error`, a reference with both interpretations raises 42702. SQL output aliases have precedence in a bare ORDER BY item. The profile assumes the default collation for collatable PL variables and actual routine arguments. The separately declared collation of a table column is carried through the SQL derivation. [Resolver and parameter mapping](../SQLean/PLpgSQL/Spec.lean)

RETURN QUERY appends all produced rows and continues executing. For a scalar SETOF function the projection must have one column whose underlying type matches the declared element type. A FOR loop or SELECT INTO assigns each column to the corresponding declared, writable scalar destination. The contract checks compatible types and nullability for equal-width assignments. PostgreSQL can permit different widths and additional runtime assignment conversions. Those cases receive `unsupported`.

A non-STRICT SELECT INTO with an empty result assigns NULL, and one with several rows takes the first row. STRICT requires exactly one row on completion and raises P0002 or P0003 otherwise. A query FOR loop with no rows can set its targets to NULL even though its body never runs. Its control-flow proof admits zero iterations and propagates labeled EXIT and CONTINUE through surrounding loops. A scalar function whose only RETURN occurs inside the query loop can still reach the end. Table contents, permissions, cardinality, runtime expression errors and transaction outcome remain execution conditions. [Checker](../SQLean/PLpgSQL/Checker.lean) · [Control flow](../SQLean/PLpgSQL/Flow.lean)

The PostgreSQL 16 gate invokes the functions on an ordinary table containing three rows, including a NULL reading. It compares original and canonical definitions, returned rows, assignment effects, FOUND and SQLSTATEs. Lean regressions exercise the typed parser, independent certificate, nullable writes and fallthrough of an empty loop. [Native gate](../scripts/check_plpgsql_query_cli.py) · [Lean regressions](../Tests/PLQuery.lean)

## Table functions

PostgreSQL table-function syntax retains the call expression, LATERAL, WITH ORDINALITY, the relation alias and the ordered list of column aliases. The SELECT contract checks the two- and three-argument integer and bigint overloads of `pg_catalog.generate_series`. An unqualified call assumes these stock signatures resolve under the current search path. Mixed integer and bigint inputs select the bigint result. A returned value is non-null and has no collation. NULL input yields no rows, a zero step raises SQLSTATE 22023 during execution, and WITH ORDINALITY adds a non-null bigint. A scalar function source takes its default column name from its alias, or the function name if unaliased. Explicit column aliases rename its descriptor in order. [SELECT source contract](../SQLean/SelectContract/Spec.lean)

PL/pgSQL binds names in the function's arguments before making its result columns visible. Cursor formals and numbered routine arguments can supply the bounds. Once the source is bound, the projection and predicate use the usual relation-versus-variable ambiguity rules. FETCH and RETURN QUERY consume the same checked descriptor. The scalar profile also covers numeric and typed timestamp series with an interval step. [Native row and descriptor comparisons](../scripts/check_generate_series_cli.py)

## Embedded mutations

PL/pgSQL checks ordinary INSERT, UPDATE and DELETE using the catalog supplied with the function, procedure or DO block. It binds local variables, positional parameters, record fields and qualified arguments before checking SQL target columns, assignments, predicates and the RETURNING descriptor. INSERT VALUES has no target-row namespace. For UPDATE, DELETE and RETURNING, a name that can denote both a PL slot and a SQL column yields the ambiguity error `42702` under the default PostgreSQL variable-conflict setting. DEFAULT and multi-row VALUES preserve their SQL semantics. This profile covers ordinary target relations, simple scalar operands and INSERT values. INSERT SELECT, ON CONFLICT, joined mutations, nested SQL scopes and trigger-specific bindings need further rules.

A command with RETURNING must supply a writable INTO destination. Its output fields bind to the scalar list or record descriptor in order. A non-STRICT empty result writes NULL. A STRICT empty result raises `P0002`. Both forms raise `P0003` for multiple returned rows. These cardinalities, FOUND, row counts, the effects of constraints on stored data and runtime values depend on execution. [Specification](../SQLean/PLpgSQL/Spec.lean) · [Original/canonical PostgreSQL comparisons](../scripts/check_plpgsql_mutations_cli.py)

The pinned PL/pgSQL corpus gains 21 syntax matches for embedded mutations. The native suite exercises four exact upstream definitions with their tables, including `test_found`, `perform_simple_func` and the one-row and two-row `stricttest` cases. [Corpus replay](../scripts/check_plpgsql_body_corpus.py)

A leading `#variable_conflict use_variable` or `use_column` selects lexical variables or SQL columns at an ambiguous reference. Repeated compiler options apply in source order. Each nested DO compiles under its own options. PRINT_STRICT_PARAMS controls the DETAIL attached to failed strict queries. Scalar aliases and aliases of fixed row/trigger variables retain their declared type and write permissions. Aliases of mutable RECORD descriptors require shared descriptor tracking. [Native compiler and alias comparisons](../scripts/check_plpgsql_directives_cli.py)

PERFORM carries the complete SELECT when its target list, predicate or source requires a query. PostgreSQL discards the result columns and sets FOUND according to whether the query produced a row. A zero-column PERFORM FROM still tests row existence. The query rule admits joins of ordinary tables and trigger transition relations when each ON condition is independent of the procedural variables. The SQL source certificate checks visibility and column types at each join. Projection and WHERE clauses use the complete source scope and can also bind PL/pgSQL variables. References in join predicates that could bind procedural names require another disambiguation rule. The stock PostgreSQL gate exercises true and false FOUND, a column/variable collision, and both original foreign-key-style transition-table triggers from the regression source. [Native PERFORM and transition-table tests](../scripts/check_plpgsql_perform_rows_cli.py)

PL/pgSQL also accepts a bare SQL query tail in an assignment or IF condition, such as `value := reading FROM samples WHERE id = n;`. A single output column supplies the value. An empty result supplies NULL, and multiple rows raise SQLSTATE `21000` at execution. The checker resolves column and variable names, checks the destination's assignment cast and requires a Boolean result in IF and ELSIF. It also derives comparisons of ordinary `count(*)` with a nonnegative integer literal over an eligible source and predicate. The native gate covers the upstream room-validation trigger and the slot-link description function. [PostgreSQL query-value checks](../scripts/check_plpgsql_query_value_cli.py)


A nonrecursive WITH can bind several SELECTs in source order before SELECT INTO or RETURN QUERY. The first binding can group rows and use HAVING over a derived UNION ALL, and its typed output is visible under the CTE name and column aliases. For these nested scopes the checker requires that every referenced SQL name be independent of visible procedural variables. The original PostgreSQL after-update constraint trigger compares its old and new transition tables using this rule. A key-preserving swap succeeds and removing a referenced key raises its user exception. [Native CTE, ambiguity and transition-table checks](../scripts/check_plpgsql_cte_cli.py)

A procedural SELECT INTO assigns local variables. Inside RETURN QUERY, SELECT INTO instead designates a new relation. PostgreSQL accepts the definition and raises 42601 when that query executes because it produces no tuple stream. SQLean preserves the relation name and persistence in the typed tree, checks the source query, and rules out a set-returning derivation for this form. The native check `scripts/check_plpgsql_return_into_cli.py` exercises an unresolved source column, procedural assignment, and persistent and temporary targets.

Embedded COMMENT ON FUNCTION, PROCEDURE, ROUTINE and AGGREGATE statements retain the catalog reference, optional signature and text. Supply the same `catalogObjects` snapshot as a standalone COMMENT, with the effective execution role at this site. The site certificate resolves the OID, checks ownership and derives the description row after the command. Consecutive commands see the preceding description change. A whole function certificate checks the body under its supplied catalog assumptions. Branch conditions, execution and transaction commit determine the installed effect. The source replay in `scripts/check_plpgsql_routine_comment_cli.py` uses the upstream variable named `comment`, inspects pg_description, and checks ownership and missing-object errors.

A multi-variable FOREACH target can unpack the fields of a composite array element in physical attribute order. The checked invocation takes one unnamed `anyarray` argument, referenced as `$1`, and returns void. Supply `plpgsqlArrayInvocation` in the schema JSON with the reciprocal array and element OIDs, the composite's schema, name and relation OID, and its visible pg_attribute rows. The native gate `scripts/check_plpgsql_foreach_rows_cli.py` extracts this object directly from PostgreSQL. The independent checker validates identity links and ordinal order, then checks writable targets, assignment conversions and nullable fields. It handles bool, integer, floating, date and UUID fields with their built-in OIDs and no typmods. A quoted local shadowing `$1`, nonzero slices, unrepresented types and unequal widths require additional binding or conversion rules. PL argument checks apply to the supplied invocation. A null array raises 22004, an empty array performs no iterations, and a null composite element assigns null to every target. Stock PostgreSQL raises 42804 for a non-composite element when it reaches the assignment.

For embedded MERGE, the PostgreSQL 16 mutation derivation checks the target and source namespaces, join condition, clause ordering and each action. The PL proof also checks the source and every referenced expression for possible capture by procedural variables. Relation privileges and data-dependent errors such as multiple matches remain invocation conditions.

An isolated ALTER TABLE block carries the DDL contract's actual successor catalog. It requires a closed snapshot of ordinary tables and the DDL contract's namespace, ownership and dependency assumptions. Embedded SET effective_io_concurrency uses the session settings contract, including role permissions, transaction phase and the current, commit and rollback images. A positive current or reset value witnesses prefetch support for a nonzero assignment. Supply `sessionSettings` as for the standalone SET operation. [PostgreSQL setting check](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/commands/variable.c)

INSERT RETURNING ctid uses a separate `plpgsqlHeaps` inventory of named, OID-identified ordinary heap relations, plus the ordinary user-column catalog. After resolving the target, the contract checks the write and derives the physical system column's type, PostgreSQL `tid` (OID 27). A TID literal can compare a block and offset to a stored tuple identifier. The admitted literals use unsigned decimal block and offset components within the 32-bit and 16-bit storage widths. The profile resolves the unqualified type name to pg_catalog.tid. Tuple placement, the number of INSERT iterations and the lifetime of a TID are execution properties.

The 50-source differential check in `scripts/check_plpgsql_do_corpus_cli.py` verifies each original source slice and digest, then compares its stock PostgreSQL outcome to canonical output on a disposable database. It separately prepares the tables and session inputs for the embedded ALTER TABLE, SET, MERGE and three BRIN cases, checking physical database effects for each spelling.


### Record-returning FROM functions

The PostgreSQL parser retains each `ROWS FROM` member, its optional column definitions, outer column definitions, relation and column aliases, `LATERAL`, and `WITH ORDINALITY`. The SELECT contract binds each positional argument before constructing the result namespace. A right-hand function in a cross join may refer to its left input. Multi-function output retains member order and permits NULL padding to the longest member. Ordinality appends a non-null `bigint`. [Typed scope and descriptor rules](../SQLean/SelectContract/Spec.lean)

Builtin `json_to_record`, `jsonb_to_record` and their `recordset` variants use caller-supplied field declarations. A schema JSON document can supply additional effective exact positional signatures through `tableFunctions`. Each entry includes `schema`, `name`, `exposeUnqualified`, `inputs`, and a `result` object. Results can be `{"kind":"record"}`, `{"kind":"scalar","type":"integer","outName":"answer"}`, or `{"kind":"composite","columns":[{"name":"id","type":"integer"}]}`. The snapshot represents live functions visible and callable by this session. Argument evaluation, function body execution and row values remain runtime concerns. Without a completeness assertion, a missing overload remains unresolved. [Native SQLSTATE, descriptor and result checks](../scripts/check_table_functions_cli.py)


### Complete positional function lists

Use `"closedTableFunctions":[["rf_pick"],["public","rf_pick"]]` alongside `tableFunctions` only when each listed spelling has a complete set of effective candidates. Unqualified calls use the `exposeUnqualified` flags. Qualified calls match the two name components. This contract assumes ordinary fixed positional signatures with no competing type-name casts, custom implicit casts, variadics, defaults or polymorphic candidates. It covers Boolean, numeric and common character inputs. A name with no candidates can be rejected with `42883` only in a complete search.

The [FROM rules](../SQLean/SelectContract/Spec.lean) first filter by arity and implicit casts. They use the exact and preferred type scores before converting unknown literals. Thus `rf_pick('1')` can select a text overload while `rf_pick(1)` selects an integer overload. If only integer and bigint are available, `rf_pick(NULL)` is ambiguous. Duplicate visible signatures or several unknown inputs competing across multiple overloads leave this rule unresolved. The [SQL routine gate](../scripts/check_sql_from_arguments_cli.py) checks the same lookup in bodies with named input parameters and caller-provided record fields.

### PostgreSQL operator names and ordering

A general prefix or infix operator retains its maximal token, its qualifications and the written `OPERATOR(...)` decoration. PostgreSQL gives a decorated infix operator the general operator precedence, even when its name is `+`, `*`, or a comparison. An explicit ordering operator in a query or window remains part of its typed sort key. Ascending and descending stock B-tree members use the scalar sort contract. Further ordering operators need their catalog family membership. Existing anonymous templates such as `SELECT id+? n` keep their binding positions. Use `OPERATOR(+?)` for the native operator in that ambiguous spelling. [Typed operator and ordering definitions](../SQLean/AdvancedSyntax.lean)

The built-in expression inventory checks concrete PostgreSQL 16.15 input and return identities. The contract can resolve exact known arguments and the native same-type assumption for a single unknown operand. Concrete types include geometric types, and integer coordinate pairs have an input rule for point literals. The native gate compares the representable signature inventory with `pg_catalog.pg_operator` and checks original and canonical values, output types and analysis failures. Application-defined operator implementations and additional overload coercions need further evidence. [Native checks](../scripts/check_operator_expressions_cli.py)


### Embedded queries and schema commands

A declaration default, assignment, branch guard or scalar return can contain a SQL query expression. Its proof binds procedural references, checks the query output and checks assignment to the destination. A local type declaration retains type modifiers, array extents and an explicit collation. Local `%TYPE` declarations can inherit the referenced variable's collation. Returning multiple rows from a scalar query is a runtime error. [PL/pgSQL rules](../SQLean/PLpgSQL/Spec.lean) · [Native controls](../scripts/check_plpgsql_source_queries_cli.py)

A block can run table and view definitions, create a materialized view or an index, add a primary or unique key, or install a nested PL/pgSQL routine. The static rules use the corresponding command contracts, including the materialization placement, caller access and existing relation inventory. A trigger that tries to add a primary key or create an index on the table currently being modified raises `55006`. The native gate checks both statements and compares the catalog effects of successful DDL. A nested routine receives its own declaration scope, parameter and result types, and creation context. Effects of arbitrary extension installation scripts require a separate catalog model. [Native schema and trigger controls](../scripts/check_plpgsql_relation_statements_cli.py)

The pinned source sweep covers 585 direct PL/pgSQL routine definitions and DO blocks across 97 of the 286 vendored SQL files. Two more DO blocks are sent through the pinned psql client, using the original variable and connection directives. The source survey records exact expanded SQL and separately verifies execution of both canonical blocks. Every direct definition yields a typed body, including two that retain a grammar-certified embedded SQL rejection. The report separates body checks against an empty application catalog from registration checks against the native backend's language, signature and namespace snapshot. For each of the 505 named routine declarations, the checker compares any certified registration with the stored `pg_proc` fields and each refusal with the server's creation SQLSTATE. Both spellings yielded 437 matching registrations and 68 matching SQLSTATEs, preserving all 211 previous decisions. The inline compilation check matched 74 compiled blocks and eight SQLSTATEs on each spelling. An absent relation or caller-specific trigger descriptor can change the invocation result even when PostgreSQL accepts the declaration. [Source classification and static inputs](../scripts/check_plpgsql_source_bodies.py) · [Procedural grammar inventory](../fixtures/plpgsql_grammar/README.md)


### Cursor sources and assignment to record fields

A bound or unbound PL/pgSQL cursor can read rows produced by INSERT, UPDATE or DELETE with RETURNING. The bound declaration retains its formal parameters, its SQL command and its scroll option. A mutation without RETURNING is a legal unused declaration. OPEN, or an implicit open in a cursor FOR loop, checks whether its command returns rows and reports `42P11` otherwise. An unbound cursor can use a constant dynamic command with typed USING parameters. SHOW uses the supplied session settings and role snapshot to produce its output descriptor.

GET DIAGNOSTICS, FETCH, query and array loops, and EXECUTE INTO can write qualified record fields alongside scalar variables. The checker uses the established record descriptor, assignment conversion and nullability of each destination. An absent field gives `42703`. A local constant RECORD can be declared and aliased. Writing one of its fields gives `22005`. [Native cursor, field and diagnostic checks](../scripts/check_plpgsql_grammar_actions_cli.py)


## Supplied series overloads

In an explicit schema, a table list alone leaves user-defined overloads open.
For a query with a single FROM call to generate_series, the following schema
asserts that the stock pg_catalog precedes public and public has no routines.

```json
{"tables": [], "routineRegistry": {"searchPath": ["public"], "definitions": []}}
```

Under this complete inventory, two or three explicitly smallint literal
arguments tie across the integer, bigint and numeric candidates. The checker
returns SQLSTATE 42725 and records the inventory assumption. An unqualified
call with a competing public routine, an incomplete inventory or a different
search path needs additional lookup evidence. Both source and canonical
spellings are tested against the catalog signatures and implicit casts.

[Supplied overload rule](../SQLean/SuppliedSeries.lean) · [PostgreSQL comparisons](../scripts/check_generate_series_cli.py)
