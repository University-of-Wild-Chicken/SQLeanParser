# SQL prepared statements in PostgreSQL 16

The `sqlean-pg16-prepared-v0.1` profile certifies named SELECT and data-modifying preparations, checks EXECUTE operands against their declared parameter types, and computes the session registry after PREPARE and DEALLOCATE. It supports an initially empty session or an explicit `--prepared-state` file. The following example passes the actual successor of one command to the next.

```sh
sqlean=.lake/build/bin/sqlean
"$sqlean" --assurance contract 'PREPARE plan(int) AS SELECT $1 AS n' > plan-report.json
jq '.outputPreparedState' plan-report.json > plan-state.json
"$sqlean" --assurance contract --prepared-state plan-state.json 'EXECUTE plan(40 + 2)'
"$sqlean" --assurance contract --prepared-state plan-state.json 'DEALLOCATE PREPARE plan'
```

Each registry entry contains its original PREPARE SQL, parameter signature, ordered result columns and collations. The CLI reparses the SQL against the current catalog and compares all descriptor fields when loading a registry. Duplicate names, stale descriptors, unknown names and EXECUTE arity errors produce diagnostics. PREPARE and DEALLOCATE return zero columns. EXECUTE returns the registered descriptor from the SELECT or RETURNING clause, including nullable positions, and preserves the registry.

The judgment assumes that the caller’s registry describes the current PostgreSQL session and that its search path and catalog dependencies have remained stable. It checks concrete parameter declarations and parameter-free queries and mutations. Both assurance tiers accept an explicit registry. A leading cast of the next undeclared parameter to `integer`, `bigint`, `boolean` or `text` can establish one additional input. For example, `PREPARE p(int) AS SELECT $2::int` stores two integer inputs. The [elaboration rule](../SQLean/PreparedContract/Report.lean) preserves the original body, and registry loading repeats inference from the saved SQL. A single cast of `$2` to integer without a declaration for `$1` fails with `42P18`. General unification and extended-protocol bindings remain outside these rules.

For a nonempty parameter signature, EXECUTE checks the number of arguments before analyzing them from left to right. PostgreSQL 16.15 skips argument transformation for a zero-parameter plan. The typed AST retains those expressions. The session tests include unused division by zero, subqueries and unresolved names. It checks closed scalar literals, casts and unary or binary operations. Raw strings use the target input function. Numeric narrowing and conversion to string targets use assignment coercion. For example, a raw string containing a non-integral decimal fails integer input with `22P02`, while a numeric operand permits assignment to an integer. A top-level subquery is prohibited even when its query contains another error. Executing the plan, including any value-dependent overflow of a narrowing conversion, is a separate stage.

[Declarative rules](../SQLean/PreparedContract/Spec.lean) · [Checker](../SQLean/PreparedContract/Checker.lean) · [PostgreSQL session tests](../scripts/check_prepared_cli.py)

## Data-modifying plans and SELECT INTO

INSERT, UPDATE, DELETE, MERGE and modifying WITH use the same typed mutation judgment as standalone commands. PREPARE captures the RETURNING descriptor and collations. MERGE in PostgreSQL 16 has no RETURNING clause. The checker resolves these plans against the supplied relation catalog. EXPLAIN can analyze a typed mutation and return its plan descriptor.

PREPARE also accepts SELECT INTO. Its public result descriptor is empty. PostgreSQL defers materializing the table until EXECUTE, where an existing destination raises `42P07`. The checker reports `prepared_select_into.execution` when EXECUTE needs this runtime transition. CREATE TABLE AS EXECUTE requires a SELECT plan with a row result and reports `42809` for these mutation or SELECT INTO plans. [Mutation and wrapper checks](../scripts/check_mutation_wrappers_cli.py)

## Creating a table from a prepared SELECT

`CREATE TABLE … AS EXECUTE` checks the prepared SELECT in the supplied materialization catalog and verifies its arguments before building the target row type. The destination can be permanent, unlogged or temporary. The result includes the new table, its row and array types, its rows, physical persistence, access method, tablespace OID, heap options and session-local ON COMMIT action. A guarded existing destination skips prepared lookup. Plain EXPLAIN plans the covered SELECT and leaves the relation inventory alone. EXPLAIN ANALYZE creates the relation, including an empty table for WITH NO DATA.

Supply `--schema` with `materializationState` and `executeIntoState`. For a CREATE TABLE AS EXECUTE destination, including EXPLAIN, include the prepared registry in the [`preparedState` schema field](destination-prerequisites.md) or use `--prepared-state` at either assurance tier. The registry contains the full typed prepared definitions, including any data-modifying plans. Supplying both sources fails registry validation. List names of other prepared commands in `executeIntoState.otherPrepared`. The physical context includes the database name and default tablespace OID, effective permanent and temporary tablespace OIDs, registered tablespace names and CREATE privileges, table access methods, and the current session's initialized temporary namespace.

The row evaluator covers VALUES and direct projections from zero or one registered source with exact typed constant arguments. The [integer evaluator](../SQLean/PreparedMaterialization/Spec.lean) first checks intermediate int4 or int8 arithmetic, then applies the parameter width. Division truncates toward zero. Division or remainder by zero fails with `22012` even under EXPLAIN or WITH NO DATA. An out-of-range intermediate result fails with `22003` even if the parameter is wider.

Direct table creation rejects a bound INSERT with `42809`. EXPLAIN plans the write. EXPLAIN ANALYZE may insert a row, and a RETURNING list can also create the destination. The [native gate](../scripts/check_prepared_materialization_cli.py) compares both stores, including WITH NO DATA. This rule requires the actual prepared SQL and an ordinary owner-accessible or superuser-accessible heap without additional constraints, triggers or write effects. The INSERT supplies one complete tuple in column order. RETURNING projects named columns. A name in `otherPrepared` alone leaves arity and effects unknown.

Source grants, active row security, triggers, concurrent changes and extension behavior must agree with the supplied session and row snapshot. The successor reflects the statement within its transaction. The native tests observe temporary DROP and DELETE ROWS behavior again after COMMIT.

The suite runs the four unmodified upstream CREATE TABLE AS EXECUTE strings against fixture prepared definitions, exercises all concrete and generated ExecuteStmt forms, and compares original and rendered statements with PostgreSQL 16. [Prepared table contract](../SQLean/PreparedMaterialization/Spec.lean) · [PostgreSQL comparisons](../scripts/check_prepared_materialization_cli.py)
