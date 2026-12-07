# PostgreSQL 16 typed coverage

SQLean targets PostgreSQL 16.15 at commit `f0595c3d839debdb140903621c1b44a4f4d86256`.
The raw grammar has 125 outer statement families. The family gate checks
each registered example twice. The raw parser must reduce its expected family,
and the public typed parser must construct an independent certificate under the
expected statement-specific profile. The report lists all remaining families
without a registered derivation. The current checkpoint has 124 positive families and the unconditional CREATE ASSERTION rejection. A family with a witness can still have many
uncovered alternatives. [Family gate](../scripts/check_postgresql_typed_families.py)

For Lean callers, `SQLean.StatementContract.parsePostgreSQL ctx sql` returns
the pinned grammar derivation, a proof that the registered raw actions accepted it,
the typed parser result on the same source string, and the statement-specific certificate. Its result type retains
the exact input context, including the supplied table and session state.
`StatementContract.parse` also supports the SQL template parameter notation.
[Public API](../SQLean/StatementContract.lean)

## December 7 checkpoint

PostgreSQL 16.15 accepted typed witnesses for 3,273 of its 3,284 grammar productions. Ten productions lead to native parser errors and one requires a lookahead token the lexer cannot supply in that position. These counts measure individual productions. Combinations can still fail in the typed parser, including expression type modifiers in `TREAT`. [Per-production evidence](corpus/typed-coverage-v0.37/typed-production-incidence.json)

The stock SQL validator reproduced the original definition-time SQLSTATE on all 434 canonical SQL declarations. For PL/pgSQL, PostgreSQL accepted 437 of 505 routine declarations at creation and compiled 74 of 82 anonymous blocks. Each canonical form reproduced its source outcome. The independent compiler probes reached all 250 PL/pgSQL grammar alternatives. [SQL declarations](corpus/typed-coverage-v0.37/sql-source-bodies.json) · [PL/pgSQL definitions and anonymous blocks](corpus/typed-coverage-v0.37/plpgsql-source-bodies.json) · [PL/pgSQL reductions](corpus/typed-coverage-v0.37/plpgsql-reductions.json)

With a fresh schema, SQLean certified 840 successful table creations and reproduced 1,509 native errors across 2,638 upstream statements. The other 289 reached an unsupported rule. All 2,294 previously decided inputs kept their outcomes. The new comparisons include the expression trees PostgreSQL stores for integer generated columns. [Table creation results](corpus/typed-coverage-v0.37/create-table-vendored-contracts.json)

Static validity remains partial. For example, the expression contract can certify `SELECT 'x'::integer`, which PostgreSQL rejects during analysis. With no language catalog, a PL/pgSQL body diagnostic can also be reported for a declaration PostgreSQL accepts at creation. Each report above identifies the executable used for its run. The full integration replay was interrupted when work paused. The earlier whole-source and combined results below retain their own executable identities.

## Typed scripts and fragments

`SQLean.PostgresScript.parse` obtains the top-level statements from the PostgreSQL grammar's statement-list derivation. Each item carries its byte span, the extracted UTF-8 source, the typed `Advanced.Statement` and the equation linking that AST to its source. Comments, quoted body strings and the semicolons inside `BEGIN ATOMIC` bodies stay inside their grammar nodes. Empty statements produce no AST. `Parsed.check` takes one entry context for each statement and returns a derivation indexed by those ASTs and contexts. [Lean script API](../SQLean/PostgresScript.lean)

```sh
sqlean --postgres-typed 'SELECT 1; SELECT 2'
sqlean --postgres-typed --mode type-name 'numeric(12,2)[]'
sqlean --postgres-typed --mode plpgsql-expr 'a + 2'
sqlean --postgres-typed --mode plpgsql-assign1 'a := a + 2'
```

A default-mode report has a structured `ast` and a `static` result for each statement. `contextMode` records how the CLI obtained the catalog. A single `--schema` applies independently to every statement. A schema file containing `{"statementContexts":[{"tables":[]},{"tables":[]}]}` provides a separate entry snapshot for each of two statements. A typed script can contain a statement with a static diagnostic. The fragment modes check type names, expressions and assignment targets using supplied table, parameter and variable declarations. [Default-mode checks](../scripts/check_postgresql_typed_script_cli.py) · [Fragment checks](../scripts/check_typed_raw_modes_cli.py)


## Native parser actions

PostgreSQL 16.15's `raw_parser` accepted 12,547 of the 12,978 pinned inputs. SQLean built a typed AST for 12,404 of those inputs in the recorded run. The 143 remaining inputs are identified individually in the report. PostgreSQL rejected the other 431 inputs during raw parsing. Of those, 185 had typed representations, and none received a positive static certificate in the default context. The original and canonical SQL had identical native SQLSTATEs for every typed input. The native check passes fixture text to the parser as data and checks routine bodies separately through the language-specific gates. [Source-by-source report](corpus/typed-coverage-v0.37/native-raw-actions.json) · [Native checker](../scripts/check_postgresql_raw_actions_cli.py)

## Whole-source replay

Across 286 PostgreSQL 16.15 regression, module and contrib SQL files, the native raw parser accepted 37,385 of 37,807 distinct SQL slices. Every accepted slice produced a structured AST. PostgreSQL assigned every canonical form the same root statement kind and SQLSTATE as its source. 32,870 pairs had identical native raw trees. The report identifies the changed fields for the other 4,515, including routine source strings, sort directions and join structure. The driver records psql commands, interpolated statements and COPY data separately. [File hashes and outcomes](corpus/typed-coverage-v0.37/vendored-source-summary.json) · [Replay driver](../scripts/check_vendored_postgresql_cli.py)

With an empty table catalog, 3,610 native-accepted slices received a positive static certificate, 12,836 were classified invalid and 20,939 reached an unsupported rule or needed catalog evidence. These counts describe the supplied snapshot. The PostgreSQL regression drivers create relations, functions and extensions during execution. The report includes an upstream source location for each unsupported diagnostic. [Static outcomes and source examples](corpus/typed-coverage-v0.37/vendored-source-summary.json)

All 1,252 native-accepted default-mode production witnesses produced typed statements. Of 53 native rejections, 38 retained a typed AST and reproduced the native SQLSTATE in both assurance tiers on source and canonical SQL. The other 15 had raw grammar-action diagnostics. The other five parser modes cover 1,276 production witnesses and 23 adjacent controls. [Default-mode evidence](corpus/typed-coverage-v0.37/typed-script.json) · [Fragment evidence](corpus/typed-coverage-v0.37/typed-fragments.json)

The same 286 files contain 434 SQL-language function and procedure declarations after psql expansion. 431 contain typed bodies. PostgreSQL rejects the other three declarations with SQLSTATE `42601` or `42P13`. The parser records the definition-time raw-body check for 106 declarations with polymorphic inputs. There are 585 direct PL/pgSQL declarations or DO blocks and 2 additional psql expansions. 585 have ordinary typed programs and two carry typed refutations of invalid embedded SQL. The source reports give the static outcome for each declaration and preserve the exact inputs used for expansion. [SQL body results](corpus/typed-coverage-v0.37/sql-source-bodies.json) · [PL/pgSQL body results](corpus/typed-coverage-v0.37/plpgsql-source-bodies.json)

## Query and mutation rules

- The SELECT profile `sqlean-basic-select-v0.37` types PostgreSQL `TABLE relation`
  through its wildcard projection. Empty SELECT targets, zero-column relations, star expansion and zero-arity set operations preserve the distinction between field count and row count. `LIMIT ALL` lowers to an unbounded NULL
  limit. `DISTINCT ON` resolves ordinals and unambiguous projected names,
  checks grouping equality, and enforces the required leading `ORDER BY`
  keys. The native gate compares original and canonical SQL on 16 cases.
  [SELECT rules](../SQLean/SelectContract/Spec.lean) · [DISTINCT ON native checks](../scripts/check_distinct_on_cli.py)
- `INSERT`, `UPDATE` and `DELETE` derive the resolved target, assignment
  types, predicate, lexical parameter uses and ordered `RETURNING` descriptor.
  `UPDATE FROM` and `DELETE USING` include source columns in the expression
  namespace. Target and source columns appear in that order in an unqualified
  `RETURNING *`. An INSERT with omitted column names may write the first
  columns and default the remainder. Per-value DEFAULT targets its column and consumes no parameter slot. Conflict targets can name a declared constraint or infer a matching unconditional unique key. DO UPDATE resolves the target and EXCLUDED independently, including its WHERE expression. The optional index inference predicate has its own expression rules. Partial-index implication and additional assignment casts remain open. [Mutation specification](../SQLean/MutationContract/Spec.lean)
- PostgreSQL 16 `MERGE` has a typed target, source, join condition and ordered
  actions. MATCHED branches can use both relations. NOT MATCHED branches see
  the source. An unconditional branch prevents a later branch of the same
  category. Every branch contributes its own parameter occurrences. The
  contract accepts a base table or a named, non-LATERAL derived source. It
  assumes writable base targets without rewrite rules, identity or generated
  columns. Native execution independently checks cases where row constraints
  and duplicate source matches fail after successful analysis.
  [Proof-producing checker](../SQLean/MutationContract/Checker.lean) · [Native gate](../scripts/check_mutation_contract_cli.py)

## Catalog and session statements

Temporary sequence creation uses the backend's physical temporary namespace and
its effective database TEMP privilege. Unlogged sequences retain their
persistence in the successor snapshot. The sequence gate compares the namespace,
persistence, start, increment and cache to PostgreSQL, including conditional
creation and explicit option errors. It checks all 50 original CREATE SEQUENCE
fixtures and 50 generated cases, including PostgreSQL grammar-action rejections.
[Sequence persistence and options](../scripts/check_sequence_persistence_cli.py)

COPY derives its ordered columns, transfer options, query result or destination, and required privileges. Native comparisons cover text, CSV and binary transfers, including column grants and rejected options. ALTER TEXT SEARCH DICTIONARY and CONFIGURATION derive the registered dictionary options and token mappings. CREATE LANGUAGE, ACCESS METHOD and CONVERSION resolve their handler signatures and derive catalog entries. The native gates check privileges, dependencies, and invocation of a newly installed language and table access method. [COPY](../scripts/check_copy_cli.py) · [Text search](../scripts/check_text_search_cli.py) · [Handlers](../scripts/check_handler_cli.py)

CREATE TRIGGER checks relation and function privileges, event and timing restrictions, column ordinals, OLD and NEW visibility, transition tables, and constraint deferral. The firing-site checker binds a registered PL/pgSQL handler to its resolved OID and checks the body for each declared event. The SECURITY LABEL contract resolves catalog addresses and uses the pinned PostgreSQL regression provider for positive label changes. Its native gate checks both shared and database-local label rows. [Trigger rules](../SQLean/TriggerContract/Spec.lean) · [Trigger function binding](../SQLean/TriggerContract/Body.lean) · [Security labels](../SQLean/SecurityLabelContract/Spec.lean)

ALTER OWNER checks the target catalog object, effective role membership, schema privileges and the ownership transition, including dependent array types. ALTER TABLE storage and trigger settings track relation, column, trigger and rule metadata. CREATE RULE checks the event relation, transition names, predicates and covered actions. [Ownership transitions](../SQLean/ObjectOwnerContract/Spec.lean) · [Relation settings](../scripts/check_relation_settings_cli.py) · [Rules](../scripts/check_rule_cli.py)

LOCK TABLE and SET CONSTRAINTS derive table grants and constraint timing transitions against explicit transaction metadata. [Transaction controls](transaction-control-contract.md)

SQL cursor declarations, FETCH/MOVE and CLOSE check a session portal registry and preserve the declared result descriptor. [Cursor contract](cursor-contract.md)

VACUUM, ANALYZE, CLUSTER and REINDEX have option and transaction contracts. Foreign-data wrappers, servers and user mappings have checked catalog transitions. [Maintenance](maintenance-contract.md) · [Foreign catalog](foreign-catalog-contract.md)

Role membership GRANT and REVOKE accept ordered lists of target roles and recipients. The checker fixes a grantor per target, derives each graph update, and reports a successor after every edit succeeds. The native gate compares the resulting membership edges, inherited privileges and SET options. [Membership checks](../scripts/check_membership_cli.py)

Owner-issued GRANT and REVOKE cover expanded object and column ACLs. ALTER DEFAULT PRIVILEGES tracks global and per-schema templates. [Object privileges](object-privileges.md) · [Default privilege rules](../SQLean/DefaultPrivilegeContract/Spec.lean)

Table DDL derives columns, keys, inherited attributes, partition bounds, generated and identity attributes, and storage settings for the registered table profiles. EXPLAIN checks options and each of PostgreSQL 16’s ten explainable grammar alternatives. The checker derives the native `QUERY PLAN` descriptor. For creation commands, `ANALYZE` determines whether the command changes the catalog. [Table DDL](table-ddl-contract.md) · [Table population checks](../scripts/check_create_population_cli.py) · [EXPLAIN children](../scripts/check_explain_children_cli.py)

LISTEN, NOTIFY, UNLISTEN, CHECKPOINT and DISCARD have typed operands, separate
static and rendering derivations, and explicit session preconditions. One-phase
transaction control covers transaction modes, chains and savepoints. The
transaction certificate derives a successor state and command tag from the
supplied effective session state. [Utility contract](utility-contract.md) ·
[Transaction contract](transaction-contract.md)

View definitions derive the relation identity, output descriptor and storage options. The replacement rule checks the existing column prefix, and recursive views use PostgreSQL’s equivalent CTE. Temporary views and automatically updatable check-option views have native catalog and write checks. SQL PREPARE, EXECUTE and DEALLOCATE track the prepared registry. TRUNCATE derives the covered physical target set. Writable WITH derives each binding in order and makes a mutation’s RETURNING descriptor visible to later bindings. [Views](view-contract.md) · [Prepared statements](prepared-statement-contract.md) · [TRUNCATE](truncate-contract.md) · [Writable WITH](writable-with-contract.md)

ARRAY(SELECT ...) derives its array element type, typmod, collation, non-null result and lexical parameters from a single child output column. ROW_NUMBER window projections check input key bindings and comparison support. The nominal cast checker resolves registered enum and regclass identities. BIT and VARBIT retain their widths. [Array subqueries](array-subquery-contract.md) · [Window rules](../SQLean/WindowContract/Spec.lean) · [Catalog types](catalog-casts.md)

Ordinary CREATE SCHEMA derives the namespace owner and creation privilege. Role creation, attribute changes, renames and removal track role state and schema ownership. GRANT and REVOKE track membership, grantors, ADMIN, INHERIT and SET options, and dependent grants. The enum checker tracks type and array names and ordered labels. Column B-tree indexes derive key operator classes, collations, INCLUDE attributes and catalog effects. [Schemas](create-schema-contract.md) · [Roles](role-ddl.md) · [Enum DDL](catalog-casts.md) · [Indexes](create-index-contract.md)

CALL checks a positional procedure invocation against supplied typed SQL or PL/pgSQL definitions. DROP FUNCTION, PROCEDURE and ROUTINE check the input signature and derive the successor registry. SET, RESET and SHOW use a typed PostgreSQL settings snapshot with effective session values, reset defaults, privileges and transaction scope. Direct aggregate projections cover COUNT, SUM, AVG, MIN and MAX with column grouping and FILTER. [Routine calls and removal](procedure-call-contract.md) · [Session settings](../SQLean/SessionGucContract/Spec.lean) · [Grouping](aggregate-contract.md)

Database CREATE, ALTER and DROP use an explicit database, role and namespace snapshot. The typed cursor registry checks DECLARE, FETCH, MOVE and CLOSE. LOCK TABLE and SET CONSTRAINTS use effective privileges, transaction state, lock modes and constraint timing. [Database DDL](database-ddl.md) · [Cursors](cursor-contract.md) · [Locking and constraints](transaction-control-contract.md)

Top-level UNNEST derives the element type, collation and ordered parameters of an array projection. The mutation rule uses that derivation for INSERT SELECT. Mixed enum tables support direct field projections, COUNT(*), grouping by input columns and direct column DISTINCT ON keys. A stock information_schema read preserves the SQL domain identity and derives the base type PostgreSQL sends to clients. [Set-returning SELECT](../SQLean/SetReturningContract/Spec.lean) · [Mixed table rows](../SQLean/CatalogStatementContract/RowSpec.lean) · [System views](../SQLean/SystemViewContract/Spec.lean)

Event trigger creation and enablement check the event name, permitted command tags, zero-argument handler and its event-trigger return type. Row policy creation and alteration resolve roles and table ownership, preserve omitted clauses and typecheck Boolean predicates in the target table’s scope. The native policy gate also queries the table under the affected role. [Event trigger checks](../scripts/check_event_trigger_cli.py) · [Row policy checks](../scripts/check_row_policy_cli.py)

Extended statistics check ordinary table ownership, keys in physical column order, selected kinds, single-expression statistics, generated names and target changes. The successor exposes the definitions recorded in the statistics catalog. [Statistics rules](../SQLean/StatisticsContract/Spec.lean) · [Native catalog checks](../scripts/check_statistics_cli.py)

## Embedded languages

SQL functions and procedures can contain a quoted command sequence, a BEGIN ATOMIC body, or a direct RETURN. The independent body judgment checks every covered command, including writes whose RETURNING list supplies the scalar result and EXPLAIN utilities in quoted and SQL-standard bodies. PL/pgSQL rules cover declarations, scalar assignment, GET DIAGNOSTICS, IF/ELSIF, WHILE, LOOP, FOREACH and integer FOR with labeled EXIT and CONTINUE, PERFORM, ASSERT, formatted, named and SQLSTATE RAISE with USING options and scalar or void RETURN. SELECT INTO and query FOR loops check writable destinations, output types and empty-result nullability for source-free and single-table queries. Bound cursors check positional and named arguments at OPEN or cursor FOR. FETCH, MOVE and CLOSE use their portal descriptors. PL functions can declare table row types and RECORD variables, access their fields and return named or anonymous composite values and sets. Ordinary embedded INSERT, UPDATE and DELETE check PL names, target-table columns and RETURNING destinations. Exception blocks check ordered SQLSTATE handlers, handler-local variables and rethrow. Each certificate binds positional arguments and local scope. A separate control-flow proof excludes normal fallthrough for certified scalar functions. SETOF scalar functions check the final SQL query or PL/pgSQL RETURN NEXT and single-column RETURN QUERY. Literal dynamic SELECT and DML templates check USING, INTO, RETURN QUERY and FOR. Implicitly bound embedded PL joins and nested queries, runtime-dependent command strings, polymorphic routines and unrestricted composite and dynamic record operations still need rules. [Routine bodies](routine-body-contract.md) · [SQL command sequences](sql-routine-commands.md) · [OUT, INOUT and RETURNS TABLE](routine-output-parameters.md) · [PL/pgSQL locals](plpgsql-locals.md) · [Embedded queries](plpgsql-relational-queries.md) · [Bound cursors](plpgsql-cursors.md) · [Dynamic SQL](plpgsql-dynamic-sql.md) · [Exception diagnostics](plpgsql-exception-contract.md) · [Row variables and results](plpgsql-records.md) · [Control flow](../SQLean/PLpgSQL/Flow.lean)

## Reproduction and remaining work

```sh
lake build --wfail
python3 scripts/check_postgresql_typed_families.py --report-json .lake/postgresql-typed-families.json
python3 scripts/check_postgresql_production_coverage.py --report-json .lake/postgresql-production-coverage.json
```

With the PostgreSQL 16.15 binaries, matching server development headers and Bison 3.8.2 installed, these commands reproduce the native source, production and routine checks.

```sh
pg_bin=/usr/lib/postgresql/16/bin
python3 scripts/check_vendored_postgresql_cli.py --local-bin "$pg_bin" --report-json .lake/postgresql-vendored-statements.json --require-complete
python3 scripts/check_typed_production_incidence_cli.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/typed-production-incidence.json
python3 scripts/check_create_table_vendored_contract_cli.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/create-table-vendored-contracts.json
python3 scripts/check_sql_source_bodies.py --local-bin "$pg_bin" --report-json .lake/sql-source-bodies.json
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$pg_bin" --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_plpgsql_reductions_cli.py --local-bin "$pg_bin" --report-json .lake/plpgsql-reductions.json
```

The source-production suite exercises 3,283 of 3,284 grammar productions
across six modes. The remaining production has a token-level derivation and a
computed lexer lookahead boundary. The public typed parser accepts all 276 application inputs (260 distinct), gaining 19 and preserving all 257 previously accepted records. On these same inputs PostgreSQL described 270 statements. SQLean certified 268 using their application schemas, registered system relations and inferred input types. All 268 ordered output descriptors matched. The other two are TPC-H Q15 view statements with native execution errors.
[Grammar evidence](../fixtures/postgresql_grammar/README.md) · [Same-input industrial comparison](corpus/typed-coverage-v0.37/README.md)

Full typed PostgreSQL 16 syntax and static validity remain open. Outstanding work
includes delegated object grants, expression and partial indexes, general view definitions, routine and type
resolution, grouping and window clauses, correlated scopes, more DDL object
kinds, and the rest of the built-in SQL and PL/pgSQL body languages.
[Release obligations](releases/0.0.1-alpha.md)

The PL/pgSQL grammar inventory counts 250 upstream alternatives and 157 explicit Bison action cases. Its statement probes and unchanged regression body replay have separate denominators. [PL/pgSQL inventory](../fixtures/plpgsql_grammar/README.md)
