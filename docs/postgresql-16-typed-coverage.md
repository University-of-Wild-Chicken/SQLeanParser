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

## December 16 grammar contexts and routine bodies

The [namespace checkpoint](corpus/typed-coverage-v0.37/2026-12-16-namespaces/README.md) adds 458 decisions using only a table snapshot. It also checks [trigger execution](plpgsql-trigger-bodies.md) and [settings written inside routines](routine-body-contract.md#settings-written-inside-a-routine). Three more PL/pgSQL functions have direct body decisions.

The [contextual literal checkpoint](corpus/typed-coverage-v0.37/2026-12-16-contexts/README.md) checks Boolean predicates, LIMIT and OFFSET, recursive CYCLE marks and [SQL utility bodies](supplied-utility-contract.md). It resolves one previously deferred PL/pgSQL block by checking both paths through its exception handler.

The [lookup and execution checkpoint](corpus/typed-coverage-v0.37/2026-12-16-lookups/README.md) adds checks for SQL field and function resolution, derived queries and prepared commands. It also compares 119 PL/pgSQL invocation pairs under [supplied session and type facts](routine-body-contract.md#plpgsql-first-use-with-supplied-arguments-and-type-bindings).

The [overload and routine checkpoint](corpus/typed-coverage-v0.37/2026-12-16-overloads/README.md) checks supplied invocations at 23 PL/pgSQL source locations, SQL membership commands, and overloaded functions in FROM. It also covers composed window expressions and writable CTEs with enum columns. These invocation judgments depend on the [supplied caller facts](routine-body-contract.md#supplied-plpgsql-invocations).

The [trigger and handler checkpoint](corpus/typed-coverage-v0.37/2026-12-16-triggers/README.md) checks the first matching exception handler, row images, trigger arguments and dynamic SQL field widths. The explicit empty catalog now yields eight more decisions, including the body of `excpt_test4()`. The same checkpoint covers [prepared sessions](prepared-statement-contract.md), nested XMLTABLE joins, writes and correlated subqueries. The independent first-use replay still requires 56 PL/pgSQL contexts.

The [SQL session and projection checkpoint](corpus/typed-coverage-v0.37/2026-12-16-sessionsql/README.md) covers command ordering in SQL routines, result descriptors, supplied rows for PL/pgSQL assignment, and numbered arguments in dynamic SQL. It also expands procedure overload resolution and the initial operator catalog.

The [argument and identity checkpoint](corpus/typed-coverage-v0.37/2026-12-16-actuals/README.md) checks concrete PL/pgSQL input values, SQL parameter and alias lookup, composite arguments and writes to identity columns. The [body contract](routine-body-contract.md#evaluated-arguments) describes how to supply values for one call.

The [call and control-flow checkpoint](corpus/typed-coverage-v0.37/2026-12-16-calls/README.md) adds read-only execution checks for SQL and PL/pgSQL functions, Boolean conversion in procedural conditions, and supplied row, cursor, trigger and table metadata. It replays the earlier decisions and keeps unresolved body invocations separate from successful registrations.

The [binding and invocation checkpoint](corpus/typed-coverage-v0.37/2026-12-16-batches/README.md) extends argument lookup in MERGE, quoted SQL functions with table changes, PL/pgSQL dynamic command batches, and supplied table metadata. It preserves the earlier fixed populations and their outcomes. Its separate invocation checks compare return values, changed rows and failures with PostgreSQL 16.15.

The [fixture checkpoint](corpus/typed-coverage-v0.37/2026-12-16-fixtures/README.md) records a typed AST and a static decision for each of the 8,967 local fixture statements accepted by PostgreSQL. Of the 123 previously deferred cases, 94 are valid and 29 invalid in the initial catalog. The replay also corrects one timestamp at the UTC lower bound. The [entry and utility checkpoint](corpus/typed-coverage-v0.37/2026-12-16-entries/README.md) records the earlier results for 8,953 original and 940 additional outer statements. The fixture checkpoint verifies those decisions again.

The [conditional SQL checks](corpus/typed-coverage-v0.37/2026-12-16-obligations/README.md) and [PL/pgSQL entry checks](corpus/typed-coverage-v0.37/2026-12-16-entries/plpgsql-entry-contracts.json) cover all 146 deferred upstream invocations with explicit prerequisites. They retain the unresolved calls. An application still needs to provide actual argument types, installed objects, command text or an execution site where the contract requires them. The [earlier utility replay](corpus/typed-coverage-v0.37/2026-12-16-utilities/README.md) records the transition from the [catalog and routine replay](corpus/typed-coverage-v0.37/2026-12-16-scope/README.md).

The [earlier comparisons](corpus/typed-coverage-v0.37/2026-12-16-execution/README.md) include previously untyped SELECT and PL/pgSQL inputs, dynamic command arguments, stock catalog lookups and extension definitions. The additional controls are separate from the fixed upstream populations below.

The public parser now constructs a typed representation for every native success in three separate PostgreSQL 16.15 replays. The sets overlap, so their counts cannot be added. [Checkpoint results and executable hashes](corpus/typed-coverage-v0.37/2026-12-16-namespaces/checkpoint.json)

| Replay | Inputs | Accepted by PostgreSQL | Typed successes |
| --- | ---: | ---: | ---: |
| Raw action fixtures | 12,978 | 12,547 | 12,547 |
| Generated production pairs in six parser modes | 18,429 | 16,453 | 16,453 |
| Distinct slices from 286 upstream files | 37,807 | 37,385 | 37,385 |

The individual production replay still reaches 3,283 of 3,284 productions. It finds positive typed witnesses for 3,273 with the upstream SQL and adjacent controls included. Ten lead to native parser errors. Production 148 requires `WITH_LA` where neither `TIME` nor `ORDINALITY` can follow, so the lexer cannot supply the required token. [Incidence checker](../scripts/check_typed_production_incidence_cli.py)

The [distinct-input replay](corpus/typed-coverage-v0.37/2026-12-16-execution/fresh-static-replay.json) removes duplicate SQL strings from the raw-action fixtures and adds the 2,581 production witnesses. PostgreSQL accepts 12,413 distinct raw inputs and 2,512 witnesses. The stock catalog, stock type namespace and empty PL/pgSQL environment give 3,641 positive and 11,282 negative decisions. Two witnesses are empty. The [checker](../scripts/check_fresh_static_replay.py) pins all inputs, statuses and native acceptance tags, and the summary reconstructs both populations from the receipts. Native acceptance here concerns parsing. The checks of analysis and utility execution use separate controls.

The [literal replay](../scripts/check_select_literal_inputs_cli.py) starts with 971 formerly certified SELECTs containing quoted text and type-related spellings. PostgreSQL accepts 750 during preparation and rejects 221. SQLean matches all 971, including the SQLSTATE of every rejection. The separate 35 boundary examples exercise both public assurance modes. The fixed cohort does not cover every implicit cast.

With an explicit fresh schema and a collation inventory, SQLean certified 1,025 table creations and reproduced 1,613 native rejections across all 2,638 inputs. This includes the three successes and 78 rejections that the preceding profile deferred. All 2,349 decisions from the original table registry held. The comparison covers exclusion constraints, temporary table placement, collation lookup, generated columns, CHECK constraints, partition keys and defaults. The [table creation checker](../scripts/check_create_table_vendored_contract_cli.py) compares the physical columns, constraints, index metadata and partition descriptors for the relevant groups.

All 659 session commands receive the same decision under the implicit catalog and a snapshot supplying the [session checks](guc-contract.md), with 476 valid and 183 invalid. The previous snapshot still leaves 24 inputs open without those additional facts. Installing 136 referenced roles with no login privileges makes 153 of those rejections valid in a third environment. The whole-source count includes only the initial verdict for each statement. [Setting replay](../scripts/check_vendored_guc_contracts.py) · [Explicit settings results](corpus/typed-coverage-v0.37/2026-12-16-execution/vendored-guc-contracts.json)

## Production pairs

A target consists of a parent production, a zero-based position in its right-hand side and a child production for that nonterminal. The generator places each of 24,266 targets in a short surrounding derivation. Many targets spell the same SQL. The 18,201 distinct mode and SQL pairs are supplemented by 228 spellings that exercise the lexer's `NOT_LA`, `WITH_LA` and `FORMAT_LA` decisions.

The grammar CLI's `--preorder` report retains repeated occurrences and empty reductions. The checker reconstructs each child position from the observed tree. Across the probes, 20,892 different pairs occur, including 20,889 in a probe targeting that exact pair. Native successes exercise 19,531 different pairs. The remaining targets can require different surrounding tokens or be excluded by lexer, precedence or parser rules. These counts do not establish reachability for every target.

The checker replays canonical SQL for every native success, including three empty scripts, and compares native statement counts or fragment tags. It checks native rejections separately against syntax failures, raw actions or typed refutations. The report retains empty table and variable lists for the original comparison. It separately measures the implicit catalog for scripts and the stock type namespace for type names. The fresh catalog classifies 949 scripts as valid and 5,255 as invalid. Three are empty. With the stock type namespace, 106 type names succeed and 356 fail. The empty variable list rules out all eight assignment targets. Under empty variable and parameter environments, 143 PL/pgSQL expressions succeed and 9,633 fail. All 16,450 nonempty native successes have decisions in those contexts. The explicit empty schema now defers 3,718 scripts and 352 type names without the stock inventories. The [current replay](corpus/typed-coverage-v0.37/2026-12-16-namespaces/README.md) breaks down the 458 script decisions gained since the contexts checkpoint. [Generator and checker](../scripts/check_postgresql_production_pairs_cli.py) · [Results by mode](corpus/typed-coverage-v0.37/2026-12-16-namespaces/production-pairs.json)

The [expression comparison](../scripts/check_empty_raw_expressions_cli.py) matches PostgreSQL Parse and Analyze on all 9,776 accepted fragments, with 9,175 direct SQLSTATE matches and 458 internal diagnostic codes compared to their native equivalents. It also checks the 143 output descriptions. The [utility controls](../scripts/check_initial_grammar_contexts_cli.py) check error precedence in CYCLE marks, schema elements, session inputs and maintenance commands. SHOW ALL describes its three result columns. Backend-specific settings and values are external. RESET ALL in a fresh idle session has no overrides to undo.

The default-mode regression also checks all 370 unreserved and column-name keywords as unquoted columns after `NOT`. For example, `SELECT NOT exists` refers to a column, while `SELECT NOT EXISTS (SELECT 1)` uses a subquery. Parenthesized query modifiers retain PostgreSQL's clause restrictions. If moving an outer `ORDER BY` across a parameterized inner `LIMIT` or `OFFSET` would reorder anonymous bindings, the template parser requires numbered parameters.

### Earlier evidence

The [December 7 production report](corpus/typed-coverage-v0.37/typed-production-incidence.json) and [raw action report](corpus/typed-coverage-v0.37/native-raw-actions.json) retain the original executable hashes. That run lacked typed ASTs for 143 accepted raw action inputs. The current parser handles those cases, including expression-valued modifiers in `TREAT`, `SETOF` at additional type sites, qualified operator paths and written routine signatures.

## Typed scripts and fragments

`SQLean.PostgresScript.parse` obtains the top-level statements from the PostgreSQL grammar's statement-list derivation. Each item carries its byte span, the extracted UTF-8 source, the typed `Advanced.Statement` and the equation linking that AST to its source. Comments, quoted body strings and the semicolons inside `BEGIN ATOMIC` bodies stay inside their grammar nodes. Empty statements produce no AST. `Parsed.check` takes one entry context for each statement and returns a derivation indexed by those ASTs and contexts. [Lean script API](../SQLean/PostgresScript.lean)

```sh
sqlean --postgres-typed 'SELECT 1; SELECT 2'
sqlean --postgres-typed --mode type-name 'numeric(12,2)[]'
sqlean --postgres-typed --mode plpgsql-expr 'a + 2'
sqlean --postgres-typed --mode plpgsql-assign1 'a := a + 2'
```

A default-mode report has a structured `ast` and a `static` result for each statement. `contextMode` records how the CLI obtained the catalog. A single `--schema` applies independently to every statement. A schema file containing `{"statementContexts":[{"tables":[]},{"tables":[]}]}` provides a separate entry snapshot for each of two statements. A typed script can contain a statement with a static diagnostic. The fragment modes check type names, expressions and assignment targets using supplied table, parameter and variable declarations. [Default-mode checks](../scripts/check_postgresql_typed_script_cli.py) · [Fragment checks](../scripts/check_typed_raw_modes_cli.py)

In `type-name` mode, `{"tables":[],"rawModeInitialTypes":true}` selects the type namespace of the fresh postgres database. This excludes a separate type catalog and nonempty relation inventories. The [native type check](../scripts/check_initial_raw_types_cli.py) compares type OIDs, modifiers and SETOF flags for 106 successes and exact SQLSTATEs for 356 rejections across generated type-name pairs. In assignment modes an explicit `"rawModeVariables":[]` proves there is no declared target. Omitting the list leaves that question open.


A supplied `typeCatalog` can also establish a type lookup. Its `searchPath` is the effective order, including `pg_catalog`, and `closedNamespaces` lists schemas with a complete inventory of types. An optional `rawModeTypeNamespaces` array names every visible namespace, allowing the checker to distinguish a missing schema from a missing type. Include generated array names and relevant row types in the inventory. An earlier open namespace can shadow a later result. The [lookup proof](../SQLean/PostgresGrammar/TypedModes/SuppliedTypes.lean) handles stock names, supplied enums, enum arrays and SETOF. Seven syntax errors among the generated types can be decided without a catalog.

### Implicit initial catalog

When the caller omits a schema and session context, the CLI can apply the [initial catalog rules](../SQLean/InitialCatalog/Spec.lean) to an otherwise unsupported command. They assume PostgreSQL 16.15 immediately after initialization, with an empty public schema, the default search path, stock catalogs and PL/pgSQL installed. Supplying a schema, even `{"tables":[]}`, disables this fallback. The `externalConditions` field records the assumptions. A script still checks statements independently unless supplied with snapshots for each entry.

For example, `CREATE INDEX i ON absent(n)` fails with `42P01` at relation lookup. `ALTER TABLE IF EXISTS absent ADD COLUMN n integer` instead returns a certificate that the catalog is unchanged. A guarded list can use this rule only if every target is missing. The checker distinguishes an unknown schema from an unknown relation and respects qualified names such as `public.pg_attrdef`. The [catalog controls](../scripts/check_initial_catalog_cli.py) check the 264 relation names in `pg_catalog`, the search path and both assurance tiers.

For CREATE TABLE the fallback supplies the initial namespace and storage facts to the [table contract](../SQLean/DDLContract/TableStorageSpec.lean). The logical name `pg_temp` represents the current backend's temporary namespace. Partition keys inherit the source column's collation unless a key overrides it. A locale-specific collation can still need an explicit inventory. The separate table replay above supplies a schema and has a different comparison population.

### Query lookup and settings

The [query rules](../SQLean/InitialCatalog/Query.lean) follow PostgreSQL's analysis order. For example, `SELECT missing()::absent_type` fails on its cast target (`42704`), while `SELECT 'x'::absent_type FROM missing()` fails in FROM (`42883`). A visible type can act as a conversion function, so absence from the 2,694-name [routine inventory](../SQLean/InitialCatalog/Routines.lean) alone is insufficient. A visible routine name also leaves overload selection open. A small set of verified `regclass` overloads can require a relation lookup during analysis. Numeric OID spellings and quoted names need separate checks.

For SET, RESET and SHOW the [initial settings profile](../SQLean/InitialCatalog/Settings.lean) projects the settings involved in a single command. It assumes a UTF8 database initialized with C locale, 8 kB blocks, LZ4 and prefetch support. The session is idle, authenticated as the bootstrap superuser `sqlean_test`, with default settings, stock roles and PL/pgSQL loaded. The initial session uses UTC, a 2 MB stack limit and no prior use of local buffers. The checker resolves the stock access methods and tablespaces, the selected time zones and the observed locale settings. The native comparator starts a fresh backend for each command and checks all projected setting values and warnings. The CLI reports these conditions. Commands needing a different time zone inventory, installation-dependent configuration or further validation hooks can remain unsupported. An explicit session snapshot, transaction state or Boolean GUC file takes precedence.

The [role projection](../SQLean/InitialCatalog/Roles.lean) supplies role attributes, membership grants, ownership and per-database settings. Password literals require an explicit policy and remain outside the implicit catalog. With the [initial session](../SQLean/InitialCatalog/Session.lean), the connection is idle and has no portals or prepared transactions. A missing table in a cursor query fails during analysis. A standalone LOCK TABLE fails the transaction check before table lookup. Maintenance checks use the same standalone context and resolve options before opening the first relation.

The initial catalog supports [SQL and PL/pgSQL registration](routine-body-contract.md#definition-time-body-checks) for eligible declarations. For PL/pgSQL and deferred polymorphic SQL routines, `--postgres-typed` reports creation first with a nested `bodyAssurance`. The direct assurance commands return the body result and attach `creationAssurance`. Explicit snapshots retain their own search paths, installed routines and execution contexts.

For [routine drops](../SQLean/InitialCatalog/RoutineLookup.lean) the checker resolves written argument types and the target schema. A guarded drop succeeds without changing the catalog only when every target qualifies. [Procedure lookup](../SQLean/InitialCatalog/Procedure.lean) checks the arguments before distinguishing absent procedures from known functions used with CALL. A materialization such as `CREATE TABLE t AS EXECUTE absent` requires a valid destination namespace before checking for a prepared statement. The [expression comparisons](../scripts/check_initial_expressions_cli.py) check native analysis and result descriptors without running the queries.

### Object definitions and query analysis

The [initial definition rules](../SQLean/InitialCatalog/Definitions.lean) resolve names in a fresh database. They project stock scalar and array types, collations and the relevant type and relation names. For a successful definition, the [native gate](../scripts/check_initial_definitions_cli.py) checks the resulting schema and relation names, enum labels, composite attributes, domain expression or sequence parameters as applicable. It rolls back each statement. A temporary object's namespace is normalized to `pg_temp` only after matching the current backend's namespace. Sequence options are validated before creating the relation. With `IF NOT EXISTS` the namespace lookup comes first.

The [query analysis rules](../SQLean/InitialCatalog/QueryChild.lean) can reject a statement when transforming its query would fail. This includes SELECT INTO, CREATE TABLE AS, materialized views and EXPLAIN. The [open obligations](corpus/typed-coverage-v0.37/2026-12-16-execution/open-obligations.tsv) give a source location, diagnostic and both SQL hashes for each outstanding case. Filter by `population` to distinguish SQL and PL/pgSQL body occurrences. The body rows also show whether native creation or inline compilation succeeded.

The [native comparison](../scripts/check_initial_query_children_cli.py) uses Parse and Describe. It never executes an EXPLAIN ANALYZE or populates a destination. Successful query analysis leaves the destination and planning obligations open.

The [utility query comparison](../scripts/check_initial_query_children_cli.py) also checks CREATE TABLE AS, cursor and COPY queries. For COPY, the [native bridge](../fixtures/postgresql_grammar/oracle/copy_analysis.c) checks the options and analyzes the query without transferring data. The [object](../scripts/check_initial_object_alterations_cli.py) and [utility](../scripts/check_initial_utility_inputs_cli.py) checks cover dependency lookups, routine attributes, role defaults and maintenance inputs. Password aliases use erased projections and NULL-only native controls.

### Describing parameterized queries

For a missing default decision, [prepared query analysis](../SQLean/InitialCatalog/PreparedQueries.lean) can infer a contiguous numbered parameter vector and an ordered output row. The result includes `inferredParameterTypes` in parameter-number order. A declared parameter environment or schema bypasses this fallback. In `SELECT count(*) FROM pg_class WHERE relkind = $1 AND relname = $1`, the first comparison fixes the parameter as `"char"`. Reversing the comparisons fixes it as `name`. Both pass [Parse and Describe](../scripts/check_initial_describe_cli.py). These checks never execute the submitted calls, even when they could send a notification, acquire a lock or affect a session.

### Ownership, privileges and operators

The [access rules](../SQLean/InitialCatalog/Access.lean) use the roles, schemas, databases and trusted languages available after initialization. The [comparison](../scripts/check_initial_access_cli.py) inspects object and column grants, default privileges and parameter grants in rolled-back transactions. Target resolution can precede grantee resolution. For example, `GRANT EXECUTE ON FUNCTION absent(int) TO missing` fails with `42883`. In `ALTER DEFAULT PRIVILEGES IN SCHEMA absent GRANT SELECT ON TABLES TO missing`, the unknown role produces `42704` first. For `SET ON PARAMETER missing_variable` and a missing role, GRANT produces `42602` and REVOKE produces `42704`. The [parameter inventory](../SQLean/InitialCatalog/ParameterNames.lean) separates known names and aliases from build-dependent settings. [Inventory check](../scripts/check_initial_parameter_names.py)

The [callable rules](../SQLean/InitialCatalog/Callable.lean) resolve operator arguments, aggregate transition types and support routines. The [native replay](../scripts/check_initial_callable_cli.py) checks the catalog references created by PostgreSQL, including references between fresh objects. The [operator family and class rules](../SQLean/InitialCatalog/Operators.lean) use the initial operator classes and families of six access methods. The [operator comparison](../scripts/check_initial_operators_cli.py) checks new families, storage classes and guarded skips. These rules assume an isolated initial catalog. A caller working with user-defined roles, grants or operators needs the relevant catalog state.

### Foreign objects and replication

The [initial foreign catalog](../SQLean/InitialCatalog/Foreign.lean) assumes that no wrappers or servers are installed. It checks wrapper functions, options and user mappings and resolves foreign table declarations through the first mandatory error. For example, an absent parent in `CREATE FOREIGN TABLE f () INHERITS (missing) SERVER s` gives `42P01` before server lookup. A default expression that could fail earlier can keep the result open. The [foreign object replay](../scripts/check_initial_foreign_cli.py) compares stored wrappers and verifies each rollback.

The [initial replication projection](../SQLean/InitialCatalog/Replication.lean) has no user tables, publications or subscriptions. An existing system table has a separate publication rule. The [replication replay](../scripts/check_initial_replication_cli.py) compares local catalog successors, errors and notices. The additional subscription checks cover local outcomes, including a malformed port with an isolated socket path. No publisher is contacted.

## Native parser actions

PostgreSQL 16.15's `raw_parser` rejected 431 of the 12,978 fixture inputs. SQLean retained typed representations for 186 of those rejections. None received a positive static certificate in the default context. Canonical rendering preserved the native SQLSTATE on all typed inputs. The native check passes fixture text to the parser as data. The language-specific gates check embedded bodies separately. [Fixture hashes and results](corpus/typed-coverage-v0.37/2026-12-16-execution/native-raw-actions.json) · [Native checker](../scripts/check_postgresql_raw_actions_cli.py)

## Whole-source replay

Across 286 PostgreSQL 16.15 regression, module and contrib SQL files, the native raw parser accepted 37,385 of 37,807 distinct SQL slices. Every accepted slice produced a structured AST. PostgreSQL assigned every canonical form the same root statement kind and SQLSTATE as its source. The native raw trees were identical for 34,147 pairs. The other 3,238 had structural differences, including explicit sort directions, text inside routine bodies and join representations. The driver records changed fields, psql commands, interpolated statements and COPY data separately. [Replay driver](../scripts/check_vendored_postgresql_cli.py)

The initial catalog decides all 37,385 accepted statements, with 9,570 positive decisions and 27,815 rejections. This is a count of source statements in a fixed environment. The [open index](corpus/typed-coverage-v0.37/2026-12-16-execution/open-obligations.tsv) still lists 90 SQL and 56 PL/pgSQL body occurrences that need invocation types or additional catalog facts.

Two distinct anonymous blocks now bind the stock views `pg_stat_activity` and `information_schema.tables`. The [binding checks](../scripts/check_initial_pl_stock_relations_cli.py) compare embedded SQL with PostgreSQL using Parse and Describe. Execution, including backend effects and termination, remains external. The [routine replay](corpus/typed-coverage-v0.37/2026-12-16-execution/README.md) separates these corrections from the new catalog definitions and concrete invocations.

All 44 SELECTs accepted by the older expanded checker despite native literal errors in the [prior audit](corpus/typed-coverage-v0.37/2026-12-15-administration/open-assurance.tsv) now have matching negative decisions in both modes. Under ISO, MDY, PostgreSQL reports 22008 for `SELECT date '99-Jan-08'` and 22007 for `SELECT date '99 Jan 08'`. The [new audit](corpus/typed-coverage-v0.37/2026-12-16-execution/open-assurance.tsv) has no remaining unsupported statements to compare. [Replay script](../scripts/audit_postgresql_open_tiers.py)

The [native comparison](../scripts/check_postgresql_static_progress.py) uses the [December 11 registry](../fixtures/statement_families/postgresql-2026-12-11-routines-baseline.json). The [21,247 cumulative decisions](corpus/typed-coverage-v0.37/2026-12-16-execution/postgresql-static-progress.json) preserve the full [prior replay](corpus/typed-coverage-v0.37/2026-12-16-projections/README.md). That replay added 165 SELECTs and 57 other statements, with 145 successes and 77 rejections.

The [relation audit](../scripts/check_initial_relation_audit_cli.py) tracks 3,974 earlier generic missing-relation judgments. The [function checkpoint](corpus/typed-coverage-v0.37/2026-12-15-functions/README.md) withdrew 233 of them. The administration checkpoint resolved 228. A separate comparison freezes the 1,088 SELECTs open at the function checkpoint. The audit now compares every resolved pair's typed, contract and checked results with PostgreSQL's SQLSTATE or output labels and types. PostgreSQL describes 892 queries and rejects 196. All 1,088 pairs agree. Neither comparison executes the queries.

The [stock relation checker](../SQLean/InitialCatalog/SystemRelations.lean) covers the descriptors of all 140 ordinary tables and views in pg_catalog and 69 information_schema relations in this installation. It retains information_schema domain identities for direct outputs while checking the wire types separately. It checks expression order before reporting a missing column or a failed object-name lookup. Explicit schemas retain their own visibility rules. The [stock call checker](../SQLean/InitialCatalog/Functions.lean) resolves selected signatures from a catalog of 1,542 positional candidates. Descriptor coverage does not establish support for every operator or query over these relations.

The [administration rules](../SQLean/InitialCatalog/Administration.lean) use separate inventories for installed extensions and available control files. They check routine identities, database changes, ALTER SYSTEM, maintenance admission and targets. [Shell and range checks](../SQLean/InitialCatalog/TypeCreation.lean) project generated type names, arrays, constructors and catalog links from type transitions. [Collation creation](../SQLean/InitialCatalog/HostLocales.lean) uses specific ICU and libc observations on the pinned host. The [replay](../scripts/check_initial_administration_cli.py) verifies logical effects and restores the temporary cluster between commands. It makes no prediction about page layout, planner statistics or an arbitrary host's locale support.

The [query destination checker](../SQLean/InitialCatalog/Transfer.lean) supports a bounded integer generate_series in FROM or one target-list position. It derives destination metadata before populating rows. For WITH DATA, the projected row count before filtering is limited to 2,048 and the estimated text payload to 131,072 bytes. It defers a zero step with a predicate because a plan can skip the generator. The [native comparison](../scripts/check_initial_transfer_cli.py) checks stored rows, including multiplicity, for both spellings.

[JSONPath inputs](../SQLean/SelectContract/JsonPathInput.lean) use a bounded grammar over decoded SQL strings. The [native checks](../scripts/check_jsonpath_inputs_cli.py) cover 242 distinct vendored paths, named and positional arguments, the `@?` and `@@` operators, and set-returning calls in the target list and FROM. Unsupported syntax can include valid paths, such as those using comments or general regular expressions. Input validation leaves path evaluation, variables and datetime template behavior to execution.

The range rules cover six stock range and multirange families. They check element types for containment and distinguish single ranges from multiranges in arithmetic. The input checker accepts ordered integer bounds of up to nine digits for integer and numeric ranges, plus unbounded endpoints and empty ranges. It checks comma-separated multirange entries independently. Timestamp-with-time-zone bounds in ISO calendar form with signed hour offsets are compared after conversion to UTC seconds. This supports order changes across leap days and year boundaries. Other spellings can require additional input rules. The text search rules distinguish TSQUERY conjunction from array overlap and TSQUERY disjunction from TSVECTOR concatenation. [Native controls](../scripts/check_range_search_cli.py) · [Interval inputs](../scripts/check_interval_inputs_cli.py)

The [scalar checker](../SQLean/SelectContract/PgScalarSignatures.lean) also covers selected variadic calls, quantified operators, bit strings and XML documents. The [initial XML rules](../SQLean/InitialCatalog/Xml.lean) assume UTF8, XML support, stock types and `xmloption=CONTENT`. An explicit snapshot does not inherit those defaults. The rules defer XML beyond the checked input grammar. They leave cursor state and XPath evaluation to execution.

All 1,252 native-accepted default-mode production witnesses produced typed statements. Of 53 native rejections, 38 retained a typed AST and reproduced the native SQLSTATE in both assurance tiers on source and canonical SQL. The other 15 had raw grammar-action diagnostics. The other five parser modes cover 1,276 production witnesses and 23 adjacent controls. [Default-mode evidence](corpus/typed-coverage-v0.37/typed-script.json) · [Fragment evidence](corpus/typed-coverage-v0.37/typed-fragments.json)

### SQL and PL/pgSQL definitions

The definition replay checks the original SQL and its canonical form independently. The counts below are per spelling. Each rejection must match the native SQLSTATE. Each successful named creation must agree on all modeled `pg_proc` fields. The anonymous block compiler runs without invoking the block. A separate psql test executes two template blocks to verify client expansion. The [per-definition index](corpus/typed-coverage-v0.37/2026-12-16-execution/definition-replay.tsv) records source locations, body representations, empty-catalog results and both native SQLSTATEs.

| PostgreSQL 16.15 stage | Inputs | Matched successes | Matched rejections | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| SQL creation | 434 | 255 | 179 | 0 |
| PL/pgSQL creation | 505 | 437 | 68 | 0 |
| PL/pgSQL inline compilation | 82 | 74 | 8 | 0 |

The SQL declarations include 431 typed bodies. Two malformed bodies and a two-string `AS` clause are retained as declarations with native errors `42601` or `42P13`. PL/pgSQL has 585 ordinary typed programs and two typed rejections of embedded SQL. All 505 PL/pgSQL registration decisions match the prior routine checkpoint. The independent PL/pgSQL grammar probes reach all 250 alternatives. [SQL source replay](../scripts/check_sql_source_bodies.py) · [PL/pgSQL source replay](../scripts/check_plpgsql_source_bodies.py) · [Compiler probes](../scripts/check_plpgsql_reductions_cli.py)

These counts apply to the pinned source population, including the psql expansions, with the registration snapshot and `check_function_bodies` enabled. Creation and execution have different obligations. For example, 111 successful PL/pgSQL registrations had an invalid body result in the empty execution context. Conversely, eight SQL bodies passed the empty-catalog check but could not be installed in the requested namespace. Dynamic command strings and objects resolved on invocation can require additional evidence. [Contract stages, snapshot and limits](routine-body-contract.md#definition-time-body-checks)

Across 434 SQL declarations the default checks accept 163, reject 181 and leave 90 conditional. The [SQL invocation replay](../scripts/check_initial_sql_bodies_cli.py) includes four calls that fail after successful registration. Across the 585 direct PL/pgSQL inputs the initial catalog yields 311 valid, 218 invalid and 56 unsupported body results. The [first-use replay](../scripts/check_initial_pl_bodies_cli.py) covers 182 occurrences at 180 distinct command texts. The 25 additions all depend on the stated call or inline context. Each of the 56 remaining bodies has a failed registration or inline compilation. The explicit empty snapshot gives 203 valid, 157 invalid and 225 unsupported results across the 585 direct inputs. Of those 225, 110 carry an explicit conditional judgment. The two psql templates add one invalid and one unsupported result.

The [checkpoint](corpus/typed-coverage-v0.37/2026-12-16-namespaces/checkpoint.json) links all 146 deferred occurrences to paired conditional derivations under `conditionalBodies`. These entries keep their original diagnostics and hashes. See the [PL/pgSQL conditions](routine-body-contract.md#conditional-plpgsql-body-facts) for the assumptions behind the 56 blocked programs.

The [supplied-catalog comparison](corpus/typed-coverage-v0.37/2026-12-16-execution/plpgsql-catalog-bodies.json) covers all 56 PL/pgSQL programs unresolved under initial conditions. After supplying the missing dependencies, 47 routines registered and seven DO blocks compiled. Of these, 41 first uses succeeded and 13 raised the predicted errors. Two other routines failed compilation with 42601. They have no execution evidence. See [conditions and outcomes](routine-body-contract.md) for fixture assumptions.

The [trigger replay](../scripts/check_plpgsql_trigger_bodies_cli.py) checks 36 INSERT and nine UPDATE triggers on explicit firing tables. The [FOREACH replay](../scripts/check_plpgsql_foreach_rows_cli.py) checks three integer-array programs and one composite-array program with explicit argument types. These results depend on the supplied context.

With an explicit empty snapshot, 90 SQL and 18 PL/pgSQL declarations request concrete argument types. Supplying one invocation each now produces certificates and matching native results for all 108. The [call replay](../scripts/check_polymorphic_source_calls.py) checks both spellings and both assurance levels. These 108 results overlap the empty-catalog population and cannot be added to it. [Per-call results](corpus/typed-coverage-v0.37/2026-12-16-execution/polymorphic-source-calls.json) · [Binding and limits](routine-body-contract.md#polymorphic-bodies)

The [additional invocation replay](../scripts/check_sql_additional_invocations_cli.py) checks 237 more argument combinations for the same 108 source occurrences. It covers 108 wide, 107 decimal and 22 mixed cases, with 198 SQL and 39 PL/pgSQL calls. The [results](corpus/typed-coverage-v0.37/2026-12-16-execution/sql-additional-invocations.json) bring the total to 345 concrete invocation contexts. Each result depends on its supplied types and values. The default body counts stay unchanged.

The [SQL family replay](../scripts/check_sql_polymorphic_families_cli.py) checks 678 argument vectors across the 90 polymorphic SQL bodies. All 621 successes and 57 rejections match PostgreSQL. [OutputShape](../SQLean/RoutineContract/OutputShape.lean) supplies 62 derivations after binding and [GuardedOutput](../SQLean/RoutineContract/GuardedOutput.lean) supplies the other 28. The latter accounts for generated indices, operation signatures, procedure outputs and caller-supplied records. Sixteen bodies also have a direct projection proof. All 621 successful result descriptors match the symbolic predictions. These calls overlap earlier replays. Each proof states its own binding assumptions. [Family evidence](corpus/typed-coverage-v0.37/2026-12-16-execution/sql-polymorphic-families.json)

All 90 deferred SQL definitions have [symbolic value derivations](routine-body-contract.md#polymorphic-sql-row-semantics) for both spellings. They cover 621 applicable argument vectors. The remaining 57 vectors have a first failing operation. These judgments keep the requirements on the caller, operators, array bounds and range inputs explicit.

### Additional expression checks

The [row comparison](../scripts/check_record_inputs_cli.py) checks row membership and equality field by field. It retains the boundary between an anonymous record and a persistent composite type. The [scalar](../scripts/check_initial_scalar_calls_cli.py), [operator](../scripts/check_initial_scalar_operators_cli.py) and [aggregate](../scripts/check_aggregate_analysis_cli.py) controls exercise argument selection, cast direction, grouping and the order of literal conversion. The PostgreSQL oracle prepares and describes the calls without executing them.

The generated catalog covers 893 fixed scalar overloads and 55 overloads for functions in `FROM`. The native gate checks the selected function OID and ordered result fields for 2,960 source and rendered queries. It includes 532 combinations of unknown arguments at preferred text positions. [Catalog selection](../fixtures/postgresql_scalar_catalog/README.md) · [Native comparisons](../scripts/check_exact_builtins_cli.py)

### Queries using registered table functions

A separate pass supplies function signatures for 659 queries from PostgreSQL's [test_regex module](https://github.com/postgres/postgres/tree/f0595c3d839debdb140903621c1b44a4f4d86256/src/test/modules/test_regex) and 74 from [test_predtest](https://github.com/postgres/postgres/tree/f0595c3d839debdb140903621c1b44a4f4d86256/src/test/modules/test_predtest). Another 155 queries call the PL/pgSQL helper `check_estimated_rows` in `stats_ext.sql`. The replay derives its output descriptor from the certified creation record. In the initial catalog, 887 fail with `42883` because their functions are absent. The remaining `test_regex` call has a nested `repeat` argument that the initial lookup leaves unresolved. With the supplied signatures, every original and canonical query obtained a declarative certificate. PostgreSQL resolved the expected function OID and matched the ordered column names, types, modifiers and collations across 1,776 comparisons. The queries were analyzed as views and never executed. [Pinned modules and replay](../fixtures/postgresql_table_functions/README.md)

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
python3 -m pip install 'psycopg[binary]==3.2.13'
python3 scripts/check_interval_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_range_search_cli.py --local-bin "$pg_bin"
python3 scripts/check_jsonpath_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_polymorphic_routine_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_trigger_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_foreach_rows_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_query_cli.py --local-bin "$pg_bin"
python3 scripts/check_postgresql_raw_actions_cli.py --local-bin "$pg_bin" --report-json .lake/native-raw-actions.json
python3 scripts/check_postgresql_typed_script_cli.py --local-bin "$pg_bin" --report-json .lake/typed-script.json
python3 scripts/check_postgresql_production_pairs_cli.py --local-bin "$pg_bin" --report-json .lake/production-pairs.json
python3 scripts/check_select_literal_inputs_cli.py --local-bin "$pg_bin" --report .lake/select-literal-inputs.json
python3 scripts/check_stock_scalar_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_stock_table_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_record_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_vendored_postgresql_cli.py --local-bin "$pg_bin" --report-json .lake/postgresql-vendored-statements.json --require-complete
python3 scripts/check_postgresql_module_functions.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/postgresql-module-functions.json
python3 scripts/check_typed_production_incidence_cli.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/typed-production-incidence.json
python3 scripts/check_create_table_vendored_contract_cli.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/create-table-vendored-contracts.json
python3 scripts/check_sql_source_bodies.py --local-bin "$pg_bin" --report-json .lake/sql-source-bodies.json
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$pg_bin" --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_polymorphic_source_calls.py --local-bin "$pg_bin" --report-json .lake/polymorphic-source-calls.json
python3 scripts/check_sql_additional_invocations_cli.py --local-bin "$pg_bin" --report-json .lake/sql-additional-invocations.json
python3 scripts/check_vendored_guc_contracts.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/vendored-guc-contracts.json
python3 scripts/check_sql_polymorphic_families_cli.py --local-bin "$pg_bin" --report-json .lake/sql-polymorphic-families.json
python3 scripts/check_initial_relation_audit_cli.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/initial-relation-audit.json
python3 scripts/check_postgresql_static_progress.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --sql-report .lake/sql-source-bodies.json --plpgsql-report .lake/plpgsql-source-bodies.json --report-json .lake/postgresql-static-progress.json
python3 scripts/check_initial_catalog_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_creation_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_roles_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_session_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_expressions_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_sql_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_inline_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_foreign_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_replication_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_definitions_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_access_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_objects_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_transfer_cli.py --local-bin "$pg_bin"
python3 scripts/check_create_table_initial_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_functions_cli.py --local-bin "$pg_bin"
python3 scripts/check_embedded_statement_shapes_cli.py --local-bin "$pg_bin"
python3 scripts/check_extension_sql_definitions_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_catalog_select_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_database_transitions_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_table_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_destinations_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_call_resolution_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_external_registration_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_entry_flow_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_search_methods_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_setting_domains_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_type_transitions_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_command_binding_cli.py --local-bin "$pg_bin"
python3 scripts/check_catalog_sql_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_sql_extended_invocations_cli.py --local-bin "$pg_bin" --report-json .lake/sql-extended-invocations.json
python3 scripts/check_sql_from_arguments_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_stock_relations_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_utilities_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_system_relations_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_operators_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_callable_cli.py --local-bin "$pg_bin"
python3 scripts/check_fresh_static_replay.py --local-bin "$pg_bin" --report-json .lake/fresh-static-replay.json
python3 scripts/check_initial_describe_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_object_alterations_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_utility_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_query_children_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_language_creation_cli.py --local-bin "$pg_bin"
python3 scripts/check_routine_signature_types_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_query_value_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_dynamic_cli.py --local-bin "$pg_bin"
python3 scripts/check_sql_registration_conversions.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_compilation_cli.py --local-bin "$pg_bin" --matrix
python3 scripts/check_exact_builtins_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_reductions_cli.py --local-bin "$pg_bin" --report-json .lake/plpgsql-reductions.json
python3 scripts/summarize_postgresql_typed_coverage.py --definition-index .lake/definition-replay.tsv --open-index .lake/open-obligations.tsv > .lake/postgresql-typed-checkpoint.json
```

The [summary generator](../scripts/summarize_postgresql_typed_coverage.py) checks that the nineteen replay reports agree on the parser executable and their shared inputs. It verifies the inline compiler's body hashes, checks invocation receipts and recounts declaration results by source location. The saved summary records the report hashes. The PL/pgSQL compiler reduction report has its own inputs and is independent of that summary.

The public typed parser accepts all 276 application inputs (260 distinct), gaining 19 and preserving all 257 previously accepted records. On these same inputs PostgreSQL described 270 statements. SQLean certified 268 using their application schemas, registered system relations and inferred input types. All 268 ordered output descriptors matched. The other two are TPC-H Q15 view statements with native execution errors.
[Grammar evidence](../fixtures/postgresql_grammar/README.md) · [Same-input industrial comparison](corpus/typed-coverage-v0.37/README.md)

Full typed PostgreSQL 16 syntax and static validity remain open. Outstanding work
includes delegated object grants, expression and partial indexes, general view definitions, routine and type
resolution, grouping and window clauses, correlated scopes, more DDL object
kinds, and additional body forms outside the finite definition replay. The
creation results do not establish invocation behavior for deferred SQL or
dynamically constructed commands.
[Release obligations](releases/0.0.1-alpha.md)

The PL/pgSQL grammar inventory counts 250 upstream alternatives and 157 explicit Bison action cases. Its statement probes and unchanged regression body replay have separate denominators. [PL/pgSQL inventory](../fixtures/plpgsql_grammar/README.md)

After the tests and compiled trust audit finish, run `python3 -B scripts/clean_lean_intermediates.py --apply` from the checkout. Running it again without `--apply` previews any remaining generated files. The command keeps executable binaries and evidence. A later Lean build regenerates its intermediate files.
