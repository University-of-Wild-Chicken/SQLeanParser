# Query destinations in PostgreSQL 16

An explicit compact catalog with `tables` and optionally `rawModeVariables` leaves the effective creation namespace, prepared statements, privileges and physical placement open. `destination-prerequisites` in `staticContract` describes the operation, target, execution mode and missing registrations. A pending registration retains `unsupported` with no successor. Original and rendered SQL are checked under both compact input spellings.

## Required source and refresh lookups

Consider a compact catalog containing `dest` and no possible match for
`src`. PostgreSQL analyzes the source of this statement before checking
whether it can skip creation.

```sql
CREATE TABLE IF NOT EXISTS dest AS SELECT * FROM src WITH NO DATA;
```

The [lookup proof](../SQLean/DestinationSources.lean) rules out a
materialization certificate in every completion of the supplied relation
inventory. Both creation and a guarded skip require a typed source query.
A plain EXPLAIN must also analyze that query. EXPLAIN ANALYZE needs the
execution certificate. A direct REFRESH must find a stored relation under
the requested name. EXPLAIN REFRESH, including its ANALYZE form, describes
a utility command without opening the target.

The [query traversal](../SQLean/CopyContract/TargetLookup.lean) follows
base tables, inheritance markers, derived tables, ordinary joins and set
operands. For a function on the right of a cross join it checks the
left input without assuming the function is independent of that input.
The traversal stops at WITH because a common table expression can supply
a local name. The checker also leaves stock names, named key indexes and
incomplete namespace information open.

The caller must account for every object that can supply the searched
name, including temporary objects, views and foreign tables. A failed
lookup yields `destination.missing_relation` and the path in
`staticContract.missingRelation`. Schema or permission checks can raise
a different error first. A matching name alone leaves privileges, object
kind, storage and refresh requirements open.

The [PostgreSQL 16.15 comparison](../scripts/check_destination_sources_cli.py)
pins 249 upstream inputs. Under `{"tables":[]}` it adds 133 rejections,
covering 94 table or materialized view creations, 33 refreshes and six
EXPLAIN commands. Of these, PostgreSQL reported 130 missing relations and
three missing schemas. The other 116 judgments are unchanged. Four
generated refresh statements also failed with `42P01`. The 46 additional
controls include an occupied destination, a source supplied by a CTE and
the same transfer with and without a supplied source relation.

## Deciding a registration

| Statement | Registered inputs |
| --- | --- |
| CREATE TABLE AS, CREATE MATERIALIZED VIEW, REFRESH MATERIALIZED VIEW and their applicable EXPLAIN forms | `materializationState` supplies relation and type identities, definitions, row inventories, index properties, privileges and scope. |
| A query with an explicit physical destination, including EXPLAIN SELECT INTO | Also supply `executeIntoState` for the database, current temporary schema, table methods, tablespaces and effective defaults. |
| CREATE TABLE AS EXECUTE, including EXPLAIN | Also register prepared SELECT definitions using `preparedState`. Omission represents an empty registry with complete physical destination metadata. With only namespace facts, omission leaves the registry open. Other names in `executeIntoState.otherPrepared` remain outside SELECT coverage. |
| Direct SELECT INTO TEMP | `tableNamespace`, `viewDefinitions` and `tables` identify the real session schema, namespace inventory, table descriptors and privileges. A coherent `tableStorage` can also supply the temporary schema and privilege when `viewDefinitions` is absent. |

The `preparedState` schema field accepts the same snapshot as `--prepared-state` for these EXECUTE destinations. Supply only one source. Each saved statement is reparsed, checked against its source catalog and compared with its recorded signature, output columns and collations. Prepared names must be unique across the registry and other prepared entries. A zero-parameter example follows.

```json
{"preparedState":{"statements":[{"sql":"PREPARE witness_1 AS SELECT","parameterTypes":[],"outputColumns":[],"outputCollations":[]}]}}
```

The optional `executeIntoState.heapMethods` array names additional registered table methods backed by `pg_catalog.heap_tableam_handler`. Each entry must be distinct and present as a table method in `accessMethods`. Omitting this array admits only the built-in heap implementation. The supplied handler identity and stock heap option inventory remain assumptions. Extensions that add options or change method semantics require another profile.

## Decisions from a namespace inventory

[DestinationLookup](../SQLean/DestinationLookup.lean) uses a well-formed `tableNamespace` that agrees with `tables`. It assumes complete relation names for registered schemas, the effective search path including implicit entries, the creation schema and effective CREATE rights. A coherent `tableStorage` additionally supplies the complete schema inventory and the current session’s physical temporary schema when known. A missing `pg_temp` alias in the inventory alone cannot establish SQLSTATE `3F000`.

* An occupied destination produces `42P07` or an unchanged catalog for `IF NOT EXISTS`. This precedes the prepared-statement lookup in `CREATE TABLE AS EXECUTE`. A SELECT source still needs successful analysis, here limited to standalone literal targets or an empty target list.
* For a free target, plain EXPLAIN can return the plan descriptor without creating a table. EXPLAIN ANALYZE follows execution. Missing CREATE rights can rule out simple permanent or unlogged destinations. Missing schema errors require the complete schema inventory.
* REFRESH can return `42P01` when the registered path excludes the requested relation. A name match without a row type rules out both tables and materialized views. A row type alone cannot establish ownership, a usable index or a refreshable definition.
* Direct SELECT INTO TEMP uses the descriptor and creation checks with the actual session schema and effective temporary creation rights. The resulting catalog includes the new relation. Unresolved temporary identity remains open.

Lean proves the guarded and strict collision rules against the materialization contracts for agreeing catalogs. `absent_refresh` excludes a refresh derivation in every completion with the same path and matching relation inventory. These checks assume stock PostgreSQL behavior without concurrent DDL, extension membership checks, event triggers or security hooks.

[The differential test](../scripts/check_destination_lookup_cli.py) compares source and canonical SQL on PostgreSQL 16.15. It uses 92 grammar pairs and 19 controls in four physical catalogs, then omits the 12 direct TEMP pairs in each of two namespace-only catalogs. The [preceding replay](corpus/typed-coverage-v0.37/2026-12-21-registrations/README.md) left 218 of the 642 observations open. The current replay accepts 156, rejects 270 and defers 216. The test reconstructs both previous result digests by case identifier.

Five REFRESH commands resolve to a sequence. Its name appears in the relation inventory without a corresponding row type. PostgreSQL reports `42809` even when the actor does not own the sequence. [The exclusion proof](../SQLean/DestinationLookup.lean) uses the first visible match for an unqualified reference. A temporary table with the same name can prevent this inference.

Three previously reported missing-method errors now require the effective tablespace. When `default_tablespace` is `pg_global`, PostgreSQL can raise `22023` or `42501` before consulting the access method. A complete list of available tablespaces cannot identify the current default.

Two additional source checks precede destination lookup. A SELECT without a FROM clause or outer scope cannot bind a bare column. A closed path can exclude a FROM relation. `InputError.excludes` proves these errors prevent a SELECT derivation for every agreeing catalog. For a vacant ordinary destination, alias count and ON COMMIT checks precede CREATE permissions. Resolving a written tablespace can also fail.

## Prepared statements before placement

[DestinationExecution](../SQLean/DestinationExecution.lean) accepts a complete `preparedState` alongside `tables: []`, `tableNamespace` and optional `tableStorage`. The plans in this registration must be standalone SELECT projections. To assert that the registry is empty, supply `"preparedState":{"statements":[]}`.

For example, suppose `witness_1` is the zero-parameter plan above. The following commands use the same registry.

```sql
CREATE TABLE IF NOT EXISTS t AS EXECUTE unknown_plan;
EXPLAIN CREATE TABLE u AS EXECUTE witness_1(1/0);
```

The first statement skips creation if `t` exists, otherwise a free destination gives `26000`. The second can produce a plan for a free `u` because PostgreSQL consumes no operands for this signature. For a one-integer signature, division by zero instead gives `22012` even for plain EXPLAIN.

* `syntax_blocks` rules out a valid transition for incorrect arity or a DEFAULT in the first consumed slot.
* `Obstruction.excludes` covers missing plans and value evaluation errors for every completion with the same registry and a vacant destination.
* `Bound.plan` constructs the physical planning witness independently of placement defaults for an empty source catalog.

[The differential replay](../scripts/check_destination_execution_cli.py) checks 55 commands against five registry and namespace snapshots. Of 275 previously deferred cases, 25 now produce plans or unchanged catalogs and 204 report errors. The 46 actual creations still need physical state.

When full placement facts are present, contextual integer and Boolean inputs can be stored as concrete values. The [input checker](../SQLean/SelectContract/LiteralInput.lean) returns the parsed signed integer as well as checking its width. A separate 33-case replay compares stored rows and descriptors for decimal, hexadecimal, binary, octal and Boolean inputs, including each signed integer width's minimum.

Twelve additional EXPLAIN checks exercise input conversion before placement. PostgreSQL accepts vertical tabs and form feeds around these integer and Boolean inputs. For an integer parameter it reports `22P02` for `2147483649x` but `22003` for `2147483650x`. In the latter, overflow is known before the last digit is accumulated. In the former, trailing syntax must be checked before the final range test. These checks are separate from the stored-row counts.

## Registering a new destination

[DestinationRegistration](../SQLean/DestinationRegistration.lean) checks a SELECT of literals, a zero-column SELECT or a prepared SELECT with literal or parameter targets. Supply an empty `tables` list and the following facts from the same session.

| Input | Facts used |
| --- | --- |
| `tableNamespace` | Complete relation and type names for the listed schemas, effective creation rights and search path |
| `schemaState` | Current and session users, roles and the complete namespace list |
| `executeIntoState` | Active temporary schema, database, effective tablespaces, access methods and other prepared names |
| `preparedState` | Optional prepared SELECT registry, empty when absent |

The checker projects the destination relation, row type and array type from the namespace inventory. The actor comes from `schemaState.currentUser`. Privileges already include any superuser rights. The proofs `occupancy`, `row_type` and `array_type` establish that the projected lookups agree with the input. The existing materialization contracts check query typing, parameter evaluation, placement, rows and the resulting store.

An occupied name can bypass the prepared lookup. With a vacant target and a missing prepared name, the result is `26000`. A zero-parameter statement ignores written arguments. When a parameter is consumed, a top-level DEFAULT is rejected with `42601`. [The parameter checker](../SQLean/PreparedContract/Checker.lean) proves that no valid consumed list contains that marker.

On creation, `outputTableNamespace` extends the original inventory with one relation and two type names. `createdStores` contains that store’s owner, descriptor, rows and optional materialized view definition. `outputTablePlacement` reports persistence, access method, tablespace, options and transaction-end behavior. Skipped commands and plain EXPLAIN preserve the catalog. The result describes the session before ON COMMIT actions. Existing source tables, refresh dependencies, collisions with other type names and unknown temporary placement can require a full registration.

[The registration comparison](../scripts/check_destination_registration_cli.py) replays 92 grammar pairs and 30 additional commands with free targets, limited permissions and occupied names. Two prepared signatures each exercise 34 commands. All 434 observations were previously deferred. The new results include 171 successes, with 115 new stores, and 259 errors. Four REFRESH requests remain open because names alone cannot identify a materialized view or prove its refresh conditions. Seven separate controls check incomplete and inconsistent inputs.

## What the proofs exclude

`DestinationPrerequisites.excess_excludes` inverts a SELECT derivation with an empty target list and excludes nonempty aliases for an unguarded creation. `PreparedMaterialization.placement_obligations` extracts the physical requirements of successful placement. `QueryMaterialization.obstructed_destination` excludes execution of an unguarded permanent or unlogged destination with ON COMMIT, and of an unguarded destination carrying an unknown bare flag under the stock heap assumptions. Planning alone skips these physical checks. An occupied IF NOT EXISTS target can also skip creation. `DestinationPrerequisites.Report.excludes` links either compact diagnosis to the absence of the corresponding execution certificate in every registered state. These exclusions do not select the first SQLSTATE across all catalogs.

`scripts/check_destination_prerequisites_cli.py` pins 92 grammar pairs from the PostgreSQL 16.15 probes. Seven have structural exclusions. An empty table inventory excludes four more because the refresh targets are absent. The other 81 need registration. Eleven additional controls compare guarded creation, planning and EXPLAIN ANALYZE in occupied and vacant namespaces. The local comparison executes both SQL spellings in isolated contexts, checking success and failure for all 85 structurally possible pairs, including the four refreshes when a matching view is supplied. It covers namespace absence and collisions, permission precedence, nondefault heap aliases and tablespaces, prepared snapshots, concurrent refresh with and without a suitable index, plan-only output, persisted rows and temporary placement. Runtime changes to source data, concurrent DDL, event triggers and transaction-end actions remain external.
