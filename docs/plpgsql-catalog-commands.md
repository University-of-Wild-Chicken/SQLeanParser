# Partition commands, index removal and temporary PL/pgSQL objects

Nine PostgreSQL 16.15 source bodies gain conditional judgments on the explicit empty application catalog. Eight are functions and one is a DO block. Each keeps its prior `unsupported` status and diagnostic on `{"tables":[]}`. Its `staticContract` identifies the additional facts needed for an execution judgment. The typed script continues to report routine installation and inline compilation separately. The source locations below are relative to `src/test/regress/sql/`.

| Source | Contract and execution inputs | Result under those inputs |
| --- | --- | --- |
| `alter_table.sql:2958`, `create_table.sql:690` | `partition-block` with the parent as the only catalog table, `triggerInvocation`, `triggerBinding`, `triggerDepth` 1, `triggerPartition` and `tableNamespace` | An open parent prevents ATTACH or direct PARTITION OF (55006). A separate CREATE can fail earlier if its name is occupied (42P07). |
| `create_index.sql:1005,1018` | `partition-tree` with `routineInvocationArguments` and `plpgsqlPartitionTree` | A CTAS snapshot or the ordered comparison rows. Errors cover a NULL identifier (22004), missing relation (42P01) and duplicate destination (42P07). |
| `matview.sql:236` | `stored-index-drop` with an empty argument list and `objectDropState` in a transaction | A Boolean return and removed addresses, or an object lookup or dependency failure. The native matrix includes wrong kind (42809) and an index owned by a constraint (2BP01). |
| `plancache.sql:59,146` | `temporary-plan` with `routineInvocationArguments` and `plpgsqlTemporary` | A checked integer sum or recreated temporary table and view, with the loop notice values. Failure cases include narrowing overflow (22003), duplicate object (42P07) and a view where DROP TABLE expects a table (42809). |
| `temp.sql:106` | `temporary-check` with `plpgsqlTemporary` and `plpgsqlGeneratedCheck` | The actual formatted CHECK is reparsed before confirming temporary creation with ON COMMIT DROP or a name collision (42P07). |
| `transactions.sql:416` | `temporary-insert` with an empty argument list, `plpgsqlTemporary` and `plpgsqlTemporaryCallee` | A name collision (42P07), no matching function (42883), or division by zero (22012) inside the resolved `invert(float8)` from line 413. |

The trigger certificate checks an enabled BEFORE INSERT statement trigger on a public, permanent, single-key int4 list parent without children. The namespace covers the parent and any same-named child candidate with their row and array types. In the two-command case the first CREATE has a schema transition certificate or its own duplicate error. The Lean determinism result excludes conflicting first errors. The native replay includes zero-row inserts and verifies rollback of a child created before ATTACH fails.

All other contracts above use `tables: []` and the relevant scoped input. A partition snapshot has at most 256 parent-before-child nodes. Each gives `parentOid` (zero for a root) and a `row` with `oid`, `relname`, `relfilenode`, `relkind` and `reltoastrelid`. The catalog covers public ordinary and partitioned tables and indexes with no other visible matches. A comparison also supplies the saved `log` with its name, ordered column descriptor and complete row bag. Lean proves membership for the tree traversal and sorted name join. Replacement OIDs do not break this join. Native comparisons cover nested partitions, standalone relations, quoted identifiers, TRUNCATE, index replacement and renamed leaves.

The stored index command uses the existing object removal contract. Its result applies to the function invocation. The enclosing concurrent refresh in the upstream example subsequently fails because it needs the dropped unique index. The test checks that separate failure and rollback. An absent-name-only `plpgsqlIndexLookup` continues to use its existing invocation rule.

A temporary namespace supplies `complete`, `publicEmpty`, `canCreate` and an ordered list of `relations` with names, kinds and optional view sources. The inventory describes ordinary owned tables and simple views, with no other dependencies or type conflicts. A sum invocation, for example, can use this schema.

```json
{"tables": [], "routineInvocationArguments": [4],
 "plpgsqlTemporary": {"complete": true, "publicEmpty": true, "canCreate": true, "relations": []}}
```

The sum proof bounds int8 accumulation and characterizes successful int4 assignment before DROP. The series rule removes dependent views, then binds fresh objects. Rows and notice values are compared as bags. The DO input gives the observed aggregate text of the random draws. The native replay reseeds the private generator, inspects the stored CHECK expression and checks disappearance after commit. The failed insert closes a routine and type lookup and checks the supplied reciprocal body. Its execution judgment ends at the first failure. A separate native control verifies savepoint rollback, continued use of the independent cursor and rejection of the failed cursor.

`scripts/check_plpgsql_catalog_commands_cli.py --local-bin PATH` uses an isolated 16.15 cluster and pins both source and canonical spellings. It covers 118 execution observations (64 successful and 54 failed), 18 empty-catalog observations and 125 controls, each through the contract, checked and typed-script interfaces. These 261 cases and the 48 Lean guards in `Tests/PLCatalogCommands.lean` measure examples separately from the nine conditional source judgments.
