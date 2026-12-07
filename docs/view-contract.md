# PostgreSQL regular view definitions

The `sqlean-pg16-view-v0.1` profile handles ordinary persistent `CREATE VIEW [schema.]name [(column, ...)] AS query` and single-target `DROP VIEW [IF EXISTS] [schema.]name [CASCADE | RESTRICT]`. The typed AST preserves the alias list, query, target components and drop flags. Ordinary CREATE, DROP, checked validation and syntax assurance all use the public typed parser. SQLite view DDL has a separate grammar and is outside this profile. [AST](../SQLean/AdvancedSyntax.lean) · [Parser](../SQLean/AdvancedParser.lean)

A creation certificate includes a parameter-free SELECT derivation against the supplied base-table catalog. Aliases rename a prefix of the SELECT output. Remaining columns keep PostgreSQL's derived labels. The resulting descriptor must have unique names, determinate collations for collatable columns and at most 1,600 attributes. A single unnamed expression can produce a column named `?column?`. Two unnamed expressions with that same label require aliases. The returned `viewColumns` preserve types, type modifiers and collations. They report catalog nullability because PostgreSQL regular view attributes have no declared NOT NULL constraint. The underlying query derivation retains its expression nullability. [Independent rules](../SQLean/ViewContract/Spec.lean) · [Checker](../SQLean/ViewContract/Checker.lean)

Use `--schema` to supply separate `tables` and `views` arrays. Each existing regular view has a name and an optional schema. Omitting its schema denotes `public`. For this profile, legacy base tables without a schema also belong to public. Unqualified names resolve in public, and tables in other schemas require `exposeUnqualified: false`. The supplied snapshot must identify key indexes. View names must be distinct and disjoint from table and index names.

```json
{"tables": [{"name": "t", "columns": [{"name": "id", "type": "int"}]}],
 "views": [{"schema": "reporting", "name": "old_view"}]}
```

```sh
lake exe sqlean --assurance contract --schema schema.json 'CREATE VIEW reporting.ids(key) AS SELECT id FROM t'
lake exe sqlean --assurance checked --schema schema.json 'DROP VIEW IF EXISTS reporting.old_view'
```

Both commands return an empty statement result descriptor. `outputViews` is the successor view-name inventory. A DROP of a base table or key index fails even when IF EXISTS is set. Dropping an absent target succeeds with IF EXISTS. The catalog-only compatibility API directs callers to the view contract because it cannot express the separate view inventory.

The profile assumes the named schemas exist, referenced names resolve exactly as declared, and no unregistered types, relations, indexes, temporary objects or system names conflict. Existing view definitions and dependencies are external. The drop rules assume the target has no dependent objects, including for CASCADE. Definitions that need to read existing views require additional row descriptors. The single-target drop profile leaves dependencies and concurrent changes to the caller.

## Replacement, recursive and temporary views

The `sqlean-pg16-view-definition-v0.1` contract handles `OR REPLACE`, temporary views, `RECURSIVE`, storage options and `WITH [LOCAL | CASCADED] CHECK OPTION`. A recursive definition constructs the recursive CTE and outer projection specified by PostgreSQL’s grammar action. Replacing a view preserves the existing column names, types, type modifiers and collations in their original order. New columns can follow that prefix. A successful result exposes the target namespace, replacement status, stored options and view attributes. [Definition rules](../SQLean/ViewDefinitionContract/Spec.lean)

The `viewDefinitions` field supplies existing attribute descriptors, effective ownership, the session’s temporary namespace and permission to create temporary relations. Supplying it also selects this contract for plain `CREATE VIEW`. Use the physical temporary namespace name when a query reads an existing temporary table or view. The `tableNamespace` snapshot supplies the creation schema, search path, CREATE privileges and occupied names. With these omitted, the default inventory uses the declared base tables and view names, public and the session’s temporary namespace.

```json
{"tables": [],
 "viewDefinitions": {
   "temporarySchema": "pg_temp", "canCreateTemporary": true,
   "views": [{"schema": "public", "name": "v", "owned": true,
              "columns": [{"name": "i", "type": "integer", "collation": null}]}]}}
```

```sh
lake exe sqlean --assurance contract --schema schema.json 'CREATE OR REPLACE VIEW v AS SELECT 1 AS i, 2 AS j'
```

The native gate compares descriptors, `pg_class.reloptions`, persistence and PostgreSQL error codes for original and canonical SQL. It queries a recursive view, inserts through a local check option and observes SQLSTATE `44000` when a row violates the view predicate. Its replacement controls change an existing column’s name, type, type modifier or collation. General source queries, automatic updatability involving catalog-dependent expressions, and read access to views without supplied descriptors remain coverage boundaries. [PostgreSQL integration checks](../scripts/check_view_definitions_cli.py)

## TPC-H Q15

The CLI gate exercises the two unchanged normalized PostgreSQL registry strings `benchbase:tpch:Q15:createview_stmt` and `benchbase:tpch:Q15:dropview_stmt` through typed parsing and rendering. The stored CREATE template contains numbered date placeholders. PostgreSQL rejects those placeholders in a stored view. The native test performs a separate benchmark-style date substitution, creates the view from original and canonical SQL, and checks its two attribute names. The static certificate for the stored DROP template uses an explicit view inventory containing `revenue0`. [Registered benchmark templates](../fixtures/external_postgresql/benchbase.jsonl) · [Native and CLI gate](../scripts/check_view_cli.py)

The same gate compares six original/canonical definitions with PostgreSQL's `pg_attribute` and `pg_collation` descriptors. Seven native rejection cases cover conflicting names and object kinds, excess aliases, duplicate columns, parameters and missing targets. [Lean tests](../Tests/ViewContract.lean)
