# Guarded tables, text search edits and collation copies

The [definition checker](../SQLean/InitialCatalog/DefinitionLookup.lean)
can resolve a pending declaration when given `{"tables":[]}` with an
optional empty `rawModeVariables` list. A table list alone cannot
establish the status of every schema, type, index or view. The checker
records the additional premises in `externalConditions` and reports the
judgment under `definitionLookup`. The original obligation remains in
`staticContract`. Richer snapshots use their own catalog facts.

## Guarded table placement

The assumed PostgreSQL 16.15 database has empty public and temporary
namespaces, stock catalog objects, methods and tablespaces, and a
bootstrap owner with CREATE and TEMP privileges. The destination of
each declaration is vacant. For example, the following two statements
run independently.

```sql
CREATE TEMP TABLE IF NOT EXISTS audit_temp ();
CREATE TABLE IF NOT EXISTS child PARTITION OF no_parent DEFAULT USING no_method;
```

The first statement creates an empty heap in the session's temporary
schema. The registration reports the logical schema, name, persistence,
columns and ON COMMIT action. A successful creation requires both the
new table entry and the new storage row. The second statement fails
with `42P01` at parent lookup, before checking the access method. An
ON COMMIT clause on a permanent partition fails earlier with `42P16`.
For an ordinary table with LIKE, the server opens the source during
transformation, before ON COMMIT. Thus a missing LIKE source still
gives `42P01` in that case. An existing view named `child` can instead make the guard skip the
operation.

The rule uses the [storage judgment](../SQLean/DDLContract/TableStorage.lean)
for unqualified IF NOT EXISTS declarations with no declared columns,
ordinary constraints or partition key. It also covers missing LIKE,
INHERITS and OF sources. An unsupported storage transition stays open.

## Target lookup

The following commands illustrate the distinction between a text
search configuration and a dictionary in a missing schema.

```sql
ALTER TEXT SEARCH CONFIGURATION absent.cfg ALTER MAPPING FOR word WITH absent.d;
ALTER TEXT SEARCH DICTIONARY absent.d (Accept=true);
CREATE COLLATION IF NOT EXISTS echo FROM absent.original;
```

Configuration lookup reports `42704` for the entire missing target.
Dictionary lookup reports `3F000` for the missing schema. The same
schema error applies to a dictionary named in a mapping after the
configuration has been found. An absent source schema for CREATE
COLLATION FROM also yields `3F000` with a vacant destination.

The [native replay](../scripts/check_definition_lookup_cli.py) compares
32 table declarations, 25 text search edits and two collation copies
under the stated premises. It checks both SQL spellings, both assurance
levels, the actual heap metadata for eight successful declarations
and the SQLSTATE for all 51 failures. It also compares the 96 decisions
by this rule among 195 further variants, plus 16 explicit controls for
source lookup, placement and error order. For ON COMMIT DROP it verifies
the new temporary heap in an isolated session, commits the transaction
and checks that the heap is gone. The [text search state replay](../scripts/check_text_search_cli.py)
also checks name resolution with explicit dictionaries and configurations.
