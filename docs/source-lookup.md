# Wrapped query analysis with an empty supplied catalog

PostgreSQL transforms the source query of a command before it can open
a cursor, transfer rows or populate a destination. A missing target
inventory can leave the outer operation unresolved even when a closed
source must fail. For example, these statements both fail with
`42601` during analysis.

```sql
COPY (SELECT DISTINCT *) TO STDOUT;
WITH bad AS (SELECT 1 HAVING DEFAULT) DELETE FROM missing;
```

The first statement has no range table for star expansion. The second
uses DEFAULT outside an assignment. PostgreSQL analyzes the WITH binding
before looking for the relation named `missing`.

## Conditional rule

The [source checker](../SQLean/InitialCatalog/SourceLookup.lean) applies
to `{"tables":[]}` with an optional empty `rawModeVariables` array.
The result lists its assumptions in `externalConditions`. They include
stock PostgreSQL 16.15 privileges and options, an empty public schema and
no temporary objects, prepared commands or open portals. A supplied
session, additional inventory or parameter context takes precedence.

The checker reuses [Transfer.UtilityRejected](../SQLean/InitialCatalog/Transfer.lean)
for the whole statement. Its certificate retains the earlier obligation
and the first SQLSTATE. For COPY TO, STDIN and STDOUT both denote the
client stream. Lean proves that normalizing this spelling preserves
the endpoint check. The normalization leaves files and programs alone.

The rule checks destination and wrapper options before using a child
failure. It allows closed, nonrecursive SELECT bindings with valid
names and column counts. A missing source relation, invalid option,
conflicting cursor flags, duplicate WITH name or unknown target
expression can change the first failure. In these cases the previous
analysis remains in force. The CLI preserves any earlier `staticContract`
and records `sourceLookup.priorDiagnostic` alongside the wrapper kind,
analysis stage, SQLSTATE and failure detail. No rows or output catalog
are derived from a rejected source.

## Evidence

The [native replay](../scripts/check_source_lookup_cli.py) covers 41
previously deferred raw fixtures under the supplied assumptions.

| Command | Inputs |
| --- | ---: |
| CREATE TABLE AS and CREATE MATERIALIZED VIEW | 18 |
| COPY TO | 8 |
| DECLARE CURSOR | 7 |
| WITH on DELETE, EXPLAIN, PREPARE and CREATE VIEW | 8 |

For both source and canonical SQL, PostgreSQL 16.15 reports eight
unbound stars in `ExpandAllTables` and 33 misplaced defaults in
`transformExprRecurse`. The replay checks the typed trees and reviewed
text before issuing commands in an isolated database. It compares both
assurance levels and verifies the earlier report on two explicit
contexts. Ten variants exercise changed names, literals, stream
spellings and options. Eleven boundary cases protect competing errors
and prior decisions, including the existing cursor rejection for
`SELECT GROUP BY DEFAULT`.

The [query children replay](../scripts/check_initial_query_children_cli.py)
also checks the same wrappers in the initial database and examines
the COPY query through a no-transfer PostgreSQL bridge.
