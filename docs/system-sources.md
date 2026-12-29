# Querying stock system relations and views

With an explicit empty table list, a query can still read PostgreSQL
system relations. The [system source rules](../SQLean/SelectContract/SystemSources.lean)
apply when the remaining obligation is a system catalog or view snapshot.
For example, the following query needs both a view descriptor and a
domain definition.

```sql
SELECT table_name, column_name, is_identity
FROM information_schema.columns
WHERE table_name = 'itest6'
ORDER BY ordinal_position;
```

The first two columns have SQL type `information_schema.sql_identifier`.
The third has SQL type `information_schema.yes_or_no`. The wire descriptor
shows `name`, `name` and `varchar(3)`. The report preserves the SQL types
in `sqlOutputTypes`, the wire types in `outputColumns`, and the collation
of each field in `outputCollations`. These results do not require any
rows for the named table.

## Catalog assumptions and evidence

The projection requires the stock PostgreSQL 16.15 UTF8 descriptors and
search path, with no interfering objects. Additional bindings, a nonempty
table inventory or a resource override disable this rule. Each
`systemSource` report records the previous obligation, the analysis
rule and the system ranges used as premises. Each range includes its
schema, name, relation kind and complete ordered fields with their type
OIDs, nullability and collations.

The Lean certificate ties the query to the original statement and requires
every external range in the projection to resolve. The
`Certificate.agreement` theorem lets a different catalog supply the same
range descriptors when its lookups agree at all required names. Routine,
operator and type visibility remain separate assumptions. Range collection
alone cannot decide a query. The [query rules](../SQLean/InitialCatalog/SystemRelations.lean)
check physical fields, aliases, expressions and domain outputs.
An invalid result requires a witnessed failure during query analysis,
including a missing routine, type, collation or regclass input.
A view can use a failure in its defining query. Success of that query
alone leaves view registration open.

## Evidence from PostgreSQL 16.15

The [replay](../scripts/check_system_sources_cli.py) covers 64 SELECT
statements and two view definitions in the upstream corpus. It checks
both spellings against native analysis and compares all 315 live
attributes of the 17 referenced system relations. The 51 successful
queries comprise 37 physical column analyses and 14 domain projections.
Seven routine lookups fail with `42883`, four object lookups with
`42704` and four relation lookups with `42P01`.

The replay uses Parse and Describe for SELECT, then creates temporary
views inside rolled-back transactions to compare type modifiers, domain
OIDs and collations without executing the queries. It submits the two
view definitions inside rolled-back transactions so that PostgreSQL
actually transforms their queries. A control registers a previously
missing function and observes that the same call can now bind. Separate
controls exercise richer contexts and shadowing.
