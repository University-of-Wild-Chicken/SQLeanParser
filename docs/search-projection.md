# Text search projections

Consider a SELECT with two configuration lookups.

```sql
SELECT ts_headline('testcfg', 'news', to_tsquery('hunspell_tst', 'fox'));
```

PostgreSQL analyzes the inner call first. It converts `hunspell_tst` to
`regconfig` for `to_tsquery`, then converts `testcfg` for `ts_headline`.
Both objects must be visible. A dictionary with either name cannot
satisfy the corresponding configuration lookup.

## Contract

The [Lean contract](../SQLean/SelectContract/SearchProjection.lean)
covers a single projected call, optionally aliased, without a FROM clause
or other query modifiers. It accepts two string literals for `ts_lexize`,
`to_tsvector`, `to_tsquery`, `plainto_tsquery`, `phraseto_tsquery` and
`websearch_to_tsquery`. The three-argument `ts_headline` form above
requires a nested call returning `tsquery`. Functions can be explicitly
qualified with `pg_catalog`. Object inputs use simple unquoted names.
Quoted or qualified object names and numeric OID input remain outside
this rule.

With `{"tables":[]}`, the checker reports a conditional `valid`
result. Its `select-text-search` contract retains the ordered
`searchInputs`, `columnIfBound` and `collationIfBound`. The
[Lean binding](../SQLean/SelectContract/SearchBinding.lean) constructs
one example inventory in `staticContract.binding`. It lists each
non-stock name once per object kind, even when the query uses it twice.

`Binding.transfer` proves that the same descriptor follows for any
inventory satisfying the lookups. `Binding.necessary` shows that
each lookup is needed for a successful analysis in this model.
To check a specific inventory, supply it as `textSearchState`. For
the example above both names are visible in the following snapshot.

```json
{
  "tables": [],
  "textSearchState": {
    "database": "postgres",
    "namespaces": ["public"],
    "searchPath": ["public"],
    "dictionaries": [],
    "configurations": [
      {"id": ["public", "hunspell_tst"], "owned": true, "tokens": [], "mappings": []},
      {"id": ["public", "testcfg"], "owned": true, "tokens": [], "mappings": []}
    ],
    "stopLists": [],
    "synonymFiles": []
  }
}
```

The effective path begins with the implicit stock `pg_catalog`.
Supply the remaining searchable namespaces in lookup order, excluding
temporary and inaccessible namespaces. The inventory must include every
visible non-system dictionary and configuration. The rule assumes
PostgreSQL 16.15 stock functions, input types, UTF8 and default
collation, with no competing overloads or hooks. The only optional
extra field in this profile is an empty `rawModeVariables` array.

With this snapshot the result is one non-nullable `text` column named
`ts_headline` with default collation. Removing either configuration
produces `select.missing_search_input`. The earlier
[stock input checker](stock-call-inputs.md) also handles absence when
it can establish a missing input independently. The positive profile
is `sqlean-pg16-search-projection-v0.1`.

`Prepared.unique` proves that the typed projection fixes its required
keys and output descriptor. `Prepared.analysis_iff` characterizes
analysis in the model by the presence of every required key and equality
of the descriptor. The certificate covers analysis only. Executing a
dictionary, interpreting a query string or reading files can still fail.

## PostgreSQL 16.15 replay

The [test](../scripts/check_search_projection_cli.py) checks 151 accepted
upstream queries in source and canonical form. All 151 fail Parse with
`42704` in a fresh catalog. Adding nine dictionaries and five
configurations lets every query pass Parse and Describe. The test
compares the column name, type OID and type modifier. A temporary view
exposes the collation OID without executing the SELECT. Nullability
comes from the Lean signatures. Controls exercise independent missing
inner and outer configurations, hidden objects, the wrong object kind,
aliases, case folding, malformed inventories and competing routines.
