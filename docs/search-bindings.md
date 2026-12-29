# Text search declarations and edits

```sql
CREATE TEXT SEARCH CONFIGURATION en (COPY = pg_catalog.english);
ALTER TEXT SEARCH CONFIGURATION en ADD MAPPING FOR word WITH simple;
```

An English configuration already maps `word` to `english_stem`. A second
mapping for that token conflicts with the existing key (`23505`). A
configuration created with the default parser and no mappings would
accept the same edit. An absent target raises `42704`.

## Catalog assumptions

The [Lean checker](../SQLean/SearchDefinitionContract/Bindings.lean)
considers each command independently when the input is `{"tables":[]}`
with an optional empty `rawModeVariables` array. The top-level decision
requires the stated `externalConditions`. The `staticContract` field keeps
the original prerequisites. The `searchBinding` field records the resolved
catalog row or both states of an edit, with a SQLSTATE for failures.
An explicit `searchDefinitionState` or `textSearchState` takes priority.

### Registration

The target user schema exists and is empty. The bootstrap superuser
runs the command in the UTF8 database `postgres`. Lookup sees
`pg_catalog` before `public`. The
[declaration rules](../SQLean/SearchDefinitionContract/Spec.lean)
resolve method signatures, required handlers and parent identities.
A configuration with a parser alone has no mappings. COPY preserves
the token numbers, dictionary OIDs and sequence numbers of the selected
English or simple configuration. The output uses 16384 to represent
a fresh OID. The native check normalizes only this newly allocated OID.

The compact registration inventory includes only the target schema,
`pg_catalog` and `public`. This can change the first error for a
qualified handler. For example, `CREATE TEXT SEARCH TEMPLATE s
(LEXIZE = information_schema.unverified)` reports an unknown schema
(`3F000`) in this inventory. A fresh PostgreSQL 16.15 database includes
`information_schema` and reports an unknown function (`42883`).
The [initial input checks](../scripts/check_initial_type_inputs_cli.py)
preserve both results for the source and canonical SQL.

The [sample dictionary initialization rules](../SQLean/InitialCatalog/Objects.lean)
use the PostgreSQL 16.15 Ispell, Hunspell, synonym and thesaurus files.
The pairing of dictionary and affix flag encodings matters. Three
incompatible pairs in the sample fail with `F0000`. A quoted option
such as `"DictFile"` retains its case and can fail with `22023`.

### Editing an existing object

The [edit checker](../SQLean/TextSearchContract/Checker.lean) uses the
default parser's 23 token types and an owned public target. The mapping
fixture starts from English and assigns `hword_part` to three public
dictionaries in order, so REPLACE changes a real chain. Six user
dictionaries use the simple template for this mapping-only test.
The checker deduplicates requested tokens and validates their names
before a DROP. Even IF EXISTS rejects an unknown token.

Dictionary edits start separately from the installed synonym example
or from the unmodified `dict_int` and `dict_xsyn` 1.0 dictionaries. The
bounded `maxlen` rule checks the leading integer and preserves the
scanner spelling of the numeric option. The extended synonym rules use
the installed `xsyn_sample.rules` and four Boolean settings. Failed
edits leave the input unchanged. Unmodeled files, dictionary names and
initializers can still defer.

## Verification

The [native replay](../scripts/check_search_bindings_cli.py) checks
42 declarations and 31 edits from upstream. PostgreSQL accepted 55 and
rejected 18 under these hypotheses. Four generated DROP MAPPING scripts
are checked separately. The gate verifies the sample files, compares
both SQL spellings and checks the catalog after each isolated command.
It checks user dictionary dependencies as well as the ordered mappings.
It does not exercise tokenization or stemming.

```sh
python3 scripts/check_search_bindings_cli.py --binary .lake/build/bin/sqlean --local-bin "$PG_BIN"
```
