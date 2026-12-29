# Text search after PostgreSQL 16.15 initialization

The parser can check a single text search command against a freshly initialized
UTF8 database. The bootstrap superuser has an empty `public` schema. Lookups
search `pg_catalog` before `public`, while unqualified creation targets
`public`. Stock dictionaries, their files, handler symbols, descriptions
and parser token types must be present. The parser reads no live catalog.

## Try a mapping change

Run these commands from a built checkout. They only send SQL to SQLean.

```sh
echo 'ALTER TEXT SEARCH CONFIGURATION english ADD MAPPING FOR word WITH simple;' |
  .lake/build/bin/sqlean --assurance contract
echo 'ALTER TEXT SEARCH CONFIGURATION english ALTER MAPPING FOR word REPLACE english_stem WITH simple;' |
  .lake/build/bin/sqlean --assurance checked
```

The first command reports `postgresql.23505`. The configuration already
maps `word`. The second command succeeds. Inspect
`initialTextSearch.before` and `initialTextSearch.after` for the ordered
chains. A failed change leaves the chains intact. The checker resolves
tokens and dictionaries before attempting insertion. For instance, using a
missing dictionary with `word` gives `42704`. Using the quoted token
`"Word"` with that dictionary gives `22023` first.

## Try creation and comments

```sh
echo 'CREATE TEXT SEARCH DICTIONARY public.probe (template=pg_catalog.snowball,stopwords=french, language=hindi);' |
  .lake/build/bin/sqlean --postgres-typed
echo 'COMMENT ON TEXT SEARCH DICTIONARY yiddish_stem IS NULL;' |
  .lake/build/bin/sqlean --assurance contract
```

With `--postgres-typed`, read `statements[0].static.initialTextSearch`.
The new dictionary uses the existing Snowball template. The row projection
uses 16384 as a symbolic fresh OID. PostgreSQL can allocate a different
number. The second example removes the existing description at its original
object address. For a successful mapping or comment, `catalogUnchanged`
compares only the modeled values before and after the operation.

The default input and a schema file containing only `{"tables":[]}` both
enable the stock checks. Supply the latter with `--schema FILE`. A caller's
custom object inventory takes precedence, even if incomplete. When a stock
check resolves a previously unsupported command, `priorDiagnostic` preserves
the original reason. Any existing `staticContract` retains its prerequisites.

## Scope of the derivations

* [Mapping edits and comments](../SQLean/InitialCatalog/SearchStock.lean)
  use the 29 installed configurations and dictionaries, 23 parser token
  types and 19 initially mapped types per configuration. Hindi and Russian
  use the English stemmer for three ASCII token types.
* [Template and dictionary creation](../SQLean/InitialCatalog/SnowballCreate.lean)
  checks handler identities, option order, the 28 installed languages,
  Porter and the 15 stock stop lists.
* [C routine registration](../SQLean/InitialCatalog/SnowballHandler.lean)
  checks the strict `dsnowball_init` and `dsnowball_lexize` signatures
  and the exact symbols in `$libdir/dict_snowball`. The certificate
  describes registration. It makes no claim about stemming results.

The [native comparison](corpus/typed-coverage-v0.37/2026-12-27-snowball/README.md)
rolls back **each** command separately. In particular, the first
`SET search_path` in the installation file has no effect on the next
example. Sequential bootstrap execution would require a different starting
state and propagation of each preceding change.
