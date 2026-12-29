# External routine registration

```sql
CREATE FUNCTION my_cmp(int, int) RETURNS int
LANGUAGE internal IMMUTABLE AS 'btint4cmp'
```

The link name in this declaration refers to a symbol in the PostgreSQL
binary. The validator can check it without calling the function. An
ordinary table inventory cannot establish the symbol's availability.

With an explicit empty table list, the
[conditional checker](../SQLean/LanguageRoutineContract/ExternalActions.lean)
reports the required language and link information in `languageAction`.
It uses the PostgreSQL 16.15 stock type and language identities, a fresh
routine name in public, the bootstrap superuser, and enabled body checks.
A missing language can prevent registration before a missing argument
type or transform is considered. The result can change if a language
handler or shared library is installed.

On success the `registration` field contains the routine row. For a
new shell return type, the result identifies the schema and name,
marks the type undefined, and leaves OID allocation to PostgreSQL.
The shell-array case with release-specific lookup behavior stays
outside this rule. On rejection the row is null and the diagnostic
gives the SQLSTATE. The Lean certificate ties the registered source
and binary to the declaration and language. A refusal excludes success
for that same validation call.

| Language | Valid | Invalid |
| --- | ---: | ---: |
| internal | 17 | 23 |
| C | 3 | 2 |
| plperl or plperlu | 0 | 22 |
| plpython3u | 0 | 13 |
| plsample | 0 | 3 |

The [83-declaration replay](../scripts/check_external_actions_cli.py)
checks the source and canonical SQL against the
[pinned registration observations](../scripts/check_initial_language_creation_cli.py).
It compares the actual pg_proc row, including all 13 shell result
identities, or the native error. Each trial rolls back. The gate checks
registration only. It never invokes these functions or certifies their
calling conventions, language semantics or loader side effects.

```sh
python3 scripts/check_external_actions_cli.py --binary .lake/build/bin/sqlean \
  --local-bin "$PG_BIN" --report-json .lake/external-actions.json
```
