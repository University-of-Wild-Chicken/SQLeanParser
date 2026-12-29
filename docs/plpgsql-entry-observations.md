# Observed inputs at PL/pgSQL entry

The [entry checker](../SQLean/PLpgSQL/EntryFacts.lean) recognizes a body from its typed program and declaration. It preserves the original diagnostic when a caller supplies only `{"tables":[]}`. The `staticContract` names the plan, the reached stage and the facts needed to continue. To specialize one of these judgments, add a `plpgsqlEntry` object. The result under `entryObservation` assumes successful compilation and the listed conditions.

| Kind | Facts supplied by the caller | Result |
| --- | --- | --- |
| `view-sequence` | Effective permission to create and the occupied names among the targets | Check the views in order. A collision rolls the whole call back. Successful calls report the query constants and population flags. |
| `self-comment` | The visible zero-argument routine is this definition, plus the effective owner flag | Permission error or the comment and local product |
| `rewrite-check` | Successful execution of the supplied command and the actual relfilenodes for the argument OID on both sides | True for a changed file, false for an unchanged file, NULL for a missing observation |
| `full-join-return` | Two visible ordinary tables with complete lists of non-null int4 keys | Ordered FULL JOIN rows, with duplicate matches preserved and the unmatched side null |
| `protected-call` | Missing, completed or division-by-zero result for a reached zero-argument call | The normal or caught branch's return value |
| `strict-backend-call` | Stock strict function and a null pid | SQL NULL without invoking the backend operation |
| `extension-entry` | An existing installation of the requested extension | The first unguarded CREATE fails with 42710. Later installation commands remain outside this judgment. |
| `named-lookup` | A closed negative lookup or a matching integer identity function | An unresolved-function error or the integer supplied by name |
| `xpath-text` | Stock XML support and the server encoding | Evaluation on UTF8 or the early return on LATIN1 |

For example, this input describes an evaluation of the ordered join in `truncate.sql`.

```json
{"tables": [], "plpgsqlEntry": {
  "left": "truncprim", "right": "truncpart", "key": "a",
  "leftKeys": [1, 1], "rightKeys": [1, 2]
}}
```

The result contains two matches on 1 and an unmatched right row on 2. An empty list denotes an empty table. A null list denotes a missing table. All comparisons assume the effective search path and the supplied privileges. Capturing an executed command's outcome does not establish that every command text is safe or succeeds.

The [paired gate](../scripts/check_plpgsql_entry_facts_cli.py) pins nine source and canonical pairs, checks 50 concrete observations and includes 18 open cases and 70 controls. It uses a private PostgreSQL 16.15 cluster. For the extension case the native test checks only the first CREATE against an installed extension. For the strict call it uses SQL NULL exclusively. The [direct source replay](../scripts/check_plpgsql_source_bodies.py) separately requires every deferred direct PL/pgSQL program to have a conditional judgment in both assurance modes and both spellings. The two psql templates have their own expansion checks.
