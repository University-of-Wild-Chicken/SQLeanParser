# Mutations inside SQL and PL/pgSQL bodies

This probe measures typed syntax on 108 fixed statements. It does not
score static validity or estimate coverage outside this sample. The two
parsers receive the source and then the canonical SQL of each success.
The report records both binary hashes before replay and verifies them
again at the end.

The 16 writes combine UPDATE or INSERT ON CONFLICT DO UPDATE with four
assignment forms. Each returns two scalar fields directly or through a
data-modifying CTE with an explicit column alias list. The forms are
whole columns, separate subfields, a grouped ROW and a grouped subquery.
The nested targets include a composite field and a field of an array
element. Two read controls use a plain SELECT and a read-only CTE.

Every body appears in all six contexts. PostgreSQL 16.15 accepts and
executes all 108 source statements in a private cluster. The probe
runs each function, captures the DO block's local values and verifies
the pair (2, 3), the destination composite fields and array bounds.
Reads must leave the row unchanged. Each spelling runs under a private
non-superuser role with forced rollback. Only spellings matching the
reviewed digests can reach the server.

| Context | Typed reads / 2 | Typed direct writes / 8 | Typed modifying CTEs / 8 |
| --- | ---: | ---: | ---: |
| Direct SQL | 2 | 8 | 8 |
| SQL function, BEGIN ATOMIC | 2 | 8 | 8 |
| SQL function, quoted body | 2 | 8 | 8 |
| PL/pgSQL function, RETURN QUERY | 2 | 0 | 0 |
| PL/pgSQL function, INTO STRICT | 2 | 5 | 0 |
| PL/pgSQL DO, INTO STRICT | 2 | 5 | 0 |

Both parsers produce typed trees for 70 cases and return
`typed-unavailable` for 38. All 38 are native-valid PL/pgSQL inputs.
The three direct writes missing in each INTO context use field or
grouped targets in the conflict action. All four UPDATE forms and the
whole-column upsert work in those contexts.

The probe compares the embedded command to its direct SQL tree,
checks stable canonical rendering and repeats the native observation
for all 70 typed cases per parser. Of these, 58 reproduce the exact
AST. The other 12 are quoted SQL functions with a separate stored copy
of the original AS text. For each one, the probe verifies the original
string and its replacement by the direct command's canonical SQL.
Every other AST field must remain equal. The report keeps these cases
separate from the exact round-trip count.

Run from this directory in the repository with the PostgreSQL test
dependencies installed.

```bash
python3 probe.py --prior /path/to/prior --first /path/to/first \
  --local-bin /path/to/postgresql/16/bin --output results.json
```
