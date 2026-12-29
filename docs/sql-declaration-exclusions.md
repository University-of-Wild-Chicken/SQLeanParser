# SQL declarations that cannot be registered

An explicit `{"tables":[]}` leaves language and object lookup open. Two
[previously conditional SQL declarations](sql-supplied-signatures.md)
can still be rejected for every possible completion of that catalog.

* [create_function_sql.sql, line 192](../fixtures/statement_families/sources/postgres/src/test/regress/sql/create_function_sql.sql#L192)
  supplies an `AS` body and an inline `RETURN` body together.
* [create_procedure.sql, line 239](../fixtures/statement_families/sources/postgres/src/test/regress/sql/create_procedure.sql#L239)
  puts `WINDOW` on a procedure. Whether its INSERT target exists makes
  no difference to that declaration error.

For example, put `{"tables":[]}` in `tables.json` and supply this statement
to `sqlean --assurance contract --schema tables.json`.

```sql
CREATE FUNCTION functest_S_xxx(x int) RETURNS int
    LANGUAGE SQL
    AS $$ SELECT x * 2 $$
    RETURN x * 3;
```

The response is `invalid` at `sql-creation`. The diagnostic code is
`postgresql.42P13`. The executable assurance level reports `rejected`.
Both include this `declarationExclusion` evidence.

```json
{
  "rule": "conflicting-bodies",
  "phase": "body-selection",
  "routine": "functest_s_xxx",
  "procedure": false,
  "asClauses": 1,
  "inlineBody": true
}
```

## Declaration order and assumptions

[The Lean checker](../SQLean/RoutineContract/SQLDeclarationExclusions.lean)
uses the existing ordered declaration-option judgment. A disallowed
procedure attribute yields `procedure-option` (42P13). Repeating a
nonrepeatable clause yields `duplicate-option` (42601). Only a declaration
whose options pass reaches body selection. There, mixing a quoted source
and an inline body yields `conflicting-bodies` (42P13). The proof shows
that the selected rule is unique and rules out registration for every
language state and every validator predicate. This also excludes a
statement certificate, even if the validator would accept all body text.

The rejection holds independently of catalog lookup. The reported SQLSTATE
identifies the failing rule if PostgreSQL reaches that phase. In the native
comparison, a role lacking CREATE on the target schema gets 42501 first.
After renaming the SQL language, the first declaration fails language
lookup with 42704 while the procedure still fails at WINDOW with 42P13.

A single `AS 'a', 'b'` has two strings within one clause. The language
name alone cannot settle that case. In a rollback transaction PostgreSQL
16.15 permits renaming the built-in SQL language, then naming the C
language `sql`. The check observes OID 13 without registering any C function
or loading a library. The two-string declaration stays conditional.
Likewise, a window function can be installed, and setting
`transaction_read_only` on a function depends on whether body checking is
enabled. Neither of these controls receives a declaration exclusion.

## Reproduction and scope

[The differential gate](../scripts/check_sql_declaration_exclusions_cli.py)
takes `--local-bin /path/to/postgresql-16.15/bin`. To verify the prior
outcomes, use `--baseline --binary /path/to/prior` with the same local
server binaries.

The gate replays both source and rendered forms of all 434 SQL inputs
against the [pinned explicit-schema results](corpus/typed-coverage-v0.37/2026-12-19-settings/explicit-sql-replay.json),
including the two recorded psql expansions. It checks the typed tree,
rendered SQL digest, status, diagnostic code and conditional contract kind.

| Same 434 declarations with an explicit empty table list | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Prior | 160 | 83 | 191 |
| With declaration exclusions | 160 | 85 | 189 |
| With [stock session commands](sql-session-projection.md) | 161 | 85 | 188 |
| With [polymorphic SQL projections](sql-polymorphic-projection.md) | 182 | 85 | 167 |
| With [polymorphic array and range operations](sql-polymorphic-containers.md) | 213 | 85 | 136 |
| With [polymorphic operator profiles](sql-polymorphic-operators.md) | 235 | 85 | 114 |
| With [array edits, text conversion and indexed records](sql-polymorphic-frames.md) | 251 | 85 | 98 |
| With [nominal SQL validator checks](sql-signature-actions.md) | 282 | 110 | 42 |
| With row outputs, unions and first lookup failures | 288 | 115 | 31 |
| With [procedure calls](procedure-transitions.md#quoted-sql-bodies) | 289 | 116 | 29 |
| With [catalog maintenance](catalog-maintenance.md#sql-routine-body) | 290 | 116 | 28 |
| With [table function lookup](table-source-lookup.md) | 290 | 117 | 27 |
| With [body lookup](body-lookup.md) | 291 | 143 | 0 |

The gate checks the two declaration exclusions, the session body of
`public.setter`, 21 polymorphic projections, 31 array and range bodies,
22 operator bodies and 16 bodies with array edits, text conversions or
indexed records against the pinned replay. The 67 nominal declarations now yield 37 successful registrations,
25 missing first relations, one missing sequence and four missing callees
under the reported assumptions. Two SQL procedure bodies gain a decision.
The [maintenance replay](corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/README.md)
also checks the quoted `ANALYZE` body. The other 271 outcomes retain
their earlier disposition.
The [table function lookup](table-source-lookup.md) also rejects
`wrap_do_analyze` with `42883` when `do_analyze` is absent. The original
[194-case gate](../scripts/check_sql_signature_obligations_cli.py)
now has 132 valid and 62 invalid results. [Body lookup](body-lookup.md)
identifies whether creation or first use fails. The initial database
profile and all 90 polymorphic caller obligations are unchanged.

Both assurance levels are tested on the two source declarations and 16
additional examples. The PostgreSQL comparison checks every pair with
`check_function_bodies` on and off, giving 72 native CREATE failures.
Separate controls test schema privileges, language identity, target-table
availability, additional metadata and the implicit initial profile.
No routine is invoked.
