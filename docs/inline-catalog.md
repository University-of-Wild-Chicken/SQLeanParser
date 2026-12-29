# Catalog effects of inline PL/pgSQL

A `DO` statement can compile successfully and fail when its first
generated command runs. In the upstream example that starts with
`EXPLAIN ANALYZE SELECT * INTO TABLE easi FROM int8_tbl`, the first
source relation is absent. The checker reports `42P01`, zero completed
commands and a failure at position one. It makes no success claim about
the remaining commands.

The [Lean derivations](../SQLean/PLpgSQL/InlineCatalog.lean) apply only
to recognized programs with an empty supplied table list and optionally
an empty raw variable list. They retain the original requirements in
`inlineTransition.requirements`. Each judgment includes its own
`externalConditions`. Providing explicit session or catalog state
continues to use the corresponding state-specific checker.

| Recognized program | Inputs and observation | Valid | Invalid |
| --- | --- | ---: | ---: |
| Create or alter servers | Local wrappers without validators, server options, command order and final inventory | 4 | 0 |
| Create a collation from database properties | UTF8 database, C libc locale, ICU availability and projected catalog row | 4 | 0 |
| Create a temporary table with a generated CHECK | Unoccupied name and a quoted text literal, with drop at commit | 1 | 0 |
| Transfer database ownership | Missing recipient role gives `42704` | 0 | 1 |
| Explain a sequence of population commands | Missing first source gives `42P01` | 0 | 1 |

The server judgments assume the displayed wrappers and any initial
server exist. In the fresh database these four commands fail. The locale
derivation expands the database query and reparses the generated SQL,
then checks the collation definition. The comparison hides the allocated
OID and provider version.

For the temporary table, `arbitraryDraw` shows that a checked expansion
in an empty temporary namespace has no name conflict and yields the
same DDL structure with the supplied literal. It assumes a successful
expansion. The argument does not select a particular random value or
prove a distribution for PostgreSQL's generator.

The [differential gate](../scripts/check_inline_catalog_cli.py) pins
the SQL and typed trees before evaluating any block. A private PostgreSQL
16.15 cluster executes both spellings with no network listener or
foreign server handler. The gate compares server options, collation
fields and first errors. For the temporary table it reads back the CHECK,
checks all 100 numbered entries and their numeric ranges, then verifies
that the table disappears at commit. An unconstrained command string
remains unsupported.
[Per-statement results](corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/inline-catalog.json)
