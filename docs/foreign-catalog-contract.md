# Foreign wrappers, servers and user mappings

The typed parser covers the seven PostgreSQL 16 statement families for creating and altering foreign-data wrappers and foreign servers, and creating, altering and dropping user mappings. Handler and validator clauses retain qualified names. Server definitions retain their type and version. ALTER SERVER distinguishes an omitted version from explicitly setting the version to NULL. Generic option changes preserve their order, including successive edits to the same option.

The static checker resolves wrappers, servers, current and session roles, named roles and PUBLIC. It checks actor privileges and the order of existence tests. `CREATE SERVER IF NOT EXISTS` can succeed when the named server already exists and the requested wrapper is absent. The checker derives the resulting option lists, server definitions and user mappings. A wrapper with an installed options validator requires a separate contract for that function when an edit calls it.

The CLI reads `foreignState` from the schema document and returns `outputForeignState`. The snapshot supplies the full registered object inventory, the actor's effective USAGE, direct owners, and superuser status. The local PostgreSQL gate round-trips all 247 original inputs from the seven families and compares 62 original/canonical commands with the actual catalogs and SQLSTATEs. [Independent rules](../SQLean/ForeignContract/Spec.lean) · [Native gate](../scripts/check_foreign_catalog_cli.py)

The server creation rule uses effective wrapper USAGE even for the
wrapper owner. Revoking that privilege from a nonsuperuser owner prevents
creation. The [server action replay](../scripts/check_server_actions_cli.py)
includes this case and a guarded duplicate with no matching wrapper.

## Named wrapper functions

For named `HANDLER` or `VALIDATOR` clauses, supply `foreignState`,
`schemaState` and `conversionState` together. They must describe the
same session and role. The schema inventory records all namespaces. The
conversion inventory supplies effective schema visibility, an ordered search
path, `closedFunctions` and the corresponding `pg_proc` rows. Include every
overload of each closed function name. The profile expects `pg_catalog`
first on the effective search path.

The [binding checker](../SQLean/ForeignContract/Named.lean) looks for a
zero-argument handler returning `fdw_handler`. It looks for a validator
accepting `text[]` and `oid`. A procedure or a different input signature
cannot satisfy either reference. In an accepted handler registration,
`outputForeignState` stores the selected schema and function name. That
state can be used for a subsequent `ALTER` or server creation.

Registration checks wrapper permissions and existence before binding
functions. Clauses are processed in statement order. For example, an
unresolved first handler can produce `42883` before the command reaches
a second `HANDLER`. Starting with `NO HANDLER` instead makes that second
clause a conflict and gives `42601`.

Unknown function names beyond the closed inventory, unresolved search
paths and validator execution remain unsupported. A validator signature
alone says nothing about which wrapper options the function accepts.
The Lean certificate records both catalog inputs, the original unresolved
function lookup and the successful transition. Its disjointness theorem
keeps the named-function judgment separate from the existing catalog rule.

## PostgreSQL 16.15 comparisons

The [generated pair replay](../scripts/check_foreign_production_pairs_cli.py)
compares 60 generated commands and 38 additional controls in both spellings
and assurance levels. The fixture registers the local `file_fdw` extension
for a real handler identity. It performs no foreign table reads or network
operations. A success must match the reread wrapper, server and user
mapping catalogs, including ordered options. An error must match the first
SQLSTATE. The table counts only the generated commands for each initial
state of the target objects.

| Target objects before execution | Valid | Invalid |
| --- | ---: | ---: |
| No wrapper | 5 | 55 |
| Wrapper | 14 | 46 |
| Wrapper and server | 21 | 39 |
| Wrapper, server, role, user mapping and options | 27 | 33 |

Supplying tables alone identifies nine conflicts and gives conditional
[server actions](server-actions.md) for 23 commands and
[user mapping actions](mapping-actions.md) for 15 commands. The remaining
13 wrapper commands still defer. Additional controls use a
restricted role, unavailable signatures and a validator requiring external
execution. A seven-command sequence carries the actual checker output
through wrapper changes, server creation and mapping edits.
