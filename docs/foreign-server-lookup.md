# Foreign tables with no registered server

The [lookup rule](../SQLean/ForeignTableContract/ServerLookup.lean)
handles IMPORT FOREIGN SCHEMA and plain CREATE FOREIGN TABLE declarations
without inheritance. With `{"tables":[]}` it assumes a vacant target,
stock local names and no registered foreign servers. The result includes
the requested server, any remote schema, the empty inventory and the
absence of remote access in `foreignServerLookup`.

The theorem `needsServer` excludes a successful transition under the
vacancy and inventory hypotheses. The order of failures matters.
Creation can fail while analyzing the local definition. The rule uses
the initial catalog checker to require an actual `42704` rejection
before reporting that state. Imports need a server before they can
consult a remote database.

For example, IF NOT EXISTS can succeed when a table already occupies
the target name. The [native test](../scripts/check_foreign_server_lookup_cli.py)
creates that table and checks that the empty-inventory conclusion
does not carry over to a supplied table. Registered foreign servers
and richer snapshots use the existing foreign table contract.

The [PostgreSQL 16.15 replay](corpus/typed-coverage-v0.37/2026-12-27-window-and-catalog/foreign-server-lookup.json)
records `42704` for 15 upstream creations, 14 imports and seven separate
generated scripts on both spellings.
