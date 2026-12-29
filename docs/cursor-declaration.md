# Cursor declarations on an idle connection

A standalone `DECLARE` needs both a checked query and a suitable
transaction state. For example, `DECLARE c CURSOR FOR SELECT 1` fails
with `25P01` on an idle autocommit connection. Replacing the target with
an unavailable function produces `42883` first. With `WITH HOLD`, the
original query succeeds.

The [Lean rule](../SQLean/CursorContract/Standalone.lean) uses the
[initial session analysis](../SQLean/InitialCatalog/Session.lean)
for an explicit empty table list, under the reported stock catalog,
empty registry and idle session conditions. Every success carries
a checked transition. The theorem `hold_required` derives the hold flag
from that transition. `outputCursorState` retains the source spelling,
commit state, position and output columns. A supplied `cursorState`
takes precedence. Opening a portal leaves the database catalog unchanged.

The [PostgreSQL 16.15 comparison](../scripts/check_cursor_declaration_cli.py)
runs the original and canonical statements on an idle connection. It
checks pg_cursors and uses FETCH FORWARD 0 to compare portal descriptors
without consuming rows. A control supplies an active transaction and
checks the first row. Of 13 upstream DECLARE statements, five open
holdable cursors, three have unresolved functions and five require a
transaction. The [replay](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/cursor-declaration.json)
also covers 30 generated declarations.
