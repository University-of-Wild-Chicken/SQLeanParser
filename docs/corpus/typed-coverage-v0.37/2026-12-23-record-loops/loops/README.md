# PL/pgSQL loops and cursors over writes

The [original comparison](../../2026-12-22-procedural-mutations/loops/README.md)
missed twelve record loops over field or array assignments. The
[updated parser](../../../../plpgsql-loop-forms.md) now gives all 54
inputs a typed tree and retains the 42 earlier trees and renderings.

| Group | Previous typed | Current typed | PostgreSQL 16.15 |
| --- | ---: | ---: | --- |
| Original statements and functions | 42 / 54 | 54 / 54 | 54 returned rows |
| Additional loop targets and cursor operations | 12 / 24 | 24 / 24 | 24 returned rows |
| Writes without RETURNING | 0 / 2 | 2 / 2 | Both raised `42P11` at invocation |

The [replay](probe.py) checks statement and function trees before
invoking the examples in an isolated cluster. Each productive case
returns `(2, 3)`. The [results](results.json) include the source,
rendered SQL, typed AST and native outcomes. Each typed rendering
reproduces the same AST and PostgreSQL outcome.

A [separate comparison](../next/README.md) keeps the block label fixed
and varies whether the FOR header refers to a cursor or a field by its
qualified name. Eight qualified cases still lack typed trees.

From the repository root, use the previous and current binaries and a
local PostgreSQL 16.15 installation.

```sh
dir=docs/corpus/typed-coverage-v0.37/2026-12-23-record-loops/loops
python3 -B "$dir/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output .lake/loop-replay.json
cmp "$dir/results.json" .lake/loop-replay.json
```
