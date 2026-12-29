# Local types in anonymous PL/pgSQL blocks

An anonymous block has two distinct failure points. PostgreSQL must
compile the declaration before the first assignment can fail. For
example, an absent composite type prevents execution even when the
assignment would have the wrong width.

With `{"tables":[]}`, the [inline checker](../SQLean/PLpgSQL/InlineTypes.lean)
constructs a small type environment from the declaration and supported
operations. It checks PL/pgSQL access, extracts the stored source and
requires a `CompiledBlock` for that source and the typed block. The
`inlineCompilation` result describes this step. The outer status is the
outcome of entering the block under the reported assumptions.

Read `inlineType.environment` for the local binding or entry facts,
`requirements` for the original obligations, and `resolvedLocal` or
`entryObservation` for the result. User type identities are symbolic.
The conditions include unshadowed names in public, stock PL/pgSQL and
the specified operator and constraint behavior. An explicit binding
takes its own path through the checker.

| Operation | Conditions used in the replay | Result |
| --- | --- | --- |
| XML declaration and XPath | UTF8 and stock XML support | Success |
| Subscript write and read | hstore 1.8 and its subscript handler | Success |
| SELECT INTO a composite | Two integer attributes and strict multiple assignment | Two width errors, `42804` |
| Scalar or array domain writes | Nullable integer or integer array, no default, positivity check on the scalar or first element | Two successes and two second-write errors, `23514` |

The [eight comparisons](corpus/typed-coverage-v0.37/2026-12-27-window-and-catalog/inline-types.json)
use both SQL spellings. The [native test](../scripts/check_inline_types_cli.py)
installs each required type within a rolled-back transaction. In the
[fresh database test](../scripts/check_initial_pl_inline_cli.py), the seven
blocks that require additional types fail at compilation with `42704`.
The XML block uses built-in types and succeeds there too.
