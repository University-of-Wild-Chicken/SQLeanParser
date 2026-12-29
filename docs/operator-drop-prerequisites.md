# Operator and aggregate DROP prerequisites

The [operator specification](../SQLean/OperatorObjectContract/Spec.lean)
uses zero for an absent operand. PostgreSQL 16 supports prefix and binary
operators. It has no postfix operator to match a signature ending in NONE.
`noPostfix` rules out a successful unguarded removal certificate whenever
a list contains such a signature. A guarded lookup can skip a miss.
Failure to resolve the left type or the namespace can precede the
postfix error.

A compact table list yields `operator-drop-prerequisites` with the written
targets in order, including operand positions or the direct and ordered
aggregate argument counts. The caller can supply `operatorObjectState` to
check overload resolution, authority, dependencies and the post-drop state.

For DROP only, the checker accepts a complete inventory with the search
path `public, pg_catalog` as well as the catalog-first paths. Lookup still
uses the supplied order. A user-defined prefix operator in public can
therefore take precedence over a pinned operator. The
[shared inventory checks](../SQLean/ConversionContract/Spec.lean) still
require a unique, usable path and consistent type and function rows.

The [native gate](../scripts/check_removal_production_pairs_cli.py)
compares the 44 generated operator and aggregate commands over five
inventories. Six unguarded postfix signatures fail. The other 38 commands
each succeed and fail under different inventories. The two additional
inventories install matching overloads and an ordinary function with
the requested aggregate identity. Both spellings and assurance levels
are checked against native SQLSTATEs and catalog successors.
