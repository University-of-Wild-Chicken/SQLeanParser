# Range options and composite attribute edits

The [structured type certificate](../SQLean/StructuredTypeContract/Spec.lean) requires a single subtype and distinct recognized range keys. For composite alterations, a later unguarded drop cannot remove an attribute already dropped. The change pass cannot alter a removed attribute. The add pass may reuse its name. An explicit collation is incompatible with the built-in integer type.

For `ALTER TYPE`, PostgreSQL accepts the spelling `SETOF INT` and stores the ordinary integer type. Array bounds and the `ARRAY` keyword select the companion type. The checker resolves the element, requires an explicit matching companion row for an array and uses its effective type privilege. It leaves missing companion metadata and recursive dependencies open.

The [paired replay](../scripts/check_structured_type_pairs_cli.py) checks 15 generated commands in five inventories. Seven have a structural rejection. All other commands have both a successful and a failing registration. The replay compares the full successor catalog, including dropped slots and type OIDs 23 and 1007 for the scalar and array forms.
