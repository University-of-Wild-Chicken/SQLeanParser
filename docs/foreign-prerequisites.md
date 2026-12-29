# Foreign data wrapper, server and mapping prerequisites

The [option proof](../SQLean/ForeignContract/Prerequisites.lean) projects each
option name onto two states, present and absent. ADD requires absence. SET
and DROP require presence. Every successful edit has the corresponding
effect on the selected name, even when edits of other names intervene. Thus
DROP followed by ADD can succeed, while DROP followed by SET of the same
name cannot. A guarded creation may skip the entire list.

The wrapper check counts HANDLER and NO HANDLER in a single slot, and
likewise for VALIDATOR. The exclusion theorem applies to both plain and
named-function certificates. Failure to find a wrapper or a named function
may give the first PostgreSQL error before the duplicate clause.

With only the table list the CLI returns `foreign-prerequisites`. Its
`foreignState` obligation names the wrapper, server or mapping and the
ordered option keys. Named functions also require `schemaState` and
`conversionState`. The [wrapper transition](wrapper-transitions.md)
can discharge those requirements under the displayed function bindings
and stock validator policies. Arbitrary validator behavior remains external.
For [servers](server-actions.md) and [user mappings](mapping-actions.md),
conditional actions specify the authorization, lookup order and exact
row edits before a foreign catalog is available. Both retain the
`foreignState` obligation.

The [PostgreSQL 16.15 comparison](../scripts/check_foreign_production_pairs_cli.py)
checks 60 generated pairs and 38 controls in four inventories. Four
generated pairs repeat a wrapper slot and five have impossible option
edits. The other 51 each have a native success and a native failure. Eleven
additional cases exercise resolved handler and validator names, option
keys spelled like keywords and permission failures on guarded mapping
deletion. Three of those native successes execute an installed validator
and leave a `foreign.validator` diagnostic in the static model. The tests
do not connect to a foreign server.
