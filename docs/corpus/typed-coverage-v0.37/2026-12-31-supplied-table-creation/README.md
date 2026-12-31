# Table and composite creation over supplied tables

Four more statements now have valid creation certificates. Each run
starts with the same nine public tables for every statement. The
[comparison](nonselect.json) covers 572 non-SELECT inputs whose text
mentions one of those tables. Positions are zero-based.

| Catalog | Prior decisions | Current valid | Invalid | Deferred | Current decisions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tables | 438 | 353 | 89 | 130 | 442 |
| Tables and empty public routine registry | 481 | 366 | 119 | 87 | 485 |

| Position | Upstream source | Evidence at creation |
| ---: | --- | --- |
| 37 | `arrays.sql` line 713 | Temporary `t1.f1` has one dimension and uses the array of the supplied `public.int8_tbl` row type. |
| 74 | `create_view.sql` line 665 | The composite `public.nestedcomposite` contains attribute `x` of type `public.int8_tbl`. |
| 82 | `float8.sql` line 10 | Temporary `float8_tbl` has one nullable double precision column. The public table remains accessible by its qualified name. |
| 317 | `misc.sql` line 79 | Temporary `onek_copy` copies all 16 columns from `public.onek` in order. |

## Which facts carry across statements

[Temporary table creation](../../../../SQLean/SuppliedTempTable.lean)
resolves the source before adding the temporary relation, its row type
and its array. The certificate checks the previous table descriptors
and their new visibility. Bare `LIKE` preserves nullability and omits
key constraints. The reported table describes the state before any
`ON COMMIT` action. Duplicate names in a plain column list give
`42701` after the destination and column types have been checked.

[Composite creation](../../../../SQLean/SuppliedCompositeCreation.lean)
checks the supplied row identity of each attribute and its position.
Repeated brackets record additional dimensions on the same array type.
The CLI reports qualified names. PostgreSQL allocates physical OIDs.

The [shared snapshot](../../../../SQLean/SuppliedCreationCatalog.lean)
requires ordinary public tables. The profiles assume a fresh temporary
namespace, stock system objects, ordinary heap defaults and the stated
privileges. A creation certificate records a change to this snapshot.
The independent replay does not install it for the next statement.
At position 75, PostgreSQL accepts the view after installing the type
from position 74 and gives `42704` on a fresh database without that
type. The compact input alone leaves the view deferred.

## Checks against PostgreSQL 16.15

| Driver and report | Contexts | New decisions | Unchanged | Typed reports | Direct checks | Native checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Temporary tables](../../../../scripts/check_supplied_table_creation_cli.py) · [results](supplied-table-creation.json) | 77 | 36 | 41 | 154 | 308 | 60 |
| [Composite types and arrays](../../../../scripts/check_supplied_composite_creation_cli.py) · [results](supplied-composite-creation.json) | 88 | 20 | 68 | 176 | 352 | 60 |

These counts include controls and repeated contexts. Both drivers check
the original and printed SQL at both assurance levels. The first also
checks permissions, occupied names, two non-null source columns and
all three commit actions. The second reads back nested values through
the array and view. An additional 24 controls exercise the six serial
aliases. In a table declaration an unqualified `serial` becomes an
integer and `serial[]` fails with `0A000`. A qualified `public.serial[]`
can denote an array of table rows. An unqualified attribute of a
standalone composite also uses ordinary type lookup.

The [temporary table guards](../../../../Tests/SuppliedTempTable.lean)
and [composite guards](../../../../Tests/SuppliedCompositeCreation.lean)
test the direct Lean APIs. The [empty table replay](supplied-statements.json)
tracks a separate population of 37,385 inputs. The [verification record](verification.json)
identifies the local executables, test drivers and results after cleanup.
