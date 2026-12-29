# Stock SELECT calls and supplied input inventories

The [Lean judgments](../SQLean/SelectContract/StockCalls.lean) cover
selected scalar and range calls, position and name checks, and required
catalog inputs. The [checker](../SQLean/SelectContract/StockCallLookup.lean)
builds the corresponding proofs after the existing declarative profiles
defer. Run the CLI with `--schema file.json --assurance contract` or
`--assurance checked`. These rules require an empty table list. They
also accept an empty `rawModeVariables` list.

## What a table list covers

With `{"tables":[]}`, the `sqlean-pg16-stock-call-inputs-v0.1` profile
certifies selected polymorphic calls from typed arguments, collation
derivations and a stock function signature.

```sql
SELECT array_replace(ARRAY[1,2], 2, NULL);
SELECT * FROM array_cat(ARRAY[1], ARRAY[2]) AS f(v);
SELECT to_json(timestamp 'Infinity');
```

The array rules require an established common element type. Array ranks
and bounds affect execution. The projection describes the result without
evaluating it. It assumes stock PostgreSQL 16.15 argument types, input
functions, collations and function selection. That condition matters.
A visible `public.array_cat(integer[],integer[])` returning integer can
win over the polymorphic declaration and change the output type. Supplying
a routine registry disables the compact projection.

Two independent notation checks reject a positional argument following
a named argument and the same name supplied twice in a range call. Both
yield `select.range_argument_order`. No routine inventory is needed.

## Additional catalogs

Each example below selects a separate environment. The table list alone
leaves these lookups open.

```json
{"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":[]}}
```

The registry must enumerate every callable public signature. Only an
unmodified pg_catalog precedes public. The checker excludes all names
in either the PostgreSQL 16.15 pg_proc inventory or the system type
inventory before reporting `select.missing_range_function`. It assumes
no other types, casts, attributes or hooks intervene. A single complex
operand can enable attribute notation and stays open. Joins require both
inputs. In ROWS FROM and record descriptor syntax the rule follows only
the first call because later flat expression slots can hold type modifiers.
Another PostgreSQL error can precede the missing binding.

```json
{"tables":[],"textSearchState":{"database":"postgres","namespaces":["public"],
 "searchPath":["public"],"dictionaries":[],"configurations":[],
 "stopLists":[],"synonymFiles":[]}}
```

The text search state lists all non-system dictionaries and configurations
on the path. The stock pg_catalog objects are implicit. After checking a
stock call requires a regdictionary or regconfig input, the checker can
report `select.missing_search_input` for a simple name absent from both
inventories. When the object is present, the
[text search projection rule](search-projection.md) can certify the
column of a supported call. Quoted names,
qualified names and numeric OID input remain outside this rule.

```json
{"tables":[],"xmlOption":"content","typeCatalog":{
 "searchPath":["pg_catalog","public"],"closedNamespaces":["pg_catalog","public"],
 "enums":[],"otherTypes":[],"relations":[]}}
```

The `sqlean-pg16-supplied-xml-v0.1` profile requires this explicit
CONTENT mode and stock type path, PostgreSQL XML support, UTF8 and stock
bindings. XML literals are checked in XML argument positions. Plain text
in XMLELEMENT and version arguments in XMLROOT retain their text meaning.
The rules include selected XML constructors, serialization, IS DOCUMENT,
XPath and cursor XML calls. XPath evaluation, portal availability and
runtime XML errors stay outside the certificate. For example,
`SELECT xml 'text<a/>tail' IS DOCUMENT` analyzes in CONTENT mode. With
xmloption set to DOCUMENT the server rejects the input during Parse.

## PostgreSQL 16.15 replay

The [gate](../scripts/check_stock_call_inputs_cli.py) pins original and
canonical SQL, both CLI assurance tiers, and the previous reports via
`--baseline`. It uses PostgreSQL extended-protocol Parse and Describe.
The tested SQL never receives Bind or Execute.

| Supplied environment | Reviewed queries | New contract decisions | Unchanged |
|---|---:|---:|---:|
| Empty tables | 59 | 18 valid, 2 invalid | 39 |
| Routine registry | 1,239 | 1,202 invalid | 37 |
| Text search state | 152 | 151 invalid | 1 |
| Closed stock types and XML CONTENT | 60 | 36 valid | 24 |

This table records the original stock call checkpoint. A later
[required-call profile](required-calls.md) resolves 24 of the 37 routine
registry controls. The gate pins the remaining 13 and replays all 37
with `--before-required-calls`. The [text search
replay](search-projection.md) checks the same 151 missing inputs in a
populated catalog and pins the open plans in the compact context.
Use `--before-search` for the preceding reports.

These populations overlap. The two malformed range calls appear in both
the compact and routine groups. PostgreSQL reports 42601 for those two,
42883 for the other 1,200 routine misses and 42704 for all 151 search
object misses. The replay also checks the 1,387 additional decisions
remain unsupported without the relevant inventories. PostgreSQL confirms
the projected labels, type OIDs and modifiers for the positive cases.
The gate exercises matching user functions, a competing overload, a
custom dictionary and configuration, and a change of XML input mode.
