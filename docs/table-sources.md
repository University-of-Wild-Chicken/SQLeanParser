# CREATE TABLE OF and LIKE with registered sources

A [table namespace](table-creation-prerequisites.md) determines a creation
site and the first visible relation or type. For a fresh destination,
`tableSources` can supply the columns and access facts without a
`tableStorage` snapshot. The input includes `tables`, `tableNamespace`
and optionally an empty `rawModeVariables` list. A temporary destination
also needs the session's `viewDefinitions` placement facts and an empty
view list.

For example, the following fragment describes a standalone composite
`data.pair` and an ordinary table `data.base`. Both identities must appear
in the namespace's relation and type inventories. The physical fields of
`data.base` must appear in `tables`.

```json
{
  "tableSources": {
    "compositeTypes": [
      {"id": ["data", "pair"], "fields": [["quantity", "int4"], ["unit", "text"]], "usable": true}
    ],
    "tables": [[["data", "base"], true]],
    "plainCopies": [["data", "pair"]]
  }
}
```

* A composite entry uses the [storage profile's](table-ddl-contract.md)
  live fields in physical order and effective type USAGE. Each physical
  table entry pairs its identity with the actor's effective SELECT
  privilege. An explicit denial gives `42501`. Omitted entries leave
  access unknown. A same-name object earlier in the search path hides
  later entries even when the first object has no registered fields.
* `CREATE TABLE shipment OF data.pair (unit WITH OPTIONS NOT NULL)`
  retains the order and types of both fields. A missing override target
  gives `42703`, a repeated target `42701`. A new typed table reports
  `createdOfType` as the qualified identity of its source.
* `CREATE TABLE archive (LIKE data.base, note text)` copies live columns
  and nullability in place. Keys, identity properties, generation
  expressions and defaults are omitted. Duplicate names after expansion
  give `42701`. A repeated zero-column source is allowed. An ordinary
  copy reports `createdOfType` as JSON null.
* `plainCopies` attests that no optional LIKE feature adds anything to
  the copy. This includes comments, compression, constraints, defaults,
  generated expressions, identity sequences, indexes, statistics and
  storage changes. For each feature the last directive naming it or
  ALL wins. For example, `INCLUDING ALL EXCLUDING ALL` requires no such
  attestation. If a feature remains selected and no attestation is
  supplied, the checker defers.

The [Lean checker](../SQLean/DDLContract/TableSources.lean) uses the
existing placement and opening rules, including the early IF NOT EXISTS
skip. The theorem `included_last` establishes the effect of appending
an option. The theorem `expansion_iff` gives both directions between
the ordered list judgment and the executable expansion.
`typed_preserves` traces each typed table to a usable registered source
and proves that the override pass preserves its ordered names and types.
A successful creation carries a `SchemaCreate.applyCreate` derivation for
the expanded columns. The output retains the supplied source facts and
updates the table and namespace projections. It describes the instant
before transaction-end actions.

These checks assume a stable stock PostgreSQL 16.15 environment with
usable, unmodified builtin field types, default collations, the default
heap and tablespaces. Explicit source schemas must occur on the effective
search path. Additional storage settings, nonempty view inventories,
unregistered sources and nontrivial optional copies can require further
evidence. No facts about the newly created table's storage or future
readers are added to `tableSources`.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_table_sources_cli.py) compares
original and canonical spellings against a private PostgreSQL 16.15
server. For each group it also checks both assurance levels on a
representative of each outcome by command family. All 428 registrations
were deferred on parser `a17d90d0` with the same input descriptors.
A registration counts a statement in one supplied catalog.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Generated LIKE in ten catalogs | 213 | 77 | 0 |
| Generated OF in four catalogs | 76 | 26 | 0 |
| Additional composite and mixed declarations | 7 | 2 | 0 |
| Guarded temporary skips | 2 | 0 | 0 |
| Physical source with dropped, generated, identity and defaulted fields | 9 | 0 | 0 |
| Unavailable or conflicting evidence and nontrivial options | 0 | 0 | 16 |
| Total | 307 | 105 | 16 |

Of 392 generated registrations, 194 reuse a deferred statement and
catalog from the [namespace replay](../scripts/check_creation_lookup_cli.py)
and supply additional source observations. This comparison leaves that
earlier replay unchanged. The 105 rejections comprise 73 denials, 20
duplicate columns, ten missing fields and two unlogged declarations
targeting a temporary namespace. The 307 successes comprise 305 new
tables and two unchanged skips. For physical copies the replay also
checks the absence of copied keys, sequences, identity, generated
expressions and defaults. Four controls retain an optional effect and
stay conditional.

Five separate boundary checks exercise two permanent IF NOT EXISTS
skips and three overlength overrides. A skipped command retains the
input registry. Overrides match after clipping at a UTF8 character
boundary within 63 bytes. Two different spellings of the same clipped
field count as a repeated override.
