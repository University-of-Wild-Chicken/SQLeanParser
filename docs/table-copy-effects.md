# CREATE TABLE LIKE with optional source properties

The [source registry](table-sources.md) establishes visible names, columns
and SELECT access. `tableCopyEffects` adds the physical facts needed to copy
identity and generated columns. Use it with `tables`, `tableNamespace` and
`tableSources`. A source with effects must have a physical table registration
and cannot appear in `plainCopies`.

For example, consider a source `ddl.src` with a smallint identity column
`k`, an integer `qty DEFAULT 3` and a stored boolean `in_stock` generated
from `qty > 0`. Register the three live fields in `tables`, including
`"nullable": false` for `k` and `"default": "3"` for `qty`. List all
primary and unique constraints under `primaryKey`, `uniqueKeys` and
`namedKeys`. Include the sequence and index names in the namespace.

```json
{
  "tableCopyEffects": [
    {
      "id": ["ddl", "src"],
      "identities": [
        {"column": "k", "mode": "a", "sequence": "src_k_seq", "width": "smallint",
         "start": 1, "increment": 1, "min": 1, "max": 32767, "cache": 1, "cycle": false}
      ],
      "generated": [
        {"column": "in_stock", "input": "qty", "operator": ">", "constant": 0}
      ]
    }
  ]
}
```

```sql
CREATE TABLE dest (note text, LIKE ddl.src INCLUDING ALL EXCLUDING DEFAULTS);
```

The new table has four fields in that order. The integer loses its default.
The generated boolean still reads `qty`, now the third field. Each feature
uses the final directive for that feature or ALL. NOT NULL survives even
if the primary key or identity property is excluded.

## Identity, expressions and keys

* An identity entry describes the linked sequence in the table's schema.
  The mode is `a` for ALWAYS or `d` for BY DEFAULT. PostgreSQL 16.15 creates
  a fresh **bigint sequence** for a LIKE identity copy even on a smallint or
  integer column. For this example `dest_k_seq` has maximum 32767. The copy
  keeps the sequence options and starts at START with `is_called = false`.
  The [comparison](../scripts/check_table_copy_effects_cli.py) checks the width in
  `pg_sequence`, the internal link in `pg_depend` and the fresh counter.
* Stored expressions bind an integer input by name. A comparison with an
  integer constant produces a boolean. Addition, subtraction and multiplication
  by an integer constant produce an integer. The input must be a live field
  and cannot itself be generated. This mapping tolerates dropped attributes
  in the source and fields inserted before LIKE.
* INCLUDING INDEXES reconstructs immediate primary and unique constraints.
  The normal schema creation rules allocate fresh names in the destination.
  Importing two identities on the same field can fail with `42P07` while
  reserving sequence names. Repeated column names give `42701` before the
  deferred indexes are installed. Two primary keys on distinct fields give
  `42P16`. Source permission denial gives `42501`.

The [Lean rules](../SQLean/DDLContract/TableCopyEffects.lean) establish
the ordered column expansion in both directions with `expansion_iff`.
`copy_fields` identifies the retained defaults and nullability. `rename_fresh`
establishes sequence freshness, width and preservation of other attributes.
`conflict_iff` and `unique_conflict` characterize the ordered conflict checks.
Each successful transition includes a `SchemaCreate.applyCreate` derivation
and validates the restored defaults, visibility and owner access in the
successor. The successor can serve as a source for another copy.

The profile assumes stable ordinary heaps, builtin unmodified field types,
stock default privileges and default B-tree properties. The effects list
is complete for each enrolled table. No other indexes, checks, extended
statistics, comments, nondefault collations, compression or storage options
are present. More general expressions, truncated sequence names, additional
DDL options and incomplete evidence can still defer. The output describes
the instant before transaction-end actions and omits OIDs and sequence counters.

## PostgreSQL 16.15 comparison

Each registration below was deferred on `f56533ce` with the same supplied
catalog facts. Original and canonical spellings count together. The four
earlier physical controls now include the additional observations. They
still defer without those facts.

| Input | Valid | Rejected |
| --- | ---: | ---: |
| 29 generated pairs in three catalogs | 53 | 34 |
| Earlier physical controls | 4 | 0 |
| Feature combinations, temporary and unlogged copies | 40 | 8 |
| Two LIKE clauses with repeated or distinct sources | 12 | 20 |
| Total | 109 | 62 |

The replay compares both spellings in rollback transactions, checks the
full projected catalogs and samples both assurance levels for each outcome.
The rejections comprise 29 permission failures, 25 repeated columns, four
sequence collisions and four multiple-primary-key errors. Outside this
count, 17 incomplete or inconsistent inputs retain deferral. Three further
copies reuse successive output catalogs, followed by an IF NOT EXISTS skip.
[Lean tests](../Tests/TableCopyEffects.lean) cover sequence bounds and name
selection, optional features, missing evidence and error precedence.
