# Conditional table declarations

The [declaration checker](../SQLean/DDLContract/DeclarationActions.lean)
covers CREATE TABLE statements whose ordinary registration or refusal
depends on the surrounding catalog. It runs for a compact
`{"tables":[]}` input with an optional empty `rawModeVariables` list.
Existing heap, placement, declaration, parent and foreign key decisions
take priority. Other supplied metadata bypasses this projection.

## Reading a result

```sql
CREATE TABLE roster (id student_id PRIMARY KEY, aliases student_id[]);
```

In a database without `student_id`, this fails with `42704`. One possible
catalog supplies `CREATE DOMAIN public.student_id AS integer`. Under this
assumption, `tableDeclarationAction.registration.domains` records the
domain name, schema, base OID 23 and scalar or array role of each field.
The result describes a conditional registration. It does not install
domains on the user's behalf or infer the intended domain definition.

The ordinary owner has CREATE in `public` and TEMP on the database.
The search path uses implicit `pg_catalog` followed by `public`, with
a private temporary namespace for temporary targets. Stock PostgreSQL
16.15 objects, UTF8 collations, LZ4, heap and tablespaces apply. The
catalog contains no application objects beyond the listed domains and
their arrays. This includes views and standalone composite types, which
an empty table list alone cannot exclude. The relevant privileges,
vacancy and runtime assumptions are explicit in `externalConditions`.

A successful registration reports the relation name, ordered columns,
persistence, primary key, domain bindings and ON COMMIT disposition.
It describes the catalog before writes or commit actions. A refusal
carries a PostgreSQL diagnostic or a missing-source obstruction.
Existing `staticContract` prerequisites remain available separately.

## Evidence

* `Report` requires exact decoding of the empty table inventory and
  vacancy of the projected target. This selects the creation branch of
  IF NOT EXISTS. An existing view can instead cause a skip.
* `DomainRegistration` verifies the extended namespace and each
  physical type lookup. `fieldNames` proves that the representation
  change keeps the column order and names. A standalone placement
  certificate checks the base representation. This projection supports
  unconstrained domains over integer with no default, including their
  arrays. It excludes expression defaults, check expressions, generated
  expressions, foreign keys and partition keys in this branch.
* `Installed` binds a successful storage transition to exactly one
  registered table and heap descriptor. The refusal branches retain the
  corresponding storage, definition or stock declaration evidence.
  `rejects` excludes installation when the storage transition fails.
* `absentSource` excludes a storage certificate for every completion
  with the same missing LIKE source. The code `ddl.like_source` reports
  that dependency without claiming which SQLSTATE must occur first.

## Numeric storage options

PostgreSQL converts integer tokens to decimal text before the storage
option handler inspects them. In a Boolean option, `-0` therefore means
false and `01` means true. Quoted `'-0'` and `'01'` remain literal
strings and the Boolean handler rejects them. `atStorage` converts an
integer token only when its magnitude fits the scanner's signed
32-bit range and the decimal spelling parses back to the same integer.
`numericOption` and `optionNames` prove preservation of the numeric value,
key and option order. This conversion leaves the original AST intact.

## PostgreSQL 16.15 verification

The [gate](../scripts/check_table_declaration_actions_cli.py) checks
335 distinct upstream declarations previously left open by the compact
profile, including 274 `ddl_shape` and 61 `environment_type` reports.

| Result under the displayed assumptions | Declarations |
| --- | ---: |
| Integer-domain registration | 74 |
| Stock storage registration | 23 |
| Required LIKE source absent | 100 |
| Storage refusal | 69 |
| Definition refusal | 33 |
| Stock declaration refusal | 36 |

The gate pins the source and canonical spellings and typed trees before
executing either spelling in a disposable ordinary-role session.
It compares successful registrations with `pg_class`, `pg_attribute`,
`pg_type` and `pg_constraint`. It checks both assurance levels on a
sample spanning every outcome and restores the earlier report digest.

Alternate setups supply views in 100 trials and domains in 96 trials.
The same declarations then succeed in 94 and 82 trials respectively.
Those counts describe sensitivity to catalog changes. Only the 74
domain registrations with a matching Lean certificate contribute to
the corresponding row above.

In the full compact replay of 37,385 accepted PostgreSQL statements,
all 3,514 distinct `CreateStmt` inputs now have a decision. The replay
reports 1,970 valid and 1,544 invalid under their respective conditions.
This count excludes other grammar nodes, including CREATE TABLE AS
and CREATE FOREIGN TABLE.

```sh
python3 scripts/check_table_declaration_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/table-declaration-actions.json
```

The same gate separately checks 288 controls across eight heap and
TOAST options. They cover numeric separators, signed zero, leading
zeros, radix prefixes, fractions, exponents and quoted values. Of 187
previously open controls, 108 now succeed and 45 fail. All 101 earlier
decisions are preserved. The 34 remaining controls involve conversion
rules outside this projection, including fractional rounding.

Pass `--baseline` and the previous binary to compare all 335 original
deferrals and 288 controls with the same native observations.
