# PL/pgSQL temporary view inspections

An installed helper can create a temporary view from an argument, read its
catalog attributes, execute a query and then drop the view. Some helpers
also prepare the same query before creating the view. The
[inspection checker](../SQLean/PLpgSQL/ViewInspections.lean) extends the
[session commands](../SQLean/PLpgSQL/SessionCommand.lean) contract for five
such routine bodies.

For example, the [expression matrix](../scripts/check_pg_expression_forms_cli.py)
uses this routine.

```sql
CREATE FUNCTION pg_temp.describe_sql(sql text) RETURNS text LANGUAGE plpgsql AS $$
DECLARE t text;
BEGIN
  EXECUTE 'CREATE TEMP VIEW probe(r) AS ' || sql;
  SELECT atttypid::regtype::text INTO STRICT t FROM pg_attribute
    WHERE attrelid='pg_temp.probe'::regclass AND attnum=1;
  DROP VIEW probe;
  RETURN '00000|' || t;
EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE;
END $$;
```

Pass the declaration to `sqlean --assurance contract --schema call.json`
with the following contents in `call.json`.

```json
{"tables":[],"plpgsqlInitialCatalog":true,"routineInvocationArguments":["SELECT ~ NULL::bit(4)"]}
```

The result includes this `viewInspection` object.

```json
{
  "mode": "type-name",
  "attributes": [
    {"name":"r","type":"\"bit\"","regtype":"bit","nullable":true,"collation":null}
  ],
  "inspectedAttnums": [1],
  "preparedName": null
}
```

The alias `r` comes from the view declaration. The complement operator
returns an unbounded bit string. PostgreSQL prints `"bit"` for
`format_type(atttypid, atttypmod)` with modifier −1 and `bit` for
`atttypid::regtype::text`. Declaring bare SQL `BIT` would set the length to
one. The helper returns `00000|bit` on the test server.

## What the certificate establishes

* The existing frame matcher checks the entire typed program, including
  the exact metadata query, exception arms and cleanup statements. Both
  the supplied query and the expanded commands must parse. The
  [view descriptor](../SQLean/ViewDefinitionContract/Checker.lean) resolves
  the query against an empty user catalog, checks aliases and identifies
  a fresh object in `pg_temp`.
* The installed view and its row type are visible under the expected
  name. Each user attribute allows null, even for a non-null constant.
  `selected` proves that the predicate on `attnum` retrieves the
  certified attributes in order. `Certificate.inspected` shows that each
  of those attributes has a supported type that round-trips through its
  catalog declaration.
* Non-strict scalar `EXECUTE INTO` assigns the first field under default
  PL/pgSQL settings. `inspect_sql` requires an unambiguous whole-row alias.
  `frame_observe` requires two columns named `id` and `val` in that order
  and checks ordering support for `id`.
* The prepared variant of `observe` requires the same query descriptor
  from PREPARE and the view analysis. Its
  [prepared cycle](../SQLean/PLpgSQL/SessionCommand.lean) proves installation,
  zero-argument execution and deallocation. The theorem `cleaned` proves
  removal of the temporary view and its row type.

The invocation requires a complete non-null argument vector or the
equivalent `plpgsqlCommandText`, stock PostgreSQL 16.15 resolution, default
PL/pgSQL assignment settings, temporary object privileges, no shadowing,
and empty initial temporary and prepared inventories. The contract
checks the normal static path. Function registration remains separate.
Planner and execution outcomes, scalar values and handler results remain
external. Missing facts, unrecognized programs, unverified query
descriptors and unsupported types can still defer. Earlier session
decisions retain their existing report format.

## Matched replay

The [gate](../scripts/check_plpgsql_view_inspections_cli.py) counts distinct
pairs of canonical routine declaration and argument. Both source and
canonical declarations run in an isolated PostgreSQL 16.15 cluster for
each pair. A separately installed view supplies the expected catalog
attributes. The gate checks both complete return values, verifies that
neither views nor prepared entries remain, and compares both assurance
levels and the public typed body report.

| Routine and mode | Existing fixture calls | Additional calls | Total |
| --- | ---: | ---: | ---: |
| `describe_sql` type name | 53 | 41 | 94 |
| `observe` prepared | 0 | 42 | 42 |
| `observe` first row | 21 | 42 | 63 |
| `inspect_sql` records | 1 | 41 | 42 |
| `frame_observe` ordered values | 0 | 43 | 43 |
| Total | 75 | 209 | 284 |

The original calls come from the expression matrix,
[SQL/XML constructors](../scripts/check_pg_xml_constructors_cli.py) and
[XMLTABLE](../scripts/check_pg_xmltable_cli.py). Three XML constructors
raise execution errors inside a handled block. Their command analysis
succeeds. The extra invocations exercise 41 type expressions in all five
frames, two multi-column scalar assignments and two ordered scans.

The prior executable with `--baseline` deferred all 284 pairs. Twenty-one
additional controls remain deferred. The [Lean tests](../Tests/PLpgSQLViewInspections.lean)
cover type modifiers, catalog identity, lifetime, binding and ordering.
Run the same gate against both binaries with the PostgreSQL 16.15
`bin` directory.

```sh
python3 scripts/check_plpgsql_view_inspections_cli.py --local-bin "$PG_BIN" --binary "$BEFORE" --baseline
python3 scripts/check_plpgsql_view_inspections_cli.py --local-bin "$PG_BIN" --binary "$AFTER"
```
