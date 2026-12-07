# Read-only information_schema domains

The profile `sqlean-pg16-information-schema-v0.1` covers qualified reads from the PostgreSQL 16 views `information_schema.columns`, `information_schema.schemata` and `information_schema.tables`. The catalog snapshot contains all 44, 7 and 12 attributes respectively, in their native order. It records their SQL domains, modifiers, nullability and collation. The four domain declarations include base type identities, modifiers, collation, nullability and check constraints.

The SQL type of `information_schema.tables.table_name` is `information_schema.sql_identifier`. A PostgreSQL view that directly projects this field preserves its domain. PostgreSQL sends the base type `name` in a prepared statement's RowDescription. The contract report keeps the base descriptor in `outputColumns` and the corresponding SQL identity in `sqlOutputTypes`. A cast to text yields a text result with the input collation. The other registered domains are `character_data` over unmodified varchar, `yes_or_no` over varchar(3) and `cardinal_number` over integer.

The judgment requires a direct read from one registered view, or an outer EXISTS with one such child. It supports direct fields, wildcards, casts of fields to text, literal targets, registered comparison and pattern predicates, Boolean connectors and output ordering. A complete domain-base catalog supplies the independent SELECT judgment for these read contexts. Each direct projection also requires evidence linking the underlying wire type, modifier, nullability and collation to its original domain. Domains are never constructed or assigned by this profile. Rows visible to a particular user depend on PostgreSQL privileges.

Supply the captured metadata in the `informationSchema` key of the ordinary schema JSON. The application corpus audit extracts it through `scripts/application_system_catalog.py` from `pg_attribute`, `pg_class`, `pg_constraint`, `pg_type`, `pg_namespace` and `pg_collation` in a read-only transaction. Missing, incomplete and conflicting registries produce an unsupported result.

```sh
python3 scripts/check_system_views_cli.py --local-bin /usr/lib/postgresql/16/bin
```
