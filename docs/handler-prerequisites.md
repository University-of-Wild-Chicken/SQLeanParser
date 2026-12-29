# Handler registration

The 18 handler DDL pairs retain the exact language, access method or conversion request in `handler-prerequisites`. Four conversions use an unknown encoding pair. Lean proves they have no registration certificate. The first SQLSTATE depends on the creation schema and privileges. The other 14 pairs need handler signatures and object inventories.

A nonempty `handlerState.catalogSchemas` list closes the database's namespace names, including inaccessible schemas. Omitting it preserves the existing search-path-only projection. Cross-database references and absent schemas can now be distinguished from missing signatures. A known schema outside the supplied search path still needs more lookup evidence.

`scripts/check_handler_production_pairs_cli.py` checks both spellings in seven isolated inventories, including a matching database for the three-part handler name. Each conditional request has at least one positive registration. The fixtures use the installed PL/pgSQL and built-in access method entry points and compare registration rows. They do not invoke the newly registered languages or access methods.
