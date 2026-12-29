# Text search registration

Six grammar pairs for CREATE TEXT SEARCH have a single option that cannot produce a definition. The four parser and template requests name no recognized support method. The dictionary lacks a template. The configuration specifies neither PARSER nor COPY.

For such a single option, `SearchDefinitionContract.Prerequisites.noContent` proves that building the catalog row fails for every inventory and every prospective row. `noRegistration` lifts that result through namespace and superuser checks. The tables-only report retains the typed request, the relevant obligations and a refutation for every catalog. A full `searchDefinitionState` still decides the first SQLSTATE. Missing schemas or privileges can take precedence over the definition error.

`scripts/check_search_definition_production_pairs_cli.py` compares both spellings in four isolated PostgreSQL 16.15 scenarios. They vary schema existence, superuser status and CREATE privileges. Four successful definitions use the actual OIDs allocated in rollback-only transactions and compare the resulting parser, template, dictionary and configuration rows with PostgreSQL. The controls also keep valid options open when the support functions or objects are unknown.
