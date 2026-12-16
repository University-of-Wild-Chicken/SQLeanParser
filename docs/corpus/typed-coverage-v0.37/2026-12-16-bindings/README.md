# PostgreSQL 16.15 SQL argument binding and PL/pgSQL utility statements

This [checkpoint](checkpoint.json) follows the [witness replay](../2026-12-16-witnesses/README.md). The [definition index](definition-replay.tsv) records registration and body decisions separately. The [remaining conditions](open-obligations.tsv) cover 90 SQL and 56 PL/pgSQL bodies. Their interpretation depends on the supplied argument types, installed objects or site of the call.

## SQL arguments

The [FROM comparisons](../../../../scripts/check_sql_from_arguments_cli.py) cover named arguments in table sources and resolution failures. PostgreSQL described 22 spellings and rejected 14. The [extended invocation comparison](sql-extended-invocations.json) includes 48 calls. Eighteen succeeded, 24 had no matching overload, five failed the function result check and one call was ambiguous. The [polymorphic replay](sql-polymorphic-families.json) records the actual types and result descriptors used to instantiate the SQL routines.

## PL/pgSQL bodies and the initial catalog

The [stock relation checks](../../../../scripts/check_initial_pl_stock_relations_cli.py) cover six source locations and eight embedded statements. The [utility checks](../../../../scripts/check_initial_pl_utilities_cli.py) compare 23 commands and their canonical spellings. See the [supplied catalog replay](plpgsql-catalog-bodies.json) for the separate caller assumptions.

The [fresh replay](fresh-static-replay.json) records the correction to the relation binding in `r11262`. The [cumulative comparison](postgresql-static-progress.json) and [relation audit](initial-relation-audit.json) preserve the comparison populations. Across the accepted upstream scripts, 9,570 were valid and 27,815 invalid under the stated initial conditions.

Local verification covered 301 integration checks including reruns. The four executable hashes survived removal of 8,270 ignored Lean intermediates and 252 subsequent smoke checks passed.
