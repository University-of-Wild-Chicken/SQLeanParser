# Declaration bodies and inline handlers

Among 23 language routine pairs, 21 function declarations have neither a source nor an inline body. Lean proves that no external-source registration can supply the required body. The implicit PL/pgSQL DO pair has no block and cannot receive a typed built-in inline certificate. The remaining DO pair names another language. Its body requires the installed implementation's syntax and privileges.

A supplied `languageRoutineState` can distinguish a missing or denied language, an absent inline handler, and an alias of PostgreSQL's PL/pgSQL inline handler. Lone malformed PARALLEL settings and missing SUPPORT names are checked after creation privileges and before the missing language error.

`scripts/check_language_routine_production_pairs_cli.py` compares both spellings on five private PostgreSQL snapshots. The gate checks the installed alias against a valid block and the failing grammar body. An unrelated handler identity remains unsupported.
