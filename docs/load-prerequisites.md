# Backend library loading

The LOAD pair requires a backend-specific `libraryLoadState`. The contract records the filename, path search, role and file-identity obligations. Lean proves that a successful load records its identity, that loading another spelling of the same file preserves the session state and that failed permission checks exclude a certificate.

`scripts/check_load_production_pairs_cli.py` checks both spellings in private backends with a missing file, a restricted user, a first load and a previously loaded alias. The fixture names only the packaged PostgreSQL `auto_explain.so` through a temporary alias. Its setting survives rollback and preserves the configured value across a second load. No application library is involved.
