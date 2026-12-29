# Session settings at standalone entry

An active transaction can make a SET command behave differently.
For example, `SET TRANSACTION READ WRITE` in an idle session succeeds
with a warning and has no lasting effect. Inside a transaction, its
outcome can depend on prior statements and the transaction mode.

With an explicit empty table list the [standalone rule](../SQLean/InitialCatalog/StandaloneUtility.lean)
can supply the [initial settings](../SQLean/InitialCatalog/Settings.lean)
to the [session checker](../SQLean/SessionGucContract/Checker.lean).
The result assumes PostgreSQL 16.15 on a primary with the documented
configuration, idle autocommit, PL/pgSQL loaded, no custom settings
and the listed hook facts. An explicit session state takes precedence.
The rule tries the bootstrap transition and then, where available, the
stock hook inventory. It leaves result-bearing successes to the existing
descriptor checks.

Read `sessionLookup` for the previous diagnostic, relevant input state,
hook availability and either the successor or a SQLSTATE. A success
also exposes the command tag, warnings and empty result rows.
The theorem `determinate` shows that two certificates at the same site
for the same state and command have identical outputs.

The [live replay](../scripts/check_session_lookup_cli.py) gives each
spelling its own backend. It compares the SQLSTATE, command tag, warnings
and effective settings, including unchanged values after failed commands.
A custom setting control checks that a previously installed placeholder
can change the answer to SHOW.
The [26 upstream commands](corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/session-lookup.json)
produce 12 successes and 14 errors. Seven of 33 generated commands succeed.

The [vendored settings replay](../scripts/check_vendored_guc_contracts.py)
also checks 23 of those commands in its fixed 659-command cohort. For
these 23, `staticContract.status` records the outstanding catalog
prerequisite. The enclosing status reflects the lookup in the idle
session. The replay checks all nine successes and 14 rejections against
both native spellings, including warnings on success and the absence
of a successor state after a rejection.

With an explicit empty table list, the 659 commands yield 629 conditional
successes and 30 errors. With the complete session snapshot, they yield
476 successes and 183 errors. The difference is 153 role assignments
whose required target identities are absent in the initial session.
