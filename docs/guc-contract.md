# PostgreSQL session settings

## Standalone Boolean settings

The profile `sqlean-pg16-guc-v0.1` checks standalone autocommit SET, RESET and SHOW commands for `enable_seqscan`, `enable_indexscan` and `enable_hashjoin`. PostgreSQL 16 registers all three as Boolean settings with user-level SET permission and a factory default of ON. Config files, database defaults, role defaults and connection options can change the effective values.

Pass a JSON file with `--guc-state FILE --assurance contract` to describe the session before the command. This example has a role-level default of OFF for sequential scans and a current session override of ON.

```json
{
  "autocommit": true,
  "current": {"enable_seqscan": true, "enable_indexscan": true, "enable_hashjoin": true},
  "reset": {"enable_seqscan": false, "enable_indexscan": true, "enable_hashjoin": true}
}
```

A successful report gives the complete successor snapshot in `outputGucState`, the command tag, the exact output columns and `resultRows`. With the snapshot above, `RESET enable_seqscan` restores OFF, and a subsequent `SHOW "ENABLE_SEQSCAN"` returns one non-null text field named `enable_seqscan` containing `off`. With the option omitted, the contract assumes all three current and reset values equal their factory defaults.

SET and SET SESSION change the current value. The accepted Boolean values include unambiguous PostgreSQL prefixes, the numeric values 0 and 1 and their quoted forms. SET TO DEFAULT uses the setting's effective reset value. SET LOCAL outside an explicit transaction issues a warning and leaves the session unchanged. The checker declines transactional snapshots, unregistered settings and commands affecting all settings.

The independent Lean transition judgment resides in `SQLean/GucContract/Spec.lean`. The native gate runs the original and canonical command sequences on unprivileged PostgreSQL 16 sessions with role-specific defaults. It compares every current and reset value in `pg_settings`, plus emitted SHOW rows, descriptors, SQLSTATEs and SET LOCAL warnings. Its explicit transaction control checks the local value inside the block and its restoration after rollback.

```sh
python3 scripts/check_guc_cli.py --local-bin /usr/lib/postgresql/16/bin
```

## Catalog-backed sessions

The PostgreSQL typed AST represents dotted variable names, typed string, integer and numeric lists, SET FROM CURRENT, RESET and SHOW, and the SQL-standard spellings for time zones, roles, session authorization, schemas, character encodings and transaction characteristics. The parser checks a single statement against PostgreSQL's grammar before constructing the typed command. The 122 unchanged upstream sources and 46 grammar-generated witnesses have canonical typed round trips.

Supply `sessionSettings` inside the JSON passed to `--schema` to select `sqlean-pg16-session-settings-v0.1` in either assurance tier. Lean clients set `StatementContract.Context.sessionSettings`. A successful report returns `outputSessionSettings`, `outputColumns`, `resultRows`, `commandTag` and `warnings`. The successor is a reusable session snapshot. Database configuration files, prepared plans and other backend resources have their own contracts.

The snapshot records the following facts about a single backend.

- `phase` is `idle`, `active` or `failed`. An active snapshot refers to the outermost transaction. `snapshotTaken` records whether its first query snapshot has been acquired. `recovery` records hot standby.
- `roles` supplies the original authenticated identity, role membership reachable with the PostgreSQL 16 SET option, superuser and read-all-settings privileges, effective per-parameter SET grants and accessible built-in text search configurations. The entries for `role` and `session_authorization` identify the current actor and session user. Role changes support idle sessions and outermost transactions. In an active transaction all three role and session user images must resolve. If supplied, each `is_superuser` display must agree with its effective identity.
- Each `entries` row supplies the canonical case-sensitive name, its pg_settings context, type, units, enum values and integer bounds, plus list quoting, read restriction, SHOW ALL and RESET ALL flags. `current`, `onCommit`, `onRollback` and `reset` store the PostgreSQL display text and whether a SET overrides the reset source. An idle session has identical current, commit and rollback values. Transactional SET and SET LOCAL can make all three images differ. Default transaction settings also determine the next transaction's characteristics.
- `allSettings` attests completeness of the SHOW ALL and RESET ALL enumerations, including reset-eligible overrides. `closedNames` lists additional names whose absence from `entries` has been verified. That absence determines errors or creation of a custom placeholder. `reservedPrefixes` records extension prefixes already reserved in this backend. `quoteKeywords` comes from the non-unreserved categories of `pg_get_keywords()`. `timeZones` supplies known canonical PostgreSQL time-zone names.
- The native test constructs this input using backend catalogs and session observations. Its separate transaction runs execute COMMIT and ROLLBACK from the same initial connection state. The declarative certificate proves an exact transition with a well-formed successor. [Session transition](../SQLean/SessionGucContract/Spec.lean) · [Snapshot and checker](../SQLean/SessionGucContract/Checker.lean) · [Native fixture builder](../scripts/check_session_guc_cli.py)

Assignment checks cover registered Boolean settings, selected stock enums and abbreviations, integer limits and memory units, search-path and DateStyle lists, UTF8 client encoding, built-in text search configurations, custom placeholders and named or numeric time zones. Simple hour/minute interval forms have an exact offset conversion. SHOW reads any registered setting under the effective role. SHOW ALL returns visible rows in PostgreSQL name order with the descriptor `name, setting, description`. PostgreSQL parse-action errors for SET CATALOG and invalid time-zone fields, forbidden reset operations, fixed-at-startup variables, invalid values and early/late transaction restrictions have SQLSTATE diagnostics.

### Transactional identity and scalar diagnostics

`SET ROLE` checks the current session user's SET-option memberships. `SET SESSION AUTHORIZATION` checks the authenticated login and clears the selected role. A local change can affect only the immediate identity while a following session assignment affects both the immediate and committed settings. For example, after a superuser runs `SET LOCAL SESSION AUTHORIZATION settings_reader` and `RESET ROLE`, the reader is effective until commit. The committed superuser flag comes from the committed role and session user.

For a UTF8 database, [client encoding checks](client-encoding.md) resolve aliases, validate the conversion pair and distinguish an unknown encoding from an unavailable conversion. A bounded malformed time-zone interval with a checked unknown word and a numeric suffix yields `22007` or, when the numeric field overflows before word recognition, `22015`. The [input failure proof](../SQLean/SessionGucContract/Checker.lean) requires the ordinary transition to have no decision. Earlier SQLSTATEs, including `25P02` for failed transactions, keep precedence. Known encodings requiring a conversion and unobserved zone spellings may still need additional facts.

The [generated settings replay](../scripts/check_session_setting_pairs_cli.py) checks 66 generated pairs and 39 controls in both assurance tiers against PostgreSQL 16.15. For the compact table descriptor, 21 generated commands have valid actions, six have scalar input failures, one has an impossible snapshot identifier and 38 require a settings catalog. The supplied projection includes 14 settings, five closed names, role membership, quoting facts and backend-verified POSIX zone spellings. The two generated role names start absent.

| Supplied session | Generated valid | Generated invalid | Controls valid | Controls invalid |
|---|---:|---:|---:|---:|
| Idle | 33 | 33 | 33 | 6 |
| Active before first snapshot | 33 | 33 | 33 | 6 |
| Active after first snapshot | 28 | 38 | 32 | 7 |

Fresh connections compare both SQL spellings, first SQLSTATEs, warnings, command tags, SHOW results and the displayed settings immediately and after independent commit and rollback runs. Seven command chains use returned snapshots for subsequent commands. Registering the generated roles changes four missing-role errors to successes. A session user without SET membership then gets two permission errors. These checks observe display values and preserve setting metadata. They do not measure internal GUC source ranks.

### Stock setting actions

With an empty table list and no registered session, the [stock action checker](../SQLean/SessionGucContract/Stock.lean) can decide individual SET and RESET commands whose effect has a fixed form. It uses the [same scalar rules](../SQLean/SessionGucContract/Spec.lean) as the complete session checker. The stock profile assumes a usable session outside a failed transaction and the standard PostgreSQL 16.15 USERSET entries with unmodified hooks.

The compact `staticContract` records the setting key, command scope and action. For example, `SET XML OPTION DOCUMENT` sets the display to `document`. `RESET TIME ZONE` restores the backend's effective reset value. `SET SCHEMA 'a,b'` assigns a single identifier, quoted by the backend. A refused action records its SQLSTATE. A successful write has no output columns or rows. Supply `sessionSettings` to obtain concrete current, commit and rollback images and session-dependent warnings.

The rule covers stock planner switches, selected Boolean and enum variables, short printable application names, lists of search-path identifiers, whole and quarter-hour numeric offsets below 16 hours in magnitude, and resets including client encoding. Named zones, extension variables, role changes, FROM CURRENT and transaction checks can require other observations. A supplied snapshot takes priority.

For every matching session, `Checked.transfer` determines the complete transition. The proof of `Checked.certificate` checks that replacing the affected entry preserves the legal session invariants, including the role entries, check-hook metadata and idle images. `Checked.iff_success` characterizes certificate existence in both directions.

The [native comparison](../scripts/check_stock_settings_cli.py) checks 290 commands deferred by parser `4d4fb847`. PostgreSQL accepted 201 and rejected 89. Two refusals concern OIDs and 87 concern parameter values. Source and canonical forms count once. The gate compares immediate and rollback images, plus five commit controls and twelve controls that still need a session.

#### Numeric settings, enums and partial updates

The [stock value comparison](../scripts/check_stock_values_cli.py) replays 789 command and session combinations that parser `a60e13f7` deferred. PostgreSQL accepted 492 and rejected 297 with SQLSTATE 22023. Each comparison uses the source spelling and the parser's rendering. It checks the immediate display and the value after rollback or commit. The reset check reads the effective default inside a separate transaction. An initial setting can already differ from that default.

* Each numeric specification records the unit and the catalog bounds used by the checker. A supplied entry must match those attributes to use the stock rule. The profile assumes PostgreSQL 16.15 with 8 kB blocks and LZ4 support for the toast compression enum.
* Memory amounts use bare catalog units or kB, MB, GB and TB. Block counts round to nearest, with even ties. The proofs `roundedBlocks_nearest` and `roundedBlocks_half` bound the error and characterize the tie. For example, both 12 kB and 20 kB yield 16 kB for an 8 kB block setting.
* Planner costs admit integral displays through six digits. Delays include whole microseconds and selected millisecond decimals. Timeout conversions also admit fractional seconds with up to three fractional digits. Unsupported numeric spellings retain their prerequisites.
* Enum checks include the hidden aliases for Boolean-like values and message levels. For example, `SET client_min_messages TO debug` selects `debug2`.
* A `dateStyle` action inherits missing components from the current display. German supplies DMY unless the input gives another order. The `searchPath` action quotes each name before joining, so a comma inside an identifier remains part of that identifier. A single name keeps the earlier `identifier` representation.

Before the transaction mode rules, the [vendored settings replay](../scripts/check_vendored_guc_contracts.py), the compact profile preserved all 190 previous actions and decided 187 additional statements. The 370 acceptances and seven refusals left 282 of the 659 commands conditional. With a complete session snapshot the same statements still yield 476 acceptances and 183 refusals.

#### Transaction modes

The [transaction mode plan](../SQLean/SessionGucContract/Spec.lean) records each assignment in order. For instance, `SET SESSION CHARACTERISTICS AS TRANSACTION READ ONLY, READ WRITE` first enables and then disables the read-only default. The active transaction keeps its own mode. Commit carries the final session default into the next transaction. A LOCAL change expires at the boundary, and rollback restores the original state. The compact action keeps a symbolic read for `FROM CURRENT` and a symbolic reset for `DEFAULT` or `RESET`.

On a PostgreSQL 16.15 primary with the standard transaction settings, the checker can decide a change to read-only mode even after the first snapshot. Changes to read-write mode, isolation or deferrability in the running transaction can require additional facts. The compact checker retains their session prerequisite. A registered session supplies the phase, snapshot state, current and reset values and commit and rollback images.

The [native replay](../scripts/check_transaction_mode_actions_cli.py) checks 327 commands while idle, inside a transaction and after a snapshot. It compares both spellings and the resulting session values. In the 659-command upstream replay, seven more commands have valid actions with no session inventory. This brings compact results to 377 valid, seven invalid and 275 unsupported. A full snapshot still yields 476 valid and 183 invalid.

#### Session identity actions

A configured default role can differ from the login name. For example, suppose the login is alice, with analyst as her default role.

* `SET ROLE NONE` removes the explicit role selection. The session user becomes the effective user.
* `RESET ROLE` restores analyst without repeating the membership check on the cached binding.
* `SET SESSION AUTHORIZATION bob` changes the session user to bob and clears the selected role. `RESET SESSION AUTHORIZATION` restores both alice and analyst.

The [identity action checker](../SQLean/SessionGucContract/IdentityActions.lean) reports a symbolic change when the displays are unknown. A supplied `sessionSettings` snapshot computes the current, commit and rollback images, including the effective superuser flag. A LOCAL change expires at commit. Restoring the role alone preserves a prior LOCAL authorization without copying it into the commit image.

With an empty table list, `schemaState` supplies a complete role list and the current user's effective SET privileges. Missing targets yield 22023. When the current and session users coincide, a resolved SET ROLE target requires a SET grant or self-selection. When those users differ, the current user's privileges do not establish what the session user may select. For a named session authorization the original authenticated principal is required even if both current identities agree.

With a complete membership graph, the [role selection checker](membership-identities.md) can follow SET grants from the session user even after a role switch. The optional `sessionLogin` field supplies the original principal for named session authorization.

The [native identity replay](../scripts/check_identity_actions_cli.py) counts 300 newly decided cases and 132 controls with missing facts. In a separate check with a nonstandard login default, 45 cached reset operations match PostgreSQL. The previous parser gave 22 incorrect role images and seven erroneous 42501 refusals. At that checkpoint the 659-command compact replay gave 380 valid, seven invalid and 272 unsupported results. The role projection checks the effect of adding a complete role list separately.

#### Settings fixed during a session

For a compact schema such as `{"tables":[]}`, the [fixed setting rule](../SQLean/SessionGucContract/Spec.lean) covers the 176 names visible in the pinned server's `pg_settings` with context `internal`, `postmaster`, `sighup`, `backend` or `superuser-backend`. It assumes a legal idle or top-level active session and stock PostgreSQL 16.15 permissions and list flags. The caller can be an ordinary role or a superuser.

* `SET block_size TO 50`, `RESET autovacuum` and `SET LOCAL jit_provider TO DEFAULT` fail with `55P02`. The backend checks the setting context before interpreting the new value.
* `SET block_size TO a, b` fails earlier with `22023` during list flattening. Six names accept lists, so `SET listen_addresses TO a, b` reaches the context check.
* `SET jit_provider FROM CURRENT` needs read access. The compact contract leaves this and 17 other restricted reads open. An ordinary role without a grant encounters `42501` before the context check.

`Stock.Fixed.Checked.reject` proves the SQLSTATE for every matching supplied session and `excludes` rules out a successful certificate. The [differential test](../scripts/check_fixed_settings_cli.py) enumerates the five contexts, compares both SQL renderings under two roles and checks the ordered outcomes against a pinned digest. Of 880 commands, 862 have a fixed refusal and 18 depend on the role.

The [fixed settings replay](corpus/typed-coverage-v0.37/2026-12-22-fixed-settings/README.md) retained 387 earlier decisions and identified seven additional refusals with `55P02`.

### Decimal time zone offsets

The [offset reader](time-zone-offsets.md) checks quoted and unquoted hours, including exponent notation and fractional seconds. The [current replay](corpus/typed-coverage-v0.37/2026-12-22-time-zone-offsets/vendored-guc-contracts.json) retains all 396 previous actions and decides five additional upstream settings. With just an empty table list the 659 commands yield 387 valid, 14 invalid and 258 unsupported. The supplied session still decides all 659.

### Client encoding without a session inventory

The [client encoding replay](corpus/typed-coverage-v0.37/2026-12-22-client-encoding/vendored-guc-contracts.json) retains all 394 earlier actions and accepts two additional commands, `SET client_encoding TO 'UTF8'` and `SET client_encoding TO UTF8`. Both display `UTF8`. Across the 659 settings statements, that checkpoint gave 382 valid, 14 invalid and 263 unsupported. The supplied session still decides all 659.

### Session setting prerequisites

With either `{"tables":[]}` or `{"tables":[],"rawModeVariables":[]}`, a command that needs the settings catalog receives a [typed prerequisite](../SQLean/SessionPrerequisites.lean) under `staticContract`. It records the operation, scope, ordered setting names and input form. For example, the two occurrences of `DEFERRABLE` in `SET TRANSACTION DEFERRABLE, DEFERRABLE` both designate `transaction_deferrable`. The result remains `unsupported` until a supplied `SessionGucContract.State` resolves the request.

A snapshot identifier containing a character outside the hexadecimal and dash alphabet cannot designate an exported snapshot. The compact result for `SET TRANSACTION SNAPSHOT 'value_1'` is `invalid` with `guc.snapshot`. It leaves the first SQLSTATE open. Under the supplied outermost transaction profile, a failed transaction gives `25P02`, LOCAL gives `0A000`, an acquired query snapshot gives `25001`, and read committed or read uncommitted gives `0A000`. At repeatable read or serializable before the first snapshot the malformed identifier gives `22023`. Import of a plausible identifier still depends on the exporting transaction.

An entry with `vartype` set to `extension-string` describes a registered user string without check, assign or display hooks, units, enum labels, read restrictions or list quoting. The supplied `listInput` flag controls list flattening. Core names and aliases cannot use this marker. The [native replay](../scripts/check_setting_prerequisites_cli.py) registers three such settings with a [small test module](../fixtures/session_settings/custom.c) compiled in a temporary directory. Each spelling and terminal transaction outcome uses a fresh local backend.

The replay covers 68 generated pairs. In addition to the snapshot failure, `RESET TRANSACTION ISOLATION LEVEL` cannot succeed because transaction-local variables disallow individual reset. For these two inputs a registered session selects the first SQLSTATE. Of the other 66 pairs, 23 now have valid stock actions. The remaining 43 retain a typed prerequisite in the compact profile.

An active stock backend accepts 35 and rejects 32 of the 67 individual commands. With the test settings, initialized dotted placeholders and the two extra roles, 65 succeed and two fail. Successful commands compare immediate, commit and rollback displays of the affected settings and any result rows. The separate `RESET ALL` case checks a complete inventory with an overridden `work_mem`, then checks that a partial inventory defers. These bounded observations depend on the supplied registrations.

### Optional check-hook metadata

Supply `sessionSettings.hooks` when validating assignments that depend on this installation or backend. A snapshot that omits the object keeps its existing behavior. The checker preserves the object in the successor state.

| Field | Meaning |
|---|---|
| `tableMethods`, `indexMethods` | Complete lists of table and index access-method names from `pg_am`. Each name belongs to one list. |
| `tablespaces` | Complete list of names from `pg_tablespace`. |
| `locales` | Observations with fields `setting`, `spelling`, and Boolean `installed`. The category and spelling must both match. An unobserved locale remains unsupported. |
| `stackLimitBytes` | Server process stack limit in bytes. A value of zero means unknown. PostgreSQL reserves 512 KiB above `max_stack_depth`. |
| `tempBuffersUsed` | Whether the backend has already initialized local buffers. Once initialized, `temp_buffers` can retain its value but cannot change. |

Set `listInput` and `listQuote` for `session_preload_libraries` and `output_plugin_libraries`. For `createrole_self_grant` and `restrict_nonsystem_relation_kind`, set only `listInput`. Include independently checked POSIX zone spellings in `timeZones` when needed.

The [vendored settings replay](../scripts/check_vendored_guc_contracts.py) reads catalog names from a private PostgreSQL 16.15 database. It checks locale availability on that host, compares fresh sessions with a backend that has used temporary buffers, and repeats the affected assignments after registering a second table access method. An index method used as a table method gives `55000`. An absent name gives `22023`.

Independent rules are still needed for arbitrary extension check hooks, arbitrary encoding conversions, full interval/date/time-zone value parsing, snapshot identifier imports, nested transactions and security-definer or parallel contexts. These settings claims assume stable catalog and role identities, GUC metadata, built-in hooks, locale and the declared session images. The `unsupported` result identifies inputs outside these rules.

```sh
python3 scripts/check_session_guc_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_session_setting_pairs_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_setting_prerequisites_cli.py --local-bin /usr/lib/postgresql/16/bin
```

## Persistent system configuration

ALTER SYSTEM SET, SET TO DEFAULT, RESET and RESET ALL update the ordered
entries of `postgresql.auto.conf`. The `systemConfigState` snapshot supplies
the file contents, effective per-parameter ALTER SYSTEM privileges, file
eligibility and domain from the installed PostgreSQL catalog. A successful
check returns the new file entries. Session effects depend on a later reload
or restart.

The static rules cover Boolean values, canonical decimal integers in the
registered range and registered enum values. Settings with other validation
hooks can be reset. Transactions and read-only settings have separate rejection
rules. [Configuration rules](../SQLean/SystemConfigContract/Spec.lean) · [Native file comparison](../scripts/check_system_config_cli.py)

## Read-only transactions and DDL

When a validated `sessionSettings` image has phase `active` and reports
`transaction_read_only` as `on`, the [utility rules](../SQLean/UtilityAccess.lean)
reject covered DDL with `25006`. This guard follows grammar actions and
precedes object lookup. For example, a missing target of `ALTER TABLE`
can still give `25006` before the server looks up the table. An omitted
setting, the next transaction's default or a rollback image alone cannot
establish this refusal.

The guard uses typed commands classified as writes in PostgreSQL 16.15
[`ClassifyUtilityCommandAsReadOnly`](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/tcop/utility.c#L135-L222).
It leaves `ALTER SYSTEM`, `CALL`, `DO`, `COPY`, queries and commands
such as `CREATE TABLE AS SELECT` that analyze a child query first to their
own rules. A command that passes this guard can still fail other checks.

The [native comparison](../scripts/check_read_only_ddl_cli.py) tests both
spellings of 2,151 commands in 48 typed AST families. PostgreSQL rejects
all with `25006`. The previous checker rejected 396 and deferred 1,755
with the same session image. Additional controls test executable and
quoted SQL routines, PL/pgSQL, temporary tables and malformed settings.
