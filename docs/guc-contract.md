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
- `roles` supplies the original authenticated identity, role membership reachable with the PostgreSQL 16 SET option, superuser and read-all-settings privileges, effective per-parameter SET grants and accessible built-in text search configurations. The entries for `role` and `session_authorization` identify the current actor and session user. Changes of role are covered in idle sessions.
- Each `entries` row supplies the canonical case-sensitive name, its pg_settings context, type, units, enum values and integer bounds, plus list quoting, read restriction, SHOW ALL and RESET ALL flags. `current`, `onCommit`, `onRollback` and `reset` store the PostgreSQL display text and whether a SET overrides the reset source. An idle session has identical current, commit and rollback values. Transactional SET and SET LOCAL can make all three images differ. Default transaction settings also determine the next transaction's characteristics.
- `allSettings` attests completeness of the SHOW ALL and RESET ALL enumerations, including reset-eligible overrides. `closedNames` lists additional names whose absence from `entries` has been verified. That absence determines errors or creation of a custom placeholder. `reservedPrefixes` records extension prefixes already reserved in this backend. `quoteKeywords` comes from the non-unreserved categories of `pg_get_keywords()`. `timeZones` supplies known canonical PostgreSQL time-zone names.
- The native test constructs this input using backend catalogs and session observations. Its separate transaction runs execute COMMIT and ROLLBACK from the same initial connection state. The declarative certificate proves an exact transition with a well-formed successor. [Session transition](../SQLean/SessionGucContract/Spec.lean) · [Snapshot and checker](../SQLean/SessionGucContract/Checker.lean) · [Native fixture builder](../scripts/check_session_guc_cli.py)

Assignment checks cover registered Boolean settings, selected stock enums and abbreviations, integer limits and memory units, search-path and DateStyle lists, UTF8 client encoding, built-in text search configurations, custom placeholders and named or numeric time zones. Simple hour/minute interval forms have an exact offset conversion. SHOW reads any registered setting under the effective role. SHOW ALL returns visible rows in PostgreSQL name order with the descriptor `name, setting, description`. PostgreSQL parse-action errors for SET CATALOG and invalid time-zone fields, forbidden reset operations, fixed-at-startup variables, invalid values and early/late transaction restrictions have SQLSTATE diagnostics.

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
