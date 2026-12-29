# Stock setting checks in PostgreSQL 16.15

With an empty table list and no session snapshot, the
[session checker](../SQLean/SessionGucContract/Spec.lean) can certify a
single SET or RESET effect under the stock conditions printed by the
[contract](../SQLean/SessionGucContract/Stock.lean). It leaves the previous
setting, the transaction phase and the reset value symbolic. SET LOCAL
expires at commit. A rollback restores the prior rollback image.

| Setting | Inputs resolved without a session snapshot |
| --- | --- |
| createrole_self_grant | An empty list or a comma-separated list of set and inherit |
| restrict_nonsystem_relation_kind | An empty list or a comma-separated list of view and foreign-table |
| default_table_access_method | heap is a table method. The six built-in index methods give 55000. An empty name gives 22023. |
| default_tablespace | An empty string, pg_default or pg_global |
| lc_numeric, lc_time, lc_monetary | C or POSIX |

List elements accept optional double quotes and ASCII case variants.
The scanner treats space, tab, newline, form feed and carriage return as
whitespace outside the element. Repetition is legal. A comma or a quote
inside a name rules out every member of these two finite lists. A missing
element or an unknown ASCII keyword gives 22023. The display retains the
spelling of the flattened input, including quotes and whitespace. Non-ASCII
lists remain conditional. Multiple values for a scalar give 22023.

The stock projection assumes the built-in access methods and tablespaces
retain their installed kinds. The theorem Stock.method_agrees allows
additional access methods. For a supplied session, a scalar value must
agree with the session's hook observations to use this projection. The
ordinary session checker handles other cases. An unobserved locale in
a partial snapshot stays conditional. A name outside the built-in methods
or tablespaces needs an inventory. SET FROM CURRENT needs a current image.

[Lean examples](../Tests/SettingHooks.lean) exercise the public typed AST.
The [native comparison](../scripts/check_setting_hooks_cli.py) checks 96
commands, including ten upstream statements, in source and canonical form.
It checks execution in a transaction, resulting displays, commit or rollback
and SQLSTATEs. Six additional checks vary supplied method, tablespace and
locale evidence. Ten controls retain an unmet prerequisite. The
[upstream replay](../scripts/check_vendored_guc_contracts.py) independently
checks autocommit outcomes for all 659 statements and preserves all 401
previously determined actions on the same SQL.
