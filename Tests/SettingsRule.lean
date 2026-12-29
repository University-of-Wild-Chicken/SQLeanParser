import SQLean.InitialCatalog.SettingsRule
import SQLean.AdvancedParser

namespace SQLean.Tests.SettingsRule
open InitialCatalog.SettingsRule

private def status (sql : String) : Option String := do
  let .ok (.rule cmd) := Advanced.parse ("CREATE " ++ sql) | none
  return (← check? cmd).issue.getD "00000"

private def action := " WHERE new.name = old.name DO SELECT set_config(old.name, new.setting, 'f')"

#guard columns.length == 17
#guard target.owned && !target.systemProtected
#guard status ("RULE pg_settings_u AS ON UPDATE TO pg_settings" ++ action) == some "42710"
#guard status "RULE pg_settings_n AS ON UPDATE TO pg_settings DO INSTEAD NOTHING" == some "42710"
#guard status ("OR REPLACE RULE pg_settings_u AS ON UPDATE TO pg_settings" ++ action) == some "00000"
#guard status ("RULE r AS ON UPDATE TO pg_catalog.pg_settings" ++ action) == some "00000"
#guard status "RULE r AS ON UPDATE TO pg_settings DO INSTEAD NOTHING" == some "00000"
#guard status "RULE r AS ON UPDATE TO pg_settings WHERE old.sourceline = new.sourceline DO NOTHING" ==
  some "00000"
#guard status "RULE r AS ON UPDATE TO pg_settings WHERE old.pending_restart = new.pending_restart DO NOTHING" ==
  some "00000"
#guard status "RULE r AS ON UPDATE TO pg_settings DO SELECT pg_catalog.set_config(new.name, old.setting, true)" ==
  some "00000"
#guard status "RULE pg_settings_u AS ON UPDATE TO pg_settings WHERE new.bad = old.name DO NOTHING" ==
  some "42703"
#guard status "RULE pg_settings_u AS ON UPDATE TO pg_settings DO SELECT set_config(old.name, new.bad, 'f')" ==
  some "42703"
#guard status "RULE pg_settings_u AS ON UPDATE TO pg_settings DO SELECT set_config(old.name, new.setting, 'x')" ==
  some "22P02"
#guard status ("RULE r AS ON UPDATE TO public.pg_settings" ++ action) == none
#guard status ("RULE r AS ON UPDATE TO pg_class" ++ action) == none
#guard status ("RULE r AS ON DELETE TO pg_settings" ++ action) == none
#guard status "RULE r AS ON UPDATE TO pg_settings DO SELECT other(old.name, new.setting, true)" == none
#guard status "RULE r AS ON UPDATE TO pg_settings DO SELECT set_config(old.name, new.setting, true) WHERE false" == none

end SQLean.Tests.SettingsRule
