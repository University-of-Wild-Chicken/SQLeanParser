import SQLean.InitialCatalog.ControlSettings

namespace Tests.ControlSettings
open SQLean SQLean.Advanced SQLean.InitialCatalog.ControlSettings

private def shows (key v display : String) : Bool := Id.run do
  let some c := check? (.assign .session [key] (.values [.text v])) | return false
  return c.issue.isNone && c.outcome.after == ⟨display,true⟩

private def rejects (key v : String) : Bool :=
  (check? (.assign .implicit (key.splitOn ".") (.values [.text v]))).bind
    (fun c => c.issue.map (·.code)) == some "postgresql.22023"

#guard shows "work_mem" "0100" "64kB"
#guard shows "work_mem" "65024B" "64kB"
#guard shows "work_mem" "63.5kB" "64kB"
#guard shows "work_mem" "64.5kB" "64kB"
#guard shows "work_mem" "65.5kB" "66kB"
#guard shows "work_mem" "0.1MB" "102kB"
#guard shows "work_mem" "1.234GB" "1264MB"
#guard shows "work_mem" "1.25e3" "1250kB"
#guard rejects "work_mem" "65023B"
#guard rejects "work_mem" "+.1MB"
#guard rejects "work_mem" "2mb"
#guard rejects "work_mem" "2TB"
#guard shows "vacuum_cost_delay" "40.0001ms" "40ms"
#guard shows "geqo_seed" "1e-3" "0.001"
#guard rejects "geqo_seed" "1.0001"
#guard shows "idle_session_timeout" "1.5h" "90min"
#guard rejects "lock_timeout" "+.1ms"
#guard rejects "statement_timeout" "1m"
#guard rejects "plpgsql.extra_warnings" "stricter"
#guard rejects "default_text_search_config" "absent_name"
#guard rejects "restrict_nonsystem_relation_kind" "vïew"
#guard shows "datestyle" "euro" "ISO, DMY"
#guard shows "timezone" "1e-101" "<+00>-00"
#guard shows "timezone" "0xAp0" "<+10>-10"
#guard rejects "timezone" "1.5 "
#guard rejects "timezone" "1e9999999999"
#guard (check? (.assign .implicit ["timezone"] (.values [.text "1 "]))).isNone
#guard (check? (.assign .implicit ["timezone"] (.values [.text "1e"]))).isNone
#guard (check? (.assign .implicit ["timezone"] (.values [.text "Other/City"]))).isNone
#guard (check? (.assign .implicit ["work_mem"] (.values [.text "0x10MB"]))).isNone
#guard (check? (.assign .implicit ["lc_numeric"] (.values [.text "other"]))).isNone
#guard (check? (.assign .implicit ["geqo_seed"] (.values [.text "1e-400"]))).isNone
#guard (check? (.assign .implicit ["application_name"] .fromCurrent)).any
  (fun c => c.outcome.after == ⟨"",true⟩)
#guard (check? (.assign .localScope ["work_mem"] (.values [.text "1.5MB"]))).any
  (fun c => c.issue.isNone && c.outcome.after == ⟨"4MB",false⟩)
#guard (check? (.special .session (.timeZone (.interval "bogus_8" none (some (.hour,none)) none)))).any
  (fun c => c.issue.any (·.code == "postgresql.22007"))

end Tests.ControlSettings
