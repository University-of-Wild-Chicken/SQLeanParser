import SQLean.InitialCatalog.ResourceAnalysis

namespace SQLean.Tests.ResourceAnalysis
open InitialCatalog.ResourceAnalysis

private def config (value : String) : String := Id.run do
  let some c := AutoConfig.analyze? (.set ["work_mem"] (some [.text value])) | return "outside"
  return (c.issue.map (·.code)).getD "ok"
#guard config "12MB" == "ok"
#guard config "63kB" == "postgresql.22023"
#guard config "64kB" == "ok"
#guard config "64MB" == "ok"
#guard config "1TB" == "ok"
#guard config "2TB" == "postgresql.22023"
#guard config "64KB" == "outside"
#guard config "010MB" == "outside"
#guard config "1.5MB" == "outside"
#guard config "77" == "outside"
#guard AutoConfig.normalize? "12MB" == some 12288
#guard AutoConfig.update "work_mem" "12MB" [("WORK_MEM","4MB"),("other","yes")] ==
  [("other","yes"),("work_mem","12MB")]

private def validator (schema file : String) : String := Id.run do
  let sql := "CREATE FUNCTION " ++ schema ++ ".demo(text) RETURNS void AS '" ++ file ++
    "', 'entry' LANGUAGE C STRICT"
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? "language_routine.catalog" stmt | return "outside"
  return (c.issue.map (·.code)).getD "ok"
#guard validator "pg_temp" "%s" == "postgresql.58P01"
#guard validator "pg_temp" "sample_%d" == "postgresql.58P01"
#guard validator "public" "%s" == "outside"
#guard validator "pg_temp" "module" == "outside"
#guard validator "pg_temp" "/tmp/%s" == "outside"

end SQLean.Tests.ResourceAnalysis
