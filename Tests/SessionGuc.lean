import SQLean.StatementContract
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced SessionGucContract

private def baseValue (s : String) : SessionGucContract.Value := ⟨s,false⟩

private def setting (name vartype text : String) : Entry :=
  {name,context := "user",vartype,min := 0,max := 0,unit := "",enums := [],
   listInput := false,listQuote := false,showAll := true,resetAll := true,readRestricted := false,
   description := none,current := baseValue text,onCommit := baseValue text,onRollback := baseValue text,reset := baseValue text}

private def settings : State :=
  {phase := "active",snapshotTaken := false,recovery := false,authenticated := "reader",
   roles := [⟨"reader",false,false,[],[],[]⟩],entries := [setting "role" "string" "none",
    setting "session_authorization" "string" "reader",setting "application_name" "string" "psql"],
   allSettings := false,closedNames := ["example.checked"],reservedPrefixes := [],quoteKeywords := [],timeZones := []}

private def guc (s : String) : IO GucCommand := do
  let .guc c ← expectOk s (Advanced.parse s) | throw (IO.userError s!"expected SET/SHOW/RESET: {s}")
  return c

example (c : Certificate before cmd) : transition before cmd = .ok c.output := c.step

private def hookFacts : HookCatalog :=
  {tableMethods := ["heap"], indexMethods := ["btree"], tablespaces := ["pg_default","pg_global"],
   locales := [⟨"lc_time","C",true⟩,⟨"lc_time","absent_locale",false⟩],
   stackLimitBytes := 8388608, tempBuffersUsed := false}

private def hookTests : IO Nat := do
  let temp := {setting "temp_buffers" "integer" "8MB" with min := 100, max := 1073741823, unit := "8kB"}
  let stack := {setting "max_stack_depth" "integer" "2MB" with context := "superuser", min := 100, max := 2147483647, unit := "kB"}
  let libraries := {setting "session_preload_libraries" "string" "" with context := "superuser", listInput := true, listQuote := true}
  let kinds := {setting "restrict_nonsystem_relation_kind" "string" "" with listInput := true}
  let state := {settings with
    roles := [⟨"reader",true,true,[],[],[]⟩], hooks? := some hookFacts,
    entries := settings.entries ++ [temp,stack,libraries,kinds,
      setting "default_table_access_method" "string" "heap", setting "default_tablespace" "string" "",
      setting "lc_time" "string" "C"]}
  let mut count := 0
  for snapshot in [settings,state] do
    let json := Lean.Json.mkObj [("tables", Lean.Json.arr #[]), ("sessionSettings", Lean.toJson snapshot)]
    let roundtrip ← expectOk "session hooks" (SessionGucContract.decode json.compress)
    SQLean.Tests.assert (roundtrip == some snapshot) "session hook metadata did not round trip"
    SQLean.Tests.assert (((Lean.toJson snapshot).getObjVal? "hooks").isOk == snapshot.hooks?.isSome)
      "an omitted host catalog must remain absent"
    count := count + 1
  for (sql,n,expected) in [
      ("SET temp_buffers = 100",temp.name,"800kB"),
      ("SET max_stack_depth TO '7680kB'",stack.name,"7680kB"),
      ("SET session_preload_libraries TO 'test-lib'",libraries.name,"\"test-lib\""),
      ("SET restrict_nonsystem_relation_kind TO view, 'foreign-table'",kinds.name,"view, foreign-table"),
      ("SET lc_time TO 'C'","lc_time","C"),
      ("SET default_table_access_method = heap","default_table_access_method","heap"),
      ("SET default_tablespace = pg_global","default_tablespace","pg_global")] do
    let cmd ← guc sql
    let c ← expectOk sql ((SessionGucContract.check state cmd).mapError reprStr)
    SQLean.Tests.assert (c.output.state.hooks? == state.hooks? &&
      c.output.state.entries.any (fun e => e.name == n && e.current.display == expected)) sql
    count := count + 1
  for (sql,code) in [
      ("SET temp_buffers = 99","22023"),
      ("SET max_stack_depth TO '7681kB'","22023"),
      ("SET default_table_access_method = heap2","22023"),
      ("SET default_table_access_method = btree","55000"),
      ("SET default_tablespace = absent_space","22023"),
      ("SET lc_time TO 'absent_locale'","22023"),
      ("SET restrict_nonsystem_relation_kind = 'table'","22023")] do
    let cmd ← guc sql
    match SessionGucContract.check state cmd with
    | .error (.invalid d) => SQLean.Tests.assert (d.code == "postgresql." ++ code) sql
    | _ => throw (IO.userError s!"expected {code} for {sql}")
    count := count + 1
  let method ← guc "SET default_table_access_method = heap2"
  let extended := {state with hooks? := some {hookFacts with tableMethods := ["heap","heap2"]}}
  let _ ← expectOk "method registration" ((SessionGucContract.check extended method).mapError reprStr)
  let used := {state with hooks? := some {hookFacts with tempBuffersUsed := true}}
  match SessionGucContract.check used (← guc "SET temp_buffers = 100") with
  | .error (.invalid d) => SQLean.Tests.assert (d.code == "postgresql.22023") "temp buffer lock"
  | _ => throw (IO.userError "a session using temporary buffers cannot resize them")
  let inconsistent := {state with hooks? := some {hookFacts with indexMethods := ["heap"]}}
  match SessionGucContract.check inconsistent method with
  | .error (.invalid d) => SQLean.Tests.assert (d.code == "guc.catalog") "ambiguous access method"
  | _ => throw (IO.userError "ambiguous access method was admitted")
  for (snapshot,cmd) in [({state with hooks? := none},method),
      (state,← guc "SET lc_time = 'unobserved_locale'"),
      ({state with hooks? := some {hookFacts with stackLimitBytes := 0}},← guc "SET max_stack_depth = 128")] do
    match SessionGucContract.check snapshot cmd with
    | .error (.unsupported _) => pure ()
    | _ => throw (IO.userError "an unobserved host fact decided SET")
  return count + 6

private def identityTests : IO Nat := do
  let su := {setting "is_superuser" "bool" "off" with context := "internal"}
  let state := {settings with
    roles := [⟨"reader",false,false,["member"],[],[]⟩, ⟨"member",false,false,[],[],[]⟩,
              ⟨"administrator",true,true,[],[],[]⟩],
    entries := settings.entries ++ [su, setting "TimeZone" "string" "UTC", setting "client_encoding" "string" "UTF8"],
    timeZones := ["UTC","ALPHA_2"]}
  let allowed ← guc "SET ROLE member"
  let cert ← expectOk "direct SET grant" ((SessionGucContract.check state allowed).mapError reprStr)
  SQLean.Tests.assert (cert.output.state.entries.any fun e => e.name == "role" &&
    e.current.display == "member" && e.current == e.onCommit && e.onRollback == e.reset) "active role images"
  let cleared ← guc "SET LOCAL ROLE NONE"
  let clearedCert ← expectOk "local role" ((SessionGucContract.check cert.output.state cleared).mapError reprStr)
  SQLean.Tests.assert (clearedCert.output.state.entries.any fun e => e.name == "role" &&
    e.current.display == "none" && e.onCommit.display == "member" && e.onRollback == e.reset) "local role images"
  let zone ← guc "SET TIME ZONE alpha_2"
  let observed ← expectOk "observed zone" ((SessionGucContract.check state zone).mapError reprStr)
  SQLean.Tests.assert (observed.output.state.entries.any fun e =>
    e.name == "TimeZone" && e.current.display == "ALPHA_2") "zone spelling"
  let mut count := 3
  for (sql,code) in [
      ("SET ROLE administrator","42501"), ("SET ROLE missing","22023"),
      ("SET SESSION AUTHORIZATION member","42501"), ("SET LOCAL SESSION AUTHORIZATION missing","22023"),
      ("SET TIME ZONE INTERVAL (2) 'mystery_7'","22007"),
      ("SET TIME ZONE INTERVAL 'mystery_2562047789' HOUR","22015"),
      ("SET NAMES 'unknown_charset'","22023")] do
    let cmd ← guc sql
    match SessionGucContract.check state cmd with
    | .error (.invalid d) => SQLean.Tests.assert (d.code == "postgresql." ++ code) sql
    | _ => throw (IO.userError s!"expected {code} for {sql}")
    count := count + 1
  let badImage := {state with entries := state.entries.map fun e =>
    if e.name == "role" then {e with onRollback := baseValue "missing"} else e}
  for (snapshot,cmd) in [(badImage,allowed), (settings,← guc "SET NAMES 'unknown_charset'"),
      (settings,← guc "SET TIME ZONE INTERVAL 'mystery_7' HOUR"),
      (state,← guc "SET TIME ZONE INTERVAL 'year_5'"),
      (settings,← guc "SET NAMES 'LATIN1'"), ({state with timeZones := []},zone)] do
    match SessionGucContract.check snapshot cmd with
    | .error (.unsupported _) => pure ()
    | _ => throw (IO.userError "unexpected session decision without the required evidence")
    count := count + 1
  let latin ← guc "SET NAMES 'LATIN1'"
  let changed ← expectOk "SET NAMES" ((SessionGucContract.check state latin).mapError reprStr)
  SQLean.Tests.assert (changed.output.state.entries.any fun e =>
    e.name == "client_encoding" && e.current.display == "LATIN1") "encoding display"
  let missing ← guc "SET NAMES 'unknown_charset'"
  match SessionGucContract.check {state with phase := "failed"} missing with
  | .error (.invalid d) => SQLean.Tests.assert (d.code == "postgresql.25P02") "aborted transaction precedes decoder"
  | _ => throw (IO.userError "expected failed session")
  return count + 2

def sessionGucTests : IO Nat := do
  for sql in ["SET userland.name TO 1, -2, 3.25, 'a'", "SET LOCAL work_mem FROM CURRENT",
      "SET TIME ZONE INTERVAL '4:10' HOUR TO MINUTE", "RESET \"Custom\".thing", "SHOW SESSION AUTHORIZATION",
      "SET SESSION CHARACTERISTICS AS TRANSACTION READ ONLY, NOT DEFERRABLE","SET XML OPTION CONTENT",
      "SET LOCAL \"Local\".level = 1", "SET NAMES", "SET TIME ZONE -1.5"] do
    let cmd ← guc sql
    let rendered := Advanced.renderPostgres (.guc cmd)
    SQLean.Tests.assert (cmd == (← guc rendered)) s!"Setting command lost information: {rendered}"
  for sql in ["SET LOCAL application_name TO 'inside'", "SET application_name TO 'outside'",
              "RESET application_name","SHOW application_name"] do
    let cmd ← guc sql
    let c ← expectOk sql ((SessionGucContract.check settings cmd).mapError reprStr)
    let some e := c.output.state.entries.find? (·.name == "application_name") | throw (IO.userError "lost entry")
    SQLean.Tests.assert (e.onRollback == baseValue "psql") "session rollback value changed"
    if cmd matches .assign .localScope .. then
      SQLean.Tests.assert (e.current.display == "inside" && e.onCommit == baseValue "psql") "SET LOCAL leaked through commit"
    if cmd matches .show _ then
      SQLean.Tests.assert (c.output.rows == [[some "psql"]] && c.output.columns == [("application_name",false)]) "incorrect SHOW output"
  expectError "multiple statements" (Advanced.parse "SHOW ALL; SELECT 1")
  expectError "unregistered setting" (SessionGucContract.check settings (.show "unregistered"))
  expectError "SET in failed block" (SessionGucContract.check {settings with phase := "failed"} (.show "application_name"))
  let cmd ← guc "SET example.checked TO 7"
  let c ← expectOk "custom placeholder" ((SessionGucContract.check settings cmd).mapError reprStr)
  SQLean.Tests.assert (c.output.state.entries.any (fun e => e.name == "example.checked" && e.current.display == "7"))
    "missing custom session variable"
  let _ ← expectOk "public session dispatch" ((StatementContract.check {sessionSettings := some settings} (.guc cmd)).mapError reprStr)
  let scan := {setting "min_parallel_table_scan_size" "integer" "8MB" with max := 715827882, unit := "8kB"}
  let delay := {setting "vacuum_cost_delay" "real" "0" with max := 100, unit := "ms"}
  let workers := {setting "max_parallel_workers_per_gather" "integer" "2" with max := 1024}
  let hashMemory := {setting "HASH_MEM_MULTIPLIER" "real" "2" with min := 1, max := 1000}
  let queryId := {setting "compute_query_id" "enum" "auto" with
    context := "superuser", enums := ["auto","regress","on","off"]}
  let context := {settings with entries := settings.entries ++ [scan,delay,workers,queryId,hashMemory]}
  for (sql,name,display) in [
      ("SET min_parallel_table_scan_size = '4kB'",scan.name,"0"),
      ("SET min_parallel_table_scan_size = '12kB'",scan.name,"16kB"),
      ("SET min_parallel_table_scan_size = 128",scan.name,"1MB"),
      ("SET vacuum_cost_delay = 80.1",delay.name,"80100us"),
      ("SET vacuum_cost_delay = '900us'",delay.name,"900us"),
      ("SET max_parallel_workers_per_gather TO 0",workers.name,"0")] do
    let cmd ← guc sql
    let cert ← expectOk sql ((SessionGucContract.check context cmd).mapError reprStr)
    SQLean.Tests.assert (cert.output.state.entries.any (fun e =>
      e.name == name && e.current.display == display && e.onCommit == e.current && e.onRollback == e.reset)) sql
  for (sql,code) in [("SET vacuum_cost_delay TO '10s'","22023"),
      ("SET hash_mem_multiplier TO 1001","22023"),
      ("SET max_parallel_workers_per_gather = -1","22023"),("SET compute_query_id = 1","42501")] do
    let cmd ← guc sql
    match SessionGucContract.check context cmd with
    | .error (.invalid d) => SQLean.Tests.assert (d.code == "postgresql." ++ code) sql
    | _ => throw (IO.userError s!"expected {code} for {sql}")
  let ro := {settings with entries := setting "transaction_read_only" "bool" "on" :: settings.entries}
  for text in ["CREATE TEMP TABLE t(i integer)", "ALTER ROLE CURRENT_USER", "GRANT missing TO reader",
               "CREATE FUNCTION f() RETURNS integer RETURN 1"] do
    match StatementContract.parsePostgreSQL {sessionSettings := some ro} text with
    | .error (.typed (.contract (.invalid d))) => SQLean.Tests.assert (d.code == "postgresql.25006") text
    | _ => throw (IO.userError text)
  let rw := {settings with entries := setting "transaction_read_only" "bool" "off" :: settings.entries}
  for (image,code) in [(rw,"postgresql.25001"),(ro,"postgresql.25006")] do
    let sql := "DROP INDEX CONCURRENTLY IF EXISTS gone CASCADE"
    match StatementContract.parsePostgreSQL {sessionSettings := some image} sql with
    | .error (.typed (.contract (.invalid d))) => SQLean.Tests.assert (d.code == code) sql
    | _ => throw (IO.userError sql)
  return 35 + (← hookTests) + (← identityTests)

end SQLean.Tests
