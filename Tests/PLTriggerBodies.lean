import SQLean.TriggerContract.Body
import SQLean.AdvancedParser
import SQLean.RoutineContract.Checker
import Tests.Support

namespace SQLean.Tests
open Advanced RoutineContract

def triggerBodyTests : IO Unit := do
  let cat : Catalog := [{name := "samples", schema := some "public", columns := [{name := "id", type := ⟨.int, []⟩}]}]
  let site : TriggerSite := ⟨"public","samples","insert","before",true,none,none⟩
  let run : String → IO Routine := fun sql => do
    let .routine f ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    return f
  let f ← run "CREATE FUNCTION f() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN NEW.id:=NEW.id+1; RETURN NEW; END$$"
  let cert ← expectOk "trigger site" ((checkTrigger .basicV37 cat f site).mapError reprStr)
  SQLean.Tests.assert (cert.context.records.any fun (name,cols) => name == "old" && cols.map (·.name) == ["id"]) "OLD descriptor at INSERT"
  SQLean.Tests.assert (!(RoutineContract.check .basicV37 cat f).isOk) "generic trigger image writes need a descriptor"
  let generic ← run "CREATE FUNCTION f() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN RETURN NEW; END$$"
  let _ ← expectOk "generic return" ((RoutineContract.check .basicV37 [] generic).mapError reprStr)
  let event ← run "CREATE FUNCTION e() RETURNS event_trigger LANGUAGE plpgsql AS $$BEGIN ASSERT TG_EVENT<>''; END$$"
  let _ ← expectOk "event body" ((RoutineContract.check .basicV37 [] event).mapError reprStr)
  SQLean.Tests.assert (!(checkTrigger .basicV37 cat event site).isOk) "event trigger in regular row context"
  let tr := {site with timing := "after", rowLevel := false, newTable := some "fresh"}
  let some ctx := triggerContext? f cat tr | throw (IO.userError "fresh transition table")
  SQLean.Tests.assert (ctx.readCatalog.any (·.name == "fresh") && !(ctx.catalog.any (·.name == "fresh"))) "separate read and write namespaces"
  SQLean.Tests.assert ((triggerContext? f cat {tr with oldTable := some "prior"}).isNone) "INSERT cannot have an OLD transition table"

  let .createTrigger cmd ← expectOk "trigger registration AST" (Advanced.parse
    "CREATE TRIGGER tg BEFORE INSERT OR UPDATE ON public.samples FOR EACH ROW EXECUTE FUNCTION public.f()")
    | throw (IO.userError "expected trigger")
  let proc : ConversionContract.Proc := ⟨45001,"public","f",[],2279,"f",false,"v",true,true,false⟩
  let target : TriggerContract.Target := ⟨"public","samples","r",true,false,false,false,[some "id"],[],[]⟩
  let registry : TriggerContract.State := ⟨"postgres",["public"],["public"],[target],["f"],[proc],[]⟩
  let installed ← expectOk "installed trigger" ((TriggerContract.check .basicV37 cat (some registry) cmd 1024).mapError reprStr)
  let handler : TriggerContract.HandlerBody := ⟨45001,{f with schema := some "public"}⟩
  let result ← expectOk "all registered events" ((TriggerContract.checkRegisteredBody installed handler).mapError reprStr)
  SQLean.Tests.assert (result.catalogFunction.oid == 45001 && cmd.events.length == 2) "two firing sites"
  for bad in [{handler with oid := 45002}, {handler with routine := {handler.routine with name := "other"}},
      {handler with routine := {handler.routine with schema := some "other"}}] do
    match TriggerContract.checkRegisteredBody installed bad with
    | .error (.invalid d) => SQLean.Tests.assert (d.code == "trigger_handler_identity") "identity diagnostic"
    | _ => throw (IO.userError "mismatched handler identity accepted")

end SQLean.Tests
