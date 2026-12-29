import SQLean.HandlerContract.Prerequisites
import SQLean.InitialCatalog.Routines

/-! Handler registration against the visible PostgreSQL 16 signatures.
Only a fully described spelling or a name absent from the bootstrap
pg_proc inventory may close an overload lookup. -/
namespace SQLean.HandlerContract.Bootstrap
open Advanced
open Lean (Json toJson)

private def actor := "sqlean_test"
private def proc (oid : Nat) (name : Name) (inputs : List Nat) (output : Nat)
    (volatility := "v") (pinned := true) : ConversionContract.Proc :=
  ⟨oid,"pg_catalog",name,inputs,output,"f",false,volatility,true,true,pinned⟩

def functions := [
  proc 3 "heap_tableam_handler" [2281] 269, proc 42 "int4in" [2275] 23 "i",
  proc 330 "bthandler" [2281] 325, proc 332 "gisthandler" [2281] 325,
  proc 4374 "iso8859_1_to_utf8" [23,23,2275,2281,23,16] 23 "i",
  proc 13663 "plpgsql_call_handler" [] 2280 "v" false,
  proc 13664 "plpgsql_inline_handler" [2281] 2278 "v" false,
  proc 13665 "plpgsql_validator" [26] 2278 "v" false]

def methods : List AccessMethod := [
  ⟨"heap",true,3⟩,⟨"btree",false,330⟩,⟨"hash",false,331⟩,⟨"gist",false,332⟩,
  ⟨"gin",false,333⟩,⟨"spgist",false,334⟩,⟨"brin",false,335⟩]

private def languages : List Language := [
  ⟨"internal",actor,false,false,0,0,2246,none⟩,⟨"c",actor,false,false,0,0,2247,none⟩,
  ⟨"sql",actor,true,false,0,0,2248,none⟩,⟨"plpgsql",actor,true,true,13663,13664,13665,none⟩]

def inventory (extra : List Name) : State := {
  actor, superuser := true, database := "postgres", searchPath := ["pg_catalog","public"],
  creationSchema := "public", createSchemas := ["public"],
  closedFunctions := ((functions.map (·.name)) ++ extra).eraseDups, functions, languages, methods,
  conversions := [], catalogSchemas := ["pg_catalog","public","pg_toast","information_schema"] }

private def refs? : HandlerDDL → Option (List ConstraintRef)
  | .language _ _ n call inl val => do
    guard (!languages.any (·.name == n))
    return call :: inl.toList ++ val.toList
  | .accessMethod _ _ fn => some [fn]
  | .conversion _ n _ _ fn => do
    guard (n.schema.all (fun ns => !ns.startsWith "pg_" && ns != "information_schema"))
    return [fn]

/-- A projected overload set cannot turn an undescribed stock routine
into a missing function. -/
def covers (n : Name) : Bool :=
  functions.any (·.name == n) || !InitialCatalog.routineNames.contains n

theorem present {name} (c : covers name = true) (found : InitialCatalog.routineNames.contains name = true) :
    ∃ p ∈ functions, p.name = name := by
  simpa only [covers,found,Bool.not_true,Bool.or_false,List.any_eq_true,beq_iff_eq] using c

def conditions := [
  "PostgreSQL 16.15, superuser sqlean_test in postgres with pg_catalog before public. Stock schemas, routines, languages and access methods, no public conversions or shadowing. The report projects the closed routine spellings and destination rows only.",
  "The built-in converter accepts the stated encoding pair. No event triggers, replacement libraries, object hooks or concurrent catalog changes interfere. Registration does not execute an access method or language handler."]

structure Report where
  issue : Option SelectContract.Diagnostic
  json : Json

def inspect? (schema : String) (cmd : HandlerDDL) : Option Report := do
  guard (Prerequisites.compact schema)
  let .ok obj := Json.parse schema >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  let refs ← refs? cmd
  guard (refs.all fun r => covers r.name && r.schema.all fun n => !n.startsWith "pg_temp")
  let state := inventory (refs.map (·.name))
  let before := reportState state
  match check (some state) cmd 1024 with
  | .ok cert =>
    return ⟨none,Json.mkObj [("before",before),("after",reportState cert.after),("sqlstate",.null)]⟩
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql.")
    return ⟨some d,Json.mkObj [("before",before),("after",.null),
      ("sqlstate",toJson (d.code.dropPrefix "postgresql.").toString)]⟩
  | _ => none

end SQLean.HandlerContract.Bootstrap
