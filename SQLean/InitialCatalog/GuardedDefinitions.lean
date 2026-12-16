import SQLean.InitialCatalog.ExtensionSQL
import SQLean.PLpgSQL.EntryFlow

/-!
Conditional utility statements in registered PL/pgSQL routines. Raw
validation is a prerequisite even for a branch the interpreter skips.
An unreachable utility does not install a routine or validate its SQL body.
-/
namespace SQLean.InitialCatalog.GuardedDefinitions
open Advanced
open Lean (Json toJson)
open ExtensionSQL (PreludeExpr)

inductive Item where
  | sql (header : PLRoutineHeader) (body : SQLRoutineBody)
  | cast (source target : RoutineTargetType)

/-- Only complete, typed CREATE commands may be counted here. In
particular a rejected raw SQL operand is never a skipped command. -/
inductive Utilities : PLProgram → List Item → Prop where
  | done : Utilities .done []
  | sql : Utilities tail rest →
      Utilities (.sqlStatement (.sqlRoutine h b) tail) (.sql h b :: rest)
  | cast : Utilities tail rest →
      Utilities (.sqlStatement (.conversion (.createCast src dst method mode)) tail) (.cast src dst :: rest)

def utilities? : (p : PLProgram) → Option {items // Utilities p items}
  | .done => some ⟨[],.done⟩
  | .sqlStatement (.sqlRoutine h b) tail => do
    let ⟨rest,proof⟩ ← utilities? tail
    return ⟨.sql h b :: rest,.sql proof⟩
  | .sqlStatement (.conversion (.createCast a b _ _)) tail => do
    let ⟨rest,proof⟩ ← utilities? tail
    return ⟨.cast a b :: rest,.cast proof⟩
  | _ => none

private def text (v : String) : Advanced.Expr := .literal (.text v)
private def localText (n : Name) (v : Advanced.Expr) : PLDeclaration :=
  .scalar ⟨n,⟨.named (some "pg_catalog") "text",[]⟩,false,false,some v⟩
private def schemaExpr : Advanced.Expr :=
  .call ["pg_catalog","quote_ident"] [.call ["pg_catalog","current_schema"] []]
private def currentPath : Advanced.Expr := .call ["pg_catalog","current_setting"] [text "search_path"]
private def setPath (value : Advanced.Expr) : Advanced.Expr :=
  .call ["pg_catalog","set_config"] [text "search_path",value,.literal (.bool true)]
private def localPath := setPath (text "pg_catalog, pg_temp")
private def restore (saved : Name) := setPath (.column none saved none)
private def guarded (yes next : PLProgram) : PLProgram := .branch (.literal (.bool false)) yes .done next

private def withPath (label saved : Name) (yes : PLProgram) : PLProgram :=
  .declared [localText label schemaExpr,localText saved currentPath]
    (.perform localPath (guarded yes (.perform (restore saved) .done))) .done

private def ordinary (n : Name) := TableNamespace.idOK n && n != "found" && !n.startsWith "$"

/-- A literal false condition enters the empty arm. The saved text
variable is still in scope and cannot have been changed by the skipped
utilities. Both set_config calls are transaction-local. -/
inductive FirstUse : PLProgram → List Item → List Name → Prop where
  | plain : Utilities yes items → FirstUse (guarded yes .done) items []
  | saved (locals : (ordinary a && ordinary b && a != b) = true)
      (quotedSchema : PreludeExpr schemaExpr 25) (path : PreludeExpr currentPath 25)
      (setting : PreludeExpr localPath 25) (contents : Utilities yes items) :
      FirstUse (withPath a b yes) items [a,b]

structure Plan (body : PLProgram) where
  items : List Item
  locals : List Name
  path : FirstUse body items locals
  hasRoutine : items.any (fun i => i matches .sql ..) = true

private def finish {body items locals} (proof : FirstUse body items locals) : Option (Plan body) :=
  if h : items.any (fun i => i matches .sql ..) then some ⟨items,locals,proof,h⟩ else none

def plan? : (body : PLProgram) → Option (Plan body)
  | .branch (.literal (.bool false)) yes .done .done => do
    let ⟨_,contents⟩ ← utilities? yes
    finish (.plain contents)
  | .declared [.scalar ⟨a,⟨.named (some "pg_catalog") "text",[]⟩,false,false,
      some (.call ["pg_catalog","quote_ident"] [.call ["pg_catalog","current_schema"] []])⟩,
      .scalar ⟨b,⟨.named (some "pg_catalog") "text",[]⟩,false,false,
      some (.call ["pg_catalog","current_setting"] [.literal (.text "search_path")])⟩]
      (.perform (.call ["pg_catalog","set_config"] [.literal (.text "search_path"),
        .literal (.text "pg_catalog, pg_temp"),.literal (.bool true)])
        (.branch (.literal (.bool false)) yes .done
          (.perform (.call ["pg_catalog","set_config"] [.literal (.text "search_path"),
            .column none restored none,.literal (.bool true)]) .done))) .done => do
    if h : (ordinary a && ordinary b && a != b) = true then
      if same : restored = b then
        let ⟨_,contents⟩ ← utilities? yes
        return ← (by
          subst restored
          exact finish (.saved h (.quote (.nameText .schema)) (.setting .text)
            (.localSetting .text .text .boolean) contents))
      else none
    else none
  | _ => none

private def plainHeader (r : Routine) :=
  r.schema.all (· == "public") && r.arguments.isEmpty && r.result == .voidFunction &&
    r.defaults.isEmpty && r.properties.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty

structure Certificate (r : Routine) where
  header : plainHeader r = true
  body : PLProgram
  parsed : r.body = .plpgsql body
  plan : Plan body

def check? (r : Routine) : Option (Certificate r) := do
  if h : plainHeader r then
    match e : r.body with
    | .plpgsql body => return ⟨h,body,e,← plan? body⟩
    | _ => none
  else none

private def Item.describe : Item → Json
  | .cast .. => Json.mkObj [("kind","cast")]
  | .sql h b =>
    let form := match b with
      | .quoted _ => "quoted"
      | .directReturn _ => "return"
      | .atomic .. => "atomic"
    Json.mkObj [("kind","sql-routine"),("schema",toJson h.schema),("name",toJson h.name),
      ("argumentCount",toJson h.arguments.length),("form",toJson form)]

def Certificate.outcome {r} (c : Certificate r) : PLpgSQL.EntryFlow.Outcome :=
  ⟨"first-use","constant-false-ddl",
    "The registered void function runs with stock current_schema, quote_ident, current_setting, set_config and the implicit name-to-text cast. IF FALSE skips every nested definition. Their registration, SQL body analysis and cast availability are not certified.",
    none,[("conditionValue",false),("skippedUtilities",toJson (c.plan.items.map Item.describe)),
      ("localNames",toJson c.plan.locals),("restoresSearchPath",toJson (!c.plan.locals.isEmpty)),
      ("executedDefinitions",toJson (0 : Nat))]⟩

end SQLean.InitialCatalog.GuardedDefinitions
