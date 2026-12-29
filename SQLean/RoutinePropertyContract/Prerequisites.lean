import SQLean.RoutinePropertyContract.Checker
import SQLean.AdvancedPretty
import Lean.Data.Json

/-! ALTER properties with open pg_proc and owner inventories. A failure
of a necessary condition excludes all supported transitions. The first
SQLSTATE can still depend on overload lookup, kind and ownership. -/
namespace SQLean.RoutinePropertyContract.Prerequisites
open Advanced
open Lean (Json toJson)

inductive Defect where
  | conflict | procedure | parallel | estimate | setting
  deriving DecidableEq, BEq, Repr

def Defect.tag : Defect → String
  | .conflict => "conflict"
  | .procedure => "procedure"
  | .parallel => "parallel"
  | .estimate => "estimate"
  | .setting => "setting"

def Defect.message : Defect → String
  | .conflict => "A singleton ALTER action occurs more than once"
  | .procedure => "The requested property cannot apply to a procedure"
  | .parallel => "PARALLEL accepts only SAFE, RESTRICTED or UNSAFE"
  | .estimate => "The planner estimate is nonpositive after conversion"
  | .setting => "The stock PostgreSQL parameter registry excludes this setting"

def item : RoutineProperty → Option Defect
  | .parallelSafety v => if v ∈ ["safe","restricted","unsafe"] then none else some .parallel
  | .cost raw | .rows raw => if Estimate.parse raw = some 0 then some .estimate else none
  | .config c => if absentParameter c then some .setting else none
  | _ => none

def defect (cmd : AlterRoutineProperties) : Option Defect :=
  if ¬ (cmd.properties.filterMap tag).Nodup then some .conflict
  else if cmd.kind = .procedure ∧ cmd.properties.all procOK ≠ true then some .procedure
  else cmd.properties.findSome? item

private theorem nonzero {raw n} (h : exactNumber raw = some n) :
    Estimate.parse raw ≠ some 0 := by
  intro zero
  rw [exactNumber,zero] at h
  contradiction

private theorem admissible {objects s r p after} (checked : Property objects s r p after) :
    item p = none := by
  cases checked with
  | cost h | rows _ h => simp [item,nonzero h]
  | parallelSafety ok => simp [item,ok]
  | config ok _ _ => simp [item,ok]
  | _ => rfl

private theorem all_admissible {objects s r ps after} (checked : Properties objects s r ps after) :
    ps.findSome? item = none := by
  induction checked with
  | nil => rfl
  | cons step _ ih => simp [List.findSome?,admissible step,ih]

theorem CertificateNecessary {catalog facts cmd} (c : Certificate catalog facts cmd) :
    defect cmd = none := by
  have proc : cmd.kind = .procedure → cmd.properties.all procOK = true := by
    intro k
    have ty := c.kind
    have same : c.target.kind = .procedure := by
      cases eq : c.target.kind <;> simp [AlterObjectContract.rightKind,k,eq] at ty <;> first | rfl | contradiction
    exact c.applicable.resolve_left (not_not_intro same)
  unfold defect
  rw [ite_eq_right (not_not_intro c.unique),ite_eq_right (fun bad => bad.2 (proc bad.1))]
  exact all_admissible c.valid

theorem noCertificate {cmd why} (blocked : defect cmd = some why) (objects attrs) :
    ¬ Nonempty (Certificate objects attrs cmd) := by
  rintro ⟨c⟩
  rw [CertificateNecessary c] at blocked
  contradiction

structure Exclusion (cmd : AlterRoutineProperties) where
  why : Defect
  identified : defect cmd = some why
  impossible : ∀ objects attrs, ¬ Nonempty (Certificate objects attrs cmd)

def exclude? (cmd : AlterRoutineProperties) : Option (Exclusion cmd) := do
  match h : defect cmd with
  | some why => return ⟨why,h,noCertificate h⟩
  | none => none

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

def conditions := [
  "PostgreSQL 16.15 with stock GUC names, ordinary object lookup and no intervening hooks. An excluded property precludes a successful transition, while a missing or inaccessible target can fail earlier."]

private def setting : PersistentEdit → String
  | .set n _ | .reset n | .fromCurrent n => n
  | .resetAll => "*"
  | .configuration (.special _ form) => match form with
    | .timeZone _ => "TimeZone" | .schema _ => "search_path" | .names _ => "client_encoding"
    | .role _ => "role" | .authorization _ => "session_authorization" | .xmlOption _ => "xmloption"
    | .snapshot _ => "TRANSACTION SNAPSHOT" | .transaction .. => "TRANSACTION" | .catalog _ => "CATALOG"
  | .configuration (.assign _ path _) => String.intercalate "." path
  | .configuration _ => "configuration"

private def action (p : RoutineProperty) : Json :=
  let (value,needs) : Json × List String := match p with
    | .config c => (toJson (setting c),if c matches .fromCurrent _ then ["current-setting"] else ["setting-policy"])
    | .volatility v | .parallelSafety v => (toJson v,[])
    | .strict b | .security b => (toJson b,[])
    | .leakproof b => (toJson b,if b then ["superuser"] else [])
    | .rows n => (toJson n,["returns-set","positive-float4"])
    | .cost n => (toJson n,["positive-float4"])
    | .support ref => (toJson (ref.database.toList ++ ref.schema.toList ++ [ref.name]),
        ["internal-support-signature","superuser","dependency-pin"])
  Json.mkObj [("tag",toJson ((tag p).getD "config")),("value",value),("requires",toJson needs)]

def report (cmd : AlterRoutineProperties) : Json :=
  let kind := match cmd.kind with | .function => "function" | .procedure => "procedure" | .routine => "routine"
  let f := cmd.identity
  Json.mkObj [("kind","routine-property-prerequisites"),("routineKind",toJson kind),
    ("schema",toJson f.schema),("name",toJson f.name),
    ("inputTypes",toJson (f.arguments.map (·.map DataType.toSql))),
    ("actions",toJson (cmd.properties.map action)),("obstruction",toJson ((defect cmd).map Defect.tag)),
    ("conditions",toJson conditions),
    ("obligations",toJson ["alterObjectState","routinePropertyState",
      if f.arguments.isNone then "unique-visible-overload" else "exact-input-identity",
      "routine-ownership","stored-attributes"])]

end SQLean.RoutinePropertyContract.Prerequisites
