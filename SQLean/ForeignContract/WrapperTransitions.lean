import SQLean.ForeignContract.Prerequisites
import SQLean.InitialCatalog.Foreign
import SQLean.InitialCatalog.Roles
import SQLean.IndexContract.Lookup

/-! Foreign wrapper registration. Handler and validator binding precede
option transformation. Only a recognized validator with a closed input
contract can discharge the validator obligation. -/
namespace SQLean.ForeignContract.WrapperTransitions
open Advanced
open Lean (Json toJson)

def conditions := [
  "Bootstrap superuser sqlean_test on PostgreSQL 16.15. Search pg_catalog then public. Only the displayed extension is installed in public, in addition to plpgsql. No event triggers or user functions.",
  "The before rows list all wrappers. No foreign servers or mappings exist. A plain ALTER target was registered with no options, handler or validator.",
  "Stock handler and validator signatures and the stated PostgreSQL 16.15 wrapper-level validator policies apply. No foreign tables are opened."]

structure Input where
  create : Bool
  name : Name
  functions : List ForeignFunction
  edits : List ForeignOption

def Input.command (x : Input) := ForeignDDL.wrapper x.create x.name x.functions x.edits

def Input.references (x : Input) : List Name :=
  x.functions.filterMap fun f => f.function.bind List.getLast?

def Input.package (x : Input) : Option Name :=
  if !x.create && x.name == "postgres_fdw" then some "postgres_fdw"
  else if !x.create && x.name == "dblink_fdw" then some "dblink"
  else if (!x.create && x.name == "file_fdw") ||
      x.references.any (["file_fdw_handler","file_fdw_validator"].contains ·) then some "file_fdw"
  else none

private def installed : Name → Wrapper
  | "dblink" => ⟨"dblink_fdw","sqlean_test",none,some ["public","dblink_fdw_validator"],[],true⟩
  | pkg => ⟨pkg,"sqlean_test",some ["public",pkg ++ "_handler"],some ["public",pkg ++ "_validator"],[],true⟩

def Input.before (x : Input) : State :=
  let stock := x.package.toList.map installed
  let rows := if x.create || stock.any (·.name == x.name) then stock else
    stock ++ [⟨x.name,"sqlean_test",none,none,[],true⟩]
  {InitialCatalog.Foreign.initial with wrappers := rows}

/-- OIDs above the bootstrap range are distinct local row identifiers.
Lookup uses the qualified name and the exact vector of input type OIDs. -/
def Input.catalog (x : Input) : Named.Catalog :=
  let funcs : List ConversionContract.Proc :=
    [⟨2316,"pg_catalog","postgresql_fdw_validator",[1009,26],16,"f",false,"i",true,true,true⟩] ++
    if x.package == some "file_fdw" then
      [⟨16385,"public","file_fdw_handler",[],3115,"f",false,"v",true,true,false⟩,
       ⟨16386,"public","file_fdw_validator",[1009,26],2278,"f",false,"v",true,true,false⟩]
    else []
  let closed := x.references.filter fun n =>
    n == "postgresql_fdw_validator" || (!InitialCatalog.routineNames.contains n &&
      (x.package.isNone || x.package == some "file_fdw"))
  ⟨true,["pg_catalog","public"],["pg_catalog","public"],[],closed,[],funcs,[],[],[],none⟩

/-- No libpq, file or column option is accepted in the wrapper context
of these bundled validators. The dblink validator uses a different state.
Leave nonempty arguments to the legacy core validator open. -/
private def validate (v : Option (List Name)) (opts : Options) : Option (Option String) :=
  if opts.isEmpty then some none else
  match v with
  | none => some none
  | some ["public","file_fdw_validator"] | some ["public","postgres_fdw_validator"] => some (some "HV00D")
  | some ["public","dblink_fdw_validator"] => some (some "HV00J")
  | _ => none

abbrev Result := Except String State

def Input.resolve (x : Input) : Option Result := do
  let s := x.before
  let old ← match wrapperTarget s x.create x.name with
    | .ok w => some w
    | .error _ => none
  let (h,v) ← match Named.bind InitialCatalog.roleSchema x.catalog [] (old.handler,old.validator) x.functions with
    | .ok pair => pure pair
    | .error .absent => return .error "42883"
    | .error .result => return .error "42809"
    | _ => none
  let opts ← match applyOptions true old.options x.edits with
    | .ok out => pure out
    | .error .missing => return .error "42704"
    | .error .duplicate => return .error "42710"
    | _ => none
  if let some code ← validate v opts then return .error code
  let next := {old with handler := h, validator := v, options := opts}
  let rows := if x.create then s.wrappers ++ [next] else
    s.wrappers.map (fun w => if w.name == x.name then next else w)
  return .ok {s with wrappers := rows}

private def success {α β : Type} [DecidableEq β] (r : Except α β) (v : β) :
    Decidable (r = .ok v) := by
  cases r with
  | error => exact isFalse (by intro h; cases h)
  | ok a =>
    exact if h : a = v then isTrue (h ▸ rfl) else isFalse (fun he => h (Except.ok.inj he))

local instance {α β : Type} [DecidableEq β] (r : Except α β) (v : β) :
    Decidable (r = .ok v) := success r v

structure Effect (x : Input) where
  after : State
  row : Wrapper
  resolved : x.resolve = some (.ok after)
  legal : wellFormed after = true
  found : after.wrappers.find? (·.name == x.name) = some row
  others : after.wrappers.filter (·.name != x.name) = x.before.wrappers.filter (·.name != x.name)
  unchanged : {after with wrappers := x.before.wrappers} = x.before
  options : applyOptions true [] x.edits = .ok row.options
  ordinary : x.functions.all (·.function.isNone) = true → x.package = none →
    transition x.before x.command = .ok after

theorem Effect.feasible (e : Effect x) : possibleOptions x.edits = true := options_ok e.options

theorem Effect.unique (a b : Effect x) : a.after = b.after :=
  Except.ok.inj (Option.some.inj (a.resolved.symm.trans b.resolved))

theorem excluded (bad : x.resolve = some (.error code)) : ¬ Nonempty (Effect x) := by
  rintro ⟨effect⟩
  have h := effect.resolved
  rw [bad] at h
  cases h

inductive Outcome (x : Input) where
  | installed (result : Effect x)
  | refused (code : String) (proof : x.resolve = some (.error code))

private def outcome? (x : Input) : Option (Outcome x) := do
  match resolved : x.resolve with
  | none => none
  | some (.error code) => return .refused code resolved
  | some (.ok after) =>
    let some row := after.wrappers.find? (·.name == x.name) | none
    if legal : wellFormed after then
      if found : after.wrappers.find? (·.name == x.name) = some row then
        if others : after.wrappers.filter (·.name != x.name) = x.before.wrappers.filter (·.name != x.name) then
          if frame : {after with wrappers := x.before.wrappers} = x.before then
            if edits : applyOptions true [] x.edits = .ok row.options then
              if agrees : x.functions.all (·.function.isNone) = true → x.package = none →
                  transition x.before x.command = .ok after then
                return .installed ⟨after,row,resolved,legal,found,others,frame,edits,agrees⟩
    none

structure Report (source : String) (cmd : ForeignDDL) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  input : Input
  syntaxEq : input.command = cmd
  beforeOK : wellFormed input.before = true
  aligned : Named.aligned input.before InitialCatalog.roleSchema input.catalog = true
  outcome : Outcome input

def check? (source : String) (cmd : ForeignDDL) : Option (Report source cmd) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match shape : cmd with
      | .wrapper create n fs ops =>
        let x : Input := ⟨create,n,fs,ops⟩
        guard (idOK n && uniqueFunctions [] fs && ops.all optionOK)
        if legal : wellFormed x.before then
          if aligned : Named.aligned x.before InitialCatalog.roleSchema x.catalog then
            return ⟨compact,empty,x,shape.symm,legal,aligned,← outcome? x⟩
        none
      | _ => none
    | _ => none
  else none

def Report.issue (r : Report source cmd) : Option String :=
  match r.outcome with | .installed _ => none | .refused code _ => some code

def Report.json (r : Report source cmd) : Json :=
  let after := match r.outcome with | .installed effect => effect.after | _ => r.input.before
  Json.mkObj [("before",toJson r.input.before.wrappers),("after",toJson after.wrappers),
    ("extension",toJson r.input.package),("closedFunctions",toJson r.input.catalog.closedFunctions),
    ("sqlstate",toJson r.issue)]

end SQLean.ForeignContract.WrapperTransitions
