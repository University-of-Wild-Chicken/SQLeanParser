import SQLean.SystemConfigContract.Checker
import SQLean.InitialCatalog.Administration
import SQLean.IndexContract.Lookup

/-! ALTER SYSTEM with a closed GUC lookup and an open input file. Bind
only the requested parameter. Derive an operation on ordered entries by
factoring the ordinary transition through the empty-file instance. -/
namespace SQLean.SystemConfigContract.FileActions
open Advanced InitialCatalog
open Lean (Json toJson)

def conditions := [
  "One top-level ALTER SYSTEM in an idle PostgreSQL 16.15 session as superuser, with the stock parameters, 8 MiB stack limit and no custom modules, placeholders, reserved extension prefixes or parameter hooks.",
  "The auto-configuration file has well-formed entries, is readable and writable, and no concurrent changes intervene. Preserve unrelated entries in order. Validation describes file input, independently of subsequent reload or restart."]

def target : SystemConfig → List Name
  | .resetAll => []
  | .reset ns | .set ns _ => ns

private def part (n : Name) := TableNamespace.idOK n &&
  n.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_'))

/-- With no custom module or placeholder, a dotted name has no registry row.
An omitted built-in domain rule alone cannot justify a missing parameter. -/
def parameters? (cmd : SystemConfig) : Option (List Parameter) := do
  if cmd == .resetAll then return []
  let ns := target cmd
  guard (!ns.isEmpty && ns.all part)
  if ns.length > 1 then
    guard ((ns.head?.map String.toLower) != some "plpgsql")
    return []
  let [n] := ns | none
  if ParameterNames.registered? n == some false then return []
  let args := match cmd with | .set _ xs => xs | _ => none
  return [← (Administration.parameter n.toLower args).toOption]

def keep (cmd : SystemConfig) (entries : List (String × String)) : List (String × String) :=
  match cmd with
  | .resetAll => []
  | .set ns _ | .reset ns =>
    entries.filter (fun p => p.1.toLower != (String.intercalate "." ns).toLower)

private theorem change_frame (ps : List Parameter) (ns : List Name) (args : Option (List ConfigValue))
    (entries : List (String × String)) :
    change ⟨true,ps,entries⟩ ns args =
      (change ⟨true,ps,[]⟩ ns args).map (fun s =>
        {s with entries := entries.filter (fun p => p.1.toLower != (String.intercalate "." ns).toLower) ++ s.entries}) := by
  unfold change
  simp only [bind,Except.bind,pure,Except.pure,Except.map,Option.mapM]
  split <;> simp_all [throw] <;> repeat' first | split | simp_all

/-- Both the first error and every appended value are independent of prior
entries. RESET ALL is the only successful operation discarding other keys. -/
theorem frame (ps : List Parameter) (cmd : SystemConfig) (entries : List (String × String)) :
    transition ⟨true,ps,entries⟩ .idle cmd =
      (transition ⟨true,ps,[]⟩ .idle cmd).map (fun s =>
        {s with entries := keep cmd entries ++ s.entries}) := by
  cases cmd with
  | resetAll => rfl
  | reset ns => exact change_frame ps ns none entries
  | set ns args => exact change_frame ps ns args entries

def code : Error → Option String
  | .lookup => some "42704"
  | .fixed => some "55P02"
  | .value => some "22023"
  | _ => none

inductive Decision (ps : List Parameter) (cmd : SystemConfig) where
  | accepted (cert : Certificate (some ⟨true,ps,[]⟩) .idle cmd)
  | refused (err : Error) (sqlstate : String) (known : code err = some sqlstate)
      (step : transition ⟨true,ps,[]⟩ .idle cmd = .error err)

theorem excludes (bad : transition ⟨true,ps,[]⟩ .idle cmd = .error err)
    (entries : List (String × String)) (c : Certificate (some ⟨true,ps,entries⟩) .idle cmd) : False := by
  have h := c.step
  rw [← Option.some.inj c.supplied,frame,bad] at h
  contradiction

structure Checked (source : String) (cmd : SystemConfig) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  params : List Parameter
  resolved : parameters? cmd = some params
  result : Decision params cmd

private def decide? (ps : List Parameter) (cmd : SystemConfig) : Option (Decision ps cmd) := do
  if wf : wellFormed ⟨true,ps,[]⟩ then
    match h : transition ⟨true,ps,[]⟩ .idle cmd with
    | .error err =>
      match hc : code err with
      | some sqlstate => return .refused err sqlstate hc h
      | none => none
    | .ok out =>
      if ok : wellFormed out then return .accepted ⟨_,_,rfl,wf,h,ok⟩
      none
  else none

def check? (source : String) (cmd : SystemConfig) : Option (Checked source cmd) := do
  if h : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match resolved : parameters? cmd with
      | some ps => return ⟨h,empty,ps,resolved,← decide? ps cmd⟩
      | none => none
    | _ => none
  else none

def Checked.issue (c : Checked source cmd) : Option String :=
  match c.result with | .accepted _ => none | .refused _ state .. => some state

def Checked.json (c : Checked source cmd) : Json :=
  let write := match c.result with
    | .accepted cert => Json.mkObj [
        ("clearAll",toJson (cmd == .resetAll)),("remove",toJson (target cmd)),
        ("append",toJson cert.after.entries)]
    | .refused .. => Json.null
  Json.mkObj [("kind",toJson "auto-configuration-edit"),("parameters",toJson c.params),
    ("closedLookup",toJson true),("write",write)]

end SQLean.SystemConfigContract.FileActions
