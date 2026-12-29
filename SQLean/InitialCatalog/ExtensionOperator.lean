import Lean.Data.Json
import SQLean.OperatorObjectContract.Spec

/-! ALTER OPERATOR binds the exact pg_operator key before reading estimator
settings. A polymorphic anyarray entry does not bind an int4[] identity. -/
namespace SQLean.InitialCatalog.ExtensionOperator
open Advanced OperatorObjectContract
open Lean (Json toJson)

private def types : List ConversionContract.TypeEntry :=
  [⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
   ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
   ⟨1007,"pg_catalog","_int4","b",true,true,true,true,none,true,-1,false,"i"⟩]

-- All stock text/text keys. No stock _int4/_int4 entries.
private def textOps : List Name :=
  ["!~","!~*","!~~","!~~*","<","<=","<>","=",">",">=","@@","^@","||","~","~*",
   "~<=~","~<~","~>=~","~>~","~~","~~*"]

private def schemas := ["pg_catalog","public"]

/-- Only the exact, absent key is inspected in the negative projection. -/
private def snapshot (n : Name) : State :=
  ⟨⟨true,schemas,schemas,types.map (·.name),[],types,[],[],[],[],none⟩,["public"],[n],[],[],some schemas⟩

private def target? : Cmd → Option (OperatorIdentity DataType)
  | .alter id _ => some id
  | .alterDefinition w => writtenIdentity (snapshot "") w.target
  | _ => none

private def missing (id : OperatorIdentity DataType) (args : Nat × Nat) : Bool :=
  id.ref.schema.all schemas.contains && id.ref.name != "!=" &&
  (args == (1007,1007) || (args == (25,25) &&
    (id.ref.schema == some "public" || !textOps.contains id.ref.name)))

structure Refutation (cmd : Cmd) where
  target : OperatorIdentity DataType
  parsed : target? cmd = some target
  args : Nat × Nat
  resolved : operandIds (snapshot target.ref.name) target = some args
  absent : missing target args = true
  valid : legalFor (snapshot target.ref.name) cmd = true

private theorem noRow {s : State} (empty : s.operators = [])
    (found : operatorRow s ref args = some row) : False := by
  unfold operatorRow at found
  rw [empty] at found
  generalize path s ref = names at found
  induction names with
  | nil => contradiction
  | cons _ _ ih => exact ih found

theorem Refutation.excludes (r : Refutation cmd) :
    ¬ Nonempty (Certificate (some (snapshot r.target.ref.name)) cmd) := by
  rintro ⟨⟨s,h,_,out,step,_⟩⟩
  cases h
  have target := r.parsed
  cases step with
  | written _ _ sub =>
    cases sub with
    | alter _ _ _ found => exact noRow rfl found
  | alter _ _ _ found => exact noRow rfl found
  | _ => simp [target?] at target

def check? (cmd : Cmd) : Option (Refutation cmd) := do
  let ⟨id,h⟩ ← (target? cmd).attach
  let s := snapshot id.ref.name
  let ⟨args,resolved⟩ ← (operandIds s id).attach
  if absent : missing id args then
    if valid : legalFor s cmd then return ⟨id,h,args,resolved,absent,valid⟩
    else none
  else none

def Refutation.code (_ : Refutation cmd) := "42883"

def Refutation.conditions (_ : Refutation cmd) :=
  ["Fresh PostgreSQL 16.15 with empty public, pg_catalog first, exact text/text and int4[]/int4[] operator signatures."]

def Refutation.json (r : Refutation cmd) : Json :=
  Json.mkObj [("operator",toJson r.target.ref.name),("schema",toJson r.target.ref.schema),
    ("operandOids",toJson [r.args.1,r.args.2]),("stage","operator-lookup")]

end SQLean.InitialCatalog.ExtensionOperator
