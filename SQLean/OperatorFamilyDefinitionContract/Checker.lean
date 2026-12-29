import SQLean.OperatorFamilyDefinitionContract.Spec
import SQLean.OpFamilyContract.Checker
import SQLean.OpFamilyContract.Json
import SQLean.ConversionContract.Json
import SQLean.SelectContract.Checker

namespace SQLean.OperatorFamilyDefinitionContract
open Advanced SelectContract
open Lean (FromJson ToJson Json fromJson? toJson)
deriving instance FromJson, ToJson for Method, Operator, Family, ClassRow, Member, State

deriving instance FromJson, ToJson for NamespaceInventory, Access

/-- The compact lookup profile only applies by itself. A full or legacy
operator family inventory retains its original interpretation. -/
def accessOnly (doc : Json) : Bool :=
  (doc.getObjVal? "operatorFamilyAccess").isOk &&
    ["operatorFamilyDefinitionState","operatorFamilyState","conversionState"].all
      (fun key => (doc.getObjVal? key).isOk == false)

def readAccess (doc : Json) : Except String Access := do
  let obj ← doc.getObjVal? "operatorFamilyAccess"
  let a : Access ← fromJson? obj
  unless toJson a == obj do throw "Unexpected or missing operator family lookup fields"
  return a

def decode (source : String) : Except String (Option State) := do
  let doc ← (← Json.parse source).getObj?
  let some j := doc.get? "operatorFamilyDefinitionState" | return none
  return some (← fromJson? j)

def check (st : Option State) (types : Option Types) (cmd : OperatorFamilyDefinition) (fuel : Nat) :
    Except Failure (Certificate st types cmd) := do
  if fuel == 0 then throw exhausted
  match hs : st,hc : types with
  | some s,some c =>
    if wf : legal s c = true then
      match h : apply s c cmd with
      | .ok after =>
        if out : legal after c = true then return ⟨s,c,⟨hs,hc⟩,wf,after,h,out⟩
        else throw (unsupported "opfamily.output" "Successor catalog is incomplete")
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "PostgreSQL rejected the operator class or family definition")
      | .error .outside => throw (unsupported "opfamily.scope" "Missing type, routine, dependency or access method evidence")
    else throw (unsupported "opfamily.catalog" "Inconsistent operator family or identity inventory")
  | _,_ => throw (unsupported "opfamily.catalog" "Supply operatorFamilyDefinitionState and conversionState")

def richCommand (st : Option State) (cmd : OpFamilyContract.Cmd) :=
  if st.isSome then ofLegacy cmd else none

def LegacyCertificate (st : Option State) (types : Option Types) (old : Option OpFamilyContract.State)
    (cmd : OpFamilyContract.Cmd) :=
  match richCommand st cmd with
  | some richer => Certificate st types richer
  | none => OpFamilyContract.Certificate old cmd

def checkLegacy (st : Option State) (types : Option Types) (old : Option OpFamilyContract.State)
    (cmd : OpFamilyContract.Cmd) (fuel : Nat) : Except Failure (LegacyCertificate st types old cmd) := by
  unfold LegacyCertificate
  split
  next richer _ => exact check st types richer fuel
  next => exact OpFamilyContract.check old cmd fuel

end SQLean.OperatorFamilyDefinitionContract
