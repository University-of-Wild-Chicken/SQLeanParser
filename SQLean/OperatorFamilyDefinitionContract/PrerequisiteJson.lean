import SQLean.OperatorFamilyDefinitionContract.Spec
import SQLean.DefinitionPrerequisiteJson

namespace SQLean.OperatorFamilyDefinitionContract.Prerequisites
open Advanced
open Lean (Json toJson)

def Defect.code : Defect → String
  | .familyStorage => "opfamily.family_storage"
  | .repeatedStorage => "opfamily.repeated_storage"
  | .operatorTypes => "opfamily.operator_types"

def Defect.message : Defect → String
  | .familyStorage => "STORAGE requires an operator class and cannot be added to a family."
  | .repeatedStorage => "An operator class can declare only one storage type."
  | .operatorTypes => "An operator added to a family needs explicit operand types."

def conditions := [
  "PostgreSQL 16.15 with stable namespaces, method descriptors and dependencies without intervening DDL or event triggers.",
  "Namespace, method, privilege or object lookup may fail first. These structural checks do not select the first SQLSTATE."]

def command? : Advanced.Statement → Option OperatorFamilyDefinition
  | .writtenOpFamily cmd => some cmd
  | .opFamily cmd => ofLegacy cmd
  | _ => none

structure Report (source : String) (cmd : OperatorFamilyDefinition) where
  input : DefinitionPrerequisites.Input
  decoded : DefinitionPrerequisites.decode source = some input
  consistent : input.coherent = true
  compact : input.data = .unspecified
  result : Option Defect
  inspected : defect cmd.change = result

def inspect? (source : String) (cmd : OperatorFamilyDefinition) : Option (Report source cmd) := do
  match decoded : DefinitionPrerequisites.decode source with
  | none => none
  | some input =>
    match compact : input.data with
    | .unspecified =>
      if consistent : input.coherent then return ⟨input,decoded,consistent,compact,defect cmd.change,rfl⟩
      none
    | _ => none

theorem Report.excludes (r : Report source cmd) (bad : r.result = some problem)
    (cert : Certificate state catalog cmd) : False :=
  Prerequisites.excludes (r.inspected.trans bad) cert

theorem Report.excludesLegacy (r : Report source cmd) (bad : r.result = some problem)
    (converted : command? (.opFamily old) = some cmd)
    (cert : OpFamilyContract.Certificate state old) : False :=
  Prerequisites.excludesLegacy converted (r.inspected.trans bad) cert

private def operation : OperatorFamilyChange → String × Bool × Nat
  | .createFamily => ("create-family",false,0)
  | .createClass _ _ _ xs => ("create-class",false,xs.length)
  | .add xs => ("add",false,xs.length)
  | .remove xs => ("remove",false,xs.length)
  | .drop isClass guarded _ => (if isClass then "drop-class" else "drop-family",guarded,0)

private def obligation (field type : String) :=
  Json.mkObj [("field",toJson field),("type",toJson type)]

def Report.json (r : Report source cmd) : Json :=
  let failed := r.result.isSome
  let (action,guarded,count) := operation cmd.change
  let order := match cmd.change with
    | .createFamily | .createClass .. => ["destination","index-method"]
    | _ => ["index-method","object"]
  Json.mkObj [
    ("kind",toJson "operator-family-prerequisites"),("stage",toJson "catalog-check"),
    ("target",toJson cmd.name),("operation",toJson action),("method",toJson cmd.method),
    ("lookupOrder",toJson order),("guarded",toJson guarded),("memberCount",toJson count),
    ("conditions",toJson conditions),
    ("earlyLookup",obligation "operatorFamilyAccess" "OperatorFamilyDefinitionContract.Access"),
    ("obligations",toJson [
      obligation "operatorFamilyDefinitionState" "OperatorFamilyDefinitionContract.State",
      obligation "conversionState" "ConversionContract.State"]),
    ("status",toJson (if failed then "invalid" else "unsupported")),
    ("resolution",toJson (if failed then "declaration-refutation" else "registration"))]

end SQLean.OperatorFamilyDefinitionContract.Prerequisites
