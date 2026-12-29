import SQLean.ConversionContract.Prerequisites
import SQLean.DefinitionPrerequisiteJson
import SQLean.AdvancedPretty

namespace SQLean.ConversionContract.Prerequisites
open Advanced
open Lean (Json toJson)

def Defect.code : Defect → String
  | .selfCast => "conversion.self_cast"
  | .arrayBinary => "conversion.binary_array"
  | .castArity => "conversion.cast_arity"
  | .transformArity => "conversion.transform_arity"
  | .sharedHandler => "conversion.shared_handler"

def Defect.message : Defect → String
  | .selfCast => "A same-type cast needs a length coercion function."
  | .arrayBinary => "A binary cast cannot use an array endpoint."
  | .castArity => "A cast function needs one to three input arguments."
  | .transformArity => "A transform handler needs exactly one input argument."
  | .sharedHandler => "The same resolved handler cannot return both internal and the transformed type."

def conditions := [
  "PostgreSQL 16.15 under a stable type, routine, language and conversion catalog.",
  "These exclusions do not select a first SQLSTATE. Type lookup, authority and handler resolution may fail earlier."]

structure Report (source : String) (cmd : ConversionDDL) where
  inventory : DefinitionPrerequisites.Input
  decoded : DefinitionPrerequisites.decode source = some inventory
  coherent : inventory.coherent = true
  result : Option Defect
  inspected : defect cmd = result

def inspect? (source : String) (cmd : ConversionDDL) : Option (Report source cmd) := do
  match decoded : DefinitionPrerequisites.decode source with
  | none => none
  | some inventory =>
    if consistent : inventory.coherent then
      return ⟨inventory,decoded,consistent,defect cmd,rfl⟩
    none

theorem Report.excludes (r : Report source cmd) (bad : r.result = some d) :
    ¬ Transition s cmd out := Prerequisites.excludes (r.inspected.trans bad)

private def routine (kind : String) (f : RoutineTarget) : Json :=
  let inputs := f.arguments.map fun args =>
    (args.filter (·.mode != .output)).map (fun a => signatureTypeSql a.type)
  Json.mkObj [("slot",toJson kind),("path",toJson f.path),("inputTypes",toJson inputs),
    ("inputArity",toJson (arity f)),("lookup",toJson (if inputs.isSome then "signature" else "unique-name"))]

private def target : ConversionDDL → String × List RoutineTargetType × Option Name × List Json
  | .createCast a b m _ =>
    let refs := match m with | .function f => [routine "cast" f] | _ => []
    ("create-cast",[a,b],none,refs)
  | .dropCast _ a b _ => ("drop-cast",[a,b],none,[])
  | .createTransform _ t lang fr toFn =>
    ("create-transform",[t],some lang,fr.toList.map (routine "from-sql") ++ toFn.toList.map (routine "to-sql"))
  | .dropTransform _ t lang _ => ("drop-transform",[t],some lang,[])

def Report.json (r : Report source cmd) : Json :=
  let (action,types,lang,refs) := target cmd
  let failed := r.result.isSome
  Json.mkObj [
    ("kind",toJson "conversion-prerequisites"),
    ("stage",toJson "catalog-check"),
    ("action",toJson action),
    ("endpointTypes",toJson (types.map signatureTypeSql)),
    ("language",toJson lang),
    ("routines",toJson refs),
    ("conditions",toJson conditions),
    ("obligations",toJson [Json.mkObj [("field",toJson "conversionState"),("type",toJson "ConversionContract.State")]]),
    ("status",toJson (if failed then "invalid" else "unsupported")),
    ("resolution",toJson (if failed then "catalog-independent-refutation" else "registration"))]

end SQLean.ConversionContract.Prerequisites
