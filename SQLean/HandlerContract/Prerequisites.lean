import SQLean.HandlerContract.Checker

namespace SQLean.HandlerContract.Prerequisites
open Advanced
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

structure Exclusion (cmd : HandlerDDL) where
  code : String
  message : String
  impossible : ∀ state, ¬ Nonempty (Certificate state cmd)

theorem noConversion {src dst e} (rejected : encodings src dst = .error e) (pref name fn state) :
    ¬ Nonempty (Certificate state (.conversion pref name src dst fn)) := by
  rintro ⟨cert⟩
  have applied := cert.applied
  cases ns : creation cert.before name <;> simp [edit,ns,rejected] at applied <;> contradiction

def exclude? : (cmd : HandlerDDL) → Option (Exclusion cmd)
  | .conversion pref name src dst fn =>
    match h : encodings src dst with
    | .ok _ => none
    | .error _ =>
      some ⟨"handler.encoding","The encoding pair cannot be registered as a PostgreSQL conversion",
        noConversion h pref name fn⟩
  | _ => none

def conditions := [
  "The caller supplies complete handler signatures and role privileges. A nonempty catalogSchemas closes schema names including those outside the effective search path.",
  "Conversion namespace and CREATE privilege checks precede source and target encoding resolution. The first SQLSTATE can therefore depend on the catalog.",
  "Only registration is checked. Handler execution, dynamic library loading, extensions and concurrent changes remain external."]

private def path (r : ConstraintRef) : Json :=
  Json.mkObj [("database",toJson r.database),("schema",toJson r.schema),("name",toJson r.name)]

def report (cmd : HandlerDDL) : Json :=
  let (fields,needs) : List (String × Json) × List String := match cmd with
    | .language replace trusted n call inlineFn validator =>
      ([("operation","language"),("name",toJson n),("replace",toJson replace),("trusted",toJson trusted),
        ("call",path call),("inlineFn",toJson (inlineFn.map path)),("validator",toJson (validator.map path))],
       ["superuser","language-handler()","replace-or-fresh-language"] ++
       (if inlineFn.isSome then ["inline-handler(internal)"] else []) ++
       (if validator.isSome then ["validator(oid)"] else []))
    | .accessMethod table n h =>
      ([("operation","accessMethod"),("name",toJson n),("table",toJson table),("handler",path h)],
       ["superuser","fresh-access-method",if table then "table-am-handler(internal)" else "index-am-handler(internal)"])
    | .conversion preferred name src dst h =>
      ([("operation","conversion"),("name",path name),("preferred",toJson preferred),("handler",path h),
        ("source",toJson src),("target",toJson dst)],
       ["creation-namespace","encoding-pair","executable-stock-converter","conversion-name-and-default"])
  Json.mkObj ([("kind",toJson "handler-prerequisites"),("conditions",toJson conditions),
    ("obligations",toJson (["handlerState","handler-signatures"] ++ needs)),
    ("obstruction",toJson ((exclude? cmd).map (·.code)))] ++ fields)

end SQLean.HandlerContract.Prerequisites
