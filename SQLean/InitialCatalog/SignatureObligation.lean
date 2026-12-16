import SQLean.PLpgSQL.EntryFlow
import SQLean.PLpgSQL.BodyTransfer

/-!
A rejected declaration has no invocation in the fresh catalog. Retain the
signature error together with a typed conditional body judgment. The latter
requires a different result type or a supplied catalog, respectively.
-/
namespace SQLean.InitialCatalog.SignatureObligation
open Advanced LanguageRoutineContract
open Lean (Json toJson)
open PLpgSQL

/-- Match the complete parsed routine as well as the separately read
header that PostgreSQL uses for signature lookup. -/
private def agrees (source : String) (r : Routine) (d : RoutineDeclaration)
    (allowVolatile : Bool) : Bool :=
  (Advanced.parse source).toOption.any (fun
    | .routine x => x == r
    | _ => false) &&
  r.name == d.name && r.schema == d.schema && r.schema.all (· == "public") &&
  r.arguments == d.arguments && r.result == d.result && r.replace == d.replace &&
  d.languages == ["plpgsql"] && r.properties == d.properties && !d.isWindow &&
  (r.properties.isEmpty || r.properties == [.volatility "immutable"] ||
    (allowVolatile && r.properties == [.volatility "volatile"])) &&
  r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.defaults.isEmpty &&
  d.typeColumns.isEmpty && d.writtenTypes.isEmpty && d.defaults.isEmpty

structure Rejected (source : String) (r : Routine) (allowVolatile : Bool := false) where
  decl : RoutineDeclaration
  read : Advanced.quotedRoutineHeader? source = some decl
  same : agrees source r decl allowVolatile = true
  initial : State
  lookup : creation? decl = some initial
  rejected : signature initial decl = .error (.sql "42704")

/-- Opt into an explicit VOLATILE declaration only in a derivation
that also verifies that property on its own body. -/
def refusal? (source : String) (r : Routine) (allowVolatile : Bool := false) :
    Option (Rejected source r allowVolatile) := do
  match h : Advanced.quotedRoutineHeader? source with
  | none => none
  | some d =>
    if same : agrees source r d allowVolatile = true then
      match found : creation? d with
      | none => none
      | some s =>
        match fail : signature s d with
        | .error (.sql "42704") => return ⟨d,h,same,s,found,fail⟩
        | _ => none
    else none

/-- The first branch carries RETURN NULL assignment and reachability.
The second carries the equality transfer for every pair of nullable
integer payloads. Neither constructor supplies the missing type. -/
inductive Conditional {source r} (blocked : Rejected source r) where
  | arrayResult (proof : EntryFlow.Blocked r blocked.decl blocked.initial)
      (shape : r.result = .scalar ⟨.array (.named none "void"),[]⟩)
  | comparison (body : BodyTransfer.ComparisonProof r)
      (missing : typeOid blocked.initial ⟨.named none body.plan.target,[]⟩ = .error (.sql "42704"))
      (castTarget : typeOid blocked.initial ⟨.int,[]⟩ = .ok 23)
      (result : typeOid blocked.initial ⟨.bool,[]⟩ = .ok 16)

def derive? {source r} (blocked : Rejected source r) : Option (Conditional blocked) := do
  match args : r.arguments, shape : r.result, body : r.body,
      bad : typeOid blocked.initial ⟨.array (.named none "void"),[]⟩ with
  | [], .scalar ⟨.array (.named none "void"),[]⟩, .plpgsql (.returnValue .null .done),
      .error (.sql "42704") =>
    return .arrayResult (.absentArray bad args shape body (by intro; rfl) .returnValue) shape
  | _, _, _, _ =>
    let proof ← BodyTransfer.comparisonProof? r
    match missing : typeOid blocked.initial ⟨.named none proof.plan.target,[]⟩,
        castTarget : typeOid blocked.initial ⟨.int,[]⟩, result : typeOid blocked.initial ⟨.bool,[]⟩ with
    | .error (.sql "42704"), .ok 23, .ok 16 => return .comparison proof missing castTarget result
    | _, _, _ => none

private def describe {source r} {blocked : Rejected source r} (proof : Conditional blocked) : Json :=
  let common : List (String × Json) :=
    [("kind","signature"),("stage","signature"),("evidence","declarative-derivation"),
     ("registration",Json.mkObj [("status","invalid"),("sqlstate","42704")]),
     ("invocation","unresolved"),
     ("conditions",toJson ["Fresh PostgreSQL 16.15 database with the stock pg_catalog type and array OIDs, an empty public schema, the default search path and PL/pgSQL enabled.",
       "The independent result assumes entry into this non-STRICT body after satisfying its type obligations. No compilation, invocation or stored function is certified."])]
  Json.mkObj (common ++ match proof with
    | .arrayResult .. =>
      [("missingType",Json.mkObj [("position","result"),("name","void"),("array",true)]),
       ("obligations",toJson ["Replace the missing void array result with a concrete nullable array type.",
         "Register and compile the resulting declaration before invocation."]),
       ("conditionalResult",Json.mkObj [("rule","return-null"),("reachesReturn",true),("value",Json.null)])]
    | .comparison body .. =>
      [("missingType",Json.mkObj [("position","inputs"),("arguments",toJson [1,2]),
         ("name",toJson body.plan.target),("array",false)]),
       ("obligations",toJson ["Resolve both input positions to the same ordinary scalar type in a supplied catalog.",
         "Provide a binary cast from that type to pg_catalog.int4 with its ordinary integer representation.",
         "Register and compile the declaration with unshadowed integer equality before invocation."]),
       ("conditionalResult",Json.mkObj [("rule","integer-equality"),("comparisonTypeOid",toJson 23),
         ("resultTypeOid",toJson 16),("bothNull",toJson body.plan.bothNull),
         ("singleNullReplacement",toJson body.plan.fallback)])])

def report? (source : String) (stmt : Advanced.Statement) : Option Lean.Json := do
  let .routine r := stmt | none
  let failure ← refusal? source r
  return describe (← derive? failure)

end SQLean.InitialCatalog.SignatureObligation
