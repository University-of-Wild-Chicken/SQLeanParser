import SQLean.InitialCatalog.Creation
import SQLean.RoutineContract.PolymorphicObligation
import SQLean.RoutineContract.InformationSQL
import SQLean.LanguageRoutineContract.Checker

/-!
A tables-only schema is not a closed pg_type or pg_namespace inventory.
For SQL definitions whose signatures use non-stock names, expose the
ordered lookups required of the caller. Derive the result in the fresh
catalog separately, without treating it as the caller's environment.
The header and ordered type obligations also apply to PL/pgSQL registrations.
The body obligations are language-specific.
-/
namespace SQLean.RoutineContract.SQLSignature
open Advanced LanguageRoutineContract
open Lean (Json toJson)

structure Reference where
  schema : Option Name
  name : Name
  array : Bool
  deriving DecidableEq, Repr

def Reference.written (t : Reference) : DataType :=
  let n := TypeName.named t.schema t.name
  ⟨if t.array then .array n else n,[]⟩

structure Slot where
  position : RoutineTypePosition
  label : Option Name
  mode : Option RoutineMode
  ref : Reference

/-- A missing base type differs from a stock type with no array. Only
non-stock bases with ordinary, unmodified declaration spellings enter. -/
private def classify (pos : RoutineTypePosition) (label : Option Name)
    (mode : Option RoutineMode) (t : DataType) : Option (List Slot) := do
  if signatureType t then return []
  let .named ns n := t.name.scalarBase | none
  guard (exactIdentifier n && ns.all exactIdentifier &&
    ns.all (fun s => !["pg_temp","pg_catalog","information_schema"].contains s) &&
    (ns.isSome || !InitialCatalog.catalogNames.contains n))
  let ref : Reference := ⟨ns,n,t.name.isArray⟩
  guard (t == ref.written)
  return [⟨pos,label,mode,ref⟩]

def required? (r : Routine) : Option (List Slot) := do
  let args ← r.arguments.zipIdx.mapM fun (a,i) => classify (.argument i) a.name a.mode a.type
  let last ← match r.result with
    | .setOf t | .scalar t => classify .result none none t
    | .table cols => do
      let fields ← cols.zipIdx.mapM fun ((n,t),i) => classify (.tableColumn i) n none t
      pure fields.flatten
    | .procedure | .voidFunction => pure []
    | _ => none
  return args.flatten ++ last

private def agrees (r : Routine) (d : RoutineDeclaration) : Bool :=
  (match r.body with
    | .quoted _ => d.languages == ["sql"]
    | .plpgsql _ => d.languages == ["plpgsql"]
    | _ => false) && r.schema == d.schema && r.name == d.name &&
  r.arguments == d.arguments && r.result == d.result && r.replace == d.replace &&
  !d.isWindow && r.properties == d.properties &&
  d.typeColumns.isEmpty && d.writtenTypes.isEmpty && d.defaults.isEmpty &&
  r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.defaults.isEmpty &&
  signatureNamesValid r && (functionBehavior r).isOk && !hasPolySignature r

inductive Failure where
  | missingSchema | unknownType
  deriving DecidableEq

def Failure.code : Failure → String
  | .missingSchema => "3F000"
  | .unknownType => "42704"

/-- Preserve ordering. The destination namespace is needed before any
lookup, including when the very first argument uses that same namespace. -/
inductive Blocked (s : State) (d : RoutineDeclaration) (first : Slot) : Failure → Prop
  | missingSchema (target : creationNamespace s d.schema = .ok n) (absent : n ∉ s.schemas) :
      Blocked s d first .missingSchema
  | missing (absent : typeOid s first.ref.written = .error (.sql "42704"))
      (failed : signature s d = .error (.sql "42704")) :
      Blocked s d first .unknownType

structure Request (source : String) (r : Routine) where
  outer : Routine
  parsed : Advanced.parse source = .ok (.routine outer)
  matchesAst : (outer == r) = true
  header : RoutineDeclaration
  read : Advanced.quotedRoutineHeader? source = some header
  linked : agrees r header = true
  first : Slot
  rest : List Slot
  slots : required? r = some (first :: rest)
  initial : State
  stock : InitialCatalog.creation? header = some initial
  failure : Failure
  blocked : Blocked initial header first failure
  issue : SelectContract.Diagnostic
  refused : LanguageRoutineContract.check (some initial) header [] 1024 = .error (.invalid issue)
  stateCode : issue.code = "postgresql." ++ failure.code

/-- Binding requires a single pg_type snapshot for the whole declaration.
Occurrences of the same reference must resolve to the same OID, including
when it appears as both an argument and a result. -/
structure Binding {source r} (p : Request source r) (s : State) where
  target : Name
  lookupSchema : creationNamespace s p.header.schema = .ok target
  present : target ∈ s.schemas
  allowed : target ∈ s.createSchemas
  oid : Slot → Nat
  lookedUp : ∀ k ∈ p.first :: p.rest, typeOid s k.ref.written = .ok (oid k)
  inputs : List Nat
  result : Nat
  set : Bool
  resolved : signature s p.header = .ok (inputs,result,set)

theorem Binding.sameOid {source r} {p : Request source r} {s : State}
    (b : Binding p s) {x y : Slot} (hx : x ∈ p.first :: p.rest)
    (hy : y ∈ p.first :: p.rest) (same : x.ref = y.ref) : b.oid x = b.oid y := by
  have h := b.lookedUp x hx
  rw [same,b.lookedUp y hy] at h
  exact (Except.ok.inj h).symm

theorem Request.freshUnbound {source r} (p : Request source r) :
    ¬ Nonempty (Binding p p.initial) := by
  rintro ⟨b⟩
  have impossible : ∀ f, Blocked p.initial p.header p.first f → False := by
    intro f h
    cases h with
    | missingSchema target absent =>
      have t := b.lookupSchema
      rw [target] at t
      exact absent ((Except.ok.inj t).symm ▸ b.present)
    | missing absent _ =>
      have yes := b.lookedUp p.first (List.mem_cons_self ..)
      rw [absent] at yes
      contradiction
  exact impossible _ p.blocked

def certifyHeader? (source : String) (r : Routine) : Option (Request source r) := do
  match parsed : Advanced.parse source with
  | .ok (.routine a) =>
    if same : a == r then
      match read : Advanced.quotedRoutineHeader? source, slots : required? r with
      | some d, some (first :: rest) =>
        if linked : agrees r d then
          match stock : InitialCatalog.creation? d with
          | some s =>
            match refused : LanguageRoutineContract.check (some s) d [] 1024 with
            | .error (.invalid issue) =>
              if bad : issue.code = "postgresql." ++ Failure.missingSchema.code then
                match target : creationNamespace s d.schema with
                | .ok n =>
                  if absent : n ∉ s.schemas then
                    return ⟨a,parsed,same,d,read,linked,first,rest,slots,s,stock,.missingSchema,
                      .missingSchema target absent,issue,refused,bad⟩
                  none
                | .error _ => none
              else if bad : issue.code = "postgresql." ++ Failure.unknownType.code then
                match absent : typeOid s first.ref.written, failed : signature s d with
                | .error (.sql "42704"), .error (.sql "42704") =>
                  return ⟨a,parsed,same,d,read,linked,first,rest,slots,s,stock,.unknownType,
                    .missing absent failed,issue,refused,bad⟩
                | _,_ => none
              else none
            | _ => none
          | none => none
        else none
      | _,_ => none
    else none
  | _ => none

def certify? (source : String) (r : Routine) : Option (Request source r) := do
  guard (r.body matches .quoted _)
  certifyHeader? source r

def Slot.report (k : Slot) : Json :=
  let (site,index) : String × Option Nat := match k.position with
    | .argument i => ("argument",some (i+1))
    | .tableColumn i => ("table-column",some (i+1))
    | .result => ("result",none)
  let mode := k.mode.map fun
    | .input => "in" | .output => "out" | .variadic => "variadic" | .inout => "inout"
  Json.mkObj [("site",toJson site),("position",toJson index),("label",toJson k.label),
    ("mode",toJson mode),("schema",toJson k.ref.schema),("name",toJson k.ref.name),
    ("array",toJson k.ref.array)]

def report {source r} (p : Request source r) : Json :=
  let slots := p.first :: p.rest
  Json.mkObj [("kind","sql-signature"),("stage","conditional-sql-creation"),
    ("routine",toJson r.name),("schema",toJson r.schema),("replace",toJson r.replace),
    ("routineKind",if r.result == .procedure then "procedure" else "function"),
    ("setReturning",toJson (r.result matches .setOf _ | .table _)),
    ("requiredTypes",toJson (slots.map Slot.report)),
    ("freshRegistration",Json.mkObj [("status","invalid"),("sqlstate",toJson p.failure.code),
      ("conditions",toJson InitialCatalog.creationConditions)]),
    ("obligations",toJson (["creation-namespace","type-visibility-and-usage"] ++
      (if slots.any (·.ref.array) then ["array-type-identity"] else []) ++
      [if r.replace then "replacement-compatible-or-fresh" else "fresh-overload",
       "validate-sql-body"])),
    ("conditions",toJson [
      "Resolve every listed occurrence in declaration order against one caller type catalog. Unqualified types follow the effective search path. Preserve the same OID for repeated references.",
      "The independent fresh registration result assumes an empty public schema. The supplied tables do not close type or schema lookup. Body analysis and invocation remain open."])]

def polymorphic? (source : String) (stmt : Advanced.Statement) : Option Json :=
  (PolymorphicObligation.report? source stmt).orElse fun _ => do
    match parsed : Advanced.parse source with
    | .ok (.routine r) =>
      guard (stmt == .routine r && polyResultDeducible r)
      discard (PostgresScript.checkDeferredBody source r parsed)
      InformationSQL.obligation? r
    | _ => none

end SQLean.RoutineContract.SQLSignature
