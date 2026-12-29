import SQLean.ConversionContract.Checker
import SQLean.ConversionContract.Json
import SQLean.InitialCatalog.Descriptions
import SQLean.InitialCatalog.Types
import SQLean.InitialCatalog.Routines
import SQLean.IndexContract.Lookup

/-! Command-local inventories for cast and transform registrations. The
displayed catalog is a hypothesis. All identity lookup, method checks,
dependency changes and guarded removals use the ordinary transition. -/

namespace SQLean.ConversionContract.Transitions
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 in postgres, bootstrap superuser sqlean_test, pg_catalog before public, no temporary objects, event triggers, concurrent changes or other visible overloads.",
  "The displayed rows and effective privileges are complete for the requested lookups. Application types are defined base types with the displayed physical layout. Application handlers are unique scalar functions with the displayed signatures. Additional languages are installed.",
  "Only the addressed cast or transform and its normal dependencies are projected. There are no other dependents, extension memberships or applicable binary coercions. Application OIDs are local identifiers. Creation does not predict an allocated OID, call a function or assert the semantic safety of a binary cast."]

private def stock : List TypeEntry := [
  ⟨20,"pg_catalog","int8","b",true,true,true,true,some 1016,false,8,true,"d"⟩,
  ⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
  ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
  ⟨700,"pg_catalog","float4","b",true,true,true,true,some 1021,false,4,true,"i"⟩,
  ⟨701,"pg_catalog","float8","b",true,true,true,true,some 1022,false,8,true,"d"⟩,
  ⟨1007,"pg_catalog","_int4","b",true,true,true,true,none,true,-1,false,"i"⟩,
  ⟨1082,"pg_catalog","date","b",true,true,true,true,some 1182,false,4,true,"i"⟩,
  ⟨2275,"pg_catalog","cstring","p",true,true,true,true,some 1263,false,-2,false,"c"⟩,
  ⟨2281,"pg_catalog","internal","p",true,true,true,true,none,false,8,true,"d"⟩]

private def support : List Proc := [
  ⟨2304,"pg_catalog","internal_in",[2275],2281,"f",false,"i",true,true,true⟩,
  ⟨2406,"pg_catalog","int4recv",[2281],23,"f",false,"i",true,true,true⟩,
  ⟨3097,"pg_catalog","varchar_support",[2281],2281,"f",false,"i",true,true,true⟩,
  ⟨3721,"pg_catalog","prsd_lextype",[2281],2281,"f",false,"i",true,true,true⟩]

private def plain (t : RoutineTargetType) : Option (Option Name × Name) := do
  let .named ref := t | none
  guard ref.base.modifierValues.isEmpty
  let key ← typeName ref.lookupType.name.scalarBase
  guard (!ref.lookupType.name.isArray || key.2 == "int4")
  return key

private def endpoints : ConversionDDL → List RoutineTargetType
  | .createCast a b .. | .dropCast _ a b _ => [a,b]
  | .createTransform _ a .. | .dropTransform _ a .. => [a]

private def base? (cmd : ConversionDDL) : Option State := do
  let keys ← (endpoints cmd).mapM plain
  let schemas := (["pg_catalog","public"] ++ keys.filterMap Prod.fst).eraseDups
  let guarded := cmd matches .dropCast true .. | .dropTransform true ..
  guard (schemas.all fun n => n == "pg_catalog" || n == "public" ||
    (guarded && nameOk n && !n.startsWith "pg_" && n != "information_schema"))
  let mut applications := []
  let mut layout := ((4 : Int),true,"i")
  for (ns,n) in keys do
    if let some t := stock.find? (·.name == n) then
      guard (ns.all (· == "pg_catalog") && t.kind == "b")
      layout := (t.length,t.byValue,t.alignment)
    else
      guard (!InitialCatalog.catalogNames.contains n && nameOk n && !n.startsWith "_" &&
        n.utf8ByteSize ≤ 50 && (guarded || ns.all (· == "public")))
      applications := applications ++ [n]
  -- An unguarded application endpoint denotes a scalar base type. On
  -- guarded removals the visible namespaces instead have no such type.
  let aliases : List TypeEntry := if guarded then [] else applications.eraseDups.zipIdx.map fun (n,i) =>
    ⟨32768+i,"public",n,"b",true,true,true,false,some (32770+i),false,
      layout.1,layout.2.1,layout.2.2⟩
  let core := stock.filter fun t => keys.any (·.2 == t.name) ||
    (t.oid == 1007 && keys.any (·.2 == "int4")) || [23,2275,2281].contains t.oid
  return {superuser := true, searchPath := ["pg_catalog","public"], usableSchemas := schemas,
          closedTypes := (core.map (·.name) ++ applications).eraseDups, closedFunctions := [],
          types := core ++ aliases, functions := [], languages := [], casts := [], transforms := []}

private def withHandler (s : State) (input result : Nat) (f : RoutineTarget) : Option State := do
  let (ns,n) ← match f.path with
    | [n] => some (none,n)
    | [ns,n] => some (some ns,n)
    | _ => none
  guard (f.indirection.isEmpty && nameOk n && f.arguments.all (fun args =>
    args.length == 1 && args.all (fun arg => arg.mode == .unspecified && (plain arg.type).isSome)))
  let fn ← if let some p := support.find? (·.name == n) then do
      guard (ns.all (· == "pg_catalog"))
      pure p
    else do
      guard (!InitialCatalog.routineNames.contains n && ns.all (· == "public"))
      pure (⟨32800 + (s.functions.filter (fun f => !f.pinned)).length,"public",n,[input],result,"f",false,"i",true,true,false⟩ : Proc)
  guard (!s.closedFunctions.contains n)
  return {s with functions := s.functions ++ [fn], closedFunctions := s.closedFunctions ++ [n]}

private def casts (s : State) (a b : RoutineTargetType) (fn : Option RoutineTarget) (drop guarded : Bool) :
    Option State := do
  if guarded && (typeMissing s a || typeMissing s b) then return s
  let x ← (resolveType s a).toOption
  let y ← (resolveType s b).toOption
  guard ((InitialCatalog.Descriptions.castOid? x.oid y.oid).isNone)
  if let some f := fn then
    -- Only a unary application function is postulated. In particular
    -- this cannot satisfy a same-type length-coercion request.
    guard (f.path.getLast?.all fun n => !InitialCatalog.routineNames.contains n)
    return ← withHandler s x.oid y.oid f
  if drop && x.oid != y.oid && (!x.pinned || !y.pinned) then
    let prior := newCast x y "i" .explicit none
    return {s with casts := [{prior with oid? := some 32900, dependentCount? := some 0}]}
  return s

private def transforms (s : State) (t : RoutineTargetType) (lang : Name)
    (fr toFn : Option RoutineTarget) (occupied guarded : Bool) : Option State := do
  guard (nameOk lang && !["c","internal","plpgsql"].contains lang)
  let l : Language := if lang == "sql" then ⟨lang,14,true,true⟩ else ⟨lang,32790,true,false⟩
  let mut env := {s with languages := [l]}
  if guarded && typeMissing env t then return env
  let ty ← (resolveType env t).toOption
  if let some f := fr then env ← withHandler env 2281 2281 f
  if let some f := toFn then
    guard (ty.oid == 23 || !ty.pinned)
    env ← withHandler env 2281 ty.oid f
  if occupied then
    let seed ← support.find? (·.oid == 3097)
    let prior := putTransform env ty l (some seed) none
    let rows := prior.transforms.map fun row => {row with oid? := some 32900}
    return {prior with
            transforms := rows, functions := (seed :: env.functions).eraseDups
            closedFunctions := (seed.name :: env.closedFunctions).eraseDups}
  return env

def inventory (cmd : ConversionDDL) : Option State := do
  let s ← base? cmd
  match cmd with
  | .createCast a b meth _ =>
    let f := match meth with | .function target => some target | _ => none
    casts s a b f false false
  | .dropCast g a b _ => casts s a b none true g
  | .createTransform replace t l fr toFn => transforms s t l fr toFn replace false
  | .dropTransform g t l _ => transforms s t l none none (!g) g

/-- A successful compact registration has a witness for exactly the
inventory shown to the caller, including its legal successor. -/
structure Registration (cmd : ConversionDDL) where
  state : State
  projected : inventory cmd = some state
  certificate : Certificate (some state) cmd

theorem Registration.applies (r : Registration cmd) :
    legal r.state = true ∧ Transition r.state cmd r.certificate.after ∧ legal r.certificate.after = true := by
  have eq := Option.some.inj r.certificate.supplied
  exact ⟨by simpa only [← eq] using r.certificate.input,
    by simpa only [← eq] using r.certificate.step,r.certificate.output⟩

/-- Lookup failures rule out a transition independently of the checker.
Two other possible refusals involve resolved unary functions. -/
def Impossible (s : State) (cmd : ConversionDDL) := ∀ after, ¬ Transition s cmd after

private theorem noLength {a b f x p} (ha : resolveType s a = .ok x)
    (hb : resolveType s b = .ok x) (hf : resolveFunction s f = .ok p) (short : p.args.length < 2) :
    Impossible s (.createCast a b (.function f) ctx) := by
  intro after step
  cases step with
  | createCast _ _ _ _ _ _ _ how =>
    cases how with
    | function h _ len =>
      simp_all
      omega

private theorem badFrom {p} (h : resolveFunction s f = .ok p) (invalid : p.args ≠ [2281]) :
    Impossible s (.createTransform replace t l (some f) toFn) := by
  intro after step
  cases step with
  | createTransform _ _ _ _ _ _ _ hf _ =>
    have rejected : ∀ candidate, transformFn s 2281 (some f) candidate = false := by
      intro candidate
      cases candidate with
      | none => rfl
      | some q =>
        by_cases same : p = q
        · subst q
          simp [transformFn,h,Except.toOption,invalid]
        · simp [transformFn,h,Except.toOption,same]
    rw [rejected] at hf
    contradiction

private def evidence? (s : State) (cmd : ConversionDDL) (code : String) :
    Option (PLift (Impossible s cmd)) := do
  if let some fail := refuteIdentity? s cmd code then
    return ⟨fun _ => fail.down.excludes⟩
  guard (code == "42P17")
  match hcmd : cmd with
  | .createCast a b (.function f) _ =>
    match ha : resolveType s a, hb : resolveType s b, hf : resolveFunction s f with
    | .ok x, .ok y, .ok p =>
      if same : y = x then
        if short : p.args.length < 2 then return ⟨by rw [hcmd]; exact noLength ha (by rw [hb,same]) hf short⟩
      none
    | _, _, _ => none
  | .createTransform _ _ _ (some f) _ =>
    match h : resolveFunction s f with
    | .ok p =>
      if invalid : p.args ≠ [2281] then return ⟨by rw [hcmd]; exact badFrom h invalid⟩
      none
    | _ => none
  | _ => none

structure Report where
  issue : Option String
  unchanged : Bool
  json : Json

private def report (s : State) (after : Option State) (issue : Option String) : Report :=
  ⟨issue,after == some s,Json.mkObj [("before",toJson s),("after",toJson after),("sqlstate",toJson issue)]⟩

def check? (source : String) (cmd : ConversionDDL) : Option Report := do
  guard (IndexContract.Lookup.compact source)
  let .ok obj := Json.parse source >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  match projected : inventory cmd with
  | none => none
  | some s =>
    match check (some s) cmd with
    | .ok c =>
      let r : Registration cmd := ⟨s,projected,c⟩
      return report r.state (some r.certificate.after) none
    | .error (.invalid d) =>
      guard (d.code.startsWith "postgresql.")
      let state := (d.code.dropPrefix "postgresql.").toString
      let _ ← evidence? s cmd state
      return report s none (some state)
    | _ => none

end SQLean.ConversionContract.Transitions
