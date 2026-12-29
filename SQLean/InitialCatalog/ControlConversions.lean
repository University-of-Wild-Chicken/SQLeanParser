import SQLean.ConversionContract.Checker
import SQLean.ConversionContract.Json
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.StandaloneUtility

/-! Stock casts and transforms. Resolve identities under the same type,
function and binary coercion rules as an explicit conversion inventory.
An unobserved overload or endpoint stays outside this projection. -/
namespace SQLean.InitialCatalog.ControlConversions
open Advanced ConversionContract
open Lean (Json toJson)

private def types : List TypeEntry := [
  ⟨19,"pg_catalog","name","b",true,true,true,true,some 1003,false,64,false,"c"⟩,
  ⟨20,"pg_catalog","int8","b",true,true,true,true,some 1016,false,8,true,"d"⟩,
  ⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
  ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
  ⟨1007,"pg_catalog","_int4","b",true,true,true,true,none,true,-1,false,"i"⟩,
  ⟨1043,"pg_catalog","varchar","b",true,true,true,true,some 1015,false,-1,false,"i"⟩,
  ⟨2278,"pg_catalog","void","p",true,true,true,true,none,false,4,true,"i"⟩,
  ⟨2281,"pg_catalog","internal","p",true,true,true,true,none,false,8,true,"d"⟩]

/-- Include every overload, even if its input type cannot be named in
this projection. Bare names must see the same ambiguities as pg_proc. -/
private def procedures : List Proc :=
  [fn 456 "hashvarlena" [2281] 23, fn 1317 "length" [25] 23,
   fn 1318 "length" [1042] 23, fn 1530 "length" [601] 701, fn 1531 "length" [602] 701,
   fn 1681 "length" [1560] 23, fn 1713 "length" [17,19] 23 "f" "s", fn 2010 "length" [17] 23,
   fn 2107 "sum" [20] 1700 "a", fn 2108 "sum" [23] 20 "a", fn 2109 "sum" [21] 20 "a",
   fn 2110 "sum" [700] 700 "a", fn 2111 "sum" [701] 701 "a", fn 2112 "sum" [790] 790 "a",
   fn 2113 "sum" [1186] 1186 "a", fn 2114 "sum" [1700] 1700 "a",
   fn 2147 "count" [2276] 20 "a", fn 2803 "count" [] 20 "a",
   fn 3097 "varchar_support" [2281] 2281, fn 3100 "row_number" [] 20 "w",
   fn 3711 "length" [3614] 23]
where
  fn (oid : Nat) (n : Name) (args : List Nat) (ret : Nat) (kind := "f") (vol := "i") : Proc :=
    ⟨oid,"pg_catalog",n,args,ret,kind,false,vol,true,true,true⟩

/-- All directed pg_cast edges among the projected types. In particular
varchar can be passed to length(text) via an implicit binary coercion.
The implicit name to text conversion instead needs function 406. -/
private def casts : List CastRow :=
  [edge 19 25 "i" 406, edge 19 1043 "a" 1401, edge 20 23 "a" 480, edge 23 20 "i" 481,
   edge 25 19 "i" 407, edge 25 1043 "i" 0, edge 1043 19 "i" 1400, edge 1043 25 "i" 0,
   edge 1043 1043 "i" 669]
where
  edge (src dst : Nat) (ctx : String) (oid : Nat) : CastRow :=
    ⟨src,dst,if oid == 0 then "b" else "f",ctx,if oid == 0 then none else some oid,
      [],true,false,false,none,none⟩

private def stock : State :=
  { superuser := true, searchPath := ["pg_catalog","public"], usableSchemas := ["pg_catalog","public"]
    closedTypes := types.map (·.name), types
    closedFunctions := ((procedures.map (·.name)) ++ ["absent","authorization"]).eraseDups
    functions := procedures, casts, transforms := []
    languages := [⟨"internal",12,true,true⟩,⟨"c",13,true,true⟩,⟨"sql",14,true,true⟩,
                  ⟨"plpgsql",13666,true,false⟩] }

private def Impossible (s : State) (cmd : ConversionDDL) := ∀ after, ¬ Transition s cmd after

private theorem badKind {a b x y} (ha : resolveType s a = .ok x) (hb : resolveType s b = .ok y)
    (pseudo : x.kind = "p" ∨ y.kind = "p") :
    Impossible s (.createCast a b method ctx) := by
  intro after step
  cases step <;> rcases pseudo with h|h <;> simp_all

private theorem badCast {a b f x y p} (ha : resolveType s a = .ok x) (hb : resolveType s b = .ok y)
    (hf : resolveFunction s f = .ok p) (bad : castSignature s x y p ≠ .valid) :
    Impossible s (.createCast a b (.function f) ctx) := by
  intro after step
  cases step with
  | createCast _ _ _ _ _ _ _ how => cases how <;> simp_all

private theorem wrongResult {p} (hf : resolveFunction s fn = .ok p) (bad : p.result ≠ ret) :
    transformFn s ret (some fn) candidate = false := by
  cases candidate with
  | none => rfl
  | some q =>
    by_cases h : p = q
    · subst q; simp [transformFn,bad]
    · simp [transformFn,hf,Except.toOption,h]

private theorem badFrom {p} (hf : resolveFunction s fn = .ok p) (bad : p.result ≠ 2281) :
    Impossible s (.createTransform replace t lang (some fn) target) := by
  intro after step
  cases step with
  | createTransform _ _ _ _ _ _ _ ok _ => rw [wrongResult hf bad] at ok; contradiction

private theorem badTo {p x} (ht : resolveType s t = .ok x) (hf : resolveFunction s fn = .ok p)
    (bad : p.result ≠ x.oid) : Impossible s (.createTransform replace t lang fr (some fn)) := by
  intro after step
  cases step with
  | createTransform _ found _ _ _ _ _ _ ok =>
    rw [ht] at found
    cases found
    rw [wrongResult hf bad] at ok
    contradiction

/-- The checker's first SQLSTATE must also have an independent proof
that no successor exists in the projected transition relation. -/
private def refuted? (s : State) (cmd : ConversionDDL) (code : String) :
    Option (PLift (Impossible s cmd)) := do
  if let some reason := refuteIdentity? s cmd code then return ⟨fun _ => reason.down.excludes⟩
  match hc : cmd with
  | .createCast a b method _ =>
    match ha : resolveType s a, hb : resolveType s b with
    | .ok u, .ok v =>
      if pseudo : u.kind = "p" ∨ v.kind = "p" then
        return ⟨by rw [hc]; exact badKind ha hb pseudo⟩
      match hm : method with
      | .function f =>
        match hf : resolveFunction s f with
        | .ok p =>
          if bad : castSignature s u v p ≠ .valid then
            return ⟨by rw [hc,hm]; exact badCast ha hb hf bad⟩
          none
        | _ => none
      | _ => none
    | _,_ => none
  | .createTransform _ t _ fr target =>
    match h : fr with
    | some f =>
      match hf : resolveFunction s f with
      | .ok p =>
        if bad : p.result ≠ 2281 then
          return ⟨by rw [hc,h]; exact badFrom hf bad⟩
      | _ => pure ()
    | none => pure ()
    match h : target with
    | some f =>
      match ht : resolveType s t, hf : resolveFunction s f with
      | .ok x, .ok p =>
        if bad : p.result ≠ x.oid then return ⟨by rw [hc,h]; exact badTo ht hf bad⟩
        none
      | _,_ => none
    | none => none
  | _ => none

inductive Evidence (cmd : ConversionDDL) where
  | registration (yes : ConversionContract.Certificate (some stock) cmd)
  | blocked (d : SelectContract.Diagnostic)
      (failure : check (some stock) cmd = .error (.invalid d))
      (excluded : ∀ after, ¬ Transition stock cmd after)
  | lookup (code : String) (failure : Objects.evaluate (.conversionDDL cmd) = some (.error code))
  | skipped (row : Objects.Row) (success : Objects.evaluate (.conversionDDL cmd) = some (.ok row))
      (absent : row.skipped = true)

private def projected : ConversionDDL → Bool
  | .createCast _ _ (.function fn) _ =>
    fn.path.getLast?.any fun n => procedures.any (·.name == n)
  | .createCast a b .inout _ => [a,b].any fun t =>
    (resolveType stock t).toOption.any (·.kind == "p")
  | .createTransform _ t "plpgsql" .. => (resolveType stock t).toOption.any (·.oid == 23)
  | _ => false

private def decide? (cmd : ConversionDDL) : Option (Evidence cmd) := do
  guard (!malformedRoutine cmd)
  if projected cmd then
    match h : check (some stock) cmd with
    | .ok cert => return .registration cert
    | .error (.invalid d) =>
      guard (d.code.startsWith "postgresql.")
      let why ← refuted? stock cmd (d.code.dropPrefix "postgresql.").toString
      return .blocked d h why.down
    | _ => pure ()
  -- Only use object lookup for endpoint errors, an unavailable
  -- language, or a guarded or absent cast. Never infer handler validity.
  guard (cmd matches .createCast .. | .createTransform .. | .dropCast ..)
  if let .createCast a b .. := cmd then
    guard ([a,b].any fun t => RoutineLookup.inputOid ⟨none,.unspecified,t⟩ matches .error (.sql _))
  match h : Objects.evaluate (.conversionDDL cmd) with
  | some (.error code) =>
    guard (["3F000","42704","22023","42601","42809"].contains code)
    return .lookup code h
  | some (.ok row) =>
    guard (cmd matches .dropCast true ..)
    if skip : row.skipped then return .skipped row h skip
    none
  | _ => none

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  pending : reason = "conversion.catalog"
  cmd : ConversionDDL
  parsed : stmt = .conversionDDL cmd
  proof : Evidence cmd
  selected : decide? cmd = some proof

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Certificate schema reason stmt) := do
  if pending : reason = "conversion.catalog" then
    if compact : StandaloneUtility.accepts schema then
      match parsed : stmt with
      | .conversionDDL cmd =>
        let ⟨e,h⟩ ← (decide? cmd).attach
        return ⟨compact,pending,cmd,parsed,e,h⟩
      | _ => none
    else none
  else none

theorem registration_legal {cmd} (c : ConversionContract.Certificate (some stock) cmd) :
    legal stock = true ∧ Transition stock cmd c.after ∧ legal c.after = true := by
  have h := Option.some.inj c.supplied
  exact ⟨by simpa only [← h] using c.input,by simpa only [← h] using c.step,c.output⟩

variable {schema reason : String} {stmt : Advanced.Statement}

def Certificate.issue (c : Certificate schema reason stmt) : Option SelectContract.Diagnostic :=
  match c.proof with
  | .lookup code _ => some ⟨"postgresql." ++ code,"The initial type, language or cast lookup failed"⟩
  | .blocked d .. => some d
  | _ => none

def Certificate.unchanged (c : Certificate schema reason stmt) : Bool :=
  match c.proof with
  | .skipped .. => true
  | _ => false

def Certificate.conditions (c : Certificate schema reason stmt) : List String :=
  Objects.conditionsFor stmt ++ match c.proof with
  | .registration .. | .blocked .. => [
      "The projected PostgreSQL 16.15 type identities, privileges, routine overloads and directed cast edges are complete for this command. The PL/pgSQL language has OID 13666 and no transforms are registered.",
      "Only catalog registration and normal dependencies are modeled. No conversion procedure is called."]
  | _ => []

def Certificate.json (c : Certificate schema reason stmt) : Json :=
  let state := c.issue.map fun d => (d.code.dropPrefix "postgresql.").toString
  let (rule,fields) := match c.proof with
    | .registration yes => ("registration",[("before",toJson stock),("after",toJson yes.after)])
    | .blocked .. => ("refutation",[("before",toJson stock),("after",Json.null)])
    | .lookup .. => ("lookup",[])
    | .skipped .. => ("skipped",[])
  Json.mkObj ([("rule",toJson rule),("sqlstate",toJson state)] ++ fields)

end SQLean.InitialCatalog.ControlConversions
