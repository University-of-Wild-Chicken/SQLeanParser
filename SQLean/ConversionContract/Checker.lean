import SQLean.ConversionContract.Spec
import SQLean.SelectContract.Checker
namespace SQLean.ConversionContract
open Advanced SelectContract

private def metadata := unsupported "conversion.catalog" "Supply closed named type, function and dependency inventories"
private def permission := invalid "postgresql.42501" "Insufficient ownership, type or language usage, function execution, or superuser privilege"
private def signature := invalid "postgresql.42P17" "The conversion function has the wrong kind, argument types, return type or volatility"
private def wrongType := invalid "postgresql.42P17" "PostgreSQL disallows this type combination"
private def wrongKind := invalid "postgresql.42809" "This type kind is unavailable for conversion"
private def existsAlready := invalid "postgresql.42710" "This conversion is already registered"
private def absent := invalid "postgresql.42704" "No such conversion exists"
private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f

private def bind {α : Type} (o : Option α) (f : Failure) : Except Failure {x // o = some x} :=
  match o with | some x => .ok ⟨x,rfl⟩ | none => .error f

private def identityFailure : LookupIssue → Failure
  | .outside => metadata
  | .sql state => invalid ("postgresql." ++ state) "The closed type or routine inventory refutes this PostgreSQL identity"

private def resolved (r : Lookup α) : Except Failure {x // r = .ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error (identityFailure e)

private def getType (s : State) (t : RoutineTargetType) := resolved (resolveType s t)
private def getProc (s : State) (f : RoutineTarget) := resolved (resolveFunction s f)

private def castMethod (s : State) (a b : TypeEntry) : (m : CastMethod) →
    Except Failure (Σ kind, {f : Option Proc // MethodValid s a b m kind f})
  | .inout => do
    let ⟨diff⟩ ← need (a.oid ≠ b.oid) (invalid "postgresql.42P17" "Source and target data types are the same")
    return ⟨"i",none,.inout diff⟩
  | .binary => do
    let ⟨admin⟩ ← need (s.superuser = true) permission
    let ⟨layout⟩ ← need (binaryCompatible a b = true) wrongType
    let ⟨diff⟩ ← need (a.oid ≠ b.oid) (invalid "postgresql.42P17" "Source and target data types are the same")
    return ⟨"b",none,.binary admin layout diff⟩
  | .function f => do
    let ⟨p,h⟩ ← getProc s f
    let ⟨sig⟩ ← need (castSignature s a b p = .valid)
      (if castSignature s a b p == .unknown then
        unsupported "conversion.binary_coercion" "Additional coercion or dependency evidence is required"
      else signature)
    let ⟨length⟩ ← need (a.oid ≠ b.oid ∨ p.args.length ≥ 2) wrongType
    return ⟨"f",some p,.function h sig length⟩

private def handler (s : State) (ret : Nat) : (input : Option RoutineTarget) →
    Except Failure {p // transformFn s ret input p = true}
  | none => pure ⟨none,rfl⟩
  | some ref => do
    let ⟨p,_⟩ ← getProc s ref
    if !(p.owned && p.executable) then throw permission
    let ⟨ok⟩ ← need (transformFn s ret (some ref) (some p) = true) signature
    return ⟨some p,ok⟩

private def dropReason (cascade dependents : Bool) := if cascade && dependents then
    unsupported "conversion.cascade" "The dependent objects require additional catalog transitions"
  else invalid "postgresql.2BP01" "The conversion is pinned, extension-owned or referenced"

private def step (s : State) : (cmd : ConversionDDL) → malformedRoutine cmd = false → Except Failure {out // Transition s cmd out}
  | .createCast source target meth _ctx, syntaxOK => do
    let ⟨a,ha⟩ ← getType s source
    let ⟨b,hb⟩ ← getType s target
    let ⟨kinds⟩ ← need ((a.kind != "p" && b.kind != "p") = true) wrongKind
    let ⟨own⟩ ← need ((a.owned || b.owned) = true) permission
    let ⟨usage⟩ ← need ((a.usage && b.usage) = true) permission
    let ⟨_,_,h⟩ ← castMethod s a b meth
    let ⟨fresh⟩ ← need (castEntry s a b = none) existsAlready
    return ⟨_,.createCast syntaxOK ha hb own usage kinds fresh h⟩
  | .dropCast g source target cas, _ => do
    if guarded : g = true then
      if known : (typeClassified s source && typeClassified s target) = true then
        if noType : (typeMissing s source || typeMissing s target) = true then
          return ⟨s,guarded ▸ Transition.missingTypeCast known noType⟩
      if typeMissing s source || typeMissing s target then throw metadata
    let ⟨a,ha⟩ ← getType s source
    let ⟨b,hb⟩ ← getType s target
    match hx : castEntry s a b with
    | none =>
      let ⟨guarded⟩ ← need (g = true) absent
      return ⟨_,guarded ▸ Transition.absentCast ha hb hx⟩
    | some c =>
      let ⟨own⟩ ← need ((a.owned || b.owned) = true) permission
      if recursive : cas = true then
        if movable : c.pinned = false then
          match closed : cascadeCasts s c with
          | some out => return ⟨out,recursive ▸ Transition.cascadeCast ha hb hx own movable closed⟩
          | none => pure ()
      let ⟨clear⟩ ← need ((!(c.pinned || c.extension || c.dependents)) = true) (if c.pinned then
        invalid "postgresql.2BP01" "The database system requires this cast" else dropReason cas (c.dependents && !c.extension))
      let ⟨refs⟩ ← need (referencesKnown s c = true)
        (unsupported "conversion.dependencies" "Supply the supporting cast OIDs and dependent counts")
      return ⟨_,.dropCast ha hb hx own clear refs⟩
  | .createTransform replace ty n fr toFn, syntaxOK => do
    let ⟨t,ht⟩ ← getType s ty
    let ⟨kind⟩ ← need ((t.kind != "p" && t.kind != "d" && t.oid != 2281) = true) wrongKind
    -- CREATE TRANSFORM checks type rights before the language lookup.
    unless t.owned && t.usage do throw permission
    let ⟨l,hl⟩ ← bind (languageEntry s n) (invalid "postgresql.42704" "No such language exists")
    let ⟨rights⟩ ← need ((t.owned && t.usage && l.usage) = true) permission
    let ⟨arms⟩ ← need ((fr.isSome || toFn.isSome) = true) signature
    let ⟨_,hf⟩ ← handler s 2281 fr
    let ⟨_,hg⟩ ← handler s t.oid toFn
    let ⟨ok⟩ ← need ((transformEntry s t l).all (fun x => replace && !x.pinned) = true)
      (if replace then unsupported "conversion.replace" "Replacing a pinned transform needs additional dependency rules" else existsAlready)
    return ⟨_,.createTransform syntaxOK ht hl rights kind ok arms hf hg⟩
  | .dropTransform g ty n cas, _ => do
    if guarded : g = true then
      if known : typeClassified s ty = true then
        if missing : (typeMissing s ty || (languageEntry s n).isNone) = true then
          return ⟨s,guarded ▸ Transition.missingTransformName known missing⟩
    let ⟨t,ht⟩ ← getType s ty
    let ⟨l,hl⟩ ← bind (languageEntry s n) (if g then metadata else invalid "postgresql.42704" "No such language exists")
    match hx : transformEntry s t l with
    | none =>
      let ⟨guarded⟩ ← need (g = true) absent
      return ⟨_,guarded ▸ Transition.absentTransform ht hl hx⟩
    | some x =>
      let ⟨owner⟩ ← need (t.owned = true) permission
      let ⟨clear⟩ ← need ((!(x.pinned || x.extension || x.dependents)) = true) (dropReason cas (x.dependents && !x.extension && !x.pinned))
      return ⟨_,.dropTransform ht hl hx owner clear⟩

private def failedWith? (code : String) : (r : Lookup α) → Option (PLift (r = .error (.sql code)))
  | .error (.sql state) => if h : state = code then some ⟨by rw [h]⟩ else none
  | _ => none

private def sameType? (s : State) (a b : RoutineTargetType) :
    Option (Σ x, PLift (resolveType s a = .ok x ∧ resolveType s b = .ok x)) :=
  match resolveType s a, resolveType s b with
  | .ok x,.ok y => if h : x = y then some ⟨x,⟨rfl, congrArg Except.ok h.symm⟩⟩ else none
  | _,_ => none

private def refuteMethod (s : State) (a b : RoutineTargetType) (ctx : CastContext) (code : String) :
    (m : CastMethod) → Option (PLift (IdentityRefuted s (.createCast a b m ctx) code))
  | .function f => (failedWith? code (resolveFunction s f)).map fun h => ⟨.handler h.down⟩
  | .binary => do
    let ⟨_,⟨ha,hb⟩⟩ ← sameType? s a b
    if h : code = "42P17" then some ⟨h ▸ .sameBinary ha hb⟩ else none
  | .inout => do
    let ⟨_,⟨ha,hb⟩⟩ ← sameType? s a b
    if h : code = "42P17" then some ⟨h ▸ .sameInout ha hb⟩ else none

private def handlerError (s : State) (code : String) (f : Option RoutineTarget) :
    Option (Σ r, PLift (f = some r ∧ resolveFunction s r = .error (.sql code))) :=
  match f with
  | some r => (failedWith? code (resolveFunction s r)).map fun h => ⟨r,⟨rfl,h.down⟩⟩
  | none => none

private def foundType (s : State) (a : RoutineTargetType) : Option {x // resolveType s a = .ok x} :=
  match resolveType s a with | .ok x => some ⟨x,rfl⟩ | .error _ => none

private def refuteCatalogIdentity (s : State) (code : String) :
    (cmd : ConversionDDL) → Option (PLift (IdentityRefuted s cmd code))
  | .createCast a b m ctx => do
    if let some ⟨err⟩ := failedWith? code (resolveType s a) then return ⟨.castSource err⟩
    if let some ⟨err⟩ := failedWith? code (resolveType s b) then return ⟨.castTarget err⟩
    refuteMethod s a b ctx code m
  | .createTransform _ t n fr toFn => do
    if let some ⟨err⟩ := failedWith? code (resolveType s t) then return ⟨.transformType err⟩
    if noLang : languageEntry s n = none then
      if h : code = "42704" then return ⟨h ▸ .language noLang⟩
    if let some ⟨_,⟨h,err⟩⟩ := handlerError s code fr then
      return ⟨by rw [h]; exact .fromHandler err⟩
    if let some ⟨_,⟨h,err⟩⟩ := handlerError s code toFn then
      return ⟨by rw [h]; exact .toHandler err⟩
    none
  | .dropCast false a b _ => do
    if let some ⟨err⟩ := failedWith? code (resolveType s a) then return ⟨.dropSource err⟩
    if let some ⟨err⟩ := failedWith? code (resolveType s b) then return ⟨.dropTarget err⟩
    let ⟨x,hx⟩ ← foundType s a
    let ⟨y,hy⟩ ← foundType s b
    match joined : castEntry s x y with
    | none => if h : code = "42704" then some ⟨h ▸ .missingCast hx hy joined⟩ else none
    | some row =>
      if pinned : row.pinned = true then
        if h : code = "2BP01" then return ⟨h ▸ .pinnedCast hx hy joined pinned⟩
      none
  | .dropTransform false t n _ => do
    if let some ⟨err⟩ := failedWith? code (resolveType s t) then return ⟨.dropTransformType err⟩
    let ⟨x,hx⟩ ← foundType s t
    if h : code = "42704" then
      match lang : languageEntry s n with
      | none => return ⟨h ▸ .dropLanguage lang⟩
      | some l =>
        if absent : transformEntry s x l = none then return ⟨h ▸ .missingTransform hx lang absent⟩
    none
  | _ => none

/-- Construct an independent refutation for an observed identity SQLSTATE.
The caller can eliminate any proposed catalog transition using its proof. -/
def refuteIdentity? (s : State) (cmd : ConversionDDL) (code : String) : Option (PLift (IdentityRefuted s cmd code)) :=
  if bad : malformedRoutine cmd = true then
    if h : code = "42601" then some ⟨h ▸ .syntaxError bad⟩ else none
  else refuteCatalogIdentity s code cmd

def check (inventory : Option State) (cmd : ConversionDDL) (fuel : Nat := 1024) : Except Failure (Certificate inventory cmd) := do
  if fuel == 0 then throw exhausted
  let ⟨syntaxOK⟩ ← need (malformedRoutine cmd = false)
    (invalid "postgresql.42601" "A function identity cannot contain a star or subscript")
  let ⟨s,supplied⟩ ← bind inventory metadata
  let ⟨input⟩ ← need (legal s = true) metadata
  let result ← step s cmd syntaxOK
  let ⟨output⟩ ← need (legal result.val = true) metadata
  return ⟨s,supplied,input,result.val,result.property,output⟩
end SQLean.ConversionContract
