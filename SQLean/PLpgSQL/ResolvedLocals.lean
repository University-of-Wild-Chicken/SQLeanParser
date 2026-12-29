import SQLean.PLpgSQL.LocalEntry
import SQLean.PLpgSQL.DomainLayers

/-! Instantiate existing local transfer proofs at a supplied visible type.
The declaration is compiled before these judgments are used. A parameter's
numeric scale and the target's typmod remain independent. -/
namespace SQLean.PLpgSQL.ResolvedLocals
open Advanced SelectContract
open Lean (Json toJson)

def conditions := [
  "After successful compilation the supplied public type and all layers of its description are visible with no shadowing. Each supplied domain layer is nullable with no defaults or extra constraints. Composite descriptors contain every field in order with no dropped attributes.",
  "PostgreSQL 16.15 uses stock casts, operators, privileges and PL/pgSQL settings except the supplied strict_multi_assignment flag. No conflicting casts, hooks or resource failures interfere. Each supplied predicate is installed as written and takes VALUE as its sole argument for one CHECK. An hstore binding denotes the stock extension, handler and operators. Notice delivery succeeds."]

structure Result where
  target : Name
  rule : String
  state : Option String
  value : Option String := none
  failedWrite : Option Nat := none
  assumptions : List String := conditions

def Result.issue (r : Result) : Option Diagnostic :=
  r.state.map fun code => ⟨"postgresql." ++ code,"The supplied local type rejects this conversion or assignment"⟩

def Result.report (r : Result) (inline : Bool) : Json :=
  Json.mkObj [("stage",toJson (if inline then "inline-entry" else "function-invocation")),
    ("type",toJson r.target),("rule",toJson r.rule),("sqlstate",toJson r.state),
    ("value",toJson r.value),("failedWrite",toJson r.failedWrite)]

private def supplied? (source : String) (call : Bool) : Option (Json × List Json) := do
  let doc ← (Json.parse source).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]) && obj.toList.all fun (k,_) =>
    ["tables","plpgsqlLocalBinding"].contains k ||
      (call && ["routineInvocationArguments","routineInvocationNulls"].contains k))
  let bind ← obj.get? "plpgsqlLocalBinding"
  if !call then return (bind,[])
  let args := (← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption).toList
  if let some flags := obj.get? "routineInvocationNulls" then guard (flags == toJson (args.map (· == .null)))
  return (bind,args)

private def domain (names : List Name) (base : Nat) (typmod : Int) (checks : List String) (nn := false) : Json :=
  Json.mkObj [("schema","public"),("layers",toJson names),("baseOid",toJson base),
    ("typmod",toJson typmod),("checks",toJson checks),("notNull",toJson nn),("default",.null)]

private def composite (name : Name) (oids : List Nat) (strict : Bool) : Json :=
  Json.mkObj [("schema","public"),("name",toJson name),("attributeOids",toJson oids),
    ("typmods",toJson (oids.map fun _ => (-1 : Int))),("strictMultiAssignment",toJson strict)]

/-- Round the unsigned rational to nearest. The lower endpoint belongs
to this interval and the upper endpoint to the next interval. Applying
the sign afterwards gives PostgreSQL numeric ties away from zero. -/
def nearest (x unit : Nat) := (2*x + unit) / (2*unit)

theorem nearest_bounds (x unit : Nat) (nonzero : 0 < unit) :
    nearest x unit * (2*unit) ≤ 2*x + unit ∧ 2*x + unit < 2*unit * (nearest x unit + 1) :=
  ⟨Nat.div_mul_le_self _ _,Nat.lt_mul_div_succ _ (by omega)⟩

structure Decimal where
  coefficient : Int
  scale : Nat

def Decimal.display (d : Decimal) : String := Id.run do
  let digits := toString d.coefficient.natAbs
  let padded := String.ofList (List.replicate (d.scale+1-digits.length) '0') ++ digits
  let sign := if d.coefficient < 0 then "-" else ""
  if d.scale == 0 then return sign ++ padded
  return sign ++ (padded.dropEnd d.scale).toString ++ "." ++ (padded.takeEnd d.scale).toString

def convert (precision scale : Nat) : Option Decimal → Except String (Option Decimal)
  | none => .ok none
  | some d =>
    let rounded := nearest (d.coefficient.natAbs * 10 ^ scale) (10 ^ d.scale)
    let signed := if d.coefficient < 0 then -(Int.ofNat rounded) else Int.ofNat rounded
    if rounded < 10 ^ precision then .ok (some ⟨signed,scale⟩) else .error "22003"

theorem readNumeric (p s : Nat) (v : Option Decimal) :
    BodyTransfer.writeRead (convert p s) v = convert p s v := BodyTransfer.writeRead_exact _ _

/-- Low eleven bits of a PostgreSQL numeric type modifier encode a
signed scale. Reject reserved encodings, including high padding bits. -/
def scale? (bits : Nat) : Option Int :=
  if bits ≤ 1000 then some ((bits : Int))
  else if 1048 ≤ bits ∧ bits < 2048 then some ((bits : Int) - 2048)
  else none

theorem scale_bounds {bits s} (h : scale? bits = some s) :
    -1000 ≤ s ∧ s ≤ 1000 := by
  unfold scale? at h
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  contradiction

/-- Negative scale rounds the magnitude to a multiple of a positive
power of ten. Precision limits the rounded unit count before expansion.
The result has no fractional places, including when it rounds to zero. -/
def negative (precision places : Nat) : Option Decimal → Except String (Option Decimal)
  | none => .ok none
  | some d =>
    let units := nearest d.coefficient.natAbs (10 ^ (d.scale + places))
    let v := Int.ofNat (units * 10 ^ places)
    if units < 10 ^ precision then .ok (some ⟨if d.coefficient < 0 then -v else v,0⟩)
    else .error "22003"

theorem negative_overflow (p k : Nat) (d : Decimal) :
    negative p k (some d) = .error "22003" ↔
      10 ^ p ≤ nearest d.coefficient.natAbs (10 ^ (d.scale+k)) := by
  unfold negative
  simp only
  split <;> simp_all [Nat.not_lt]

theorem negative_grid (p k : Nat) (d e : Decimal)
    (h : negative p k (some d) = .ok (some e)) :
    e.scale = 0 ∧ 10 ^ k ∣ e.coefficient.natAbs := by
  simp only [negative] at h
  split at h
  · cases h
    simp only [true_and]
    split
    · rw [Int.natAbs_neg]
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_left _ _
  contradiction

def scaled (precision : Nat) (s : Int) :=
  if s < 0 then negative precision s.natAbs else convert precision s.toNat

theorem writeScaled (p : Nat) (s : Int) (v : Option Decimal) :
    BodyTransfer.writeRead (scaled p s) v = scaled p s v := BodyTransfer.writeRead_exact _ _

private def numeric? (target : Name) (binding raw : Json) : Option Result := do
  let names ← (binding.getObjValAs? (List String) "layers").toOption
  let typmod ← (binding.getObjValAs? Nat "typmod").toOption
  guard (names.head? == some target && names.length ≤ 4 && names.Nodup && typmod ≥ 4 &&
    names.all (fun n => TableNamespace.idOK n && InitialCatalog.hasType? none n == some false) &&
    binding == domain names 1231 typmod [])
  let precision := (typmod-4)/65536
  let scale ← scale? ((typmod-4)%65536)
  guard (precision > 0 && precision ≤ 1000)
  let value ← match raw with
    | .null => some none
    | .num ⟨n,s⟩ => do
      guard (s ≤ 32 && n.natAbs < 10^40)
      pure (some (Decimal.mk n s))
    | _ => none
  match BodyTransfer.writeRead (scaled precision scale) value with
  | .ok result => return {target,rule := "numeric-cell",state := none,value := result.map Decimal.display}
  | .error code => return {target,rule := "numeric-cell",state := some code,failedWrite := some 1}

/-- A completed binding identifies the whole CHECK list. A failure
is attributed to the earliest write, before any further updates. -/
private def expressions? (target : Name) (binding : Json) (rule : String) (f : ValueEntry.Form)
    (start : Nat) (vs : List f.Value) : Option Result := do
  let ⟨nn,tests⟩ ← DomainLayers.compile? target f binding
  let bad := DomainChecks.firstRefusal nn tests start vs
  let assumptions := if nn || !(binding.getObjVal? "checks").isOk then [
    "After successful compilation the visible public domain and all parent domains have the given base, nullability and complete CHECK expressions. No layer has a default. Each supplied helper is installed as written and used in exactly one CHECK with VALUE as its sole argument.",
    "Checks use unshadowed PostgreSQL 16.15 built-ins and ordinary one-based integer arrays. Privileges and resources suffice. There are no additional casts or hooks."] else conditions
  return {target,rule,state := bad.map Prod.snd,failedWrite := bad.map Prod.fst,assumptions}

private def ordered? (target : Name) (binding raw : Json) : Option Result := do
  let .int i ← InvocationFlow.decodeValue ⟨.int,[]⟩ raw | none
  let out ← expressions? target binding "ordered-cell" .pair 1 [some [some 1,some 2],some [some 1,i]]
  let value := if out.state.isNone then i.map toString else none
  return {out with value}

private def ordinary (r : Routine) :=
  r.schema.all (· == "public") && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.properties.isEmpty && r.defaults.isEmpty && RoutineContract.headerSupported r

private def resolve? {r : Routine} (source : String) (proof : LocalEntry.Local r) : Option Result := do
  guard (ordinary r)
  let (binding,args) ← supplied? source true
  match proof,args with
  | .numeric d ..,[arg] => numeric? d.target binding arg
  | .ordered d ..,[arg] => ordered? d.target binding arg
  | .mismatch d ..,[] =>
    guard (binding == composite d.target [23,1043] false)
    return {target := d.target,rule := "record-int4",state := some "22P02"}
  | _,_ => none

structure Invocation (source : String) (r : Routine) where
  localProof : LocalEntry.Local r
  result : Result
  instantiated : resolve? source localProof = some result

def invocation? (source : String) (r : Routine) : Option (Invocation source r) := do
  let localProof ← LocalEntry.local? r
  match h : resolve? source localProof with
  | some _ => return ⟨localProof,_,h⟩
  | none => none

/-- A check inspects either the assigned integer or the first cell at
that write. The extracted blocks only produce nonnegative int4 literals.
For an initially NULL local, the strict comparison yields NULL, accepted
by CHECK. -/
def compare? (op : BinOp) (k : Nat) : Option (Nat → Bool) :=
  match op with
  | .eq => some (· == k)
  | .ne => some (· != k)
  | .lt => some (· < k)
  | .le => some (· ≤ k)
  | .gt => some (· > k)
  | .ge => some (· ≥ k)
  | _ => none

def checkedWrites (tests : List (Nat → Bool)) (xs : List Nat) :=
  LocalEntry.failure (fun v => tests.all (· v)) xs

theorem all_writes (tests : List (Nat → Bool)) (xs : List Nat) :
    checkedWrites tests xs = none ↔ ∀ v ∈ xs, ∀ test ∈ tests, test v = true := by
  simp [checkedWrites, LocalEntry.passes]

theorem first_violation (tests : List (Nat → Bool)) (xs ys : List Nat) (v : Nat)
    (before : ∀ x ∈ xs, ∀ f ∈ tests, f x = true)
    (refused : ∃ f ∈ tests, f v = false) :
    checkedWrites tests (xs ++ v :: ys) = some (xs.length + 1) := by
  apply LocalEntry.first
  · simpa using before
  · simpa using refused

private def predicate? (array : Bool) (text : String) : Option (Name × BinOp × Nat × (Nat → Bool)) := do
  let ⟨helper,some n,e,false⟩ ← DomainChecks.helper? (if array then .pair else .integer) text | none
  let value := Advanced.Expr.column none n none
  let operand := if array then Advanced.Expr.subscript value [.index (.literal (.int 1))] else value
  let .binary op arg (.literal (.int k)) := e | none
  guard (arg == operand && k ≤ 2147483647)
  return (helper,op,k,← compare? op k)

private def checks? (target : Name) (array : Bool) (binding : Json) (xs : List Nat) : Option Result := do
  let checks ← (binding.getObjValAs? (List String) "checks").toOption
  guard (checks.length ≤ 32 && binding == domain [target] (if array then 1007 else 23) (-1) checks)
  let tests ← checks.mapM (predicate? array)
  guard (tests.map Prod.fst).Nodup
  let rule := if tests.map (fun t => (t.2.1,t.2.2.1)) == [(.gt,0)] then "positive-check" else "integer-checks"
  let failedWrite := checkedWrites (tests.map (·.2.2.2)) xs
  return {target,rule,state := failedWrite.map (fun _ => "23514"),failedWrite}

/-- The helper projection retains just the first cell. Direct CHECK
expressions can inspect other cells and the array dimensions, so use
the complete value from each already-certified inline operation. -/
private def inlineChecks? (target : Name) (binding : Json) (p : PLProgram) : Option Result := do
  let .declared [.scalar ⟨_,_,_,_,init⟩] body .done := p | none
  let direct := expressions? target binding "domain-expressions"
  match init,body with
  | none,.assign _ (.literal (.int x)) .done =>
    direct .integer 0 [none,some (Int.ofNat x)]
  | some (.literal (.int a)),.assign _ (.literal (.int b)) .done =>
    direct .integer 1 [some (Int.ofNat a),some (Int.ofNat b)]
  | none,.assign _ (.array [.literal (.int a)])
      (.assign _ (.concat _ (.literal (.int b))) .done) =>
    let x := some (Int.ofNat a)
    direct .pair 0 [none,some [x],some [x,some (Int.ofNat b)]]
  | some (.array [.literal (.int a)]),.assign _ (.concat (.literal (.int b)) _) .done =>
    let x := some (Int.ofNat a)
    direct .pair 1 [some [x],some [some (Int.ofNat b),x]]
  | _,_ => none

private def inlineResult? {p : PLProgram} (source : String) (proof : LocalEntry.Inline p) : Option Result := do
  let (binding,_) ← supplied? source false
  let target := proof.body.target
  match proof.body.plan with
  | .into widths =>
    let strict ← (binding.getObjValAs? Bool "strictMultiAssignment").toOption
    let oids ← (binding.getObjValAs? (List Nat) "attributeOids").toOption
    guard (!oids.isEmpty && oids.length ≤ 1600 && oids.all (· == 23) &&
      binding == composite target oids strict)
    let failedWrite := LocalEntry.into strict oids.length widths
    return {target,rule := "record-into",state := failedWrite.map (fun _ => "42804"),failedWrite}
  | .positive array tests => checks? target array binding tests <|> inlineChecks? target binding p
  | .hstore key value =>
    guard (binding == Json.mkObj [("schema","public"),("name","hstore"),("extension","hstore"),
      ("version","1.8"),("handler","hstore_subscript_handler")] &&
      key.utf8ByteSize ≤ 1048576 && value.utf8ByteSize ≤ 1048576 &&
      !key.contains '\u0000' && !value.contains '\u0000')
    let stored := [(key,value)]
    return {target,rule := "hstore-read",state := none,value := stored.lookup key}

structure Inline (source : String) (p : PLProgram) where
  localProof : LocalEntry.Inline p
  result : Result
  instantiated : inlineResult? source localProof = some result

def inline? (source : String) (p : PLProgram) : Option (Inline source p) := do
  let localProof ← LocalEntry.inline? p
  match h : inlineResult? source localProof with
  | some _ => return ⟨localProof,_,h⟩
  | none => none


/-- A successful replacement of an anonymous row by an explicitly typed
composite still leaves the scalar result coercion to int4. Its record
text starts with a parenthesis and cannot be an integer. -/
private def explicitRow? (source : String) (r : Routine) : Option (Name × BodyTransfer.PairValue) := do
  let (binding,[]) ← supplied? source true | none
  guard (ordinary r && r.arguments.isEmpty && r.result == .scalar ⟨.int,[]⟩)
  let .plpgsql (.returnValue (.cast (.row [.literal (.int n),.literal (.text s)])
    ⟨.named none t,[]⟩) .done) := r.body | none
  guard (n ≤ 2147483647 && s.utf8ByteSize ≤ 4096 && !s.contains '\u0000' &&
    TableNamespace.idOK t && InitialCatalog.hasType? none t == some false &&
    binding == composite t [23,1043] false)
  return (t,⟨n,s⟩)

structure ExplicitRow (source : String) (r : Routine) where
  target : Name
  row : BodyTransfer.PairValue
  bound : explicitRow? source r = some (target,row)
  converted : BodyTransfer.PairResult (.scalar row) (.error "22P02")

def explicit? (source : String) (r : Routine) : Option (ExplicitRow source r) := do
  match h : explicitRow? source r with
  | some (t,v) => return ⟨t,v,h,.parseRecord⟩
  | none => none

def ExplicitRow.result {source r} (d : ExplicitRow source r) : Result :=
  {target := d.target,rule := "record-int4",state := some "22P02"}

/-- Extract the same conditional rule without exporting a negative
lookup from the initial catalog into an open schema. -/
def pending? (source : String) (stmt : Advanced.Statement) : Option Json := do
  guard ((Json.parse source).toOption == some (Json.mkObj [("tables",.arr #[])]))
  let rule ← LocalEntry.report? stmt
  let fields ← rule.getObj?.toOption
  let name ← fields.get? "missingType"
  let kind ← fields.get? "kind"
  guard (kind == .str "local-entry")
  return Json.obj (((fields.erase "missingType").insert "type" name).insert "kind" (.str "local-type"))

/-- These compilation errors occur before an invocation. A scalar local of
type refcursor supplies no query. For GET DIAGNOSTICS the caller must first
establish that the target is a composite. -/
structure Rejection (r : Routine) where
  block : PLProgram
  body : r.body = .plpgsql block
  witness : BodyDefect.Witness r.arguments r.result block
  early : witness.issue.compileTime = true

def compile? (r : Routine) : Option (Rejection r) := do
  guard (r.schema.all (· == "public") && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.properties.isEmpty && r.defaults.isEmpty)
  match h : r.body with
  | .plpgsql p =>
    let w ← BodyDefect.certify r.arguments r.result p
    if early : w.issue.compileTime = true then return ⟨p,h,w,early⟩ else none
  | _ => none

def Rejection.target (w : Rejection r) := w.witness.issue.composite.getD "refcursor"

def Rejection.pending (w : Rejection r) : Json :=
  Json.mkObj [("kind","compile-binding"),("stage","compilation"),("invocation","unresolved"),
    ("type",toJson w.target),("conditionalSqlstate",toJson w.witness.issue.state),
    ("obligations",toJson ["resolve-type","enter-plpgsql-compiler"]),
    ("conditions",toJson [if w.witness.issue.composite.isSome then
        "Resolve the input as a composite. A record is not a scalar GET DIAGNOSTICS target."
      else "Resolve the scalar local as pg_catalog.refcursor. No query is bound to the cursor FOR loop."])]

def Rejection.applies (w : Rejection r) (doc : Json) (catalog types : Advanced.Catalog) : Bool :=
  match w.witness.issue with
  | .unboundCursor =>
    doc == Json.mkObj [("tables",.arr #[]),("plpgsqlLocalBinding",
      Json.mkObj [("schema","pg_catalog"),("name","refcursor"),("oid",toJson 1790)])]
  | .diagnosticRecord t =>
    (doc.getObj?.toOption.any fun o => o.toList.all (fun p => ["tables","plpgsqlCompositeTypes"].contains p.1)) &&
    (tableRow? (catalog ++ types) none t).isSome
  | _ => false

end SQLean.PLpgSQL.ResolvedLocals
