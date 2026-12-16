import SQLean.PLpgSQL.LocalEntry
import SQLean.PLpgSQL.InvocationFlow

/-! Instantiate existing local transfer proofs at a supplied visible type.
The declaration is compiled before these judgments are used. A parameter's
numeric scale and the target's typmod remain independent. -/
namespace SQLean.PLpgSQL.ResolvedLocals
open Advanced SelectContract
open Lean (Json toJson)

structure Result where
  target : Name
  rule : String
  state : Option String
  value : Option String := none
  failedWrite : Option Nat := none

def Result.issue (r : Result) : Option Diagnostic :=
  r.state.map fun code => ⟨"postgresql." ++ code,"The supplied local type rejects this conversion or assignment"⟩

def Result.report (r : Result) (inline : Bool) : Json :=
  Json.mkObj [("stage",toJson (if inline then "inline-entry" else "function-invocation")),
    ("type",toJson r.target),("rule",toJson r.rule),("sqlstate",toJson r.state),
    ("value",toJson r.value),("failedWrite",toJson r.failedWrite)]

def conditions := [
  "After successful compilation the supplied public type and all layers of its description are visible with no shadowing. Each supplied domain layer is nullable with no defaults or extra constraints. Composite descriptors contain every field in order with no dropped attributes.",
  "PostgreSQL 16.15 uses stock casts, operators, privileges and PL/pgSQL settings except the supplied strict_multi_assignment flag. No conflicting casts, hooks or resource failures interfere. Each listed predicate is installed as supplied and is called with VALUE as the complete CHECK expression."]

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

private def domain (names : List Name) (base : Nat) (typmod : Int) (checks : List String) : Json :=
  Json.mkObj [("schema","public"),("layers",toJson names),("baseOid",toJson base),
    ("typmod",toJson typmod),("checks",toJson checks),("notNull",toJson false),("default",.null)]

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

private def numeric? (target : Name) (binding raw : Json) : Option Result := do
  let names ← (binding.getObjValAs? (List String) "layers").toOption
  let typmod ← (binding.getObjValAs? Nat "typmod").toOption
  guard (names.head? == some target && names.length ≤ 4 && names.Nodup && typmod ≥ 4 &&
    names.all (fun n => TableNamespace.idOK n && InitialCatalog.hasType? none n == some false) &&
    binding == domain names 1231 typmod [])
  let precision := (typmod-4)/65536
  let scale := (typmod-4)%65536
  guard (precision > 0 && precision ≤ 18 && scale ≤ precision)
  let value ← match raw with
    | .null => some none
    | .num ⟨n,s⟩ => do
      guard (s ≤ 32 && n.natAbs < 10^40)
      pure (some (Decimal.mk n s))
    | _ => none
  match BodyTransfer.writeRead (convert precision scale) value with
  | .ok result => return {target,rule := "numeric-cell",state := none,value := result.map Decimal.display}
  | .error code => return {target,rule := "numeric-cell",state := some code,failedWrite := some 1}

private def ordered? (target : Name) (binding raw : Json) : Option Result := do
  guard (binding == domain [target] 1007 (-1) ["VALUE[1] < VALUE[2]"])
  let .int i ← InvocationFlow.decodeValue ⟨.int,[]⟩ raw | none
  match BodyTransfer.replace (some 1) (some 2) i with
  | .ok [_,last] => return {target,rule := "ordered-cell",state := none,value := last.map toString}
  | .error code => return {target,rule := "ordered-cell",state := some code,failedWrite := some 2}
  | _ => none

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

/-- The only positive-check payloads are the complete declarations of
immutable scalar predicates returning their argument (or first element)
compared with zero. A different body is not a witness. -/
private def positive? (target : Name) (array : Bool) (binding : Json) : Option Unit := do
  let [text] ← (binding.getObjValAs? (List String) "checks").toOption | none
  guard (binding == domain [target] (if array then 1007 else 23) (-1) [text])
  let .routine pred ← (Advanced.parse text).toOption | none
  let [⟨some n,t,.input⟩] := pred.arguments | none
  let value := Advanced.Expr.column none n none
  let operand := if array then Advanced.Expr.subscript value [.index (.literal (.int 1))] else value
  guard (pred.schema.all (· == "public") && pred.defaults.isEmpty && pred.properties == [.volatility "immutable"] &&
    RoutineContract.headerSupported pred && pred.result == .scalar ⟨.bool,[]⟩ &&
    n != "found" && !n.startsWith "$" && t == ⟨if array then .array .int else .int,[]⟩ &&
    pred.body == .plpgsql (.returnValue (.binary .gt operand (.literal (.int 0))) .done))
  return ()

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
  | .positive array tests =>
    let _ ← positive? target array binding
    let failedWrite := LocalEntry.failure (· != 0) tests
    return {target,rule := "positive-check",state := failedWrite.map (fun _ => "23514"),failedWrite}
  | .hstore .. => none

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

end SQLean.PLpgSQL.ResolvedLocals
