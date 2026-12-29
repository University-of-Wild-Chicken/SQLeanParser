import SQLean.PLpgSQL.BodyDefect
import SQLean.PLpgSQL.BodyEffects
import SQLean.PLpgSQL.BodyTransfer

/-! Supplied, already evaluated values for a named scalar input. The formal
operation is recovered from the routine. An external Boolean call, when
needed, carries its name, actual arguments and result together. -/
namespace SQLean.PLpgSQL.ScalarCalls
open Advanced BodyTransfer BodyEffects
open Lean (Json toJson)

inductive Plan (r : Routine) where
  | equality (proof : ComparisonProof r)
  | identity (name : Name) (block : PLProgram) (body : r.body = .plpgsql block)
      (proof : BodyDefect.Identity r.arguments r.result block name)
  | label (name suffix : Name) (proof : OperationProof r)
      (same : proof.plan = .appendLabel name suffix)
  | negate (name fn : Name) (proof : OperationProof r)
      (same : proof.plan = .negateResult name fn)

def project? (r : Routine) : Option (Plan r) := do
  guard (r.defaults.isEmpty && r.writtenTypes.isEmpty && r.typeColumns.isEmpty &&
    (r.properties.isEmpty || r.properties == [.volatility "immutable"]))
  if let some p := comparisonProof? r then return .equality p
  match body : r.body with
  | .plpgsql block =>
    if let some ⟨name,p⟩ := BodyDefect.identity? r.arguments r.result block then
      return .identity name block body p.down
    let p ← operationProof? r
    match same : p.plan with
    | .appendLabel name suffix => return .label name suffix p same
    | .negateResult name fn => return .negate name fn p same
    | _ => none
  | _ => none

def Plan.target : Plan r → Name
  | .equality p => p.plan.target
  | .identity t .. | .label t .. | .negate t .. => t

def Plan.rule : Plan r → String
  | .equality _ => "integer-equality"
  | .identity .. => "identity"
  | .label .. => "enum"
  | .negate .. => "negate"

def Plan.pending (p : Plan r) : Json :=
  let facts : List (String × Json) := match p with
    | .equality x => [("bothNull",toJson x.plan.bothNull),("fallback",toJson x.plan.fallback)]
    | .negate _ fn .. => [("function",toJson fn)]
    | .label _ suffix .. => [("suffix",toJson suffix)]
    | .identity .. => []
  Json.mkObj ([("kind",toJson "scalar-input"),("rule",toJson p.rule),("type",toJson p.target),
    ("stage","function-invocation"),("invocation","unresolved"),
    ("conditions",toJson ["All occurrences of the named type denote one ordinary scalar. The routine has been registered and its inputs evaluated."]),
    ("obligations",toJson ["visible-scalar-type","typed-arguments","resolved-operations"])] ++ facts)

def int4? (v : Json) : Option (Option Int) := do
  if v == .null then return none
  let x ← v.getInt?.toOption
  guard (toJson x == v && -2147483648 ≤ x && x ≤ 2147483647)
  return some x

private def label? (labels : List String) (v : Json) : Option (Option String) := do
  if v == .null then return none
  let x ← v.getStr?.toOption
  guard (labels.contains x)
  return some x

def suffixValue (suffix : String) (v : Option String) := v.map (· ++ suffix)

theorem suffix_preserves_null (suffix : String) (v : Option String) :
    suffixValue suffix v = none ↔ v = none := by
  cases v <;> simp [suffixValue]

theorem comparison_unique (plan : Comparison) (x y : Option Int)
    (h : CompareResult plan x y z) : z = plan.eq x y := by
  cases h with
  | both | bothPresent => rfl
  | leftMissing h | rightMissing h | leftDefault h | rightDefault h => simp [Comparison.eq,h]

def binary (t : Name) : Json := Json.mkObj [("type",toJson t),("representation","binary-int4")]

/-- The same catalog and suffix checks apply with or without a concrete argument. -/
def enumLabels? (t suffix : Name) (input : Json) : Option (List String) := do
  let labels ← (input.getObjValAs? (List String) "labels").toOption
  guard (input == Json.mkObj [("type",toJson t),("representation","enum"),("labels",toJson labels)] &&
    labels.length ≤ 4096 && labels.eraseDups.length == labels.length &&
    labels.all (fun s => s.utf8ByteSize < 64 && !s.contains '\u0000') &&
    suffix.utf8ByteSize ≤ 1048576 && !suffix.contains '\u0000')
  return labels

private def evaluate? (plan : Plan r) (input : Json) (args : List Json) : Option Json := do
  match plan with
  | .equality p =>
    let [x,y] := args | none
    guard (input == binary p.plan.target)
    return toJson (p.plan.eq (← int4? x) (← int4? y))
  | .identity t .. =>
    let [x] := args | none
    guard (input == binary t)
    return toJson (← int4? x)
  | .label t suffix .. =>
    let [arg] := args | none
    let labels ← enumLabels? t suffix input
    return toJson (suffixValue suffix (← label? labels arg))
  | .negate t fn .. =>
    let [x,y] := args | none
    guard ((int4? x).isSome && (int4? y).isSome)
    let val ← (input.getObjVal? "result").toOption
    let out ← if val == .null then some (none : Option Bool)
              else (val.getBool?.toOption.map some)
    guard (input == Json.mkObj [("type",toJson t),("representation","binary-int4"),
      ("function",toJson fn),("arguments",toJson args),("result",val)])
    return toJson (out.map (!·))

def inputs? (doc : Json) : Option (Json × List Json) := do
  let obj ← doc.getObj?.toOption
  guard (obj.toList.all (fun field =>
    ["tables","plpgsqlScalarInput","routineInvocationArguments","routineInvocationNulls"].contains field.1))
  let args := (← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption).toList
  if let some flags := obj.get? "routineInvocationNulls" then
    guard (flags == toJson (args.map (· == .null)))
  return (← obj.get? "plpgsqlScalarInput", args)

def evaluate (p : Plan r) (doc : Json) : Option Json := do
  let (input,args) ← inputs? doc
  evaluate? p input args

structure Call (p : Plan r) (doc : Json) where
  value : Json
  result : evaluate p doc = some value

theorem Call.unique (a b : Call p doc) : a.value = b.value :=
  Option.some.inj (a.result.symm.trans b.result)

def check? (p : Plan r) (doc : Json) : Option (Call p doc) :=
  match h : evaluate p doc with
  | none => none
  | some v => some ⟨v,h⟩

def Call.report {p : Plan r} (c : Call p doc) : Json :=
  Json.mkObj [("rule",toJson p.rule),("type",toJson p.target),("value",c.value)]

def conditions := [
  "The installed declaration uses the named base type with binary int4 representation and casts, or the stated enum with stock label output. All inputs are evaluated and have this type.",
  "Stock operators and conversions apply. Any reported external Boolean result is the successful call on the stated inputs. There are no interfering hooks or resource failures."]

end SQLean.PLpgSQL.ScalarCalls
