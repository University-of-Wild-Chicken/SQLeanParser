import SQLean.CallContract.Signature
import SQLean.NominalContract.Spec

namespace SQLean.RoutineContract
open Advanced SelectContract

inductive PolyShape where
  | element | array | nonarray | range | multirange | enumType
  deriving BEq, Repr

/-- PostgreSQL maintains two independent polymorphic families. Compatible
arguments select a common type. Simple arguments agree on a single OID. -/
structure PolyType where
  compatible : Bool
  shape : PolyShape
  deriving BEq, Repr

def polyType? : DataType → Option PolyType
  | ⟨.named schema n,[]⟩ => do
    guard (schema.isNone || schema == some "pg_catalog")
    let compatible := n.startsWith "anycompatible"
    guard (compatible || n.startsWith "any")
    let shape ← match (n.drop (if compatible then 13 else 3)).toString with
      | "" => if compatible then some .element else none
      | "element" => if compatible then none else some .element
      | "array" => some .array | "nonarray" => some .nonarray | "range" => some .range
      | "multirange" => some .multirange | "enum" => if compatible then none else some .enumType
      | _ => none
    return ⟨compatible,shape⟩
  | _ => none

private def resultTypes (r : Routine) : List DataType :=
  ((allArgs r).filter (fun a => !inputOnly a)).map (·.type) ++ match r.result with
    | .setOf t | .scalar t => [t]
    | _ => []

private def rangeShape (s : PolyShape) := s == .range || s == .multirange

/-- check_valid_polymorphic_signature also applies separately to OUT columns. -/
def polyResultDeducible (r : Routine) : Bool :=
  let inputs := (inputArgs r).filterMap fun a => polyType? a.type
  ((resultTypes r).filterMap polyType?).all fun o =>
    inputs.any fun i => o.compatible == i.compatible && (!rangeShape o.shape || rangeShape i.shape)

inductive PolyError where
  | undeducibleResult | outputConflict | sqlStandard | invocation | argument | unsupportedType | variadicType
  deriving Repr, BEq

/-- An exact OID conflict at a supplied invocation. This deliberately
does not use failure of the common-type search as negative evidence. A
range fixes its element OID, so a scalar that would require a narrowing
cast cannot join the compatible family. -/
private def numericOidRank : ScalarType → Option Nat
  | .smallInt => some 0
  | .int32 => some 1
  | .int64 => some 2
  | .numeric _ => some 3
  | _ => none

private def constrainedElement (shape : PolyShape) (t : ScalarType) : Option ScalarType := do
  match shape with
  | .range => t.rangeSubtype?
  | .multirange =>
    let range ← t.singleRange?
    guard (range != t)
    range.rangeSubtype?
  | .array => match t with | .array elem => some elem | _ => none
  | .element | .nonarray => some t
  | .enumType => none

def bindingConflict (r : Routine) (args : Option (List ScalarType)) : Bool := Id.run do
  let some actual := args | return false
  let formals := inputArgs r
  unless actual.length == formals.length do return false
  let pairs := (formals.zip actual).filterMap fun (a,t) =>
    (polyType? a.type).map fun p => (p,t.unmodified)
  for (p,t) in pairs do
    if p.shape == .enumType && (numericOidRank t).isSome then return true
    if p.shape == .multirange && t.rangeSubtype?.isSome then return true
    if p.shape == .range && t.singleRange?.isSome && t.rangeSubtype?.isNone then return true
    let some first := constrainedElement p.shape t | continue
    let some rank := numericOidRank first | continue
    for (q,u) in pairs do
      unless p.compatible == q.compatible do continue
      let some other := constrainedElement q.shape u | continue
      let some next := numericOidRank other | continue
      if !p.compatible && rank != next then return true
      if rangeShape p.shape && rank < next then return true
  return false

private structure FamilyTypes where
  element : ScalarType
  range : Option ScalarType

private def resolveFamily (compatible : Bool) (args : List (PolyType × ScalarType)) :
    Except PolyError (Option FamilyTypes) := do
  let family := args.filter (fun (p,_) => p.compatible == compatible)
  if family.isEmpty then return none
  let elements ← family.mapM fun (p,t) => do
    match p.shape with
    | .element => return t
    | .nonarray => if t.isArray then throw .argument else return t
    | .array => match t with | .array e => return e | _ => throw .argument
    | .range => match t.rangeSubtype? with | some e => return e | none => throw .argument
    | .multirange =>
      let some range := t.singleRange? | throw .argument
      if range == t then throw .argument
      let some elem := range.rangeSubtype? | throw .argument
      return elem
    | .enumType => throw .unsupportedType
  let some first := elements.head? | throw .argument
  let element ← if compatible then
      match conditionalBase (elements.map fun t => .known ⟨t,true⟩) with
      | some t => pure t | none => throw .argument
    else if elements.all (· == first) then pure first else throw .argument
  -- Both ranges and multiranges constrain the single pg_range identity.
  -- A compatible scalar can be widened, but a range cannot be re-typed.
  let ranges := family.filterMap fun (p,t) => if rangeShape p.shape then t.singleRange? else none
  unless ranges.all (fun t => some t == ranges.head? && t.rangeSubtype? == some element) do throw .argument
  return some ⟨element,ranges.head?⟩

private def specializeType (simple common : Option FamilyTypes) (t : DataType) : Except PolyError DataType := do
  let some p := polyType? t | return t
  let some types := (if p.compatible then common else simple) | throw .undeducibleResult
  let oid ← match p.shape with
    | .element => pure types.element
    | .nonarray => if types.element.isArray then throw .argument else pure types.element
    | .array => if types.element.isArray then throw .unsupportedType else pure types.element.asArray
    | .range => match types.range with | some t => pure t | none => throw .argument
    | .multirange => do
      let some range := types.range | throw .argument
      let some row := stockRanges.find? (fun pair => .catalogAtom pair.1 == range) | throw .unsupportedType
      pure (.catalogAtom row.2)
    | .enumType => throw .unsupportedType
  let stored := storedOidType oid
  unless routineType stored == some oid do throw .unsupportedType
  return stored

def hasPolySignature (r : Routine) : Bool :=
  ((inputArgs r).map (·.type) ++ resultTypes r).any (fun t => (polyType? t).isSome)

/-- Each use of the nominal argument must be the direct operand of an
explicit text conversion. No enum comparisons, implicit coercions or
overload decisions are delegated to the scalar text checker. -/
private def enumTextExpression : Advanced.Expr → Bool
  | .cast (.parameter (.numbered 1)) ⟨.text,[]⟩ => true
  | .literal (.text _) => true
  | .concat a b => enumTextExpression a && enumTextExpression b
  | _ => false

/-- Enum output converts a value to its label. At that conversion boundary
the continuation sees an ordinary nullable text value. Require a resolved
scalar enum identity before specializing this restricted PL/pgSQL body. -/
private def enumTextInvocation (r : Routine) (snapshot : NominalContract.Snapshot)
    (actual : DataType) : Except PolyError Routine := do
  unless decide (NominalContract.WellFormed snapshot) do throw .unsupportedType
  let some ⟨.enumeration _,false⟩ := NominalContract.resolve snapshot actual | throw .argument
  let [a] := r.arguments | throw .unsupportedType
  unless a.mode == .input && a.name.isNone && r.defaults.isEmpty &&
    polyType? a.type == some ⟨false,.enumType⟩ && r.result == .scalar ⟨.text,[]⟩ do throw .unsupportedType
  let .plpgsql (.returnValue e .done) := r.body | throw .unsupportedType
  unless enumTextExpression e do throw .unsupportedType
  return {r with arguments := [{a with type := ⟨.text,[]⟩}]}

/-- A fully supplied call does not coerce a stored polymorphic default to
the type selected by the actual arguments. Validate such defaults against
the original declaration, and leave fixed-type defaults to DefaultsValid. -/
private def suppliedDefaults (r : Routine) : Except PolyError (List (Nat × Advanced.Expr)) := do
  unless defaultOrder r do throw .unsupportedType
  let mut remaining := []
  for (i,e) in r.defaults do
    let some a := r.arguments[i]? | throw .unsupportedType
    if let some p := polyType? a.type then
      match e with
      | .null => pure ()
      | .cast (.literal (.text s)) ⟨.text,[]⟩ =>
        unless p.shape == .element && !s.toList.contains '\u0000' do throw .unsupportedType
      | _ => throw .unsupportedType
    else remaining := (i,e) :: remaining
  return remaining.reverse

/-- Specialize the chosen declaration for one vector of known actual input OIDs.
The original pg_proc identity and source body remain available in the certificate. -/
def invocationRoutine (r : Routine) (actual : Option (List ScalarType)) (compositeArray : Bool)
    (nominal : Option (NominalContract.Snapshot × DataType) := none) :
    Except PolyError Routine := do
  if !hasPolySignature r then return r
  -- An array-valued actual cannot make VARIADIC anyelement legal.
  if r.arguments.any (fun a => a.mode == .variadic &&
      (polyType? a.type).any (fun p => p.shape != .array)) then throw .variadicType
  unless polyResultDeducible r do throw .undeducibleResult
  match (allArgs r).filter (fun a => !inputOnly a), r.result with
  | [out], .scalar t | [out], .setOf t =>
    if polyType? out.type != polyType? t then throw .outputConflict
  | _, _ => pure ()
  match r.body with
  | .plpgsql _ | .quoted _ | .quotedCommands _ => pure ()
  | _ => throw .sqlStandard
  if let some (snapshot,t) := nominal then
    if actual.isSome then throw .invocation
    return ← enumTextInvocation r snapshot t
  if actual.isNone && compositeArray then return r
  let some args := actual | throw .invocation
  -- This API supplies every input, including a packed VARIADIC array.
  -- Omitted arguments need a separate call binding.
  let formals := inputArgs r
  unless formals.length == args.length do throw .invocation
  let mut pairs := []
  for (formal,t) in formals.zip args do
    if let some p := polyType? formal.type then pairs := (p,t.unmodified) :: pairs
    else
      let some target := routineType formal.type | throw .unsupportedType
      unless implicitCast t target do throw .argument
  let simple ← resolveFamily false pairs.reverse
  let common ← resolveFamily true pairs.reverse
  let specialize := specializeType simple common
  let arguments ← r.arguments.mapM fun a => do return {a with type := ← specialize a.type}
  let result ← match r.result with
    | .scalar t => RoutineResult.scalar <$> specialize t
    | .setOf t => RoutineResult.setOf <$> specialize t
    | .table cols => do pure (RoutineResult.table (← cols.mapM fun (n,t) => do return (n, ← specialize t)))
    | other => pure other
  return {r with arguments,result, defaults := ← suppliedDefaults r}

end SQLean.RoutineContract
