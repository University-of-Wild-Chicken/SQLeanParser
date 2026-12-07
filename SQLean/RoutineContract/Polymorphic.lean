import SQLean.CallContract.Signature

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
  | undeducibleResult | outputConflict | sqlStandard | invocation | argument | unsupportedType
  deriving Repr, BEq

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
    | .enumType | .multirange => throw .unsupportedType
  let some first := elements.head? | throw .argument
  let element ← if compatible then
      match conditionalBase (elements.map fun t => .known ⟨t,true⟩) with
      | some t => pure t | none => throw .argument
    else if elements.all (· == first) then pure first else throw .argument
  let ranges := family.filterMap fun (p,t) => if p.shape == .range then some t else none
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
    | .enumType | .multirange => throw .unsupportedType
  let stored := storedOidType oid
  unless routineType stored == some oid do throw .unsupportedType
  return stored

def hasPolySignature (r : Routine) : Bool :=
  ((inputArgs r).map (·.type) ++ resultTypes r).any (fun t => (polyType? t).isSome)

/-- Specialize the chosen declaration for one vector of known actual input OIDs.
The original pg_proc identity and source body remain available in the certificate. -/
def invocationRoutine (r : Routine) (actual : Option (List ScalarType)) (compositeArray : Bool) :
    Except PolyError Routine := do
  if !hasPolySignature r then return r
  unless polyResultDeducible r do throw .undeducibleResult
  match (allArgs r).filter (fun a => !inputOnly a), r.result with
  | [out], .scalar t | [out], .setOf t =>
    if polyType? out.type != polyType? t then throw .outputConflict
  | _, _ => pure ()
  match r.body with
  | .plpgsql _ | .quoted _ | .quotedCommands _ => pure ()
  | _ => throw .sqlStandard
  if actual.isNone && compositeArray then return r
  let some args := actual | throw .invocation
  unless r.defaults.isEmpty && r.arguments.all (·.mode != .variadic) do throw .unsupportedType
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
  return {r with arguments,result}

end SQLean.RoutineContract
