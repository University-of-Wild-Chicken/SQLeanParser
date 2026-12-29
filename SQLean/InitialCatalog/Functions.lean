import SQLean.InitialCatalog.FunctionInventory
import SQLean.InitialCatalog.QueryChild

/-! Positional resolution in the unmodified pg_catalog. A candidate is
admitted only when no other visible routine can compete at this arity.
A positive decision describes the projection without invoking the routine. -/
namespace SQLean.InitialCatalog.Functions
open Advanced SelectContract FunctionInventory

def profileName := "sqlean-pg16-stock-functions-v0.1"

private def logPosition (s : String) : Bool := Id.run do
  let [a,b] := s.splitOn "/" | return false
  return [a,b].all fun part => !part.isEmpty && part.length ≤ 8 && part.toList.all fun c =>
    c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def unsigned (raw : String) (bound : Nat) : Bool :=
  -- These input functions can read a leading zero as octal. Restrict
  -- the decimal witness to canonical digits (including zero itself).
  (raw == "0" || !raw.startsWith "0") && raw.length ≤ 20 && raw.toNat?.any (· ≤ bound)

private def literal (t : ScalarType) (s : String) : Bool :=
  match t with
  | .catalogAtom .pgLsn => logPosition s
  | .catalogAtom .xid8 => unsigned s 18446744073709551615
  | .catalogAtom .xid | .catalogAtom .oid => unsigned s 4294967295
  | .name => s.utf8ByteSize ≤ 63
  | _ => LiteralInput.classify t s == .accepted

/-- A subset of the implicit pg_cast edges. Assignment-only casts and
unknown input conversions are disjoint from this rule. -/
private def coerces (a b : ScalarType) : Bool :=
  a.unmodified == b || match a.unmodified, b with
  | .smallInt, .int32 | .smallInt, .int64 | .int32, .int64
  | .smallInt, .doublePrecision | .int32, .doublePrecision | .int64, .doublePrecision
  | .real, .doublePrecision | .numeric [], .doublePrecision
  | .smallInt, .numeric [] | .int32, .numeric [] | .int64, .numeric []
  | .int32, .catalogAtom .oid | .int64, .catalogAtom .oid | .smallInt, .catalogAtom .oid
  | .varchar _, .text => true
  | _, _ => false

private def fits (e : Advanced.Expr) (oid : Nat) : Bool := Id.run do
  let some target := scalar oid | return false
  match e with
  | .null => return true
  | .literal (.text s) => return literal target s
  | .cast (.literal (.text s)) ⟨.named ns n,[]⟩ =>
    if ns.all (· == "pg_catalog") && ["xid","xid8","pg_lsn"].contains n then
      return target == .catalogAtom .xid && n == "xid" && literal target s ||
        target == .catalogAtom .xid8 && n == "xid8" && literal target s ||
        target == .catalogAtom .pgLsn && n == "pg_lsn" && literal target s
  | _ => pure ()
  let .ok arg := checkCompleteExpr 256 .basicV37 [] .empty e | return false
  return arg.uses.isEmpty && (arg.derivation == .none || arg.derivation == .implicit .databaseDefault) &&
    arg.type.any (fun t => coerces t.base target)

private def targets (p : Signature) (arity : Nat) : Option (List Nat) := do
  guard (arity ≤ 100 && p.inputs.length ≤ arity + p.defaults)
  if p.variadicText then
    let fixed := p.inputs.dropLast
    return fixed.take arity ++ List.replicate (arity - fixed.length) 25
  guard (arity ≤ p.inputs.length)
  return p.inputs.take arity

/-- Positional candidates include functions whose defaults or variadic
tail cover this arity. The inventory generator rules out competition from
unmodeled pg_proc entries before selecting its representable rows. -/
def candidates (name : Name) (arity : Nat) : List Signature :=
  signatures.filter fun p => p.name == name && (targets p arity).isSome

/-- Unique stock candidate with all positional arguments checked. -/
def resolve (path : List Name) (args : List Advanced.Expr) : Option Signature := do
  let name ← builtinName path
  let [p] := candidates name args.length | none
  let types ← targets p args.length
  guard (types.length == args.length && (args.zip types).all fun (e,t) => fits e t)
  return p

private def output (name : Name) (oid : Nat) : Option OutputColumn := do
  let t ← scalar oid
  return ⟨name,⟨t,true⟩,t.defaultCollation⟩

private def columns (p : Signature) (alias : Option Name) (aliases : List Name) (ord : Bool) :
    Option Scope := do
  guard (alias.all TableNamespace.idOK && aliases.all TableNamespace.idOK)
  let name := alias.getD p.name
  let fields := if p.outputs.isEmpty then [(name,p.result)] else p.outputs
  let cols ← fields.mapM (fun (n,oid) => output n oid)
  let cols := if ord then cols ++ [⟨"ordinality",⟨.int64,false⟩,none⟩] else cols
  guard (decide (ColumnAliasesValid aliases cols))
  return Scope.ofFunction name alias.isSome (renameOutput aliases cols)

structure Result where
  oid : Nat
  returnsSet : Bool
  columns : List OutputColumn

private def analyze (q : Advanced.Query) : Option Result := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.orderBy.isEmpty &&
    q.limit.isNone && q.offset.isNone)
  let .select s := q.body | none
  guard (s.groupBy.isEmpty && s.having.isNone && !s.distinct && s.distinctOn.isEmpty)
  match s.source with
  | none =>
    guard s.whereClause.isNone
    let [.expression (.call path args) alias] := s.items | none
    guard (alias.all TableNamespace.idOK)
    let p ← resolve path args
    let col ← output (alias.getD p.name) p.result
    return ⟨p.oid,p.returnsSet,[col]⟩
  | some (.rangeFunction (.call path args) alias aliases _ ord) =>
    let p ← resolve path args
    let scope ← columns p alias aliases ord
    let pred ← (checkPredicateCore NoSubqueries [] noSubqueryChecker 256 .basicV37 [] scope s.whereClause).toOption
    let items ← (checkStoredItems 256 .basicV37 scope s.items).toOption
    guard (pred.val.isEmpty && items.uses.isEmpty && !items.output.isEmpty)
    return ⟨p.oid,p.returnsSet,items.output⟩
  | _ => none

structure Certificate (q : Advanced.Query) where
  result : Result
  derived : analyze q = some result

def check? (q : Advanced.Query) : Option (Certificate q) :=
  match h : analyze q with
  | some result => some ⟨result,h⟩
  | none => none

end SQLean.InitialCatalog.Functions
