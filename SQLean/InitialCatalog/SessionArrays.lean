import SQLean.InitialCatalog.SessionQueries

/-! Array constructors first resolve their elements, then operators unify
their array arguments. The stock comparison, inclusion and overlap operators
all take two anyarray inputs. Unlike an ARRAY constructor they do not choose
a common scalar type across two already constructed arrays. -/
namespace SQLean.InitialCatalog.SessionArrays
open SelectContract

inductive Kind where
  | boolean | name | int64 | int32 | text | oid
  deriving DecidableEq, BEq

def Kind.element : Kind → Nat
  | .boolean => 16 | .name => 19 | .int64 => 20 | .int32 => 23 | .text => 25 | .oid => 26

def Kind.array : Kind → Nat
  | .boolean => 1000 | .name => 1003 | .int64 => 1016
  | .int32 => 1007 | .text => 1009 | .oid => 1028

def fromArray : Nat → Option Kind
  | 1000 => some .boolean | 1003 => some .name | 1016 => some .int64
  | 1007 => some .int32 | 1009 => some .text | 1028 => some .oid
  | _ => none

def fromElement : Nat → Option Kind
  | 16 => some .boolean | 19 => some .name | 20 => some .int64
  | 23 => some .int32 | 25 => some .text | 26 => some .oid
  | _ => none

theorem Kind.roundTrip (k : Kind) :
    fromArray k.array = some k ∧ fromElement k.element = some k ∧
    SessionQueries.descriptor k.array = (SessionQueries.descriptor k.element).map ScalarType.array := by
  cases k <;> exact ⟨rfl,rfl,rfl⟩

/-- OID 705 represents a still unknown argument. At least one side must
supply a concrete array identity, and every known argument must agree. -/
structure Matching (left right : Nat) where
  kind : Kind
  anchored : left = kind.array ∨ right = kind.array
  lhs : left = 705 ∨ left = kind.array
  rhs : right = 705 ∨ right = kind.array

theorem Matching.unique (x y : Matching l r) : x.kind = y.kind := by
  have ne : x.kind.array ≠ 705 := by cases x.kind <;> decide
  have eq : x.kind.array = y.kind.array := by
    rcases x.anchored with h|h
    · exact h.symm.trans (y.lhs.resolve_left (fun bad => ne (h.symm.trans bad)))
    · exact h.symm.trans (y.rhs.resolve_left (fun bad => ne (h.symm.trans bad)))
  exact Option.some.inj (x.kind.roundTrip.1.symm.trans ((congrArg fromArray eq).trans y.kind.roundTrip.1))

def matchInputs (l r : Nat) : Option (Matching l r) := do
  let k ← fromArray l <|> fromArray r
  if a : l = k.array ∨ r = k.array then
    if b : l = 705 ∨ l = k.array then
      if c : r = 705 ∨ r = k.array then return ⟨k,a,b,c⟩
  none

/-- Among the supported types, name and text coerce both ways and the
first known string type wins. Numeric candidates promote along the
int4 → int8 → oid chain. Unknown arguments are handled by the caller. -/
def common (x y : Kind) : Option Kind :=
  match x,y with
  | .boolean,.boolean => some .boolean
  | .name,.name | .name,.text => some .name
  | .text,.name | .text,.text => some .text
  | .int32,.int32 => some .int32
  | .int32,.int64 | .int64,.int32 | .int64,.int64 => some .int64
  | .oid,.oid | .oid,.int32 | .oid,.int64 | .int32,.oid | .int64,.oid => some .oid
  | _,_ => none

end SQLean.InitialCatalog.SessionArrays
