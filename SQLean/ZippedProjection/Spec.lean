import SQLean.CatalogStatementContract.RowSpec
import SQLean.SetReturningContract.Spec

/-! Nested scalar expressions over a single set-returning UNNEST per target.
PostgreSQL projects these sets in lockstep and pads the shorter sets with NULL.
The judgment records a conservative nullable field for every such target. -/
namespace SQLean.ZippedProjection
open Advanced SelectContract CatalogStatementContract.Rows

private def scalar (t : ScalarType) : Field := .ordinary ⟨"", ⟨t,true⟩,t.defaultCollation⟩

def arrayElement (s : NominalContract.Snapshot) (ps : SelectContract.ParameterEnv) (n : Nat) (decl : DataType) : Option Field := do
  guard (n > 0 && decl.modifiers.isEmpty)
  let [b] := ps.filter (·.index == n) | none
  if let some (.array t) := concreteType decl then
    guard (concreteType b.type == some (.array t) && t == t.unmodified)
    return scalar t
  let t ← NominalContract.resolve s decl
  guard (t.array && (t.base matches .enumeration _) && NominalContract.resolve s b.type == some t)
  return .named ⟨"",{t with array := false},true⟩

/-- An unambiguous ISO date/time with bounded calendar fields and UTC offset.
Days 1–28 are valid in every month, including February. -/
def utcTimestamp (v : String) : Bool := Id.run do
  let [date,time,"+0000"] := v.splitOn " " | return false
  let [y,m,d] := date.splitOn "-" | return false
  let [hh,mm,ss] := time.splitOn ":" | return false
  let between := fun (s : String) (len low high : Nat) => s.length == len && s.toList.all Char.isDigit &&
    s.toNat?.any (fun n => low ≤ n && n ≤ high)
  return between y 4 1 9999 && between m 2 1 12 && between d 2 1 28 &&
    between hh 2 0 23 && between mm 2 0 59 && between ss 2 0 59

def nullIfInput : Field → Advanced.Expr → Bool
  | .ordinary c, .literal (.text str) => (c.type.base == .bytea && str.isEmpty) ||
    (c.type.base == .timestampTZ [] && utcTimestamp str)
  | .ordinary c, .literal (.int n) => c.type.base == .int32 && n ≤ 2147483647
  | _, _ => false

def castField (s : NominalContract.Snapshot) (input : Field) (decl : DataType) : Option Field := do
  let .ordinary c := input | none
  if let some t := concreteType decl then
    guard (decide (DataTypeWellFormed decl) && (t matches .bit _) && [.int32, .int64].contains c.type.base)
    return scalar t
  let t ← NominalContract.resolve s decl
  guard (!t.array && (t.base matches .enumeration _) && c.type.base == .text)
  return .named ⟨"",t,true⟩

inductive Expression (s : NominalContract.Snapshot) (ps : SelectContract.ParameterEnv) :
    Advanced.Expr → Field → Parameter → Prop where
  | unnest (function : SetReturningContract.builtin ids) (element : arrayElement s ps n ty = some resultCol) :
      Expression s ps (.call ids [.cast (.parameter (.numbered n)) ty]) resultCol (.numbered n)
  | split (function : ids = ["string_to_array"] ∨ ids = ["pg_catalog", "string_to_array"])
      (child : Expression s ps e (.ordinary c) u) (text : c.type.base = .text) :
      Expression s ps (.call ids [e,.literal (.text delimiter)]) (scalar (.array .text)) u
  | nullIf (child : Expression s ps e resultCol u) (equality : nullIfInput resultCol literal) :
      Expression s ps (.nullIf e literal) resultCol u
  | cast (child : Expression s ps e resultCol u) (coercion : castField s resultCol decl = some out) :
      Expression s ps (.cast e decl) out u

inductive Items (s : NominalContract.Snapshot) (ps : SelectContract.ParameterEnv) :
    List Advanced.SelectItem → List Field → List Parameter → Prop where
  | nil : Items s ps [] [] []
  | cons (label : alias.all NominalContract.nameOK) (typed : Expression s ps e col u) (tail : Items s ps rest out us) :
      Items s ps (.expression e alias :: rest) (Field.rename (outputName e alias) col :: out) (u :: us)

inductive Valid (_p : Profile) (s : NominalContract.Snapshot) (ps : SelectContract.ParameterEnv) :
    Advanced.Query → List Field → List Parameter → Prop where
  | select (present : items ≠ []) (projection : Items s ps items out uses) :
      Valid _p s ps ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],first⟩ out uses

structure Certificate (p : Profile) (s : NominalContract.Snapshot) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  output : List Field
  uses : List Parameter
  valid : Valid p s params q output uses
end SQLean.ZippedProjection
