import SQLean.SuppliedAbsentCall
import SQLean.RoutineContract.Checker

/-! An installed, scalar PL/pgSQL identity followed by IN or NOT IN.
A routine's declared result type is insufficient to infer the result of
the application. Require its checked program and the exact RETURN $1
instruction, including on a NULL argument. -/
namespace SQLean.SuppliedIdentityMembership
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-installed-identity-membership-v0.1"

def conditions := SuppliedAbsentCall.conditions ++ [
  "The installed definitions are exact, the caller has EXECUTE privilege, and PL/pgSQL, scalar types, casts and equality operators are stock. No concurrent changes, temporary objects or hooks intervene.",
  "The effective default text collation is deterministic. Text equality compares identical encoded strings. Inputs are valid PostgreSQL UTF8 literals."]

/-- A single anonymous IN parameter is read by position. The program
neither tests FOUND nor reads a relation or a second function. -/
structure Definition (r : Routine) where
  target : TypeName
  supported : target = .int ∨ target = .text
  publicName : r.schema = some "public"
  argument : r.arguments = [⟨none,⟨target,[]⟩,.input⟩]
  result : r.result = .scalar ⟨target,[]⟩
  stable : r.properties = [.volatility "stable"]
  program : r.body = .plpgsql (.returnValue (.parameter (.numbered 1)) .done)
  checked : RoutineContract.Certificate .basicV37 [] r {}

def definition? (r : Routine) : Option (Definition r) := do
  guard (!r.replace && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    !InitialCatalog.routineNames.contains r.name && !InitialCatalog.catalogNames.contains r.name)
  match arg : r.arguments, result : r.result, props : r.properties, body : r.body with
  | [⟨none,⟨t,[]⟩,.input⟩], .scalar ⟨u,[]⟩, [.volatility "stable"],
      .plpgsql (.returnValue (.parameter (.numbered 1)) .done) =>
    if h : (t = .int ∨ t = .text) ∧ r.schema = some "public" ∧ u = t then
      let checked ← (RoutineContract.check .basicV37 [] r).toOption
      return ⟨t,h.1,h.2.1,arg,by rw [result,h.2.2],props,body,checked.down⟩
    none
  | _,_,_,_ => none

/-- Either one identity function or the two distinct functions in
expressions.sql. A second overload, competing name, hidden definition
or unrelated catalog supplement lies outside this rule. -/
def inventory? (schema : String) : Option CallContract.Registry := do
  let fields ← (Json.parse schema >>= Json.getObj?).toOption
  guard (fields.size == 2 && fields.get? "tables" == some (.arr #[]) && fields.contains "routineRegistry")
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  guard (reg.searchPath == ["public"] && reg.wellFormed && reg.dropConditions.isNone)
  match reg.definitions with
  | [a] => discard (definition? a)
  | [a,b] =>
    let left ← definition? a
    let right ← definition? b
    guard (a.name != b.name && left.target != right.target)
  | _ => none
  return reg

inductive Datum where
  | int4 (value : Int)
  | text (value : String)
  deriving DecidableEq

abbrev Cell := Option Datum

/-- Distinguish SQL NULL (some none) from an unsupported input (none).
Resolve unknown string literals only at an exact text input. -/
def atom? (target : TypeName) : Advanced.Expr → Option Cell
  | .null => some none
  | .literal (.int n) =>
    if target = .int ∧ n ≤ 2147483647 then some (some (.int4 (Int.ofNat n))) else none
  | .unary .neg (.literal (.int n)) =>
    if target = .int ∧ n ≤ 2147483648 then some (some (.int4 (-(Int.ofNat n)))) else none
  | .literal (.text s) =>
    if target == .text && !s.toList.contains (Char.ofNat 0) then some (some (.text s)) else none
  | _ => none

def literal? (target : TypeName) : Advanced.Expr → Option Cell
  | .cast e ⟨t,[]⟩ => if target == t then atom? target e else none
  | e => atom? target e

/-- A match wins even if the list also contains NULL. Only an absent
value with no unknown comparison establishes a definite miss. -/
inductive Membership (xs : List Cell) : Cell → Option Bool → Prop where
  | nullInput : Membership xs none none
  | hit (a : Datum) (present : some a ∈ xs) : Membership xs (some a) (some true)
  | uncertain (a : Datum) (absent : some a ∉ xs) (null : none ∈ xs) : Membership xs (some a) none
  | miss (a : Datum) (absent : some a ∉ xs) (complete : none ∉ xs) : Membership xs (some a) (some false)

def evaluate (xs : List Cell) : Cell → Option Bool
  | none => none
  | some a => if some a ∈ xs then some true else if none ∈ xs then none else some false

theorem evaluate_iff (xs : List Cell) (x : Cell) (v : Option Bool) :
    Membership xs x v ↔ evaluate xs x = v := by
  constructor
  · intro h
    cases h with
    | nullInput => rfl
    | hit a present => simp [evaluate,present]
    | uncertain a absent null => simp [evaluate,absent,null]
    | miss a absent complete => simp [evaluate,absent,complete]
  · rintro rfl
    cases x with
    | none => exact .nullInput
    | some a =>
      by_cases hit : some a ∈ xs
      · rw [evaluate,ite_eq_left hit]
        exact .hit a hit
      · rw [evaluate,ite_eq_right hit]
        by_cases unknown : none ∈ xs
        · rw [ite_eq_left unknown]
          exact .uncertain a hit unknown
        · rw [ite_eq_right unknown]
          exact .miss a hit unknown

def negate (negated : Bool) (value : Option Bool) : Option Bool :=
  if negated then value.map Bool.not else value

structure Site where
  name : Name
  argument : Advanced.Expr
  list : List Advanced.Expr
  negated : Bool
  label : Name

def site? (q : Advanced.Query) : Option Site := do
  let ⟨.select ⟨[.expression e label],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  let (negated,term) := match e with
    | .unary .not arg => (true,arg)
    | _ => (false,e)
  let .inList (.call path [arg]) xs := term | none
  let name ← match path with
    | [name] | ["public",name] => some name
    | _ => none
  guard (!xs.isEmpty && label.all RoutineContract.exactIdentifier)
  return ⟨name,arg,xs,negated,label.getD "?column?"⟩

structure Certificate (schema : String) (q : Advanced.Query) where
  site : Site
  shape : site? q = some site
  registry : CallContract.Registry
  supplied : inventory? schema = some registry
  routine : Routine
  selected : registry.definitions.filter (fun r => r.name == site.name) = [routine]
  identity : Definition routine
  input : Cell
  applied : literal? identity.target site.argument = some input
  values : List Cell
  typed : site.list.mapM (literal? identity.target) = some values
  comparison : Option Bool
  result : Membership values input comparison

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  match shape : site? q with
  | none => none
  | some site =>
    match supplied : inventory? schema with
    | none => none
    | some reg =>
      match selected : reg.definitions.filter (fun r => r.name == site.name) with
      | [r] =>
        let identity ← definition? r
        match applied : literal? identity.target site.argument,
            typed : site.list.mapM (literal? identity.target) with
        | some input, some values =>
          return ⟨site,shape,reg,supplied,r,selected,identity,input,applied,values,typed,
            evaluate values input,(evaluate_iff values input _).2 rfl⟩
        | _,_ => none
      | _ => none

variable {schema : String} {q : Advanced.Query}

theorem Certificate.unique (c : Certificate schema q) {f : Routine}
    (member : f ∈ c.registry.definitions) (same : f.name = c.site.name) : f = c.routine := by
  apply List.mem_singleton.mp
  rw [← c.selected]
  exact List.mem_filter.mpr ⟨member,by simp [same]⟩

def Certificate.value (c : Certificate schema q) : Option Bool :=
  negate c.site.negated c.comparison

theorem Certificate.value_eq (c : Certificate schema q) :
    c.value = negate c.site.negated (evaluate c.values c.input) := by
  rw [(evaluate_iff _ _ _).1 c.result]
  rfl

def Certificate.column (c : Certificate schema q) : OutputColumn :=
  {name := c.site.label, type := ⟨.bool,c.value.isNone⟩}

def Certificate.fields (c : Certificate schema q) : List (String × Json) :=
  [("identityMembership",Json.mkObj [
    ("schema",toJson c.routine.schema),("callee",toJson c.site.name),
    ("typeOid",toJson (if c.identity.target == .int then (23 : Nat) else 25)),
    ("negated",toJson c.site.negated),("value",toJson c.value)])]

end SQLean.SuppliedIdentityMembership
