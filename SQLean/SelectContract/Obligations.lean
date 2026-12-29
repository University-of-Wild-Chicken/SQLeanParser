import SQLean.SelectContract.RequiredCalls

/-! Necessary bindings for a specific written application. The supplied
table list says nothing about the set of visible routine signatures. -/
namespace SQLean.SelectContract.Obligations
open Advanced

inductive Input where
  | boolean | int4 | int8 | numeric | string | nullValue | pending
  deriving BEq, Repr

def input : Advanced.Expr → Input
  | .literal (.bool _) => .boolean
  | .literal (.int n) =>
    if n < 0 then .pending else if n ≤ 2147483647 then .int4
    else if n ≤ 9223372036854775807 then .int8 else .numeric
  | .literal (.text _) => .string
  | .null => .nullValue
  | _ => .pending

inductive Site where
  | target | operand
  | range (aliases : List Name) (ordinality : Bool)
  | member
  deriving BEq, Repr

structure Request where
  path : List Name
  arguments : List CallArgument
  site : Site

inductive Written (site : Site) : Advanced.Expr → Request → Prop where
  | positional : Written site (.call path es) ⟨path,es.map .positional,site⟩
  | named : Written site (.namedCall path args) ⟨path,args,site⟩

inductive Source (r : Request) : Advanced.From → Prop where
  | range (site : Written (.range labels ord) e r) : Source r (.rangeFunction e alias labels lat ord)
  | first (site : Written .member e r) : Source r (.functionTable spec (e :: rest))
  | left (edge : Source r a) : Source r (.join k a b conds)
  | right (edge : Source r b) : Source r (.join k a b conds)

/-- Every step witnesses an operand that PostgreSQL must transform.
The selected call need not be the first eventual server error. -/
inductive Operand (r : Request) : Advanced.Expr → Prop where
  | here (written : Written .operand e r) : Operand r e
  | via (edge : RequiredCalls.Child (.term outer) (.term inner))
      (required : Operand r inner) : Operand r outer

inductive Required (q : Advanced.Query) (r : Request) : Prop where
  | target (shape : q.body = .select core) (item : Advanced.SelectItem.expression e alias ∈ core.items)
      (written : Written .target e r)
  | nested (shape : q.body = .select core)
      (item : Advanced.SelectItem.expression e alias ∈ core.items) (child : Operand r e)
  | predicate (shape : q.body = .select core) (condition : core.whereClause = some e)
      (child : Operand r e)
  | source (shape : q.body = .select core) (fromItem : core.source = some f) (edge : Source r f)

/-- The length is a lower bound on the number of result fields before
WITH ORDINALITY contributes its additional column. A ROWS FROM member
cannot be assigned a share of aliases that cover the entire table. -/
def minimum : Site → Nat
  | .range labels ord => labels.length - (if ord then 1 else 0)
  | _ => 0

def positional (r : Request) : Bool := r.arguments.all (·.name?.isNone)

def conversion (r : Request) : Bool := r.arguments.length == 1

def projection (r : Request) : Bool :=
  r.path.length == 1 && positional r &&
    match r.arguments with
    | [a] => !StockCalls.atom a.expression
    | _ => false

inductive Kind where
  | routine | conversion | projection
  deriving BEq, Repr

def alternatives (r : Request) : List Kind :=
  [.routine] ++ (if conversion r then [.conversion] else []) ++
    (if projection r then [.projection] else [])

structure Candidate where
  path : List Name
  kind : Kind
  least : Nat
  most : Option Nat
  accepts : List Name
  width : Nat

def labels (r : Request) := r.arguments.filterMap CallArgument.name?

/-- Arity includes the effects of defaults and variadic expansion.
A visible routine may be scalar or set returning. Argument coercions,
overload ranking and result types are deliberately outside this filter. -/
inductive Applicable (r : Request) (c : Candidate) : Prop where
  | routine (kind : c.kind = .routine)
      (lower : c.least ≤ r.arguments.length)
      (upper : ∀ cap ∈ c.most, r.arguments.length ≤ cap)
      (named : ∀ n ∈ labels r, n ∈ c.accepts)
  | conversion (kind : c.kind = .conversion) (one : conversion r = true)
  | projection (kind : c.kind = .projection) (composite : projection r = true)

structure Bound (r : Request) (c : Candidate) : Prop where
  spelling : c.path = r.path
  viable : Applicable r c
  width : match r.site with
    | .range aliases ord => aliases.length ≤ c.width + (if ord then 1 else 0)
    | _ => True

def Analyzed (visible : Candidate → Prop) (q : Advanced.Query) : Prop :=
  ∀ r, Required q r → ∃ c, visible c ∧ Bound r c

structure Necessary (r : Request) (c : Candidate) : Prop where
  path : c.path = r.path
  kind : c.kind ∈ alternatives r
  width : minimum r.site ≤ c.width
  signature : c.kind = .routine →
    c.least ≤ r.arguments.length ∧ (∀ cap ∈ c.most, r.arguments.length ≤ cap) ∧
    (∀ n ∈ labels r, n ∈ c.accepts)

theorem necessary (edge : Required q r) (ok : Analyzed visible q) :
    ∃ c, visible c ∧ Necessary r c := by
  obtain ⟨c,seen,binding⟩ := ok r edge
  refine ⟨c,seen,binding.spelling,?_,?_,?_⟩
  · cases binding.viable with
    | routine kind _ _ _ => simp [kind,alternatives]
    | conversion kind one => simp [kind,alternatives,one]
    | projection kind composite => simp [kind,alternatives,composite]
  · have h := binding.width
    cases e : r.site with
    | target | operand | member => simp [minimum]
    | range ls ord =>
      rw [e] at h
      exact Nat.sub_le_iff_le_add.mpr h
  · intro routine
    cases binding.viable with
    | routine _ lower upper named => exact ⟨lower,upper,named⟩
    | conversion kind _ | projection kind _ => rw [kind] at routine; contradiction

theorem impossible (edge : Required q r)
    (noneFit : ∀ c, visible c → ¬ Necessary r c) : ¬ Analyzed visible q := by
  intro ok
  obtain ⟨c,seen,fit⟩ := necessary edge ok
  exact noneFit c seen fit

/-- Explicit stock type names in a catalog literal. Only the canonical
two-component decimal subset of tidin is admitted. -/
def tupleId (s : String) : Bool := Id.run do
  unless s.startsWith "(" && s.endsWith ")" do return false
  let [raw,slot] := ((s.drop 1).dropEnd 1).toString.splitOn "," | return false
  let some block := raw.toInt? | return false
  let some offset := slot.toNat? | return false
  return raw.length ≤ 12 && slot.length ≤ 5 && -2147483648 ≤ block &&
    block ≤ 4294967295 && offset ≤ 65535

inductive TupleColumn : Advanced.SelectItem → OutputColumn → Prop where
  | literal (stock : ns = none ∨ ns = some "pg_catalog") (checked : tupleId raw = true) :
      TupleColumn (.expression (.cast (.literal (.text raw)) ⟨.named ns "tid",[]⟩) label)
        (StockCalls.field (label.getD "tid") (.catalogAtom .tid))

inductive Tuples : List Advanced.SelectItem → List OutputColumn → Prop where
  | nil : Tuples [] []
  | cons (first : TupleColumn item col) (rest : Tuples items cols) : Tuples (item :: items) (col :: cols)

end SQLean.SelectContract.Obligations
