import SQLean.SelectContract.ScopedInputs
import SQLean.SelectContract.StockCalls

/-! Necessary routine inputs and dependency ordering. No call result is
inferred from a missing signature. A positive WITH derivation checks the
complete query after moving an independent VALUES provider before its user. -/
namespace SQLean.SelectContract.RequiredCalls
open Advanced Dependencies

/-- A single composite argument could make function notation a field
selection. Restrict the exclusion to non-composite syntax. -/
def scalar : Advanced.Expr → Bool
  | .array _ => true
  | .cast _ t =>
    match concreteType t with
    | some (.array _) | some .text | some .int32 | some .int64 | some .smallInt
    | some .bool | some .date | some .doublePrecision | some (.numeric []) => true
    | _ => false
  | e => StockCalls.atom e

def nonRecord : ScalarType → Bool
  | .catalogAtom t => t.geometry ||
      [CatalogAtom.int4range,.int8range,.numrange,.tsrange,.tstzrange,.daterange,
       .int4multirange,.int8multirange,.nummultirange,.tsmultirange,.tstzmultirange,.datemultirange].contains t
  | .array _ | .text | .int32 | .int64 | .smallInt | .bool | .date | .doublePrecision | .numeric _
  | .real | .varchar _ | .char _ | .name | .json | .jsonb => true
  | _ => false

inductive NoAttribute : List Advanced.Expr → Prop where
  | direct (simple : args.length ≠ 1 ∨ args.all scalar = true) : NoAttribute args
  | typed (known : ExprValidCore NoSubqueries [] [] .empty e (some t) [])
      (plain : nonRecord t.base = true) : NoAttribute [e]

inductive Callable (routines types : List Name) (name : Name) (args : List Advanced.Expr) : Prop where
  | routine (existsName : name ∈ routines)
  | conversion (arity : args.length = 1) (existsType : name ∈ types)
  | projection (possible : ¬ NoAttribute args)

theorem absent (routine : name ∉ routines) (typeName : name ∉ types)
    (plain : NoAttribute args) : ¬ Callable routines types name args := by
  intro proof
  cases proof with
  | routine h => exact routine h
  | conversion _ h => exact typeName h
  | projection h => exact h plain

/-- SQL transforms all CASE branches and IN operands even when a
particular runtime value would prevent evaluation. -/
def operands : Advanced.Expr → List Advanced.Expr
  | .caseExpr subject branches otherwise =>
    subject.toList ++ branches.flatMap (fun (a,b) => [a,b]) ++ otherwise.toList
  | .nullIf a b | .concat a b | .distinctFrom a b _ | .pattern a b _ | .regex a b _ _
  | .jsonAccess _ a b | .jsonExistence _ a b | .containment a b _ | .overlap a b
  | .quantifiedComparison _ _ a b | .filteredAggregate a b => [a,b]
  | .inList e args => e :: args
  | .between a b c _ => [a,b,c]
  | .collate e _ | .fieldSelect e _ | .subscript e _ | .extract _ e => [e]
  | .pgScalar (.appliedWindow _) es | .pgScalar .expressionStar es
  | .pgScalar (.operatorCall ..) es | .pgScalar (.jsonConstruct _) es
  | .substring _ es | .coalesce es | .greatest es | .least es => es
  | _ => []

inductive Child : Fragment → Fragment → Prop where
  | mandatory (edge : Requires a b) : Child a b
  | main (nonempty : defs ≠ []) :
      Child (.query ⟨b,defs,recFlag,o,l,p,k,f⟩) (.query ⟨b,[],false,o,l,p,k,f⟩)
  | cte (member : d ∈ defs) : Child (.query ⟨b,defs,recFlag,o,l,p,k,f⟩) (.query d.query)
  | argument (member : e ∈ operands parent) : Child (.term parent) (.term e)

def Local (routines types : List Name) (v : ScopedInputs.Candidates) (s : NominalContract.Snapshot) :
    Fragment → Prop
  | .term e =>
    (∀ n args, StockCalls.written e = some (n,args) → Callable routines types n args) ∧
    (∀ path raw oid, e = .call path [.literal (.text raw)] → v path 1 = [(oid,[2205])] →
      ∃ nullable, NominalContract.InputValid s [] ⟨.regclass,false⟩ (.literal (.text raw)) nullable)
  | _ => True

inductive Analyzed (routines types : List Name) (v : ScopedInputs.Candidates) (s : NominalContract.Snapshot) :
    Fragment → Prop where
  | intro (binding : Local routines types v s root)
      (children : ∀ child, Child root child → Analyzed routines types v s child) :
      Analyzed routines types v s root

theorem descend (edge : Child root child) (h : Analyzed rs ts v s root) : Analyzed rs ts v s child := by
  cases h with | intro _ children => exact children _ edge

theorem required (hit : StockCalls.written e = some (n,args))
    (h : Analyzed rs ts v s (.term e)) : Callable rs ts n args := by
  cases h with | intro binding => exact binding.1 n args hit

theorem stock (ref : reference raw n ns) (unique : v path 1 = [(oid,[2205])])
    (h : Analyzed rs ts v s (.term (.call path [.literal (.text raw)]))) : Named s n ns := by
  cases h with
  | intro binding => exact ScopedInputs.literalInput ref (binding.2 path raw oid rfl unique)

/-- A direct, unqualified read outside any nested WITH can refer to a
sibling definition. A schema-qualified table is never such a dependency. -/
inductive Reads (n : Name) : Advanced.Query → Prop where
  | table (source : core.source = some (.table n a cs none)) :
      Reads n ⟨.select core,[],false,o,l,p,k,f⟩
  | left (edge : Reads n a) : Reads n ⟨.set op all a b,[],false,o,l,p,k,f⟩
  | right (edge : Reads n b) : Reads n ⟨.set op all a b,[],false,o,l,p,k,f⟩

/-- COUNT(*) is aggregate notation. The recursive reference must be
local to the same SELECT level, outside any nested query or window. -/
inductive RecursiveCount (n : Name) : Advanced.Query → Prop where
  | step (source : core.source = some (.table n a cs none))
      (count : Advanced.SelectItem.expression .countAll alias ∈ core.items) :
      RecursiveCount n ⟨.set .union all first ⟨.select core,[],false,o,l,p,k,f⟩,[],false,u,v,w,x,y⟩

def Schedulable (q : Advanced.Query) : Prop :=
  q.recursive = true → ∃ rank : Name → Nat,
    (∀ a ∈ q.ctes, ∀ b ∈ q.ctes, a.name ≠ b.name → Reads b.name a.query → rank b.name < rank a.name) ∧
    (∀ d ∈ q.ctes, ¬ RecursiveCount d.name d.query)

theorem cycle {q : Advanced.Query} (recFlag : q.recursive = true) (da : a ∈ q.ctes) (db : b ∈ q.ctes)
    (distinct : a.name ≠ b.name) (ab : Reads b.name a.query) (ba : Reads a.name b.query) :
    ¬ Schedulable q := by
  intro h
  obtain ⟨rank,less,_⟩ := h recFlag
  exact Nat.lt_asymm (less a da b db distinct ab) (less b db a da (Ne.symm distinct) ba)

theorem recursiveCount {q : Advanced.Query} (recFlag : q.recursive = true)
    (member : d ∈ q.ctes) (bad : RecursiveCount d.name d.query) : ¬ Schedulable q := by
  intro h
  obtain ⟨_,_,free⟩ := h recFlag
  exact free d member bad

inductive Independent : Advanced.Query → Prop where
  | values (constants : rows.all (fun row => row.all StockCalls.atom) = true) :
      Independent ⟨.values rows,[],false,[],none,none,[],false⟩

/-- The later definition contains only constant VALUES rows. The other
definition needs it. PostgreSQL must therefore analyze the provider first. -/
inductive Ordered : Advanced.Query → List OutputColumn → Prop where
  | forward (distinct : a.name ≠ b.name) (edge : Reads b.name a.query)
      (closed : Independent b.query)
      (checked : SelectValid .basicV37 [] [] ⟨body,[b,a],true,o,l,p,k,f⟩ cols) :
      Ordered ⟨body,[a,b],true,o,l,p,k,f⟩ cols

end SQLean.SelectContract.RequiredCalls
