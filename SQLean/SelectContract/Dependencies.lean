import SQLean.CopyContract.Spec
import SQLean.NominalContract.Spec

/-! Necessary name bindings during SELECT analysis. A chosen function,
operator or result type is immaterial to a failure in a required operand.
This judgment forgets those choices. No rule enters a WITH scope. -/
namespace SQLean.SelectContract.Dependencies
open Advanced CopyContract.Required NominalContract

inductive Fragment where
  | query (q : Advanced.Query)
  | select (s : Advanced.Select)
  | source (f : Advanced.From)
  | term (e : Advanced.Expr)

/-- Database-qualified sources need a separate database identity. -/
def transparent : RangeDecoration → Bool
  | .database _ => false
  | _ => true

/-- Only operands that must be transformed during parse analysis.
Lateral visibility affects columns, not the lookup of a base relation.
Target entries are expressions, never aliases introduced by ORDER BY. -/
inductive Requires : Fragment → Fragment → Prop where
  | plain : Requires (.query ⟨.select s,[],false,o,l,p,k,b⟩) (.select s)
  | windows : Requires (.query ⟨.namedWindows s ds es,[],false,o,l,p,k,b⟩) (.select s)
  | ties : Requires (.query ⟨.fetchWithTies q,[],false,o,l,p,k,b⟩) (.query q)
  | setLeft : Requires (.query ⟨.set op all q r,[],false,o,l,p,k,b⟩) (.query q)
  | setRight : Requires (.query ⟨.set op all q r,[],false,o,l,p,k,b⟩) (.query r)
  | value (row : xs ∈ rows) (entry : e ∈ xs) :
      Requires (.query ⟨.values rows,[],false,o,l,p,k,b⟩) (.term e)
  | fromItem (h : s.source = some f) : Requires (.select s) (.source f)
  | project (h : Advanced.SelectItem.expression e a ∈ s.items) : Requires (.select s) (.term e)
  | predicate (h : s.whereClause = some e) : Requires (.select s) (.term e)
  | havingClause (h : s.having = some e) : Requires (.select s) (.term e)
  | decorate (same : transparent d = true) : Requires (.source (.decorated f d es)) (.source f)
  | joinLeft : Requires (.source (.join k l r c)) (.source l)
  | joinRight : Requires (.source (.join k l r c)) (.source r)
  | joinOn : Requires (.source (.join k l r (.on e))) (.term e)
  | derived : Requires (.source (.derived q a c lat)) (.query q)
  | anonymous : Requires (.source (.derivedAnonymous q lat)) (.query q)
  | range : Requires (.source (.rangeFunction e a c lat ord)) (.term e)
  | rowsFrom (h : e ∈ es) : Requires (.source (.functionTable spec es)) (.term e)
  | positional (h : e ∈ es) : Requires (.term (.call n es)) (.term e)
  | named (h : a ∈ args) : Requires (.term (.namedCall n args)) (.term a.expression)
  | cast : Requires (.term (.cast e t)) (.term e)
  | unary : Requires (.term (.unary op e)) (.term e)
  | nullTest : Requires (.term (.isNull e neg)) (.term e)
  | left : Requires (.term (.binary op l r)) (.term l)
  | right : Requires (.term (.binary op l r)) (.term r)
  | array (h : e ∈ es) : Requires (.term (.array es)) (.term e)
  | row (h : e ∈ es) : Requires (.term (.row es)) (.term e)
  | aggregate : Requires (.term (.aggregate fn e d)) (.term e)
  | subject : Requires (.term (.inList e es)) (.term e)
  | valueIn (h : v ∈ es) : Requires (.term (.inList e es)) (.term v)
  | sublist : Requires (.term (.inQuery e q)) (.query q)
  | quantified : Requires (.term (.quantifiedQuery op quant e q)) (.query q)
  | scalar : Requires (.term (.scalarQuery q)) (.query q)
  | existsSub : Requires (.term (.exists q)) (.query q)
  | arraySub : Requires (.term (.arrayQuery q)) (.query q)

/-- The ordinary SourceValid and nominal input judgments are independent.
The table lookup uses an empty CTE environment.
An unknown literal cast to the stock scalar regclass goes through regclassin
during analysis, even in a branch that will never run. -/
def LocalBinding (ts : Catalog) (s : Snapshot) (ps : ParameterEnv) : Fragment → Prop
  | .source (.table n a cols ns) => Source (some (.table n a cols ns)) ts
  | .term (.cast (.literal (.text raw)) t) =>
    resolve s t = some ⟨.regclass,false⟩ →
      ∃ nullable, InputValid s ps ⟨.regclass,false⟩ (.literal (.text raw)) nullable
  | _ => True

inductive Bound (ts : Catalog) (s : Snapshot) (ps : ParameterEnv) : Fragment → Prop where
  | intro (binding : LocalBinding ts s ps root)
      (children : ∀ child, Requires root child → Bound ts s ps child) : Bound ts s ps root

theorem descend (edge : Requires root child) (h : Bound ts s ps root) : Bound ts s ps child := by
  cases h with | intro _ children => exact children _ edge

theorem base (h : Bound ts s ps (.source (.table n a cols ns))) : Binds n ns ts := by
  cases h with | intro binding => exact table binding

def Named (s : Snapshot) (n : Name) (ns : Option Name) : Prop :=
  ∃ k ∈ (ns.map List.singleton).getD s.searchPath, Identity.mk k n ∈ s.relations

def reference (raw : String) (n : Name) (ns : Option Name) : Prop :=
  raw.splitOn "." = ns.toList ++ [n] ∧ (raw.splitOn ".").all simpleIdentifier = true

instance (raw n ns) : Decidable (reference raw n ns) := by unfold reference; infer_instance

private theorem sameId (a b : Identity) (eq : (a == b) = true) : a = b := by
  cases a; cases b
  change (_ && _) = true at eq
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  simp [eq]

theorem input (ref : reference raw n ns) (target : resolve s t = some ⟨.regclass,false⟩)
    (h : Bound ts s ps (.term (.cast (.literal (.text raw)) t))) : Named s n ns := by
  cases h with
  | intro binding =>
    obtain ⟨_,typed⟩ := binding target
    cases typed with
    | atom valid =>
      cases valid with
      | literal accepted =>
        obtain ⟨id,hit⟩ := Option.isSome_iff_exists.mp (show (relationFor s raw).isSome from accepted)
        simp only [relationFor,ref.2] at hit
        rw [ref.1] at hit
        cases ns with
        | none =>
          change s.searchPath.findSome? (fun k => s.relations.find? (· == ⟨k,n⟩)) = some id at hit
          obtain ⟨_,k,_,visible,found,_⟩ := List.findSome?_eq_some_iff.mp hit
          have key := List.find?_some found
          have eq := sameId id ⟨k,n⟩ key
          subst id
          exact ⟨k,by simp [visible],List.mem_of_find?_eq_some found⟩
        | some k =>
          change s.relations.find? (· == ⟨k,n⟩) = some id at hit
          have key := List.find?_some hit
          have eq := sameId id ⟨k,n⟩ key
          subst id
          exact ⟨k,by exact .head [],List.mem_of_find?_eq_some hit⟩

/-- Existing SELECT and set-operand derivations supply the required
binding for an ordinary range, independently of the projected terms. -/
theorem ordinaryTable
    (h : Read ⟨.select ⟨items,some (.table n a cols ns),w,g,havingClause,d,ds⟩,[],false,o,l,p,k,b⟩ ts) :
    Bound ts s ps (.source (.table n a cols ns)) :=
  .intro (CopyContract.Required.select h) (by intro _ edge; cases edge)

private theorem atomBound (h : AtomValid s ps target e nullable) : Bound ts s ps (.term e) := by
  cases h <;> exact .intro trivial (by intro _ edge; cases edge)

private theorem inputBound (h : InputValid s ps target e nullable) : Bound ts s ps (.term e) := by
  cases h with
  | atom ok => exact atomBound ok
  | array elements =>
    refine .intro trivial ?_
    intro child edge
    cases edge with
    | array mem =>
      obtain ⟨_,ok⟩ := elements _ mem
      exact atomBound ok

private theorem castBound (resolved : resolve s t = some target) (ok : InputValid s ps target e nullable) :
    Bound ts s ps (.term (.cast e t)) := by
  refine .intro ?_ ?_
  · cases ok with
    | array => trivial
    | atom h =>
      cases h with
      | literal valid =>
        intro stock
        rw [stock] at resolved
        cases resolved
        exact ⟨_,.atom (.literal valid)⟩
      | _ => trivial
  · intro child edge
    cases edge
    exact inputBound ok

private theorem itemsBound (h : NominalContract.ItemsValid s ps items output)
    (member : Advanced.SelectItem.expression e a ∈ items) : Bound ts s ps (.term e) := by
  induction h with
  | nil => cases member
  | cons resolved valid _ ih =>
    cases member with
    | head => exact castBound resolved valid
    | tail _ mem => exact ih mem

/-- The nominal projection contract already entails every required
binding. A dependency refusal therefore excludes all such certificates,
including an alternative output, parameter set or search path satisfying
the stated projection and type identity premises. -/
theorem nominal (cert : NominalContract.Certificate s ps q) : Bound ts s ps (.query q) := by
  obtain ⟨items,shape,_,valid⟩ := cert.valid
  unfold projection? at shape
  split at shape <;> try contradiction
  cases shape
  refine .intro trivial ?_
  intro child edge
  cases edge
  refine .intro trivial ?_
  intro arg need
  cases need with
  | project mem => exact itemsBound valid mem
  | _ => contradiction

end SQLean.SelectContract.Dependencies
