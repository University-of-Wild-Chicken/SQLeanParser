import SQLean.SelectContract.Dependencies
import SQLean.WithContract.Spec

/-! Necessary SELECT inputs across WITH scopes and positional calls.
Preserve every possible CTE binding, including forward references.
Admitting more aliases weakens the test without allowing a false miss. -/
namespace SQLean.SelectContract.ScopedInputs
open Advanced Dependencies NominalContract CopyContract.Required

/-- Visible alternatives at the written name and arity, represented by
routine OID and ordered argument OIDs. A competing conversion or overload
prevents treating a stock signature as the only possible choice. -/
abbrev Candidates := List Name → Nat → List (Nat × List Nat)

def names (defs : List Advanced.CTE) (outer : List Name) := defs.map (·.name) ++ outer

inductive Step : List Name → Fragment → List Name → Fragment → Prop where
  | ordinary (edge : Requires parent child) : Step scope parent scope child
  | body (present : defs ≠ []) :
      Step scope (.query ⟨b,defs,recFlag,o,l,p,k,f⟩)
        (names defs scope) (.query ⟨b,[],false,o,l,p,k,f⟩)
  | definition (member : d ∈ defs) :
      Step scope (.query ⟨b,defs,recFlag,o,l,p,k,f⟩)
        (names defs scope) (.query d.query)

/-- An overlength CTE name may be clipped to the written identifier.
Avoid an unqualified miss until clipping can be proved exact. -/
def Captured (scope : List Name) (n : Name) (ns : Option Name) :=
  ns = none ∧ (n ∈ scope ∨ scope.any (fun k => k.utf8ByteSize > 63) = true)

instance (scope n ns) : Decidable (Captured scope n ns) := by unfold Captured; infer_instance

/-- A positive call must convert the unknown string to the mandatory
first parameter. No constraint is deduced from an absent overload. -/
def Needs (visible : Candidates) (ts : Catalog) (s : Snapshot) (ps : ParameterEnv)
    (scope : List Name) : Fragment → Prop
  | .source (.table n a cs ns) => Captured scope n ns ∨ Source (some (.table n a cs ns)) ts
  | .term (.call path (.literal (.text raw) :: args)) =>
    ∀ oid inputs, visible path (args.length + 1) = [(oid,2205 :: inputs)] →
      ∃ nullable, InputValid s ps ⟨.regclass,false⟩ (.literal (.text raw)) nullable
  | other => LocalBinding ts s ps other

inductive Analyzed (visible : Candidates) (ts : Catalog) (s : Snapshot) (ps : ParameterEnv) :
    List Name → Fragment → Prop where
  | intro (binding : Needs visible ts s ps scope root)
      (children : ∀ ns child, Step scope root ns child → Analyzed visible ts s ps ns child) :
      Analyzed visible ts s ps scope root

theorem descend (step : Step scope root ns child) (proof : Analyzed v ts s ps scope root) :
    Analyzed v ts s ps ns child := by
  cases proof with | intro _ children => exact children _ _ step

theorem physical (free : ¬ Captured scope n ns)
    (h : Analyzed v ts s ps scope (.source (.table n a cols ns))) : Binds n ns ts := by
  cases h with
  | intro binding =>
    change Captured scope n ns ∨ Source _ ts at binding
    exact table (binding.resolve_left free)

theorem literalInput (ref : reference raw n ns)
    (ok : ∃ nullable, InputValid s ps ⟨.regclass,false⟩ (.literal (.text raw)) nullable) :
    Named s n ns := by
  have target : resolve s ⟨.named (some "pg_catalog") "regclass",[]⟩ = some ⟨.regclass,false⟩ := rfl
  apply input (ts := []) (ps := ps) ref target
  refine .intro (fun _ => ok) ?_
  intro _ edge
  cases edge
  exact .intro trivial (by intro _ sub; cases sub)

theorem positional (ref : reference raw n ns)
    (unique : visible path (args.length + 1) = [(oid,2205 :: inputs)])
    (h : Analyzed visible ts s ps scope (.term (.call path (.literal (.text raw) :: args)))) :
    Named s n ns := by
  cases h with
  | intro binding => exact literalInput ref (binding oid inputs unique)

theorem explicitCast (ref : reference raw n ns)
    (target : resolve s t = some ⟨.regclass,false⟩)
    (h : Analyzed v ts s ps scope (.term (.cast (.literal (.text raw)) t))) : Named s n ns := by
  cases h with
  | intro binding => exact literalInput ref (binding target)

/-- A data-modifying CTE opens its target as a real relation, even
when the target has the same spelling as the CTE. Permit arbitrary
dependency order and read environments in this necessary condition. -/
def Bodies (cmd : WithStatement) (ts : Catalog) : Prop :=
  ∀ b ∈ cmd.bindings, ∃ p ps env cols uses, WithContract.BodyValid p ts ps env b.body cols uses

private theorem binding (ok : WithContract.Bindings p ts ps recFlag env unavail bs final blocked uses)
    (member : b ∈ bs) : ∃ scope cols params, WithContract.BodyValid p ts ps scope b.body cols params := by
  induction ok with
  | nil => cases member
  | cons _ _ body _ _ ih =>
    cases member with
    | head => exact ⟨_,_,_,body⟩
    | tail _ h => exact ih h

theorem bodies (ok : WithContract.ValidIn p ts ps snap cmd out uses) : Bodies cmd ts := by
  intro b member
  cases ok with
  | statement _ _ _ _ _ _ _ bindings =>
    obtain ⟨env,cols,params,h⟩ := binding bindings member
    exact ⟨_,_,env,cols,params,h⟩

def target : WithBody → Option (Name × Option Name)
  | .insert i => some (i.table,i.schema)
  | .update u => some (u.table,u.schema)
  | .delete d => some (d.table,d.schema)
  | .query _ => none

theorem writes (mem : b ∈ cmd.bindings) (hit : target b.body = some (n,ns))
    (ok : Bodies cmd ts) : Binds n ns ts := by
  obtain ⟨p,ps,env,cols,uses,body⟩ := ok b mem
  generalize b.body = statement at hit body
  cases body with
  | query | projectSet => contradiction
  | insert proof =>
    cases hit
    cases proof with
    | insert _ source => exact table ⟨_,_,_,_,source⟩
  | update proof =>
    cases hit
    cases proof with
    | update source => exact table ⟨_,_,_,_,source⟩
  | delete proof =>
    cases hit
    cases proof with
    | delete source | deletePhysical source => exact table ⟨_,_,_,_,source⟩

end SQLean.SelectContract.ScopedInputs
