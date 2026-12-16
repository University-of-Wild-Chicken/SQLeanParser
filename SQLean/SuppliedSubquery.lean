import SQLean.CallContract.Json
import SQLean.CorrelatedContract.Checker
import SQLean.InitialCatalog.Query
import SQLean.SchemaJson

/-! An inner range alias hides an enclosing row of the same name. A
missing qualified field can denote a function applied to the entire
row. Require a complete registry before ruling out that interpretation. -/
namespace SQLean.SuppliedSubquery
open Advanced SelectContract

def conditions := [
  "The supplied tables include all visible fields. The routineRegistry lists the non-system routines in public.",
  "The stock PostgreSQL 16.15 pg_catalog precedes public. No additional types or conversions provide field-style calls."]

structure Field where
  parent : Option Advanced.From
  outerItems : List Advanced.SelectItem
  child : Option Advanced.From
  preceding : List Advanced.SelectItem
  alias : Name
  field : Name

private def atomic : Advanced.SelectItem → Bool
  | .expression (.column ..) _ | .expression (.literal _) _ => true
  | _ => false

/-- Match the first field of the projection, or the first qualified
field in a simple comparison after the projection. Earlier expressions
must have independent typing proofs. -/
def field? (q : Advanced.Query) : Option Field := do
  let ⟨.select ⟨items,parent,some (.exists child),[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  let ⟨.select ⟨inner,src,cond,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := child | none
  guard ((parent matches some (.table ..)) && (src matches some (.table ..)) &&
    !items.isEmpty && items.all atomic && !inner.isEmpty && inner.all atomic)
  if let .expression (.column (some alias) field none) _ :: _ := inner then
    return ⟨parent,items,src,[],alias,field⟩
  match cond with
  | some (.binary _ (.column (some alias) field none) _) =>
    return ⟨parent,items,src,inner,alias,field⟩
  | some (.binary _ (.literal a) (.column (some alias) field none)) =>
    return ⟨parent,items,src,inner ++ [.expression (.literal a)],alias,field⟩
  | _ => none

def Field.shadowed (f : Field) (outer inner : SelectContract.Scope) : Bool := Id.run do
  let [_] := outer.matchingRelations f.alias | return false
  let [_] := inner.matchingRelations f.alias | return false
  if ["ctid","tableoid","xmin","xmax","cmin","cmax"].contains f.field then return false
  return (outer.columns (some f.alias)).any (·.name == f.field) &&
    !(inner.columns (some f.alias)).any (·.name == f.field)

def Field.absent (f : Field) (schema : String) (t : Catalog) : Bool := Id.run do
  let .ok fields := Lean.Json.parse schema >>= Lean.Json.getObj? | return false
  unless fields.toList.all (fun (k,_) => ["tables","routineRegistry"].contains k) do return false
  let .ok (some reg) := CallContract.decodeRegistry schema | return false
  return reg.wellFormed && reg.concrete && reg.searchPath == ["public"] &&
    reg.definitions.all (fun d => d.schema == some "public") &&
    !CallContract.hasVisibleFunctionName reg [f.field] &&
    !InitialCatalog.routineNames.contains f.field && !InitialCatalog.catalogNames.contains f.field &&
    t.all (fun table => table.schema == some "public" && table.exposeUnqualified && table.name != f.field)

structure Refuted (schema : String) (q : Advanced.Query) : Prop where
  failure : ∃ f t outer inner us vs out prior ws xs, field? q = some f ∧
    Advanced.decodeCatalogJson schema = .ok t ∧ EnvironmentEvidence .basicV37 t [] ∧
    SourceValid .basicV37 t [] [] f.parent outer us ∧
    ItemsValidCore (QueryValid .basicV37 t []) .basicV37 [] [] outer f.outerItems out vs ∧
    SourceValid .basicV37 t [] [] f.child inner ws ∧
    ItemsValidCore (QueryValid .basicV37 t []) .basicV37 [] [] inner f.preceding prior xs ∧
    f.shadowed outer inner = true ∧ f.absent schema t = true

def refute? (schema : String) (q : Advanced.Query) (n : Nat) :
    Option (PLift (Refuted schema q)) := do
  match shape : field? q with
  | none => none
  | some f =>
    let .ok _ := RenderContract.inspectQuery q | none
    match metadata : Advanced.decodeCatalogJson schema with
    | .error _ => none
    | .ok t =>
      let ⟨env⟩ ← (checkEnvironment .basicV37 t []).toOption
      let outer ← (checkSource n .basicV37 t [] [] f.parent).toOption
      let targets ← (checkReturningIn n .basicV37 t [] [] outer.scope f.outerItems).toOption
      let inner ← (checkSource n .basicV37 t [] [] f.child).toOption
      let prior ← (checkReturningIn n .basicV37 t [] [] inner.scope f.preceding).toOption
      if hidden : f.shadowed outer.scope inner.scope then
        if unavailable : f.absent schema t then
          return ⟨⟨f,t,_,_,_,_,_,_,_,_,shape,metadata,env,outer.valid,targets.valid,
            inner.valid,prior.valid,hidden,unavailable⟩⟩
      none

end SQLean.SuppliedSubquery
