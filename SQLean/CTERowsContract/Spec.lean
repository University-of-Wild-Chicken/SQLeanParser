import SQLean.CatalogStatementContract.RowSpec
import SQLean.SetReturningContract.Spec
import SQLean.CorrelatedContract.Spec
import SQLean.AggregateContract.Spec

namespace SQLean.CTERowsContract
open Advanced SelectContract
open CatalogStatementContract

def profileName := "sqlean-pg16-cte-rows-v0.1"

def ordinary : Rows.Field → Option OutputColumn
  | .ordinary c => some c | _ => none

def allowed (s : Option NominalContract.Snapshot) (t : Catalog) (ps : SelectContract.ParameterEnv) : Prop :=
  match s with | none => SupportedEnvironment t ps | some types => CatalogStatementContract.Declared types t ps

instance (s : Option NominalContract.Snapshot) (t : Catalog) (ps : SelectContract.ParameterEnv) :
    Decidable (allowed s t ps) := by cases s <;> unfold allowed <;> infer_instance

/-- A previously bound CTE shadows an unqualified table of the same name. -/
def unshadowed (env : CTEEnv) (f : Rows.Form) := f.schema.isSome || !env.any (·.name == f.name)

inductive Body (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : Option NominalContract.Snapshot)
    (env : CTEEnv) : Advanced.Query → List OutputColumn → List Parameter → Prop where
  | grouped (initial : env = []) (typed : AggregateContract.Derivation p t ps q out uses) : Body p t ps s env q out uses
  | basic (typed : QueryValid p t ps env q out uses) : Body p t ps s env q out uses
  | setRows (typed : SetReturningContract.Valid p t ps env q out uses) : Body p t ps s env q out uses
  | castSet (label : NominalContract.nameOK n) (builtin : SetReturningContract.builtin ids)
      (typed : ExprValidCore NoSubqueries ps [] .empty arg (some ⟨.array elem,nullable⟩) uses)
      (collated : ExprCollationValidCore NoSubqueries p ps [] .empty arg (some ⟨.array elem,nullable⟩) c)
      (identity : concreteType target = some elem.unmodified ∧ elem = elem.unmodified)
      (comparable : !distinct || (elem.orderable && (!elem.collatable || (c.determinate && c.identity.isSome)))) :
      Body p t ps s env ⟨.select ⟨[.expression (.cast (.call ids [arg]) target) (some n)],none,none,[],none,distinct,[]⟩,
        [],false,[],none,none,[],first⟩ [SetReturningContract.unnestColumn (some n) elem c] uses
  | nominal (registered : s = some types) (form : Rows.form? q = some f) (visible : unshadowed env f)
      (bound : t.filter (fun tab => tab.matchesReference f.name f.schema) = [tab])
      (fields : tab.columns.mapM (Rows.field types tab) = some cs)
      (projection : f.items.mapM (Rows.project ⟨tab,f.alias,cs⟩) = some parts)
      (output : parts.flatten.mapM ordinary = some cols)
      (clauses : Rows.clausesOK ⟨tab,f.alias,cs⟩ f parts.flatten [] = true)
      (simple : q.orderBy = [] ∧ q.limit = none ∧ q.offset = none)
      (predicate : Rows.Predicate p types ps ⟨tab,f.alias,cs⟩ f.predicate uses) : Body p t ps s env q cols uses
  | correlated (clear : env.all (fun binding => !t.any (fun tab => tab.matchesReference binding.name none)))
      (src : SourceValid p t ps env source scope us)
      (present : items ≠ []) (columns : CorrelatedContract.Targets p t ps scope items out vs) :
      Body p t ps s env ⟨.select ⟨items,source,none,[],none,false,[]⟩,[],false,[],none,none,[],first⟩ out (vs ++ us)

inductive Bindings (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : Option NominalContract.Snapshot) :
    CTEEnv → List Advanced.CTE → CTEEnv → List Parameter → Prop where
  | nil : Bindings p t ps s env [] env []
  | cons {opts : CTEOptions} (ordinary : opts.traversal = false) (name : NominalContract.nameOK n && !env.any (·.name == n))
      (checked : Body p t ps s env q cols uses) (labels : ColumnAliasesValid aliases cols)
      (rest : Bindings p t ps s (⟨n,renameOutput aliases cols,.ordinary⟩ :: env) tail out more) :
      Bindings p t ps s env (⟨n,q,aliases,opts⟩ :: tail) out (uses ++ more)

structure Certificate (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : Option NominalContract.Snapshot)
    (q : Advanced.Query) where
  output : List OutputColumn
  env : CTEEnv
  cteUses : List Parameter
  bodyUses : List Parameter
  wf : WellFormedEnvironment t ps
  declarations : allowed s t ps
  collations : CollationEnvironment p t
  nonrecursive : q.recursive = false
  present : q.ctes ≠ []
  definitions : Bindings p t ps s [] q.ctes env cteUses
  body : Body p t ps s env (withoutWith q) output bodyUses
  ordered : ParameterOrder (cteUses ++ bodyUses)
end SQLean.CTERowsContract
