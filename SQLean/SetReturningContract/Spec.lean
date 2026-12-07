import SQLean.SelectContract.Spec

/-! Top-level UNNEST and generate_series target expressions in a SELECT. PostgreSQL expands the
arrays for each input row and pads shorter set results with NULL. Scalar
contexts and DML RETURNING use different placement rules. -/
namespace SQLean.SetReturningContract
open Advanced SelectContract

def profileName := "sqlean-pg16-set-returning-select-v0.1"

def builtin (name : List Name) : Bool :=
  name == ["unnest"] || name == ["pg_catalog", "unnest"]

def series (name : List Name) : Bool :=
  name == ["generate_series"] || name == ["pg_catalog","generate_series"]

def direct : Advanced.SelectItem → Bool
  | .expression (.call name _) _ => builtin name || series name
  | _ => false

def handles (q : Advanced.Query) : Bool :=
  match q.body with | .select s => s.items.any direct | _ => false

def unnestColumn (alias : Option Name) (element : ScalarType) (c : CollationDerivation) : OutputColumn :=
  ⟨alias.getD "unnest", ⟨element.unmodified, true⟩, if element.collatable then c.identity else none⟩

inductive Items (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (scope : SelectContract.Scope) : List Advanced.SelectItem → List OutputColumn → List Parameter → Prop where
  | nil : Items p cat params env scope [] [] []
  | scalar (ordinary : direct item = false)
      (value : ItemsValidCore (QueryValid p cat params) p params env scope [item] cols uses)
      (tail : Items p cat params env scope rest out remaining) :
      Items p cat params env scope (item :: rest) (cols ++ out) (uses ++ remaining)
  | generateSeries (function : series name = true)
      (arguments : ExprListValidCore (QueryValid p cat params) params env scope es types uses)
      (collations : ExprCollationListValidCore (QueryValid p cat params) p params env scope es types ds)
      (signature : seriesElement? types = some base)
      (label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64)
      (tail : Items p cat params env scope rest out remaining) :
      Items p cat params env scope (.expression (.call name es) alias :: rest)
        (⟨alias.getD "generate_series",⟨base,true⟩,none⟩ :: out) (uses ++ remaining)
  | unnest (function : builtin name = true)
      (typed : ExprValidCore (QueryValid p cat params) params env scope arg (some ⟨.array elem, nullable⟩) uses)
      (coll : ExprCollationValidCore (QueryValid p cat params) p params env scope arg (some ⟨.array elem, nullable⟩) c)
      (label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64)
      (tail : Items p cat params env scope rest out remaining) :
      Items p cat params env scope (.expression (.call name [arg]) alias :: rest)
        (unnestColumn alias elem c :: out) (uses ++ remaining)

inductive Valid (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv) :
    Advanced.Query → List OutputColumn → List Parameter → Prop where
  | select (present : items.any direct = true)
      (source : SourceValid p cat params env src scope sourceUses)
      (projection : Items p cat params env scope items output projectionUses)
      (predicate : PredicateValidCore (QueryValid p cat params) p params env scope filterExpr predicateUses) :
      Valid p cat params env ⟨.select ⟨items,src,filterExpr,[],none,false,[]⟩,[],false,[],none,none,[],false⟩
        output (projectionUses ++ sourceUses ++ predicateUses)

structure Certificate (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  output : List OutputColumn
  uses : List Parameter
  environment : WellFormedEnvironment cat params
  supported : SupportedEnvironment cat params
  collations : CollationEnvironment p cat
  analysis : Valid p cat params [] q output uses
  ordered : ParameterOrder uses

end SQLean.SetReturningContract
