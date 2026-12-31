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

def pathTarget : Advanced.SelectItem →
    Option (List Name × List (Option Name) × List Advanced.Expr × Option Name)
  | .expression (.call name es) label => some (name,es.map fun _ => none,es,label)
  | .expression (.namedCall name args) label =>
    some (name,args.map CallArgument.name?,args.map CallArgument.expression,label)
  | _ => none

def isPathQuery (name : List Name) : Bool :=
  jsonSetTarget name

def unnestWrapper (path : List Name) : Bool :=
  (builtinName path).any (fun n => n == "pg_typeof" || n == "abs")

/-- UNNEST emits scalar elements at the top projection level. The ordinary
function signature then applies to each element, including a padded NULL. -/
def wrappedColumn? (path : List Name) (alias : Option Name) (element : ScalarType) :
    Option OutputColumn := do
  let label ← builtinName path
  let result ← callSignature path [.known ⟨element.unmodified,true⟩]
  guard (!result.base.collatable)
  return ⟨alias.getD label,result,none⟩

/-- PostgreSQL vectors expose their own element OID to UNNEST. An array
*of* vectors is one level higher and returns a vector. -/
def unnestType : ExprType → Option ScalarType
  | some ⟨.array element,_⟩ => some element
  | some ⟨.catalogAtom .int2vector,_⟩ => some .smallInt
  | some ⟨.catalogAtom .oidvector,_⟩ => some (.catalogAtom .oid)
  | some ⟨.catalogAtom atom,_⟩ => do
    let t := ScalarType.catalogAtom atom
    let range ← t.singleRange?
    guard (range != t)
    return range
  | _ => none

def direct : Advanced.SelectItem → Bool
  | .expression (.call wrapper [.call name [_]]) _ =>
    (unnestWrapper wrapper && builtin name) || builtin wrapper || series wrapper || isPathQuery wrapper
  | .expression (.call name _) _ => builtin name || series name || isPathQuery name
  | .expression (.namedCall name _) _ => isPathQuery name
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
  | pathQuery (syntaxShape : pathTarget item = some (name,keys,es,alias))
      (function : pathSetName? p name = some fn)
      (arguments : ExprListValidCore (QueryValid p cat params) params env scope es types uses)
      (collations : ExprCollationListValidCore (QueryValid p cat params) p params env scope es types ds)
      (signature : pathSetColumn? fn keys (scalarInputs es types) (es.map pgStringLiteral) = some column)
      (label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64)
      (tail : Items p cat params env scope rest out remaining) :
      Items p cat params env scope (item :: rest)
        ({column with name := alias.getD column.name} :: out) (uses ++ remaining)
  | generateSeries (function : series name = true)
      (arguments : ExprListValidCore (QueryValid p cat params) params env scope es types uses)
      (collations : ExprCollationListValidCore (QueryValid p cat params) p params env scope es types ds)
      (signature : seriesElement? types = some base)
      (label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64)
      (tail : Items p cat params env scope rest out remaining) :
      Items p cat params env scope (.expression (.call name es) alias :: rest)
        (⟨alias.getD "generate_series",⟨base,true⟩,none⟩ :: out) (uses ++ remaining)
  | unnest (function : builtin name = true)
      (typed : ExprValidCore (QueryValid p cat params) params env scope arg input uses)
      (coll : ExprCollationValidCore (QueryValid p cat params) p params env scope arg input c)
      (element : unnestType input = some elem)
      (label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64)
      (tail : Items p cat params env scope rest out remaining) :
      Items p cat params env scope (.expression (.call name [arg]) alias :: rest)
        (unnestColumn alias elem c :: out) (uses ++ remaining)
  | wrappedUnnest (wrapper : unnestWrapper path = true) (function : builtin name = true)
      (typed : ExprValidCore (QueryValid p cat params) params env scope arg input uses)
      (coll : ExprCollationValidCore (QueryValid p cat params) p params env scope arg input c)
      (element : unnestType input = some elem)
      (result : wrappedColumn? path alias elem = some col)
      (label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64)
      (tail : Items p cat params env scope rest out remaining) :
      Items p cat params env scope (.expression (.call path [.call name [arg]]) alias :: rest)
        (col :: out) (uses ++ remaining)

inductive Valid (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv) :
    Advanced.Query → List OutputColumn → List Parameter → Prop where
  | select (present : items.any direct = true)
      (source : SourceValid p cat params env src scope sourceUses)
      (projection : Items p cat params env scope items output projectionUses)
      (predicate : PredicateValidCore (QueryValid p cat params) p params env scope filterExpr predicateUses)
      (sort : OrdersValidCore (QueryValid p cat params) p params env scope items output false orders sortUses)
      (limitOk : PaginationValidCore (QueryValid p cat params) p params env limit limitUses)
      (offsetOk : PaginationValidCore (QueryValid p cat params) p params env offset offsetUses) :
      Valid p cat params env ⟨.select ⟨items,src,filterExpr,[],none,false,[]⟩,[],false,orders,limit,offset,[],offsetFirst⟩
        output (projectionUses ++ sourceUses ++ predicateUses ++ sortUses ++
          (if offsetFirst then offsetUses ++ limitUses else limitUses ++ offsetUses))

structure Certificate (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  output : List OutputColumn
  uses : List Parameter
  environment : WellFormedEnvironment cat params
  supported : SupportedEnvironment cat params
  collations : CollationEnvironment p cat
  analysis : Valid p cat params [] q output uses
  ordered : ParameterOrder uses

end SQLean.SetReturningContract
