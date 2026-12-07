import SQLean.IndexInferenceContract.Spec
import SQLean.WindowContract.Spec

namespace SQLean.ScopedWithContract
open Advanced SelectContract CatalogStatementContract.Rows
abbrev Env := List (Name × List Field)
structure Relation where
  row : RowScope
  physical : Bool
abbrev Namespace := List Relation

def resolve (s : Snapshot) (cat : Catalog) (env : Env) (n : Name) (alias ns : Option Name) : Option Relation := do
  guard (alias.all NominalContract.nameOK)
  if ns.isNone then
    if let some (_,fs) := env.find? (·.1 == n) then
      return ⟨⟨{name := alias.getD n, columns := []},none,fs⟩,false⟩
  let [tab] := cat.filter (·.matchesReference n ns) | none
  return ⟨⟨tab,alias,← tab.columns.mapM (field s tab)⟩,true⟩

def lookup (ns : Namespace) : Advanced.Expr → Option Field
  | .column q n schema => do
    let [f] := ns.filterMap (fun r => r.row.lookup q n schema) | none
    return f
  | _ => none

def scalar (ns : Namespace) : SelectContract.Scope := ns.foldl (fun so r => so ++ r.row.scalar) .empty

def mixed (ns : Namespace) : CatalogStatementContract.Writes.Scope := ⟨scalar ns,fun e => match lookup ns e with | some (.named c) => some c.type | _ => none⟩

def nullable (f : Field) : Field := Id.run do
  if let .ordinary c := f then return .ordinary {c with type := {c.type with nullable := true}}
  if let .named c := f then return .named {c with nullable := true}
  return f

def joined (kind : JoinKind) (l r : Relation) : Namespace :=
  [l, if kind == .left then {r with row := {r.row with fields := r.row.fields.map nullable}} else r]

def exposed (r : Relation) := r.row.alias.getD r.row.table.name

/-- Removing nominal attributes to call the ordinary scalar rules may not
resolve an otherwise ambiguous reference. Each relation has unique labels. -/
def safe (ns : Namespace) : Bool :=
  decide (ns.map exposed).Nodup && ns.all (fun r => decide (r.row.fields.map Field.name).Nodup) &&
  let fs := ns.flatMap (·.row.fields)
  fs.all (fun a => !(a matches .ordinary _) || fs.all (fun b => (b matches .ordinary _) || a.name != b.name))

inductive Predicate (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (state : IndexInferenceContract.State)
    (ns : Namespace) : Option Advanced.Expr → List Parameter → Prop where
  | base (typed : CatalogStatementContract.Writes.JointPredicate p s ps (mixed ns) e uses) : Predicate p s ps state ns e uses
  | function (registered : IndexInferenceContract.booleanFunction state (lookup ns) e = some oid) : Predicate p s ps state ns (some e) []
  | connect (opOK : op = .and ∨ op = .or) (left : Predicate p s ps state ns (some l) u)
      (right : Predicate p s ps state ns (some r) v) : Predicate p s ps state ns (some (.binary op l r)) (u++v)

inductive Source (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (state : IndexInferenceContract.State)
    (env : Env) : From → Namespace → List Parameter → Prop where
  | relation (bound : resolve s cat env n a schema = some r) (coherent : safe [r]) :
      Source p s cat ps state env (.table n a [] schema) [r] []
  | join (kindOK : kind = .inner ∨ kind = .left)
      (left : resolve s cat env n a schema = some l) (right : resolve s cat env m b schema2 = some r)
      (coherent : safe [l,r]) (cond : Predicate p s ps state [l,r] (some onExpr) u) :
      Source p s cat ps state env (.join kind (.table n a [] schema) (.table m b [] schema2) (.on onExpr)) (joined kind l r) u

def enumElse (s : Snapshot) : Advanced.Expr → Option NominalContract.Target
  | .caseExpr none _ (some (.cast (.literal (.text label)) decl)) => do
    let t ← NominalContract.resolve s decl
    guard (!t.array && CatalogStatementContract.Writes.enumTarget t && NominalContract.literalOK s t.base label)
    return t
  | _ => none

inductive Target (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (ns : Namespace) (window : Bool) :
    Advanced.Expr → Field → List Parameter → Prop where
  | column (bound : lookup ns e = some c) : Target p s ps ns window e c []
  | ordinary (typed : ExprValidCore NoSubqueries ps [] (scalar ns) e (some t) uses)
      (collated : ExprCollationValidCore NoSubqueries p ps [] (scalar ns) e (some t) d) :
      Target p s ps ns window e (.ordinary ⟨"",t,projectedCollation e (some t) d⟩) uses
  | comparison (typed : CatalogStatementContract.Writes.enumCompare s ps (mixed ns) op l r = some uses) :
      Target p s ps ns window (.binary op l r) (.ordinary ⟨"",⟨.bool,true⟩,none⟩) uses
  | enumCase (last : enumElse s e = some t) (typed : CatalogStatementContract.Writes.Value p s ps (mixed ns) (.named ⟨"",t,true⟩) e uses) :
      Target p s ps ns window e (.named ⟨"",t,true⟩) uses
  | windowCase (enabled : window) (guardTyped : CatalogStatementContract.Writes.JointPredicate p s ps (mixed ns) (some g) uses)
      (keys : (WindowContract.keys w).all (fun k => WindowContract.keyNameSupported k &&
        (lookup ns (WindowContract.keyExpr k)).any Field.comparable)) :
      Target p s ps ns window (.caseExpr none [(g,.rowNumber w)] (some .null)) (.ordinary ⟨"",⟨.int64,true⟩,none⟩) uses

inductive Items (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (ns : Namespace) (window : Bool) :
    List Advanced.SelectItem → List Field → List Parameter → Prop where
  | nil : Items p s ps ns window [] [] []
  | cons (label : a.all NominalContract.nameOK) (item : Target p s ps ns window e c u)
      (rest : Items p s ps ns window tail out us) :
      Items p s ps ns window (.expression e a :: tail) (Field.rename (outputName e a) c :: out) (u++us)

/-- With an input/output name collision ORDER BY uses the output. This fragment
admits nonempty ordering only for identity projections of bare attributes. -/
def orderOK (ns : Namespace) (items : List Advanced.SelectItem) (out : List Field) (terms : List Advanced.OrderBy) :=
  terms.isEmpty || (items.all (fun i => match i with
    | .expression (.column _ n _) a => a.all (· == n) | _ => false) &&
    terms.all (fun term => match term.expr with
      | .column none n none => match out.filter (·.name == n) with
        | [c] => c.comparable | [] => (lookup ns term.expr).any Field.comparable | _ => false
      | _ => (lookup ns term.expr).any Field.comparable))

inductive Body (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (state : IndexInferenceContract.State)
    (env : Env) : WithBody → List Field → List Parameter → Prop where
  | select (qshape : q = ⟨.select ⟨items,some src,whereExpr,[],none,false,[]⟩,[],false,orders,lim,off,locks,first⟩)
      (source : Source p s cat ps state env src ns su) (present : items ≠ [])
      (projection : Items p s ps ns locks.isEmpty items out iu) (pred : Predicate p s ps state ns whereExpr pu)
      (sorted : orderOK ns items out orders) (lockScope : locks.isEmpty || (ns.length == 1 && ns.all Relation.physical))
      (locking : LockingValid (scalar ns) false locks) (bounds : PaginationBoundsValid p ps q lu ou) :
      Body p s cat ps state env (.query q) out (iu ++ su ++ pu ++ if first then ou ++ lu else lu ++ ou)
  | update (target : resolve s cat [] n a schema = some t) (input : resolve s cat env m b schema2 = some r)
      (coherent : safe [t,r]) (columns : CatalogStatementContract.Writes.targets t.row.fields (assigns.map Advanced.Assignment.column) assigns.length = some written)
      (writes : CatalogStatementContract.Writes.Values p s ps (mixed [t,r]) written (assigns.map Advanced.Assignment.value) au)
      (pred : Predicate p s ps state [t,r] whereExpr pu) (returning : results ≠ [])
      (projection : Items p s ps [t,r] false results out iu) :
      Body p s cat ps state env (.update ⟨n,a,assigns,whereExpr,results,schema,some (.table m b [] schema2)⟩) out (au ++ pu ++ iu)

inductive Bindings (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (state : IndexInferenceContract.State) :
    Env → List WithBinding → Env → List Parameter → Prop where
  | nil : Bindings p s cat ps state env [] env []
  | cons (head : Body p s cat ps state env b out u) (tail : Bindings p s cat ps state ((name,out)::env) rest after us) :
      Bindings p s cat ps state env (⟨name,[],hint,b⟩::rest) after (u++us)
structure Certificate (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv)
    (state : IndexInferenceContract.State) (cmd : WithStatement) where
  output : List Field
  uses : List Parameter
  environment : WellFormedEnvironment cat ps ∧ CatalogStatementContract.Declared s cat ps ∧ CollationEnvironment p cat
  shape : state.builtinNamespace ∧ cmd.recursive = false ∧ cmd.bindings ≠ [] ∧ (cmd.bindings.map (·.name)).Nodup ∧ cmd.bindings.all (fun b => NominalContract.nameOK b.name)
  analysis : ∃ ns pre post, Bindings p s cat ps state [] cmd.bindings ns pre ∧ Body p s cat ps state ns cmd.body output post ∧ uses = pre ++ post
  ordered : ParameterOrder uses
end SQLean.ScopedWithContract
