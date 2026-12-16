import SQLean.InitialCatalog.Query
import SQLean.WindowContract.Checker

/-! Negative lookup in a window target after resolving a two-stage WITH
query. The first CTE is an ordinary SELECT. The second reads it through a
window projection. The join and the operands preceding the failing lookup
must all bind to the certified descriptors. This rule only applies in the
fresh initial catalog, before any user-defined aggregate is installed. -/
namespace SQLean.InitialCatalog.WindowCall
open Advanced SelectContract

structure Inputs where
  first : Advanced.CTE
  second : Advanced.CTE
  source : Advanced.From
  left : Advanced.Expr
  path : List Name
  argument : Advanced.Expr

def Inputs.windowQuery (i : Inputs) : Advanced.Query := {i.second.query with ctes := [i.first]}

def Inputs.environment (i : Inputs) (a b : List OutputColumn) : CTEEnv :=
  [{name := i.first.name, output := a}, {name := i.second.name, output := b}]

def Inputs.operands (i : Inputs) : List Advanced.SelectItem := [.expression i.left,.expression i.argument]

def inputs? (s : Advanced.Statement) : Option Inputs := do
  let .query ⟨.namedWindows sel [w] _,[a,b],false,[],none,none,[],false⟩ := s | none
  guard (a.options == {} && b.options == {} && a.columns.isEmpty && b.columns.isEmpty &&
    b.query.ctes.isEmpty && !b.query.recursive && a.name != b.name &&
    [a.name,b.name,w.name].all TableNamespace.idOK)
  let some src := sel.source | none
  let .join _ (.table x _ [] none) (.table y _ [] none) _ := src | none
  guard (x == a.name && y == b.name && sel.distinctOn.isEmpty)
  let .expression (.binary .eq left (.pgScalar (.appliedWindow (.reference n)) [.call path [arg]])) _ :: _ :=
    sel.items | none
  guard (n == w.name && (left matches .column ..) && (arg matches .column ..))
  return ⟨a,b,src,left,path,arg⟩

structure Refuted (s : Advanced.Statement) (name : Name) : Prop where
  failure : ∃ i a b scope cols, inputs? s = some i ∧
    SelectValid .basicV37 [] [] i.first.query a ∧
    WindowContract.Valid .basicV37 [] [] i.windowQuery b ∧
    SourceValid .basicV37 [] [] (i.environment a b) (some i.source) scope [] ∧
    ItemsValidCore (QueryValid .basicV37 [] []) .basicV37 [] (i.environment a b) scope i.operands cols [] ∧
    cols.length = 2 ∧ cols.all (fun c => c.type.base == .int32 || c.type.base == .int64) = true ∧
    QueryLookup.callFailure i.path [i.argument] false = some (.noRoutine name)

def refute? (s : Advanced.Statement) : Option {name // Refuted s name} := do
  match h : inputs? s with
  | none => none
  | some i =>
    let a ← (checkQuery .basicV37 [] [] i.first.query).toOption
    let b ← (WindowContract.check .basicV37 [] [] i.windowQuery).toOption
    let env := i.environment a.output b.output
    let src ← (checkSource 1024 .basicV37 [] [] env (some i.source)).toOption
    let args ← (checkReturningIn 1024 .basicV37 [] [] env src.scope i.operands).toOption
    if clean : src.uses = [] then
      if bound : args.uses = [] then
        if width : args.output.length = 2 then
          if scalar : args.output.all (fun c => c.type.base == .int32 || c.type.base == .int64) then
            match missing : QueryLookup.callFailure i.path [i.argument] false with
            | some (.noRoutine name) =>
              return ⟨name,⟨i,a.output,b.output,src.scope,args.output,h,a.valid,b.valid,
                clean ▸ src.valid,bound ▸ args.valid,width,scalar,missing⟩⟩
            | _ => none
    none

/-- transformColumnRef can reinterpret a bare relation name as a whole
row, or a qualified field access as a function on that row. A failed
column match alone cannot refute either interpretation. -/
def columnIssue (scope : Scope) (expr : Advanced.Expr) : Option String := do
  let .column qualifier name none := expr | none
  guard (TableNamespace.idOK name && qualifier.all TableNamespace.idOK)
  if let some alias := qualifier then
    match scope.matchingRelations alias with
    | [] => return "42P01"
    | [_] => pure ()
    | _ => return "42P09"
  match (scope.columns qualifier).filter (fun c => c.name == name) with
  | [] =>
    if qualifier.isNone then
      guard (scope.matchingRelations name).isEmpty
    else
      guard (!routineNames.contains name && !catalogNames.contains name)
    return "42703"
  | [_] => none
  | _ => return "42702"

/-- The left expression of the comparison precedes all function arguments.
Checking it first prevents a missing argument from masking its diagnostic. -/
inductive ColumnAt (i : Inputs) (env : CTEEnv) (scope : Scope) (code : String) : Prop where
  | left (bad : columnIssue scope i.left = some code)
  | argument (prior : ItemsValidCore (QueryValid .basicV37 [] []) .basicV37 [] env scope
      [.expression i.left] [col] [])
      (bad : columnIssue scope i.argument = some code)

structure ColumnRefuted (stmt : Advanced.Statement) (code : String) : Prop where
  failure : ∃ i a b scope, inputs? stmt = some i ∧
    SelectValid .basicV37 [] [] i.first.query a ∧
    WindowContract.Valid .basicV37 [] [] i.windowQuery b ∧
    SourceValid .basicV37 [] [] (i.environment a b) (some i.source) scope [] ∧
    ColumnAt i (i.environment a b) scope code

def refuteColumn? (stmt : Advanced.Statement) : Option {code // ColumnRefuted stmt code} := do
  match shape : inputs? stmt with
  | none => none
  | some i =>
    let a ← (checkQuery .basicV37 [] [] i.first.query).toOption
    let b ← (WindowContract.check .basicV37 [] [] i.windowQuery).toOption
    let env := i.environment a.output b.output
    let src ← (checkSource 1024 .basicV37 [] [] env (some i.source)).toOption
    if clean : src.uses = [] then
      match bad : columnIssue src.scope i.left with
      | some code =>
        return ⟨code,⟨i,_,_,_,shape,a.valid,b.valid,clean ▸ src.valid,.left bad⟩⟩
      | none =>
        let prior ← (checkReturningIn 1024 .basicV37 [] [] env src.scope [.expression i.left]).toOption
        if quiet : prior.uses = [] then
          match width : prior.output, bad : columnIssue src.scope i.argument with
          | [_], some code =>
            return ⟨code,⟨i,_,_,_,shape,a.valid,b.valid,clean ▸ src.valid,
              .argument (width ▸ quiet ▸ prior.valid) bad⟩⟩
          | _,_ => none
        else none
    else none

end SQLean.InitialCatalog.WindowCall
