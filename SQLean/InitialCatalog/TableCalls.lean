import SQLean.InitialCatalog.Functions
import SQLean.SetReturningContract.Checker
import SQLean.ExplainContract.Spec

/-! Table functions whose input descriptors require one additional analysis
step. The stock function inventory and negative name facts apply only to the
fresh PostgreSQL 16.15 database with its default search path. -/
namespace SQLean.InitialCatalog.TableCalls
open Advanced SelectContract

def profileName := "sqlean-pg16-table-call-projection-v0.1"

private def idOK := TableNamespace.idOK

private def projection (items : List Advanced.SelectItem) (src : Option Advanced.From := none) :
    Advanced.Query := {body := .select {items,source := src}}

private def absent (path : List Name) (args : List Advanced.Expr) : Bool :=
  QueryLookup.callFailure path args false matches some (.noRoutine _)

private def directSeries : Advanced.Expr → Bool
  | .call path _ => builtinName path == some "generate_series"
  | _ => false

/-- ProjectSet output columns may appear in ORDER BY by their unique alias.
The nested JSON case checks the actual inner row descriptor, before applying
array_agg(text), json_object(text[]), json_object_keys(json) and count(*). -/
inductive SetUse where
  | sort (alias : Name)
  | jsonCount (attr : Name) (label : Option Name)

def setPlan? (q : Advanced.Query) : Option (SetUse × Advanced.Query) := do
  match q with
  | ⟨.select s,[],false,[⟨.column none n none,direction,_⟩],none,none,[],false⟩ =>
    guard (direction.stock && idOK n && s.source.isNone && s.items.all fun
      | .expression e (some a) => idOK a && directSeries e
      | _ => false)
    return (.sort n,{q with orderBy := []})
  | ⟨.select ⟨[.expression .countAll label],some (.derived sub alias [] false),none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ =>
    let ⟨.select ⟨[.expression (.call keys [.call object [.call agg [.column none n none]]]) _],
      some (.derived child name [] false),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := sub | none
    guard (builtinName keys == some "json_object_keys" && builtinName object == some "json_object" &&
      builtinName agg == some "array_agg" && [alias,name,n].all idOK && label.all idOK)
    return (.jsonCount n label,child)
  | _ => none

def SetUse.resolve (use : SetUse) (cols : List OutputColumn) : Option (List OutputColumn) := do
  match use with
  | .sort n =>
    let [col] := cols.filter (·.name == n) | none
    guard col.type.base.orderable
    return cols
  | .jsonCount n label =>
    let [col] := cols | none
    guard (col.name == n && col.type.base == .text && col.collation.isSome)
    return [⟨label.getD "count",⟨.int64,false⟩,none⟩]

inductive Use where
  | wholeRow (label : Option Name)
  | expandArray (first second : Name)
  | scalarDescriptor | missingType | missingSeriesMember | missingRangeCall | missingLateralCall

/-- Preceding OUT descriptors must already be resolvable before attributing
a type lookup failure to a subsequent field. -/
private def simpleColumn (col : FunctionResultColumn) : Bool :=
  col.modifierCount == 0 && col.collation.isNone && idOK col.name && !col.type.setOf &&
    !col.type.arrayKeyword && col.type.bounds.length ≤ 6 && col.type.bounds.all Option.isNone &&
    match col.type.base with
    | ⟨.int,[]⟩ | ⟨.text,[]⟩ | ⟨.json,[]⟩ | ⟨.bigInt,[]⟩ | ⟨.named none "int8",[]⟩ => true
    | ⟨.char,[n]⟩ => n > 0 && n ≤ 10485760
    | _ => false

private def descriptor? (spec : FunctionTable) (path : List Name) (arg : Advanced.Expr) :
    Option (Use × Advanced.Query) := do
  let fn ← builtinName path
  guard (!spec.rowsFrom && !spec.ordinality && spec.descriptors == [[]] &&
    spec.alias.all idOK && spec.aliases.isEmpty && !spec.outerDescriptor.isEmpty)
  if fn == "sin" then
    guard (spec.outerDescriptor.all simpleColumn)
    return (.scalarDescriptor,projection [.expression (.call path [arg])])
  guard (fn == "json_to_record" && spec.outerDescriptor.dropLast.all simpleColumn &&
    decide (spec.outerDescriptor.map (·.name)).Nodup)
  let col ← spec.outerDescriptor.getLast?
  let ⟨.named none n,[]⟩ := col.type.base | none
  guard (idOK n && idOK col.name && !catalogNames.contains n && col.modifierCount == 0 &&
    col.collation.isNone && !col.type.setOf && !col.type.arrayKeyword && col.type.bounds.isEmpty)
  return (.missingType,projection [.expression arg])

private def sourcePlan? (src : Advanced.From) : Option (Use × Advanced.Query) := do
  match src with
  | .functionTable spec [.call path [arg]] => descriptor? spec path arg
  | .functionTable spec [first,.call path []] =>
    guard (spec.rowsFrom && spec.descriptors == [[],[]] && spec.outerDescriptor.isEmpty &&
      directSeries first && absent path [])
    return (.missingSeriesMember,projection [.all] (some (.rangeFunction first none [] false false)))
  | .rangeFunction (.call path [.call wrap [.call base [lo,hi]]]) _ _ _ _ =>
    guard (builtinName wrap == some "int4range" && builtinName base == some "int4range" &&
      absent path [.call wrap [.call base [lo,hi]]])
    return (.missingRangeCall,projection [.expression lo,.expression hi])
  | .join .cross (.join .cross (.join .cross left (.rangeFunction (.call path [arg]) _ _ true _) a)
      _ b) _ c =>
    guard ([a,b,c].all (· matches .none | .comma))
    guard (absent path [arg] && (arg matches .concat (.literal (.text _)) (.column ..)))
    return (.missingLateralCall,projection [.expression arg] (some left))
  | _ => none

def inputPlan? (q : Advanced.Query) : Option (Use × Advanced.Query) := do
  let ⟨.select ⟨items,some src,filter,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  match items,src with
  | [.expression (.call path [.pgScalar (.recordStar [n]) []]) label],
      .rangeFunction call (some relation) _ _ true =>
    guard (filter.isNone && idOK relation && n == relation && directSeries call &&
      builtinName path == some "row_to_json" && label.all idOK)
    return (.wholeRow label,projection [.all] (some src))
  | [.expression (.fieldSelect (.column (some x) a none) "x") first,
     .expression (.fieldSelect (.column (some y) b none) "n") second],
     .derived child alias [] false =>
    let ⟨.select ⟨[.expression (.call ["information_schema","_pg_expandarray"] [arg]) (some field)],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := child | none
    guard (x == alias && y == alias && a == field && b == field && [alias,field].all idOK &&
      first.all idOK && second.all idOK && (filter matches none | some (.literal (.bool _))))
    return (.expandArray (first.getD "x") (second.getD "n"),projection [.expression arg])
  | _,_ => sourcePlan? src

abbrev Decision := Except String (List OutputColumn)

/-- The stock _pg_expandarray(anyarray) result is SETOF record, with OUT
fields x anyelement and n integer. A nested unary int4range(int4range)
is a type-name coercion of an already constructed range. -/
def Use.resolve (use : Use) (cols : List OutputColumn) : Option Decision := do
  let types : List ScalarType := cols.map (fun c => c.type.base)
  match use,types with
  | .wholeRow label,[_,.int64] => return .ok [⟨label.getD "row_to_json",⟨.json,true⟩,none⟩]
  | .expandArray x n,[.array .int32] =>
    return .ok [⟨x,⟨.int32,true⟩,none⟩,⟨n,⟨.int32,true⟩,none⟩]
  | .missingType,[.json] => return .error "42704"
  | .missingSeriesMember,[_] | .missingRangeCall,[.int32,.int32] | .missingLateralCall,[.text] =>
    return .error "42883"
  | _,_ => none

private def malformed (args : List Advanced.CallArgument) : Bool := Id.run do
  let mut names := []
  for arg in args do
    match arg with
    | .named name _ _ =>
      if names.contains name then return true
      names := name :: names
    | .positional _ => if !names.isEmpty then return true
  return false

/-- Argument arrangement is checked before overload selection. In contrast,
array_in resolves successfully but its anyarray result cannot serve as a
relation descriptor in FROM. A scalar call does not have this restriction. -/
def early? (q : Advanced.Query) : Option String := do
  let ⟨.select ⟨_,some (.rangeFunction call _ _ _ _),_,_,_,_,_⟩,[],false,_,_,_,_,_⟩ := q | none
  match call with
  | .namedCall path args =>
    guard (path.length == 1 && path.all idOK && args.length ≤ 100 &&
      args.all (fun arg => arg.name?.all idOK &&
        match arg.expression with | .literal (.int i) => i ≤ 2147483647 | _ => false) &&
      malformed args)
    return "42601"
  | .call path [.literal (.text _),.cast (.literal (.text "int4")) ty,.unary .neg (.literal (.int 1))] =>
    guard (builtinName path == some "array_in" && concreteType ty == some (.catalogAtom .regtype))
    return "42804"
  | _ => none

/-- Function notation on an anonymous row can project one field. ROW
does not promote its unknown literals to text. Such a field cannot be a
standalone function table even though its name resolves successfully. -/
private def rowPlan? (q : Advanced.Query) : Option (Name × List Advanced.Expr) := do
  let ⟨.select ⟨[.all none none],some (.rangeFunction (.call [n] [.row xs]) none [] false false),
    none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (QueryLookup.bound (.row xs) && !routineNames.contains n && !catalogNames.contains n)
  return (n,xs)

private def fieldResult? (n : Name) : Advanced.Expr → Option Decision
  | .literal (.int i) => do
    guard (i ≤ 9223372036854775807)
    let t := if i ≤ 2147483647 then ScalarType.int32 else ScalarType.int64
    return .ok [⟨n,⟨t,true⟩,none⟩]
  | .literal (.bool _) => some (.ok [⟨n,⟨.bool,true⟩,none⟩])
  | .null | .literal (.text _) => some (.error "42804")
  | _ => none

inductive Judged (q : Advanced.Query) : Decision → Prop where
  | field (shape : rowPlan? q = some (n,xs)) (index : QueryLookup.rowField? n xs = some i)
      (argument : xs[i]? = some value) (selected : fieldResult? n value = some result) : Judged q result
  | set (shape : setPlan? q = some (use,child))
      (input : SetReturningContract.Valid .basicV37 [] [] [] child cols uses)
      (order : ParameterOrder uses) (selected : SetUse.resolve use cols = some out) : Judged q (.ok out)
  | input (shape : inputPlan? q = some (use,child))
      (checked : SelectValid .basicV37 [] [] child cols)
      (selected : Use.resolve use cols = some result) : Judged q result
  | scalar (shape : inputPlan? q = some (.scalarDescriptor,child))
      (signature : Functions.Certificate child) (ordinary : signature.result.returnsSet = false)
      (oid : signature.result.oid = 1604) : Judged q (.error "42601")
  | arrangement (failure : early? q = some state) : Judged q (.error state)

def decide? (q : Advanced.Query) : Option {result // Judged q result} := do
  match shape : rowPlan? q with
  | some (n,xs) =>
    match index : QueryLookup.rowField? n xs with
    | some i =>
      match arg : xs[i]? with
      | some value =>
        match selected : fieldResult? n value with
        | some result => return ⟨result,.field shape index arg selected⟩
        | none => none
      | none => none
    | none => none
  | none => pure ()
  match h : setPlan? q with
  | some (use,child) =>
    let c ← (SetReturningContract.check 1024 .basicV37 [] [] child).toOption
    match chosen : use.resolve c.output with
    | some out => return ⟨.ok out,.set h c.analysis c.ordered chosen⟩
    | none => none
  | none => pure ()
  match h : inputPlan? q with
  | some (.scalarDescriptor,child) =>
    let c ← Functions.check? child
    if scalar : c.result.returnsSet = false then
      if oid : c.result.oid = 1604 then return ⟨_,.scalar h c scalar oid⟩
    none
  | some (use,child) =>
    let c ← (checkQuery .basicV37 [] [] child).toOption
    match chosen : use.resolve c.output with
    | some result => return ⟨result,.input h c.valid chosen⟩
    | none => none
  | none => pure ()
  match h : early? q with
  | some state => return ⟨.error state,.arrangement h⟩
  | none => none

def explain? (opts : List ExplainOption) (q : Advanced.Query) :
    Option {out // ExplainContract.OptionsValid opts ∧ Judged q (.ok out)} := do
  guard (explainOptionError opts).isNone
  if valid : ExplainContract.OptionsValid opts then
    let c ← decide? q
    match result : c.val with
    | .ok out => return ⟨out,valid,result ▸ c.property⟩
    | _ => none
  none

end SQLean.InitialCatalog.TableCalls
