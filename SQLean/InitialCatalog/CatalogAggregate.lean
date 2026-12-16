import SQLean.InitialCatalog.SystemRelations

/-! Read-only catalog aggregates. A subquery can see qualified columns of
the enclosing row in its predicate. Its aggregate needs a local column.
This excludes accidental binding to another aggregate level. The procedure
caller may additionally reserve names for variables in PL/pgSQL. -/
namespace SQLean.InitialCatalog.CatalogAggregate
open Advanced SelectContract

abbrev Sources := List (Name × List PgCatalogContract.Field)
private def oid := ScalarType.catalogAtom .oid
private def stock : List SystemRelations.Descriptor :=
  (PgCatalogContract.relations.map fun r => ⟨r.name,r.kind,r.fields⟩) ++ SystemRelations.descriptors

private def unique (rs : Sources) : Bool :=
  (rs.map Prod.fst).eraseDups.length == rs.length

private def field (rs : Sources) (a : Option Name) (n : Name) : Option ScalarType := do
  let [col] := rs.flatMap fun (k,cs) =>
    if a.all (· == k) then cs.filter (·.name == n) else [] | none
  return col.base

private def comparable (t : ScalarType) : Bool :=
  [.name,.text,.smallInt,.int32,.int64,.bool,oid].contains t

/-- Resolve row-local variables only. An outer reference in an ON or WHERE
condition is allowed only by an explicit qualifier. -/
private def operand (reserved : List Name) (inner outer : Sources) :
    Advanced.Expr → Option ScalarType
  | .column a n none => do
    guard (!reserved.contains n && !a.any reserved.contains)
    field (if a.isSome then inner ++ outer else inner) a n
  | .literal (.int n) => do guard (n ≤ 2147483647); return .int32
  | .literal (.bool _) => some .bool
  | _ => none

private def predicate (reserved : List Name) (inner outer : Sources) :
    Nat → Advanced.Expr → Bool
  | 0,_ => false
  | fuel+1, e => Id.run do
    let visit := predicate reserved inner outer fuel
    let arg := operand reserved inner outer
    match e with
    | .binary .and a b | .binary .or a b => return visit a && visit b
    | .unary .not a => return visit a
    | .isNull a _ => return (arg a).isSome
    | .binary op a b =>
      unless [.eq,.ne,.lt,.le,.gt,.ge].contains op do return false
      let some x := arg a | return false
      let some y := arg b | return false
      return (x == y && comparable x) ||
        ([.smallInt,.int32,.int64].contains x && [.smallInt,.int32,.int64].contains y)
    | _ => return arg e == some .bool

private def ranges (reserved : List Name) : Nat → Advanced.From → Option Sources
  | 0,_ => none
  | _+1,.table n a [] ns => do
    guard (ns.all (· == "pg_catalog") && TableNamespace.idOK (a.getD n))
    let d ← stock.find? (·.name == n)
    return [(a.getD n,d.fields)]
  | fuel+1,.join k l r (.on pred) => do
    guard (k == .inner || k == .left)
    let both := (← ranges reserved fuel l) ++ (← ranges reserved fuel r)
    guard (unique both && predicate reserved both [] 32 pred)
    return both
  | _,_ => none

private structure Value where
  type : ScalarType
  localVar : Bool

private def scalar (reserved : List Name) (rs : Sources)
    (subquery : Advanced.Query → Option ScalarType) : Nat → Advanced.Expr → Option Value
  | 0,_ => none
  | fuel+1,e => do
    let visit : Advanced.Expr → Option Value := scalar reserved rs subquery fuel
    if let some t := operand reserved rs [] e then return ⟨t,e matches .column ..⟩
    match e with
    | .literal (.text _) => return ⟨.text,false⟩
    | .cast x ty =>
      let v ← visit x
      match ty with
      | ⟨.text,[]⟩ => guard (v.type != .catalogAtom .nodeTree); return ⟨.text,v.localVar⟩
      | ⟨.named ns "regclass",[]⟩ =>
        guard (ns.all (· == "pg_catalog") && v.type == oid)
        return ⟨.catalogAtom .regclass,v.localVar⟩
      | _ => none
    | .scalarQuery q => return ⟨← subquery q,false⟩
    | .call path args =>
      let name ← builtinName path
      let values ← args.mapM visit
      let types : List ScalarType := values.map (·.type)
      let here := values.any (·.localVar)
      match name,types with
      | "pg_get_expr",[.catalogAtom .nodeTree,.catalogAtom .oid]
      | "pg_get_constraintdef",[.catalogAtom .oid]
      | "pg_get_indexdef",[.catalogAtom .oid]
      | "pg_get_triggerdef",[.catalogAtom .oid]
      | "format_type",[.catalogAtom .oid,.int32] => return ⟨.text,here⟩
      | "pg_get_userbyid",[.catalogAtom .oid] => return ⟨.name,here⟩
      | _,_ =>
        guard (["json_build_array","jsonb_build_array","json_build_object","jsonb_build_object"].contains name &&
          args.length ≤ 100 && !types.contains (.catalogAtom .nodeTree))
        return ⟨if name.startsWith "jsonb" then .jsonb else .json,here⟩
    | _ => none

private def aggregate (inferArg : Advanced.Expr → Option Value) (e : Advanced.Expr) :
    Option (Name × ScalarType) := do
  let (path,expr,order) ← match e with
    | .pgScalar (.orderedCall path [none] [sort]) [expr,key] => do
      guard (sort.direction matches .basic _)
      pure (path,expr,some key)
    | .call path [expr] => pure (path,expr,none)
    | _ => none
  let name ← builtinName path
  guard (name == "json_agg" || name == "jsonb_agg")
  let v ← inferArg expr
  guard (v.localVar && v.type != .catalogAtom .nodeTree)
  if let some key := order then
    guard (comparable (← inferArg key).type)
  return (name, if name == "json_agg" then .json else .jsonb)

private def describe (reserved : List Name) : Nat → Sources → Advanced.Query → Option OutputColumn
  | 0,_,_ => none
  | fuel+1,outer,q => do
    let .select s := q.body | none
    let [.expression target alias] := s.items | none
    let some source := s.source | none
    guard (q == {body := .select {items := s.items,source := s.source,whereClause := s.whereClause}} &&
      alias.all TableNamespace.idOK)
    let rs ← ranges reserved 32 source
    guard (unique (rs ++ outer) && s.whereClause.all (predicate reserved rs outer 32))
    let sub := fun child => (describe reserved fuel rs child).map (·.type.base)
    let inferArg := scalar reserved rs sub 32
    let (label,t) ← match target with
      | .coalesce [a,.cast (.literal (.text value)) dest] => do
        let (_,ty) ← aggregate inferArg a
        guard (["[]","{}"].contains value && dest == ty.dataType)
        pure ("coalesce",ty)
      | a => aggregate inferArg a
    return ⟨alias.getD label,⟨t,true⟩,none⟩

def derive (q : Advanced.Query) (reserved : List Name := []) : Option OutputColumn :=
  describe reserved 6 [] q

structure Certificate (q : Advanced.Query) (reserved : List Name) where
  output : OutputColumn
  valid : derive q reserved = some output

def check? (q : Advanced.Query) (reserved : List Name := []) : Option (Certificate q reserved) :=
  match h : derive q reserved with
  | some out => some ⟨out,h⟩
  | none => none

end SQLean.InitialCatalog.CatalogAggregate
