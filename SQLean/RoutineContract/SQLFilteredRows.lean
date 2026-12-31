import SQLean.RoutineContract.CompositeArguments

/-! SETOF a named relation via SELECT * with a qualified SQL argument in
the predicate. The range table and argument namespaces are distinct.
A two-part argument reference is accepted only if the range table cannot
claim its qualifier. A three-part reference must name this routine. -/
namespace SQLean.RoutineContract.SQLFilteredRows
open Advanced SelectContract CompositeArguments
open Lean (Json toJson)

inductive Origin where
  | positional | argument | routine
  deriving DecidableEq, Repr

def Origin.label : Origin → String
  | .positional => "positional"
  | .argument => "argument"
  | .routine => "routine"

structure Plan where
  table : Name
  column : Name
  field : Name
  origin : Origin
  deriving DecidableEq, Repr

def plan? (r : Routine) : Option Plan := do
  let [arg] := r.arguments | none
  let .setOf ⟨.named none rel,[]⟩ := r.result | none
  let .quoted [.query ⟨.select ⟨[.all none none],some (.table src none [] none),
      some (.binary .eq (.column qual col none) rhs),[],none,false,[]⟩,[],false,[],none,none,[],false⟩] :=
    r.body | none
  guard (rel == src && src != r.name && qual.all (· == src) && exactIdentifier col)
  let (field,origin) ← match rhs with
    | .fieldSelect (.parameter (.numbered 1)) field => pure (field,Origin.positional)
    | .column (some var) field ns => do
      guard (arg.name == some var && var != src && var != r.name && ns.all (· == r.name))
      pure (field,if ns.isSome then Origin.routine else Origin.argument)
    | _ => none
  guard (exactIdentifier field)
  return ⟨rel,col,field,origin⟩

/-- No implicit text/integer equality exists in the stock catalog.
Unknown types and non-default collations need separate evidence. -/
inductive Equality : ScalarType → ScalarType → Bool → Prop where
  | text : Equality .text .text true
  | int : Equality .int32 .int32 true
  | textInt : Equality .text .int32 false
  | intText : Equality .int32 .text false

private def equal? (l r : ScalarType) : Option {ok : Bool // Equality l r ok} :=
  match l,r with
  | .text,.text => some ⟨true,.text⟩
  | .int32,.int32 => some ⟨true,.int⟩
  | .text,.int32 => some ⟨false,.textInt⟩
  | .int32,.text => some ⟨false,.intText⟩
  | _,_ => none

theorem Equality.iff_same {l r ok} (h : Equality l r ok) : ok = true ↔ l = r := by
  cases h <;> simp

def field? (cols : List OutputColumn) (name : Name) : Option ScalarType := do
  let [c] := cols.filter (·.name == name) | none
  guard (c.collation == c.type.base.defaultCollation)
  return c.type.base

structure Filter (catalog : Catalog) (r : Routine) where
  environment : EnvironmentEvidence .basicV37 catalog []
  plan : Plan
  syntaxRule : plan? r = some plan
  arg : Input
  inputs : inputs? false catalog r = some [arg]
  rangeRow : Row
  returns : resultRow? false catalog r.result = some rangeRow
  source : PLpgSQL.tableRow? catalog none plan.table = some rangeRow.columns
  left : ScalarType
  right : ScalarType
  column : field? rangeRow.columns plan.column = some left
  parameter : field? arg.fields plan.field = some right
  accepted : Bool
  comparison : Equality left right accepted

def filter? (catalog : Catalog) (r : Routine) : Option (Filter catalog r) := do
  match syntaxRule : plan? r, inputs : inputs? false catalog r,
      returns : resultRow? false catalog r.result with
  | some plan, some [arg], some row =>
    if source : PLpgSQL.tableRow? catalog none plan.table = some row.columns then
      match column : field? row.columns plan.column, parameter : field? arg.fields plan.field with
      | some l, some t =>
        let answer ← equal? l t
        let env ← (checkEnvironment .basicV37 catalog []).toOption
        return ⟨env.down,plan,syntaxRule,arg,inputs,row,returns,source,l,t,column,parameter,answer.val,answer.property⟩
      | _,_ => none
    else none
  | _,_,_ => none

/-- A volatility attribute on a read-only expression changes neither
argument lookup nor positional coercion. Check the original attribute and
access restrictions before discharging the remaining projection. -/
structure ReadProjection (catalog : Catalog) (r : Routine) where
  level : Name
  properties : r.properties = [.volatility level]
  access : bodyAccessSupported r = true
  projected : CompositeArguments.Certificate false catalog {r with properties := []}

def projection? (catalog : Catalog) (r : Routine) : Option (ReadProjection catalog r) := do
  match properties : r.properties with
  | [.volatility level] =>
    if access : bodyAccessSupported r then
      return ⟨level,properties,access,← CompositeArguments.check? false catalog {r with properties := []}⟩
    else none
  | _ => none

inductive Analysis (catalog : Catalog) (r : Routine) where
  | filter (c : Filter catalog r)
  | projection (c : ReadProjection catalog r)

def check? (catalog : Catalog) (r : Routine) : Option (Analysis catalog r) :=
  (filter? catalog r).map Analysis.filter <|> (projection? catalog r).map Analysis.projection

def Analysis.issue {catalog r} : Analysis catalog r → Option Diagnostic
  | .filter c => if c.accepted then none else
      some ⟨"postgresql.42883","No stock equality operator accepts the column and parameter field types"⟩
  | .projection c => if c.projected.accepted then none else
      some ⟨"postgresql.42P13","The projection cannot be assigned to the declared SQL result type"⟩

def Analysis.fields {catalog r} : Analysis catalog r → List (String × Json)
  | .filter c => [("stage","sql-body"),("filteredRow",Json.mkObj [
      ("table",toJson c.plan.table),("column",toJson c.plan.column),("field",toJson c.plan.field),
      ("binding",toJson c.plan.origin.label),("output",toJson (c.rangeRow.columns.map OutputColumn.name))])]
  | .projection c => ("projectionVolatility",toJson c.level) :: c.projected.report

def conditions := CompositeArguments.conditions ++ [
  "The supplied row descriptors and fields are authoritative, with stock search path, unshadowed field lookup and no additional equality operators. The volatility promise and execution remain external."]

/-- With an empty public routine registry, the field itself must bind.
Neither a whole row nor a lookup of a same-named function counts as a field.
Preserve the original access check even when the definition declares volatility. -/
def directField : Advanced.Expr → Bool
  | .column (some _) _ none | .fieldSelect _ _ => true
  | _ => false

structure DirectProjection (catalog : Catalog) (r : Routine) where
  visible : catalog.all (fun t => t.schema.all (· == "public") && t.exposeUnqualified) = true
  unique : (catalog.map CatalogTable.name).Nodup
  level : Option Name
  properties : r.properties = level.toList.map RoutineProperty.volatility
  access : bodyAccessSupported r = true
  projected : CompositeArguments.Projection false catalog {r with properties := []}
  field : directField projected.original = true

def direct? (catalog : Catalog) (r : Routine) : Option (DirectProjection catalog r) := do
  guard (r.result matches .scalar _)
  if visible : catalog.all (fun t => t.schema.all (· == "public") && t.exposeUnqualified) then
    if unique : (catalog.map CatalogTable.name).Nodup then
      if access : bodyAccessSupported r then
        let some (.projection p) := CompositeArguments.check? false catalog {r with properties := []}
          | none
        if field : directField p.original then
          match properties : r.properties with
          | [] => return ⟨visible,unique,none,properties,access,p,field⟩
          | [.volatility level] => return ⟨visible,unique,some level,properties,access,p,field⟩
          | _ => none
        else none
      else none
    else none
  else none

def DirectProjection.fields {catalog r} (c : DirectProjection catalog r) : List (String × Json) :=
  c.level.toList.map (fun level => ("projectionVolatility",toJson level)) ++
    (CompositeArguments.Certificate.projection c.projected).report

end SQLean.RoutineContract.SQLFilteredRows
