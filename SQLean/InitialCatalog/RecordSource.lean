import SQLean.InitialCatalog.Functions
import SQLean.InitialCatalog.SystemRelations
import SQLean.InitialCatalog.Routines

/-! Stock FROM bindings for PostgreSQL 16.15. Keep physical OIDs through
projection. A record result is expanded by its named OUT parameters, even
for a function returning a single tuple. None of these checks call it. -/
namespace SQLean.InitialCatalog.RecordSource
open Advanced SelectContract FunctionInventory

inductive Failure where
  | outside
  | sql (state : String)
  deriving BEq, Repr

abbrev Check := Except Failure

def admitIf (b : Bool) : Check Unit :=
  if b then pure () else throw .outside

def need : Option α → Check α
  | some x => pure x
  | none => throw .outside

structure Attr where
  name : Name
  oid : Nat
  collation : Option CollationId
  deriving BEq, Repr

def attr (name : Name) (oid : Nat) : Attr :=
  ⟨name,oid,(scalar oid).bind ScalarType.defaultCollation⟩

def Attr.column (a : Attr) : Option OutputColumn := do
  let base ← if a.oid == 2211 then some (.array (.catalogAtom .regtype)) else scalar a.oid
  return ⟨a.name,⟨base,true⟩,a.collation⟩

structure Binding where
  exposed : Name
  relation : Option Name
  routine : Option Signature
  attrs : List Attr
  deriving BEq, Repr

abbrev Ranges := List Binding

def rename (aliases : List Name) (attrs : List Attr) : List Attr :=
  attrs.zipIdx.map fun (a,i) => {a with name := aliases[i]?.getD a.name}

private def binding (name : Name) (alias : Option Name) (cols : List Name)
    (routine : Option Signature) (attrs : List Attr) : Check Binding := do
  admitIf (alias.all TableNamespace.idOK && cols.all TableNamespace.idOK)
  if cols.length > attrs.length then throw (.sql "42P10")
  let table := if routine.isSome then none else some name
  return ⟨alias.getD name,table,routine,rename cols attrs⟩

/-- The positional inventory excludes regtype[] results. Keep its physical
type, including both arrays, using the pg_proc row witnessed separately by
check_initial_system_view_inputs_cli.py. -/
private def prepared : Signature :=
  ⟨"pg_prepared_statement",2510,[],0,false,2249,true,
    [("name",25),("statement",25),("prepare_time",1184),("parameter_types",2211),
     ("result_types",2211),("from_sql",16),("generic_plans",20),("custom_plans",20)]⟩

/-- These OIDs are the sole pg_proc entries for their names. This additional
closed-world fact permits an arity error, unlike a missing positive row. -/
private def uniqueRecord (p : Signature) : Bool :=
  [3781,1371,2510,1065,6014,2022,3318,3317,3099].contains p.oid

private def simple : Advanced.Expr → Bool
  | .null | .literal (.bool _) | .literal (.text _) => true
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

private def record (path : List Name) (args : List Advanced.Expr) : Check Signature := do
  let name ← need (builtinName path)
  if let some p := Functions.resolve path args then
    admitIf (p.result == 2249 && !p.outputs.isEmpty &&
      p.outputs.all (fun (n,t) => TableNamespace.idOK n && (scalar t).isSome))
    return p
  let [p] := (prepared :: signatures).filter (·.name == name) | throw .outside
  admitIf (uniqueRecord p && p.defaults == 0 && !p.variadicText && args.length ≤ 100 && args.all simple)
  if args.length != p.inputs.length then throw (.sql "42883")
  match p.inputs,args with
  | [],[] => admitIf (p == prepared); return p
  | [23],[.literal (.text s)] =>
    let .refused state := LiteralInput.classify .int32 s | throw .outside
    throw (.sql state)
  | [23],[.literal (.bool _)] | [25],[.literal (.bool _)] | [25],[.literal (.int _)] =>
    throw (.sql "42883")
  | _,_ => throw .outside

private def leaf : Advanced.From → Check Binding
  | .rangeFunction (.call path args) alias cols _ ord => do
    let p ← record path args
    let attrs := p.outputs.map fun (n,t) => attr n t
    binding p.name alias cols (some p) (if ord then attrs ++ [attr "ordinality" 20] else attrs)
  | .table n alias cols schema => do
    admitIf (schema.all (· == "pg_catalog"))
    let d ← need (SystemRelations.registered.find? (·.name == n))
    binding n alias cols none (d.fields.map fun f => ⟨f.name,f.oid,f.collation⟩)
  | _ => throw .outside

abbrev Key := Name × Name

/-- Hidden system columns can compete with an ordinary OUT name in
JOIN ON. A flattened namespace is insufficient to settle that lookup. -/
def systemConflict (rs : Ranges) (n : Name) : Bool :=
  ["tableoid","ctid","xmin","xmax","cmin","cmax"].contains n && rs.any (·.relation.isSome)

def column (rs : Ranges) (q : Option Name) (n : Name) : Check (Key × Attr) := do
  admitIf (q.all TableNamespace.idOK && TableNamespace.idOK n)
  let ranges := rs.filter fun r => q.all (· == r.exposed)
  if ranges.isEmpty then throw (.sql "42P01")
  admitIf (q.isSome || !systemConflict rs n)
  let hits := ranges.flatMap fun r =>
    (r.attrs.filter (·.name == n)).map (fun a => ((r.exposed,n),a))
  match hits with
  | [a] => return a
  | [] =>
    -- System columns, whole rows and functional notation need other lookup rules.
    admitIf (!["tableoid","ctid","xmin","xmax","cmin","cmax"].contains n &&
      !(q.isNone && rs.any (·.exposed == n)) && !(q.isSome && routineNames.contains n))
    throw (.sql "42703")
  | _ => throw (.sql "42702")

/-- Bind ON before exposing either input to an enclosing join. -/
def bind (predicate : Ranges → Advanced.Expr → Check Unit) : Nat → Advanced.From → Check Ranges
  | 0,_ => throw .outside
  | k+1,.join kind l r condition => do
    let lhs ← bind predicate k l
    let rhs ← bind predicate k r
    if lhs.any (fun x => rhs.any (·.exposed == x.exposed)) then throw (.sql "42712")
    let rs := lhs ++ rhs
    match kind,condition with
    | .cross,.none | .cross,.comma => pure ()
    | .cross,_ => throw .outside
    | _,.on e => predicate rs e
    | _,_ => throw .outside
    return rs
  | _+1,f => return [← leaf f]

end SQLean.InitialCatalog.RecordSource
