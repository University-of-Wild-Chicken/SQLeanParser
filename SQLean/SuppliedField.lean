import SQLean.RoutineContract.AliasProjection
import SQLean.CallContract.Json
import SQLean.SchemaJson

/-! A single qualified column can denote an application to the whole
row. A derived relation also contributes a record namespace. Check the
source and its visible name before resolving the function or reporting
that both interpretations are absent. -/
namespace SQLean.SuppliedField
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-field-v0.1"

def conditions := [
  "The registry lists all user functions in the effective search path after pg_catalog. Table visibility and stored columns match the supplied catalog.",
  "Only the supplied row types and routines extend the stock PostgreSQL 16.15 catalog. No custom casts apply. Execution and the OID of a named row type are external."]

structure Projection where
  source : Advanced.From
  schema : Option Name
  qualifier : Name
  field : Name
  alias : Option Name

def projection? (q : Advanced.Query) : Option Projection := do
  let ⟨.select ⟨[.expression (.column (some qualifier) field schema) alias],some src,
    none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard ((src matches .table _ _ [] _ | .derived _ _ [] false) &&
    RoutineContract.exactIdentifier qualifier && RoutineContract.exactIdentifier field &&
    schema.all RoutineContract.exactIdentifier && alias.all RoutineContract.exactIdentifier)
  return ⟨src,schema,qualifier,field,alias⟩

def inventory? (schema : String) : Option CallContract.Registry := do
  let fields ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard (fields.toList.all (fun (k,_) => ["tables","routineRegistry"].contains k))
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  guard (reg.searchPath.Nodup && reg.searchPath.all RoutineContract.exactIdentifier &&
    reg.searchPath.contains "public" &&
    !reg.searchPath.contains "pg_catalog")
  return reg

/-- Resolve only ordinary, non-null-extended rows. A matching stored
column or implicit system attribute must
stay on its own lookup path. -/
def absent (reg : CallContract.Registry) (f : Projection) (scope : SelectContract.Scope) : Bool := Id.run do
  let [r] := scope.matchingRelations f.qualifier f.schema | return false
  return !r.nullable && !r.columns.any (·.name == f.field) &&
    !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains f.field &&
    reg.searchPath.contains "public"

/-- The only supplied overload takes the exact named row and returns
an ordinary integer. Its exact input identity precedes matching a stock
polymorphic or record input. A same-shaped row of another schema is
not interchangeable. A user function may return NULL. -/
def exactRow? (reg : CallContract.Registry) (f : Projection) : Option OutputColumn := do
  let .table name _ [] (some ns) := f.source | none
  guard (RoutineContract.exactIdentifier name && RoutineContract.exactIdentifier ns &&
    !["pg_catalog","information_schema","pg_toast"].contains ns)
  let [r] := reg.definitions | none
  let [a] := r.arguments | none
  let .scalar t := r.result | none
  guard (r.name == f.field && r.schema == some "public" && r.defaults.isEmpty &&
    a.mode == .input && a.type == ⟨.named (some ns) name,[]⟩ &&
    RoutineContract.headerSupportedWith r (fun _ => true) &&
    RoutineContract.routineType t == some .int32)
  return ⟨f.alias.getD f.field,⟨.int32,true⟩,none⟩

def clear (reg : CallContract.Registry) (f : Projection) : Bool :=
  reg.concrete && reg.wellFormed && !CallContract.hasVisibleFunctionName reg [f.field]

def stockColumn? (f : Projection) : Option OutputColumn := do
  let t ← RoutineContract.AliasProjection.stock.lookup f.field
  let result ← RoutineContract.routineType t
  return ⟨f.alias.getD f.field,⟨result,false⟩,result.defaultCollation⟩

def unknown (cat : Catalog) (f : Projection) : Bool :=
  !InitialCatalog.routineNames.contains f.field && !InitialCatalog.catalogNames.contains f.field &&
    !cat.any (·.name == f.field)

inductive Decision (cat : Catalog) (reg : CallContract.Registry) (f : Projection) :
    Option (Name × OutputColumn) → Prop where
  | exact (descriptor : exactRow? reg f = some col) : Decision cat reg f (some ("table-row-function",col))
  | projected (free : clear reg f = true) (descriptor : stockColumn? f = some col) :
      Decision cat reg f (some ("builtin-row-function",col))
  | missing (free : clear reg f = true) (name : unknown cat f = true) : Decision cat reg f none

structure Evidence (schema : String) (q : Advanced.Query) (result : Option (Name × OutputColumn)) : Prop where
  resolution : ∃ cat reg f scope,
    Advanced.decodeCatalogJson schema = .ok cat ∧ inventory? schema = some reg ∧
    projection? q = some f ∧ EnvironmentEvidence .basicV37 cat [] ∧
    SourceValid .basicV37 cat [] [] (some f.source) scope [] ∧
    absent reg f scope = true ∧ Decision cat reg f result

def check? (schema : String) (q : Advanced.Query) (fuel : Nat) :
    Option {out // Evidence schema q out} := do
  match shape : projection? q with
  | none => none
  | some f =>
    let .ok _ := RenderContract.inspectQuery q | none
    match metadata : Advanced.decodeCatalogJson schema, supplied : inventory? schema with
    | .ok cat,some reg =>
      let ⟨env⟩ ← (checkEnvironment .basicV37 cat []).toOption
      let src ← (checkSource fuel .basicV37 cat [] [] (some f.source)).toOption
      if quiet : src.uses = [] then
        if missing : absent reg f src.scope then
          match winner : exactRow? reg f with
          | some c => return ⟨some (_,c),⟨cat,reg,f,_,metadata,supplied,shape,env,
              quiet ▸ src.valid,missing,.exact winner⟩⟩
          | none => pure ()
          if free : clear reg f then
            match col : stockColumn? f with
            | some c => return ⟨some (_,c),⟨cat,reg,f,_,metadata,supplied,shape,env,
                quiet ▸ src.valid,missing,.projected free col⟩⟩
            | none =>
              if other : unknown cat f then
                return ⟨none,⟨cat,reg,f,_,metadata,supplied,shape,env,
                  quiet ▸ src.valid,missing,.missing free other⟩⟩
      none
    | _,_ => none

end SQLean.SuppliedField
