import SQLean.VisibleScalar.Composition

/-! Direct projections can expose a PostgreSQL pseudo-type or a table's
own row type. Keep those results outside the scalar type used for casts
and overload selection. -/
namespace SQLean.VisibleScalar.RowResult
open Advanced SelectContract

inductive Descriptor where
  | cstring
  | anonymous (array : Bool)
  | named (schema table : Name) (array : Bool)
  deriving Repr, BEq

/-- This projection never takes its type name from the range alias.
A named row needs both components of its supplied physical identity. -/
def row? (r : RelationNamespace) (array : Bool) : Option Descriptor :=
  match r.origin with
  | .derived => some (.anonymous array)
  | .base ⟨some ns,name⟩ => some (.named ns name array)
  | _ => none

/-- Resolve the actual result of the polymorphic aggregate on its single
composite input. A normal aggregate is allowed here because it is the
sole target and this query has no predicates, grouping or sort keys. -/
def descriptor? {s scope} (b : RowField.Binding s scope) : Option Descriptor := do
  guard (!b.ref.toText)
  let r ← RowField.source? scope b.ref.qualifier b.ref.schema
  match b.declaration.kind, b.declaration.input, b.declaration.output with
  | .scalar, _, 2275 => some .cstring
  | .aggregate, 2283, 2283 => row? r false
  | .aggregate, 2776, 2277 => row? r true
  | _, _, _ => none

inductive Binding (s : Snapshot) (scope : SelectContract.Scope) where
  | routine (b : RowField.Binding s scope)
  | identity (b : RowField.RecordCast s scope)

def Binding.term : Binding s scope → E
  | .routine b => b.term
  | .identity b => b.term

def Binding.name : Binding s scope → Name
  | .routine b => b.ref.name
  | .identity b => b.ref.name

def Binding.result? : Binding s scope → Option Descriptor
  | .routine b => descriptor? b
  | .identity b => if b.ref.toText then none else some (.anonymous false)

def binding? (s : Snapshot) (scope : SelectContract.Scope) (e : E) : Option (Binding s scope) :=
  match RowField.recordCast? s scope e with
  | some r => some (.identity r)
  | none => (RowField.bind? s scope e).map Binding.routine

structure Certificate (schema : String) (q : Q) where
  snapshot : Snapshot
  supplied : decode schema = some snapshot
  catalog : Catalog
  tables : Advanced.decodeCatalogJson schema = .ok catalog
  environment : EnvironmentEvidence .basicV37 catalog []
  source : Advanced.From
  permitted : Composition.permittedSource (some source) = true
  scope : SelectContract.Scope
  valid : SourceValid .basicV37 catalog [] [] (some source) scope []
  binding : Binding snapshot scope
  alias : Option Name
  bounded : alias.all TableNamespace.idOK = true
  shape : q = {body := .select {items := [.expression binding.term alias],source := some source}}
  result : Descriptor
  inferred : binding.result? = some result

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let ⟨.select ⟨[.expression e alias],some src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q
    | none
  let .ok _ := RenderContract.inspectQuery q | none
  match supplied : decode schema, tables : Advanced.decodeCatalogJson schema with
  | some s,.ok catalog =>
    if permitted : Composition.permittedSource (some src) = true then
      if bounded : alias.all TableNamespace.idOK = true then
        let ⟨env⟩ ← (checkEnvironment .basicV37 catalog []).toOption
        let fromClause ← (checkSource 1024 .basicV37 catalog [] [] (some src)).toOption
        if closed : fromClause.uses = [] then
          let b ← binding? s fromClause.scope e
          if shape : q = ({body := .select {items := [.expression b.term alias],source := some src}} : Q) then
            match result : b.result? with
            | some desc =>
              return ⟨s,supplied,catalog,tables,env,src,permitted,fromClause.scope,
                closed ▸ fromClause.valid,b,alias,bounded,shape,desc,result⟩
            | none => none
          else none
        else none
      else none
    else none
  | _,_ => none

end SQLean.VisibleScalar.RowResult
