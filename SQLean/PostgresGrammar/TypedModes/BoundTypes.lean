import SQLean.PostgresGrammar.TypedModes.TypeRequirements

/-! Resolve named user types from explicit pg_type identities. PostgreSQL
allocates the array OID and chooses its name independently of the element's
OID and spelling. An opaque entry still blocks lookup in later schemas. -/
namespace SQLean.PostgresGrammar.TypedModes.BoundTypes
open Advanced
abbrev Snapshot := NominalContract.Snapshot
abbrev Plan := TypeRequirements.Plan

def identities (row : TypeBinding) : List NominalContract.Identity :=
  [⟨row.schema,row.name⟩, ⟨row.schema,row.arrayName⟩]

/-- A supplied pair represents a defined domain, composite, range or
multirange and its generated array, with no modifier input procedure.
Only composites carry the pg_class identity in this projection. -/
def coherent (s : Snapshot) (rows : List TypeBinding) : Bool :=
  let oids := rows.flatMap fun r => [r.oid,r.arrayOid]
  let names := rows.flatMap identities
  decide oids.Nodup && oids.all (fun n => 16384 ≤ n && n ≤ 4294967295) &&
    decide names.Nodup && names.all s.otherTypes.contains &&
    rows.all fun r =>
      !r.schema.startsWith "pg_" && r.schema != "information_schema" &&
      s.closedNamespaces.contains r.schema && ["c","d","r","m"].contains r.kind &&
      s.relations.contains ⟨r.schema,r.name⟩ == (r.kind == "c") &&
      !s.relations.contains ⟨r.schema,r.arrayName⟩

def path? (p : Plan) (s : Snapshot) : Option (Name × List Name) := do
  let (ns,n) ← lookupSpelling? p.target.base.name
  guard (Initial.nameOK n && ns.all Initial.nameOK && p.leading.all Initial.nameOK)
  if let [db] := p.leading then guard (ns.isSome && s.database == some db)
  else guard p.leading.isEmpty
  return (n,ns.map List.singleton |>.getD s.searchPath)

/-- A schema can be skipped only when its contents are known and no
type, relation, implicit built-in, or enum could supply the name. -/
def absent (s : Snapshot) (n ns : Name) : Bool :=
  let key : NominalContract.Identity := ⟨ns,n⟩
  s.closedNamespaces.contains ns &&
    !(ns == "pg_catalog" && InitialCatalog.catalogNames.contains n) &&
    !(ns == "information_schema" && InitialCatalog.informationSchemaNames.contains n) &&
    !s.otherTypes.contains key && !s.relations.contains key && !s.enums.any (·.id == key)

def matchesName (ns n : Name) (r : TypeBinding) :=
  r.schema == ns && (r.name == n || r.arrayName == n)

inductive First (s : Snapshot) (rows : List TypeBinding) (n : Name) :
    List Name → TypeBinding → Prop where
  | here (listed : row ∈ rows) (same : matchesName ns n row = true) :
      First s rows n (ns :: rest) row
  | later (clear : absent s n ns = true) (next : First s rows n rest row) :
      First s rows n (ns :: rest) row

theorem First.ordered {s rows n path row} (chosen : First s rows n path row) :
    row ∈ rows ∧ ∃ before after, path = before ++ row.schema :: after ∧
      ∀ ns ∈ before, absent s n ns = true := by
  induction chosen with
  | @here row ns rest listed same =>
    have eq : row.schema = ns := eq_of_beq (Bool.and_eq_true_iff.mp same).1
    exact ⟨listed,[],rest,by simp [eq]⟩
  | @later ns _ _ _ _ ih =>
    obtain ⟨member,before,after,eq,prior⟩ := ih
    exact ⟨member,ns :: before,after,by simp_all⟩

def locate (s : Snapshot) (rows : List TypeBinding) (n : Name) :
    (path : List Name) → Option {r // First s rows n path r}
  | [] => none
  | ns :: rest => do
    match hit : rows.find? (matchesName ns n) with
    | some row => return ⟨row,.here (List.mem_of_find?_eq_some hit) (List.find?_some hit)⟩
    | none =>
      if clear : absent s n ns then
        let next ← locate s rows n rest
        return ⟨next.val,.later clear next.property⟩
      else none

inductive Result where
  | found (row : TypeBinding) (array many : Bool)
  | rejected (state : String)
  deriving Repr

def outcome (p : Plan) (n : Name) (row : TypeBinding) : Result :=
  let array := p.target.arrayKeyword || !p.target.bounds.isEmpty
  if n == row.arrayName && array then .rejected "42704"
  else if !p.args.isEmpty || !p.target.base.modifiers.isEmpty then .rejected "42601"
  else .found row (array || n == row.arrayName) p.target.setOf

inductive Resolution (ctx : Context) (t : RoutineTargetType) : Result → Prop where
  | supplied (catalog : ctx.typeCatalog = some s) (tables : ctx.catalog.any List.isEmpty = true)
      (explicit : ctx.initialTypes = false) (valid : NominalContract.WellFormed s)
      (schemas : SuppliedTypes.consistent s ctx.typeNamespaces = true)
      (consistent : coherent s ctx.typeBindings = true)
      (plan : TypeRequirements.extract t = some p) (path : path? p s = some (n,ns))
      (chosen : First s ctx.typeBindings n ns row) :
      Resolution ctx t (outcome p n row)

def decide? (ctx : Context) (t : RoutineTargetType) : Option {out // Resolution ctx t out} := do
  guard (!ctx.typeBindings.isEmpty)
  let ⟨s,catalog⟩ ← ctx.typeCatalog.attach
  if facts : ctx.catalog.any List.isEmpty = true ∧ ctx.initialTypes = false ∧
      NominalContract.WellFormed s ∧ SuppliedTypes.consistent s ctx.typeNamespaces = true ∧
      coherent s ctx.typeBindings = true then
    let ⟨p,plan⟩ ← (TypeRequirements.extract t).attach
    let ⟨(n,ns),path⟩ ← (path? p s).attach
    let selected ← locate s ctx.typeBindings n ns
    return ⟨_,.supplied catalog facts.1 facts.2.1 facts.2.2.1 facts.2.2.2.1
      facts.2.2.2.2 plan path selected.property⟩
  else none

end SQLean.PostgresGrammar.TypedModes.BoundTypes

