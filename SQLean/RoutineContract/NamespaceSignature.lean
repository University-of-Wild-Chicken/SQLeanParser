import SQLean.RoutineContract.SQLSignature
import SQLean.PostgresGrammar.TypedModes.NamespaceTypes
import SQLean.DDLContract.SchemaCreate

/-! SQL functions and procedures using types named by a partial schema.
A table namespace enumerates names without supplying a pg_type OID,
a validator or an executable body. Only derive refusals from this input. -/
namespace SQLean.RoutineContract.SQLSignature.Namespace
open Advanced LanguageRoutineContract
open PostgresGrammar.TypedModes.NamespaceTypes (absent)
open Lean (Json toJson)

/-- A language catalog may fill in OIDs, kinds, permissions on individual
types and definitions. Names in the searched namespaces must agree. -/
structure Extends (s : TableNamespace.State) (c : State) : Prop where
  path : c.searchPath = s.searchPath
  destination : c.creationSchema = s.creationSchema
  create : c.createSchemas = s.createSchemas
  closed : c.closedTypes = true
  types : ∀ t ∈ c.types, t.schema ∈ s.searchPath → (t.schema,t.name) ∈ s.types

private theorem vacant {path : List Name} (h : Extends s c) (clear : path.all (absent s name) = true) :
    path.findSome? (fun ns => c.types.find? (fun t => t.schema == ns && t.name == name)) = none := by
  induction path with
  | nil => rfl
  | cons ns more ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp clear
    have noneFound : c.types.find? (fun t => t.schema == ns && t.name == name) = none := by
      simp only [absent,Bool.and_eq_true,Bool.not_eq_true'] at head
      obtain ⟨⟨⟨⟨visible,noType⟩,_⟩,_⟩,_⟩ := head
      rw [List.contains_iff_mem] at visible
      rw [List.find?_eq_none]
      intro t member
      simp only [Bool.and_eq_true,beq_iff_eq]
      rintro ⟨rfl,rfl⟩
      exact (Bool.eq_false_iff.mp noType) (List.contains_iff_mem.mpr (h.types t member visible))
    simp [List.findSome?,noneFound,ih tail]

structure Missing (s : TableNamespace.State) (ref : Reference) : Prop where
  spelling : ConversionContract.nameOk ref.name = true
  path : ref.schema.all s.searchPath.contains = true
  clear : ((ref.schema.map List.singleton).getD s.searchPath).all (absent s ref.name) = true

theorem Missing.failed (m : Missing s ref) (h : Extends s c) :
    typeOid c ref.written = .error (.sql "42704") := by
  refine typeOid_absent (ns := ref.schema) (n := ref.name) ?_ (h.path.symm ▸ m.path) h.closed m.spelling ?_
  · unfold Reference.written
    split <;> rfl
  · rw [h.path]
    exact vacant h m.clear

inductive Refusal {source r} (p : Request source r) (s : TableNamespace.State) where
  | privilege (ordinary : p.header.schema ≠ some "pg_temp")
      (denied : p.header.schema.getD s.creationSchema ∉ s.createSchemas)
  | missing (proof : Missing s p.first.ref)

theorem Refusal.excludes {source r} {p : Request source r} (why : Refusal p s) (h : Extends s c) :
    ¬ Nonempty (Binding p c) := by
  rintro ⟨b⟩
  cases why with
  | privilege ordinary denied =>
    have dest := b.lookupSchema
    have same : p.header.schema.getD s.creationSchema = b.target := by
      cases eq : p.header.schema with
      | none => simpa [eq,creationNamespace,h.destination] using dest
      | some ns =>
        have ok : ns ≠ "pg_temp" := by simpa [eq] using ordinary
        simp [eq,creationNamespace] at dest
        exact dest
    exact denied (same.symm ▸ (h.create ▸ b.allowed))
  | missing proof =>
    have yes := b.lookedUp p.first (List.mem_cons_self ..)
    rw [proof.failed h] at yes
    contradiction

private def permanent (name : Name) : Bool :=
  name != "pg_temp" && !name.startsWith "pg_temp_" && !name.startsWith "pg_toast"

/-- Do not infer namespace absence from an omitted schema. The inventory
can be narrower than the database's pg_namespace. -/
def decide? {source r} (p : Request source r) (s : TableNamespace.State) :
    Option (Refusal p s) := do
  let target := p.header.schema.getD s.creationSchema
  guard (s.namespaces.contains target && permanent target && target != "pg_catalog" &&
    s.searchPath.head? == some "pg_catalog" && s.searchPath.all permanent)
  if ordinary : p.header.schema ≠ some "pg_temp" then
    if denied : target ∉ s.createSchemas then return .privilege ordinary denied
    let ref := p.first.ref
    if spelling : ConversionContract.nameOk ref.name then
      if path : ref.schema.all s.searchPath.contains then
        if missing : ((ref.schema.map List.singleton).getD s.searchPath).all (absent s ref.name) then
          return .missing ⟨spelling,path,missing⟩
  none

def Refusal.diagnostic {source r} {p : Request source r} : Refusal p s → SelectContract.Diagnostic
  | .privilege .. => ⟨"postgresql.42501","The target schema lacks CREATE privilege for this role"⟩
  | .missing .. => ⟨"postgresql.42704","The first required non-stock type has no visible catalog entry"⟩

def Refusal.report {source r} {p : Request source r} (why : Refusal p s) : Json :=
  let field := match why with
    | .privilege .. => ("permission",toJson "CREATE")
    | .missing .. => ("missingType",p.first.report)
  Json.mkObj [("schema",toJson (p.header.schema.getD s.creationSchema)),field]

def conditions := [
  "PostgreSQL 16.15 with stock SQL and PL/pgSQL language privileges, accessible built-in types and unmodified pg_catalog first on the type path.",
  "The namespace snapshot covers effective CREATE privileges and all relation and type names in the searched schemas. Earlier declaration options and built-in types are admissible. No concurrent DDL."]

end SQLean.RoutineContract.SQLSignature.Namespace
