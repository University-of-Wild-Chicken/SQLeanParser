import SQLean.SchemaContract.Spec

namespace SQLean.SchemaContract
open Advanced SelectContract

private def require (p : Prop) [Decidable p] (failure : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error failure

private def checkIn (ctx : Context) (cmd : CreateSchema) : Except Failure (Certificate (some ctx) cmd) := do
  let ⟨wf⟩ ← require (ctx.wellFormed = true) (.unsupported ⟨"schema.inventory", "Malformed role or namespace inventory"⟩)
  match resolved : roleOf ctx cmd with
  | none => throw (.invalid ⟨"schema.authorization", "PUBLIC cannot own a schema"⟩)
  | some owner =>
    let ⟨known⟩ ← require (owner ∈ ctx.roles) (.invalid ⟨"schema.role", "Authorization role does not exist"⟩)
    let ⟨db⟩ ← require (ctx.databaseCreate = true) (.invalid ⟨"schema.database_create", "Current user lacks CREATE on the current database"⟩)
    let ⟨perm⟩ ← require (owner = ctx.currentUser ∨ owner ∈ ctx.settableRoles) (.invalid ⟨"schema.set_role", "Current user cannot SET ROLE to the requested owner"⟩)
    let name := schemaName cmd owner
    let ⟨representable⟩ ← require (catalogName name = true) (.unsupported ⟨"schema.name", "Schema name requires a representable catalog identifier"⟩)
    let ⟨reserved⟩ ← require (name.startsWith "pg_" = false) (.invalid ⟨"schema.reserved", "Prefix pg_ is reserved for system schemas"⟩)
    let eligible : Eligible ctx cmd owner := ⟨wf, resolved, known, db, perm, representable, reserved⟩
    if existing : name ∈ ctx.namespaces.map NamespaceEntry.name then
      let ⟨conditional⟩ ← require (cmd.ifNotExists = true) (.invalid ⟨"schema.duplicate", "Schema already exists"⟩)
      return ⟨ctx, rfl, owner, false, _, .skipped eligible conditional existing⟩
    else
      return ⟨ctx, rfl, owner, true, _, .created eligible existing⟩

def check (environment : Option Context) (cmd : CreateSchema) (fuel : Nat := 1024) :
    Except Failure (Certificate environment cmd) := do
  if fuel == 0 then throw (.inconclusive ⟨"resource.depth", "zero statement budget"⟩)
  match h : environment with
  | none => throw (.unsupported ⟨"schema.environment", "Supply schemaState with roles, effective privileges and namespaces"⟩)
  | some ctx => return h ▸ (← checkIn ctx cmd)

end SQLean.SchemaContract
