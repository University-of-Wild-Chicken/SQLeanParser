import SQLean.TablespaceContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.TablespaceContract
open Advanced SelectContract
private def missing := unsupported "tablespace.catalog" "Supply the cluster tablespace, filesystem-location clearance and role dependency inventories"
private def absent := invalid "postgresql.42704" "The tablespace does not exist"
private def denied := invalid "postgresql.42501" "The current role lacks the required ownership or role privilege"
private def existsAlready := invalid "postgresql.42710" "The tablespace name already exists"
private def unknownRole := invalid "postgresql.42704" "Unknown or inapplicable tablespace owner"
private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) := if h : p then .ok ⟨h⟩ else .error f

private def nameAllowed (n : Name) := need ((SchemaContract.catalogName n && !n.startsWith "pg_") = true)
  (if n.startsWith "pg_" then invalid "postgresql.42939" "The pg_ prefix is reserved" else missing)

private def settings (s : State) (os : List TablespaceOption) (reset : Bool) := need (optionRules s os reset = true)
  (if !reset && os.any (fun o => (optionOK s.maxIoConcurrency o).isNone) then
    unsupported "tablespace.value" "This numeric spelling requires additional PostgreSQL input rules"
   else invalid (if reset then "postgresql.42601" else "postgresql.22023") "Unrecognized, duplicated, out-of-range or inapplicable tablespace option")

private def lookup (s : State) (name : Name) : Except Failure {e : Row // e ∈ s.entries ∧ e.name = name} := do
  match bound : s.entries.find? (fun e => decide (e.name = name)) with
  | none => throw absent
  | some e => return ⟨e,List.mem_of_find?_eq_some bound,of_decide_eq_true (List.find?_some (p := fun (e : Row) => decide (e.name = name)) bound)⟩

private def step (s : State) (ctx : RoleContract.State) (actor : RoleContract.Entry) :
    (cmd : TablespaceDDL) → Except Failure {out // Transition s ctx actor cmd out}
  | ⟨name,.create who loc os⟩ => do
    let ⟨su⟩ ← need (actor.flags.contains .superuser = true) denied
    match bind : RoleContract.targetName ctx (who.getD .currentUser) with
    | none => throw unknownRole
    | some owner =>
      let ⟨known⟩ ← need (owner ∈ ctx.schema.roles) unknownRole
      -- Location syntax is checked before reserved and duplicate names.
      unless loc.startsWith "/" do throw (invalid "postgresql.42P17" "An absolute filesystem location is required")
      unless canonicalLocation loc do throw (unsupported "tablespace.location" "Use a canonical absolute POSIX path within the supported size")
      if loc.contains '\'' then throw (invalid "postgresql.42602" "Tablespace locations cannot contain single quotes")
      let ⟨validName⟩ ← nameAllowed name
      let ⟨fresh⟩ ← need (s.entries.any (·.name == name) = false) existsAlready
      let ⟨path⟩ ← need (loc ∈ s.locations) (unsupported "tablespace.location" "No provisioning clearance for this location")
      let ⟨unused⟩ ← need (s.entries.any (·.location == loc) = false) (invalid "tablespace.location_used" "The PostgreSQL tablespace location is already used")
      let ⟨opts⟩ ← settings s os false
      return ⟨_,.create su bind known fresh validName path unused opts⟩
  | ⟨name,.options reset os⟩ => do
    let ⟨e,member,nameEq⟩ ← lookup s name
    let ⟨own⟩ ← need (DatabaseContract.canOwn ctx actor e.owner = true) denied
    let ⟨nonempty⟩ ← need (os ≠ []) (invalid "tablespace.option" "SET and RESET require parameters")
    let ⟨opts⟩ ← settings s os reset
    return ⟨_,nameEq ▸ Transition.edit member own nonempty opts⟩
  | ⟨name,.rename freshName⟩ => do
    let ⟨e,member,nameEq⟩ ← lookup s name
    let ⟨own⟩ ← need (DatabaseContract.canOwn ctx actor e.owner = true) denied
    let ⟨fresh⟩ ← need (s.entries.any (·.name == freshName) = false) existsAlready
    let ⟨ok⟩ ← nameAllowed freshName
    return ⟨_,nameEq ▸ Transition.rename member own fresh ok⟩
  | ⟨name,.owner who⟩ => do
    let ⟨e,member,nameEq⟩ ← lookup s name
    match tgt : RoleContract.targetName ctx who with
    | none => throw unknownRole
    | some owner =>
      let ⟨known⟩ ← need (owner ∈ ctx.schema.roles) unknownRole
      let ⟨auth⟩ ← need (owner = e.owner ∨ (DatabaseContract.canOwn ctx actor e.owner = true ∧
        (owner = actor.name ∨ owner ∈ ctx.schema.settableRoles))) denied
      return ⟨_,nameEq ▸ Transition.owner member tgt known auth⟩
  | ⟨name,.drop guarded⟩ => do
    if gone : s.entries.any (·.name == name) = false then
      if g : guarded = true then return ⟨s,by simpa only [g] using (Transition.missing (ctx := ctx) (actor := actor) gone)⟩
      throw absent
    let ⟨e,member,nameEq⟩ ← lookup s name
    let ⟨own⟩ ← need (DatabaseContract.canOwn ctx actor e.owner = true) denied
    let ⟨user⟩ ← need (e.pinned = false) (invalid "postgresql.42501" "A system tablespace cannot be removed")
    let ⟨clear⟩ ← need (e.occupied = false) (invalid "postgresql.55000" "The tablespace has dependent objects or nonempty database storage")
    return ⟨_,nameEq ▸ Transition.drop (guarded := guarded) member own user clear⟩

def check (schema : Option SchemaContract.Context) (roles : Option RoleContract.Catalog) (state : Option State)
    (cmd : TablespaceDDL) (fuel : Nat := 1024) : Except Failure (Certificate schema roles state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : schema, hr : roles, hi : state with
  | some sc,some rc,some s =>
    let ctx : RoleContract.State := ⟨sc,rc⟩
    let ⟨ok⟩ ← need (legal s ctx = true) missing
    match bind : ctx.lookup ctx.schema.currentUser with
    | none => throw missing
    | some actor =>
      let result ← step s ctx actor cmd
      let ⟨out⟩ ← need (legal result.val (updatedRoles result.val ctx cmd) = true) missing
      return ⟨ctx,hs,hr,s,hi,ok,actor,bind,result.val,result.property,out⟩
  | _,_,_ => throw missing
end SQLean.TablespaceContract
