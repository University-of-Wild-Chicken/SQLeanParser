import SQLean.ExtensionContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.ExtensionContract
open Advanced SelectContract

private def metadata := unsupported "extension.catalog" "Supply closed extension package, member, permission and namespace facts"
private def absent := invalid "extension.missing" "The extension is not installed"
private def denied := invalid "extension.permission" "The current role lacks the required ownership or installation privilege"
private def conflict := invalid "extension.options" "Conflicting extension options"
private def unavailable := invalid "extension.unavailable" "The extension package or specified version is unavailable"
private def nonemptyScript := unsupported "extension.script" "This extension requires additional SQL script effects"
private def wrongMember := invalid "extension.member" "Inapplicable member kind, membership or extension schema"

private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f

private def named {α : Type} (xs : List α) (getName : α → Name) (n : Name) (fail : Failure) :
    Except Failure {x : α // x ∈ xs ∧ getName x = n} :=
  match h : xs.find? (fun x => decide (getName x = n)) with
  | none => .error fail
  | some x => .ok ⟨x,List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p := fun x => decide (getName x = n)) h)⟩

private def getPackage (s : State) (n : Name) := named s.packages Package.name n
  (if s.closedPackages.contains n then unavailable else metadata)

private def requireScript (s : State) (p : Package) (old : Option String) (v : VersionControl) (hv : v ∈ p.versions)
    (cascade : Bool) : Except Failure (PLift (ScriptStep s p old v)) := do
  let ⟨script⟩ ← need (∃ f ∈ p.scripts, f.fromVersion = old ∧ f.toVersion = v.version ∧ scriptIsEmpty f.source = true) nonemptyScript
  let ⟨auth⟩ ← need (canRun s v = true) denied
  let ⟨req⟩ ← need (v.requires.all (fun n => s.installed.any (·.name == n)) = true)
    (if cascade then unsupported "extension.cascade" "Recursive prerequisite installation requires a separate script transition"
     else invalid "extension.prerequisite" "A required extension is missing")
  return ⟨⟨hv,script,auth,req⟩⟩

private def getVersion (p : Package) (vs : List String) : Except Failure {n // requested p vs = some n} := do
  match h : requested p vs with
  | none => throw unavailable
  | some n =>
    unless filePart n do throw (invalid "extension.version" "Invalid extension version name")
    return ⟨n,h⟩

private def step (s : State) : (cmd : ExtensionDDL) → Except Failure {out // Transition s cmd out}
  | ⟨n,.create guarded os⟩ => do
    unless filePart n do throw (invalid "extension.name" "Invalid extension name")
    if h : s.installed.any (·.name == n) = false then
      -- PostgreSQL checks duplicate options after the installed-name
      -- guard and before it tries to read the extension control file.
      let ⟨opts⟩ ← need (uniqueOptions os = true) conflict
      let ⟨p,hp,pn⟩ ← getPackage s n
      let ⟨target,chosen⟩ ← getVersion p (versions os)
      let ⟨v,hv,vn⟩ ← named p.versions VersionControl.version target unavailable
      let ⟨nsBound⟩ ← need ((schemas os).all s.schemas.contains = true) (invalid "extension.schema" "No such schema")
      let ⟨fixed⟩ ← need ((v.namespaceName.isNone || (schemas os).all (fun x => v.namespaceName == some x) || os.contains .cascade) = true)
        (invalid "extension.fixed_schema" "A different installation schema is required")
      match ns : v.namespaceName <|> (schemas os).head? <|> s.creationSchema with
      | none => throw (invalid "extension.schema" "No creation schema is selected")
      | some choice =>
        let ⟨known⟩ ← need (choice ∈ s.schemas) (unsupported "extension.schema" "The control file requires creating a schema")
        let ⟨script⟩ ← requireScript s p none v hv (os.contains .cascade)
        return ⟨_,pn ▸ Transition.create hp (pn ▸ h) opts (vn ▸ chosen) nsBound fixed ns known script⟩
    else
      let ⟨e,he,en⟩ ← named s.installed Installed.name n absent
      let ⟨g⟩ ← need (guarded = true) (invalid "extension.exists" "The extension already exists")
      return ⟨s,by simpa only [en,g] using (Transition.existing (os := os) e he)⟩
  | ⟨n,.update vs⟩ => do
    let ⟨e,he,en⟩ ← named s.installed Installed.name n absent
    let ⟨owner⟩ ← need (owns s e.owner = true) denied
    let ⟨p,hp,pn⟩ ← getPackage s n
    let ⟨opts⟩ ← need (vs.length ≤ 1) conflict
    let ⟨target,chosen⟩ ← getVersion p vs
    if cur : target = e.version then
      return ⟨s,en ▸ Transition.current he owner hp (pn.trans en.symm) opts (cur ▸ chosen)⟩
    let ⟨v,hv,vn⟩ ← named p.versions VersionControl.version target unavailable
    let ⟨script⟩ ← requireScript s p (some e.version) v hv false
    return ⟨_,en ▸ Transition.update he owner hp (pn.trans en.symm) opts (vn ▸ chosen) script⟩
  | ⟨n,.member add k r⟩ => do
    let ⟨profiled⟩ ← need (supportedKind k = true) wrongMember
    let ⟨e,he,en⟩ ← named s.installed Installed.name n absent
    let ⟨owner⟩ ← need (owns s e.owner = true) denied
    let ⟨shape⟩ ← need (((r.database.isNone || r.schema.isSome) && (k != .schema || r.schema.isNone)) = true) wrongMember
    let ⟨db⟩ ← need (r.database.all (· == s.database) = true) (invalid "extension.cross_database" "Cross-database references are unavailable")
    let ⟨access⟩ ← need (r.schema.all s.usableSchemas.contains = true) (invalid "extension.schema" "Unknown or inaccessible schema")
    let ⟨closed⟩ ← need (r.name ∈ s.closedObjects) metadata
    match h : resolve s k r with
    | none => throw (invalid "extension.object" "No such extension member object")
    | some m =>
      let ⟨kind⟩ ← need (CommentContract.correctKind k m.object = true) wrongMember
      let ⟨ordinary⟩ ← need (16384 ≤ m.object.oid) (unsupported "extension.system_object" "This member requires system catalog dependency rules")
      let ⟨auth⟩ ← need (m.object.owner.any (owns s) = true) denied
      let ⟨prior⟩ ← need (m.extension = (if add then none else some e.name)) wrongMember
      let ⟨cycle⟩ ← need ((!(add && k == .schema && r.name == e.schema)) = true) wrongMember
      return ⟨_,en ▸ Transition.member he owner profiled shape db access closed h kind ordinary auth prior cycle⟩

structure Checked (inventory : Option State) (cmd : ExtensionDDL) where
  before : State
  supplied : inventory = some before
  evidence : Certificate before cmd

def check (inventory : Option State) (cmd : ExtensionDDL) (fuel : Nat := 1024) :
    Except Failure (Checked inventory cmd) := do
  if fuel == 0 then throw exhausted
  if let .member _ k _ := cmd.edit then
    if [.database,.index,.role,.tablespace].contains k then
      throw (invalid "postgresql.42P17" "The object kind cannot be an extension member")
  match h : inventory with
  | none => throw metadata
  | some s =>
    let ⟨before⟩ ← need (legal s = true) metadata
    let result ← step s cmd
    let ⟨after⟩ ← need (legal result.val = true) metadata
    return ⟨s,h,⟨before,result.val,result.property,after⟩⟩

end SQLean.ExtensionContract
