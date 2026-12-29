import SQLean.HandlerContract.Bootstrap
import SQLean.InitialCatalog.Descriptions

/-! Registration against an existing procedural language. Resolve the
required and optional handler signatures before deciding a duplicate.
Comments use the installed language address and preserve membership. -/
namespace SQLean.InitialCatalog.InstalledLanguage
open Advanced
open Lean (Json toJson)

def conditions := [
  "One PostgreSQL 16.15 command as the bootstrap superuser after initdb, with pg_catalog before empty public.",
  "Use the installed languages, handlers, descriptions and stock routine signatures, without concurrent DDL, hooks or temporary schemas. The projection covers registration and comments only."]

def descriptions : List (Name × (Nat × String)) :=
  [("internal",12,"built-in functions"),("c",13,"dynamically-loaded C functions"),
   ("sql",14,"SQL-language functions"),("plpgsql",13666,"PL/pgSQL procedural language")]

structure Comment (cmd : CatalogObjectCommand) where
  name : Name
  oid : Nat
  before : String
  value : Option String
  parsed : cmd = .comment (.named .language [name]) value
  resolved : descriptions.lookup name = some (oid,before)
  text : value.all (fun s => !s.contains (Char.ofNat 0)) = true

def comment? (cmd : CatalogObjectCommand) : Option (Comment cmd) := do
  match h : cmd with
  | .comment (.named .language [name]) v =>
    let ⟨(oid,prior),resolved⟩ ← (descriptions.lookup name).attach
    if ok : v.all (fun s => !s.contains (Char.ofNat 0)) then
      return ⟨name,oid,prior,v,h,resolved,ok⟩
    else none
  | _ => none

def Comment.address (c : Comment cmd) : SecurityLabelContract.Address := ⟨"pg_language",c.oid,0⟩
def Comment.after (c : Comment cmd) := c.value.filter (!·.isEmpty)
def Comment.unchanged (c : Comment cmd) := c.after == some c.before

theorem Comment.store (c : Comment cmd) (s : CatalogObjectContract.State)
    (old : s.descriptions = Descriptions.rowsAt c.address (some c.before)) :
    CatalogObjectContract.storeComment s c.address c.value =
      ⟨Descriptions.rowsAt c.address c.after,s.membership⟩ :=
  Descriptions.update_eq_storeComment s c.address (some c.before) c.value old

def Comment.json (c : Comment cmd) := Json.mkObj [
  ("kind","description"),("name",toJson c.name),("oid",toJson c.oid),
  ("catalog","pg_language"),("subId",toJson c.address.subId),
  ("before",toJson c.before),("after",toJson c.after)]

private def context? : HandlerDDL → Option (Name × HandlerContract.State)
  | .language _ _ name call inl val => do
    let refs := call :: inl.toList ++ val.toList
    guard (refs.all fun r => HandlerContract.Bootstrap.covers r.name &&
      r.schema.all (fun n => !n.startsWith "pg_temp"))
    let s := HandlerContract.Bootstrap.inventory (refs.map (·.name))
    guard (s.languages.any fun l => l.name == name && l.procedural)
    return (name,s)
  | _ => none

private def sqlstate : HandlerContract.Error → Option String
  | .duplicate => some "42710"
  | .kind => some "42809"
  | .missingFunction => some "42883"
  | .missingSchema => some "3F000"
  | .crossDatabase => some "0A000"
  | _ => none

inductive Decision (cmd : HandlerDDL) (s : HandlerContract.State) where
  | accept (cert : HandlerContract.Certificate (some s) cmd)
  | reject (e : HandlerContract.Error) (code : String)
      (error : HandlerContract.edit s cmd = .error e)
      (reason : sqlstate e = some code)
      (excluded : ∀ _result : HandlerContract.Certificate (some s) cmd, False)

structure Handler (cmd : HandlerDDL) where
  name : Name
  state : HandlerContract.State
  resolved : context? cmd = some (name,state)
  valid : HandlerContract.legal state = true
  decision : Decision cmd state

def handler? (cmd : HandlerDDL) : Option (Handler cmd) := do
  let ⟨(name,s),resolved⟩ ← (context? cmd).attach
  if ok : HandlerContract.legal s then
    match h : HandlerContract.edit s cmd with
    | .ok out =>
      if after : HandlerContract.legal out then
        return ⟨name,s,resolved,ok,.accept ⟨s,out,rfl,ok,h,after⟩⟩
      else none
    | .error e =>
      let ⟨code,reason⟩ ← (sqlstate e).attach
      return ⟨name,s,resolved,ok,.reject e code h reason (by
        intro cert
        have agree : s = cert.before := Option.some.inj cert.supplied
        rw [agree,cert.applied] at h
        contradiction)⟩
  else none

def Handler.issue (h : Handler cmd) : Option String :=
  match h.decision with
  | .reject _ code .. => some code
  | .accept .. => none

def Handler.before (h : Handler cmd) := h.state.languages.find? (·.name == h.name)
def Handler.after (h : Handler cmd) : Option HandlerContract.Language :=
  match h.decision with
  | .reject .. => none
  | .accept cert => cert.after.languages.find? (·.name == h.name)

def Handler.unchanged (h : Handler cmd) := h.before == h.after
def Handler.json (h : Handler cmd) := Json.mkObj [
  ("kind","language"),("name",toJson h.name),("before",toJson h.before),("after",toJson h.after)]

def Handler.fields (h : Handler cmd) : List (String × Json) :=
  match h.decision with
  | .reject .. => []
  | .accept cert => [("outputHandlerState",HandlerContract.reportState cert.after)]

end SQLean.InitialCatalog.InstalledLanguage
