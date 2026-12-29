import SQLean.ForeignTableContract.Prerequisites
import SQLean.InitialCatalog.Foreign
import SQLean.IndexContract.Lookup

/-! Foreign table and schema import admission with no registered
server. In particular, IF NOT EXISTS may bypass binding the server
when the target is already present. -/
namespace SQLean.ForeignTableContract.ServerLookup
open Advanced
open Lean (Json toJson)

private theorem next {x : DefinitionResult α} {k : α → DefinitionResult β}
    (h : (x >>= k) = .ok z) : ∃ y, x = .ok y ∧ k y = .ok z := by
  cases x with
  | error => contradiction
  | ok v => exact ⟨v,rfl,h⟩

theorem needsServer {f : ForeignContract.State} {s : State}
    (plain : ∀ w, writtenDefinition cmd = some w → w.origin = .ordinary [])
    (vacant : s.names.relations = [])  (noneRegistered : f.servers = []) :
    ¬ Transition f s cmd after := by
  intro ok
  cases ok with
  | importSchema found _ _ _ _ _ _ _ _ _ => simp [serverFor, noneRegistered] at found
  | @definition _ w _ written ok =>
    unfold define at ok
    obtain ⟨_,_,ok⟩ := next ok
    obtain ⟨⟨dest,n⟩,_,ok⟩ := next ok
    obtain ⟨_,_,ok⟩ := next ok
    simp only [vacant,List.contains_nil,Bool.false_eq_true,ite_false] at ok
    obtain ⟨_,_,ok⟩ := next ok
    by_cases forbid : w.elements.any forbiddenElement = true
    · rw [ite_eq_left forbid] at ok
      contradiction
    rw [ite_eq_right forbid] at ok
    simp only [plain w written] at ok
    obtain ⟨_,_,ok⟩ := next ok
    obtain ⟨_,_,ok⟩ := next ok
    simp [serverFor,noneRegistered] at ok

def conditions := [
  "PostgreSQL 16.15, postgres as sqlean_test. Stock schemas, types, operators, collations and default search path. No foreign servers, other user relations, temporary objects, hooks or concurrent changes.",
  "The target is free even for IF NOT EXISTS. Creation analyzes the local declaration first. Import needs a server before any remote access."]

structure Report where
  issue : SelectContract.Diagnostic
  json : Json

def inspect? (schema : String) (statement : Advanced.Statement) : Option Report := do
  guard (IndexContract.Lookup.compact schema)
  let .ok obj := Json.parse schema >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  let .foreignTable cmd := statement | none
  let .rejected state _ ← InitialCatalog.Foreign.refuteTable? cmd
  let (source,server) ← match cmd with
    | .importSchema remote _ srv _ _ => pure (some remote,srv)
    | _ => do
      let written ← writtenDefinition cmd
      guard (written.origin == .ordinary [] && (written.target.path matches [_] | ["public",_] | ["pg_temp",_]))
      pure (none,written.server)
  guard (state == "42704")
  return ⟨⟨"postgresql.42704","Foreign table analysis requires an object absent from the projected catalog"⟩,
    Json.mkObj [("server",toJson server),("servers",.arr #[]),("remoteSchema",toJson source),
      ("remoteAccess",.bool false),("sqlstate",toJson state)]⟩

end SQLean.ForeignTableContract.ServerLookup
