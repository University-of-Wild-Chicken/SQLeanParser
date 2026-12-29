import SQLean.SecurityLabelContract.Checker
import SQLean.CatalogObjectContract.Spec
import SQLean.RenameContract.Checker

namespace SQLean.CatalogObjectContract
open Advanced SelectContract
open Lean (Json toJson fromJson? ToJson FromJson)
deriving instance FromJson, ToJson for TypePair
deriving instance FromJson, ToJson for Membership
deriving instance FromJson, ToJson for Description
deriving instance FromJson, ToJson for State
deriving instance ToJson for Output

def decode (source : String) : Except String (Option State) := do
  let some obj := (← (← Json.parse source).getObj?).get? "catalogObjects" | return none
  let s : State ← fromJson? obj
  unless toJson s == obj do throw "Unexpected object address inventory fields"
  return some s

private def missing := unsupported "object_address.catalog" "Supply closed object names, OIDs, ownership and current catalog entries"
private def failure : RenameContract.Issue → Failure
  | .outside => missing
  | .sql code => invalid ("postgresql." ++ code) "The PostgreSQL object address or dependency precondition failed"

private def write (s : State) : (cmd : CatalogObjectCommand) →
    Except Failure ((addr : Address) × {out // Transition s cmd addr out})
  | .comment t v => do
    match h : resolve s t with
    | .error e => throw (failure e)
    | .ok b =>
      if auth : b.authorized then
        if text : v.all (fun value => !value.contains (Char.ofNat 0)) then
          return ⟨b.address,_,.comment h auth text⟩
        else throw (invalid "comment.text" "A PostgreSQL comment cannot contain NUL")
      else throw (failure (.sql "42501"))
  | .extensionMember n add t => do
    match he : ObjectOwnerContract.lookup s.inventory.owners "pg_extension" false [n] (fun _ => true) with
    | none => if s.closedNames.contains ("pg_extension",n) then throw (failure (.sql "42704")) else throw missing
    | some e =>
      if owner : owns s e then
        match h : resolve s t with
        | .error err => throw (failure err)
        | .ok b =>
          if auth : b.authorized then
            match updated : changeMembership s b.address e.oid add with
            | .error err => throw (failure err)
            | .ok out => return ⟨b.address,out,.member he owner h auth updated⟩
          else throw (failure (.sql "42501"))
      else throw (failure (.sql "42501"))

def check (snapshot : Option State) (cmd : CatalogObjectCommand) (fuel : Nat := 1024) (early : Bool := true) :
    Except Failure (Certificate snapshot cmd) := do
  if fuel = 0 then throw exhausted
  match action : actionError cmd with
  | some code => throw (failure (.sql code))
  | none =>
    match hs : snapshot with
    | none =>
      if early then
        if let .comment (.largeObject token) _ := cmd then
          if let .error e := largeObjectOid token then throw (failure e)
      throw missing
    | some s =>
      if wf : legal s then
        let ⟨addr,out,proof⟩ ← write s cmd
        if post : legal {s with descriptions := out.descriptions, membership := out.membership} then
          return ⟨s,hs,wf,action,addr,out,proof,post⟩
        throw (invalid "object_address.catalog" "Inconsistent successor catalog")
      throw (invalid "object_address.catalog" "Inconsistent object address inventory")

end SQLean.CatalogObjectContract
