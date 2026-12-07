import SQLean.CommentContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.CommentContract
open Advanced SelectContract
private def missing := unsupported "comment.catalog" "Supply consistent role and native object address inventories"
private def need (p : Prop) [Decidable p] (e : Failure) : Except Failure (PLift p) := if h : p then .ok ⟨h⟩ else .error e

def check (schema : Option SchemaContract.Context) (roles : Option RoleContract.Catalog) (state : Option State)
    (cmd : CommentOn) (fuel : Nat := 1024) : Except Failure (Certificate schema roles state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : schema, hr : roles, hi : state with
  | some sc,some rc,some s =>
    let ctx : RoleContract.State := ⟨sc,rc⟩
    let ⟨ok⟩ ← need (s.legal ctx = true) missing
    match bound : ctx.lookup s.actor, parsed : split cmd with
    | none,_ => throw missing
    | _,none => throw (invalid "comment.address" "Incorrectly qualified comment target")
    | some actor,some ref =>
      let ⟨closed⟩ ← need (ref.name ∈ s.closedNames) missing
      let ⟨db⟩ ← need (ref.database.all (· == s.database) = true) (invalid "comment.database" "Cross-database relation target")
      let ⟨access⟩ ← need (ref.schema.all s.usableSchemas.contains = true) (invalid "comment.namespace" "Missing or inaccessible namespace")
      match obj : resolved s cmd.kind ref with
      | none =>
        if dbOnly : cmd.kind = .database then
          return ⟨ctx,hs,hr,s,hi,ok,actor,bound,none,s,.missingDatabase dbOnly parsed closed obj,ok⟩
        throw (invalid "comment.missing" "The named object does not exist")
      | some target =>
        let ⟨kind⟩ ← need (correctKind cmd.kind target = true) (invalid "comment.kind" "The resolved object has the wrong relation kind")
        match found : position target ref.column with
        | none => throw (invalid "comment.column" "The column does not exist")
        | some addr =>
          match perm : authorized ctx actor target with
          | none => throw missing
          | some false => throw (invalid "comment.permission" "The current role cannot comment on this object")
          | some true =>
            let ⟨content⟩ ← need (cmd.text.all (fun v => !v.contains (Char.ofNat 0)) = true) (invalid "comment.text" "PostgreSQL text cannot contain NUL")
            let ⟨out⟩ ← need ((replace s addr cmd.text).legal ctx = true) missing
            return ⟨ctx,hs,hr,s,hi,ok,actor,bound,some addr,_,.write parsed closed db access obj kind found perm content,out⟩
  | _,_,_ => throw missing
end SQLean.CommentContract
