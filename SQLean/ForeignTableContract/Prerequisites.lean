import SQLean.ForeignTableContract.Spec
import SQLean.ObjectPrerequisites

namespace SQLean.ForeignTableContract
open Advanced
open Lean (Json toJson)

structure Inspection (source : String) (cmd : Cmd) where
  context : ObjectPrerequisites.Compact source
  blocked : Bool
  checked : impossible cmd = blocked

def inspect? (source : String) (cmd : Cmd) : Option (Inspection source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source cmd) (bad : r.blocked = true) :
    ¬ Nonempty (Certificate foreignState input cmd) :=
  excludesMarkers (r.checked.trans bad)

private def create (ns : List Name) (guarded : Bool) (server : Name)
    (parents : List (List Name)) (part : Bool) : List (String × Json) :=
  [("action",toJson "create"), ("target",toJson ns), ("server",toJson server),
   ("ifNotExists",toJson guarded), ("parents",toJson parents), ("partition",toJson part)]

private def describe : Cmd → List (String × Json)
  | .create ns n guard _ server _ => create (ns.toList ++ [n]) guard server [] false
  | .define w =>
    match w.origin with
    | .ordinary ps => create w.target.path w.guarded w.server (ps.map (·.path)) false
    | .partition p _ => create w.target.path w.guarded w.server [p.path] true
  | .importSchema remote _ server dest opts =>
    [("action",toJson "import"), ("target",toJson [dest]), ("server",toJson server),
     ("remote",toJson remote), ("options",toJson (opts.map Prod.fst))]

def Inspection.json (r : Inspection source cmd) : Json :=
  Json.mkObj <| describe cmd ++ [
    ("kind",toJson "foreign-table-prerequisites"), ("stage",toJson "catalog-check"),
    ("status",toJson (if r.blocked then "invalid" else "unsupported")),
    ("resolution",toJson (if r.blocked then "bound" else "lookup")),
    ("obligations",Lean.Json.arr #[
      Json.mkObj [("field",toJson "foreignState"),("type",toJson "ForeignContract.State")],
      Json.mkObj [("field",toJson "foreignTableState"),("type",toJson "ForeignTableContract.State")]])]

end SQLean.ForeignTableContract
