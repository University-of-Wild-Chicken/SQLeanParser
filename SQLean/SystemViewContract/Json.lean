import SQLean.SystemViewContract.Spec
import Lean.Data.Json

namespace SQLean.SystemViewContract
open Lean (Json toJson)

private def collation (d : Domain) : Json := toJson (d.collation.map (fun _ => "pg_catalog.C"))

private def domainJson (d : Domain) : Json :=
  let (builtin, modifier, checks) : String × Int × List String := match d with
    | .identifier => ("name",-1,[])
    | .cardinal => ("int4",-1,["CHECK ((VALUE >= 0))"])
    | .characterData => ("varchar",-1,[])
    | .yesNo => ("varchar",7,["CHECK (((VALUE)::text = ANY ((ARRAY['YES'::character varying, 'NO'::character varying])::text[])))"])
  Json.mkObj [("name",toJson d.name),("base",toJson builtin),("baseSchema",toJson "pg_catalog"),
    ("baseTypmod",toJson modifier),("notNull",toJson false),("typeKind",toJson "d"),("collation",collation d),
    ("constraints",toJson checks)]

private def viewJson (v : View) : Json :=
  let cols := v.fields.map fun (n,d) => Json.mkObj [("name",toJson n),("type",toJson d.name),
    ("typeSchema",toJson "information_schema"),("nullable",toJson true),("typmod",toJson (-1 : Int)),
    ("collation",collation d)]
  Json.mkObj [("name",toJson v.name),("kind",toJson "v"),("columns",toJson cols)]

def inventory : Json :=
  Json.mkObj [("schema",toJson "information_schema"),("serverMajor",toJson 16),
    ("domains",toJson ([.cardinal,.characterData,.identifier,.yesNo].map domainJson)),("views",toJson (views.map viewJson))]

def decode (source : String) : Except SelectContract.Failure Registry := do
  let doc ← (Json.parse source).mapError fun msg => SelectContract.Failure.invalid ⟨"system_view_snapshot",msg⟩
  let some j := (doc.getObjVal? "informationSchema").toOption
    | throw (.unsupported ⟨"system_view_snapshot", "Supply a captured informationSchema catalog snapshot"⟩)
  unless j == inventory do
    throw (.unsupported ⟨"system_view_snapshot", "System views or domains differ from the complete PostgreSQL 16 catalog profile"⟩)
  return .pg16

end SQLean.SystemViewContract
