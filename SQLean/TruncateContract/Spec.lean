import SQLean.SelectContract.Spec

/-! Static TRUNCATE analysis under a closed snapshot of ordinary user tables.
No foreign keys, partition or inheritance edges, or additional namespace objects
are represented. RESTART IDENTITY describes the requested mode. Sequence
values, permissions, triggers, row contents, and execution remain external. -/
namespace SQLean.TruncateContract
open Advanced SelectContract

def profileName := "sqlean-pg16-truncate-v0.1"

def ordinaryNamespace (schema : Option Name) : Bool :=
  schema.all (fun n => !n.startsWith "pg_" && n != "information_schema")

/-- In a standalone snapshot the three inheritance spellings resolve to the
same table. Per-occurrence binding is retained, including repeated identities. -/
inductive Bindings (catalog : Catalog) : List TruncateTarget → List RelationIdentity → Prop where
  | nil : Bindings catalog [] []
  | cons (localDatabase : target.database = none)
      (userNamespace : ordinaryNamespace target.schema = true)
      (resolved : catalog.filter (fun t => t.matchesReference target.name target.schema) = [table])
      (ordinary : ordinaryNamespace table.schema = true)
      (tail : Bindings catalog targets ids) :
      Bindings catalog (target :: targets) (table.identity :: ids)

/-- Under the standalone-table assumptions, CASCADE adds no relations and
RESTRICT finds no referencing relations. PG ignores repeated physical targets.
TRUNCATE returns no columns and leaves the logical table definitions unchanged. -/
inductive Valid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (command : TruncateTable) : List RelationIdentity → List OutputColumn → Catalog → Prop where
  | truncate (wellFormed : WellFormedEnvironment catalog params)
      (collations : CollationEnvironment profile catalog) (supported : SupportedEnvironment catalog params)
      (bindings : Bindings catalog (command.first :: command.rest) ids) :
      Valid profile catalog params command ids.eraseDups [] catalog

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (command : TruncateTable) where
  targets : List RelationIdentity
  valid : Valid profile catalog params command targets [] catalog

end SQLean.TruncateContract
