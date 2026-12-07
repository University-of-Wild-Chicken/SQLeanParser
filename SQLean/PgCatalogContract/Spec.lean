import SQLean.PgCatalogContract.Inventory

/-! Read-only binding over complete stock relation rows and the effective visibility snapshot. -/
namespace SQLean.PgCatalogContract
open Advanced SelectContract

def profileName := "sqlean-pg16-system-catalog-v0.1"

private def stockName (name : Name) := relations.any fun r => r.name == name

/- An explicit pg_catalog reference ignores the caller's unqualified table names.
Within a WITH, unqualified CTEs shadow physical sources. -/
mutual
  private def fromTarget (app : Catalog) (ctes : List Name) : Nat → From → Bool
    | 0, _ => false
    | fuel + 1, source => match source with
      | .decorated base _ _ => fromTarget app ctes fuel base
      | .table name _ _ schema => stockName name && (schema == some "pg_catalog" ||
          (schema.isNone && !ctes.contains name && !app.any (fun t => t.matchesReference name none)))
      | .functionTable .. | .xmlTable .. => false
      | .rangeFunction .. => false
      | .join _ l r _ => fromTarget app ctes fuel l || fromTarget app ctes fuel r
      | .derived q .. | .derivedAnonymous q .. => queryTarget app ctes fuel q

  private def queryTarget (app : Catalog) (outerCTEs : List Name) : Nat → Advanced.Query → Bool
    | 0, _ => false
    | fuel + 1, q =>
      let ctes := outerCTEs ++ q.ctes.map (·.name)
      q.ctes.zipIdx.any (fun (cte, index) =>
        let before := if q.recursive then ctes else outerCTEs ++ (q.ctes.take index).map (·.name)
        queryTarget app before fuel cte.query) || match q.body with
      | .namedWindows s _ _ => queryTarget app ctes fuel {body := .select s}
      | .fetchWithTies q => queryTarget app ctes fuel q
      | .set _ _ l r => queryTarget app ctes fuel l || queryTarget app ctes fuel r
      | .values _ => false
      | .select s =>
        s.source.any (fromTarget app ctes fuel) || s.items.any (fun
          | .expression (.exists child) _ | .expression (.scalarQuery child) _ => queryTarget app ctes fuel child
          | _ => false)
end

def handles (app : Catalog) (q : Advanced.Query) := queryTarget app [] 1024 q

def compatible (registry : Registry) (app : Catalog) := app.all fun table =>
  !(stockName table.name && table.schema == some "pg_catalog") &&
  !(table.exposeUnqualified && registry.visible.any (fun r => r.name == table.name))

/-- Only the three complete registered relations and a query's own CTEs can
supply a binding to this derivation. An application relation is never replaced
by a stock relation if application metadata exposes the same basename. -/
structure Certificate (profile : Profile) (registry : Registry) (app : Catalog)
    (params : ParameterEnv) (q : Advanced.Query) where
  output : List OutputColumn
  visibility : compatible registry app = true
  valid : SelectValid profile registry.catalog params q output

end SQLean.PgCatalogContract
