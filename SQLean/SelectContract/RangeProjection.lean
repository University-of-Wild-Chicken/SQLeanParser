import SQLean.SelectContract.Descriptor.Checker
import SQLean.IndexContract.Lookup
import SQLean.RenderContract.Admissibility
import SQLean.AdvancedPretty

/-! Conditional projections of a positional function in FROM. The registry
contains effective declarations, never expressions or expected query outputs.
The ordinary SELECT judgment still checks the arguments, the call-site
RECORD descriptor, scope, aliases, ordinality and the complete projection. -/
namespace SQLean.SelectContract.RangeProjection
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-range-projection-v0.1"

def conditions := [
  "The named function resolves to the reported public declaration at these argument types. Require the stated result layout, set property and unshadowed positional binding without defaults, variadics or competing overloads.",
  "Use PostgreSQL 16.15 stock type, cast, operator, collation and other function bindings with a stable search path and no parser hooks.",
  "This certifies analysis and output columns. Permissions, execution, embedded strings, returned rows and remote resources remain external."]

structure Declaration where
  origin : String
  returnsSet : Bool
  entry : EffectiveTableFunction
  deriving Inhabited

private def record (origin name : String) (inputs : List ScalarType) : Declaration :=
  ⟨origin,true,⟨"public",name,true,inputs.map ScalarType.dataType,.record⟩⟩

private def scalar (origin name : String) (inputs : List ScalarType) (t : ScalarType)
    (many := false) : Declaration :=
  ⟨origin,many,⟨"public",name,true,inputs.map ScalarType.dataType,.scalar t.dataType none⟩⟩

private def columns (origin name : String) (inputs : List ScalarType)
    (fields : List (Name × ScalarType)) (many := false) : Declaration :=
  let cs := fields.map fun (n,t) => (⟨n,⟨t.dataType,false,false,[]⟩,none,0⟩ : FunctionResultColumn)
  ⟨origin,many,⟨"public",name,true,inputs.map ScalarType.dataType,.composite cs⟩⟩

private def cross (n : Nat) : Declaration :=
  let fields := "row_name" :: (List.range n).map (fun i => "category_" ++ toString (i+1))
  columns "tablefunc" ("crosstab" ++ toString n) [.text] (fields.map (·,.text)) true

/-- The declaration is an obligation on a completion. None of these
objects is assumed present in the initial database. -/
def declarations : List Declaration :=
  [scalar "test_regex" "test_regex" [.text,.text,.text] (.array .text) true,
   columns "test_predtest" "test_predtest" [.text]
     (["strong_implied_by","weak_implied_by","strong_refuted_by","weak_refuted_by",
       "s_i_holds","w_i_holds","s_r_holds","w_r_holds"].map (·,.bool)),
   columns "stats_ext.sql" "check_estimated_rows" [.text] [("estimated",.int32),("actual",.int32)] true,
   columns "postgres_fdw" "postgres_fdw_get_connections" [] [("server_name",.text),("valid",.bool)] true,
   scalar "postgres_fdw" "postgres_fdw_disconnect" [.text] .bool,
   scalar "postgres_fdw" "postgres_fdw_disconnect_all" [] .bool,
   columns "pageinspect" "heap_tuple_infomask_flags" [.int32,.int32]
     [("raw_flags",.array .text),("combined_flags",.array .text)],
   columns "pg_buffercache" "pg_buffercache_summary" []
     [("buffers_used",.int32),("buffers_unused",.int32),("buffers_dirty",.int32),
      ("buffers_pinned",.int32),("usagecount_avg",.doublePrecision)],
   columns "pg_buffercache" "pg_buffercache_usage_counts" []
     [("usage_count",.int32),("buffers",.int32),("dirty",.int32),("pinned",.int32)] true,
   columns "pgstattuple" "pgstattuple" [.text]
     [("table_len",.int64),("tuple_count",.int64),("tuple_len",.int64),("tuple_percent",.doublePrecision),
      ("dead_tuple_count",.int64),("dead_tuple_len",.int64),("dead_tuple_percent",.doublePrecision),
      ("free_space",.int64),("free_percent",.doublePrecision)],
   columns "pgstattuple" "pgstatindex" [.text]
     [("version",.int32),("tree_level",.int32),("index_size",.int64),("root_block_no",.int64),
      ("internal_pages",.int64),("leaf_pages",.int64),("empty_pages",.int64),("deleted_pages",.int64),
      ("avg_leaf_density",.doublePrecision),("leaf_fragmentation",.doublePrecision)],
   record "xml2" "xpath_table" [.text,.text,.text,.text,.text],
   cross 2,cross 3,cross 4,
   record "tablefunc" "crosstab" [.text],
   record "tablefunc" "crosstab" [.text,.int32],
   record "tablefunc" "crosstab" [.text,.text],
   record "tablefunc" "connectby" [.text,.text,.text,.text,.int32],
   record "tablefunc" "connectby" [.text,.text,.text,.text,.int32,.text],
   record "tablefunc" "connectby" [.text,.text,.text,.text,.text,.int32],
   record "tablefunc" "connectby" [.text,.text,.text,.text,.text,.int32,.text],
   columns "dblink" "dblink_get_pkey" [.text] [("position",.int32),("colname",.text)] true,
   scalar "dblink" "dblink_send_query" [.text,.text] .int32,
   record "dblink" "dblink" [.text],record "dblink" "dblink" [.text,.bool],
   record "dblink" "dblink" [.text,.text],record "dblink" "dblink" [.text,.text,.bool],
   record "dblink" "dblink_fetch" [.text,.int32],record "dblink" "dblink_fetch" [.text,.int32,.bool],
   record "dblink" "dblink_fetch" [.text,.text,.int32],record "dblink" "dblink_fetch" [.text,.text,.int32,.bool],
   record "dblink" "dblink_get_result" [.text],record "dblink" "dblink_get_result" [.text,.bool]] ++
  [[],[ScalarType.text]].map fun args => columns "dblink" "dblink_get_notify" args
    [("notify_name",.text),("be_pid",.int32),("extra",.text)] true

structure Request where
  path : List Name
  actual : List ExprType

def request? (q : Advanced.Query) : Option Request := do
  let .select s := q.body | none
  let some fromItem := s.source | none
  let expr ← match fromItem with
    | .rangeFunction e .. => some e
    | .functionTable spec [e] => if spec.hasModifiers then none else some e
    | _ => none
  let .call path args := expr | none
  guard (q.ctes.isEmpty && q.locking.isEmpty)
  let types ← (checkExprList 1024 [] .empty args).toOption
  return ⟨path,types.types⟩

def accepts (r : Request) (f : EffectiveTableFunction) : Bool :=
  (f.inputs.mapM concreteType).any (positionalTableInputs r.actual)

def candidates (p : Profile) (r : Request) :=
  (visibleTableFunctions p r.path).filter (accepts r)

def project (p : Profile) (r : Request) : Profile :=
  {tableFunctions := candidates p r}

def inventory : Profile := {tableFunctions := declarations.map Declaration.entry}

structure Certificate (src : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact src = true
  empty : decodeCatalogJson src = .ok []
  request : Request
  site : request? q = some request
  declaration : Declaration
  listed : declaration ∈ declarations
  unique : candidates inventory request = [declaration.entry]
  analysis : Descriptor.Certificate (project inventory request) [] [] q

/-- Only the visible overloads compatible with the analyzed inputs matter.
Transport the query judgment to a matching projection of a supplied inventory. -/
theorem Certificate.transfer (c : Certificate src q) (p : Profile)
    (resolved : candidates p c.request = [c.declaration.entry]) :
    Descriptor.Valid (project p c.request) [] [] q c.analysis.output := by
  have same : project p c.request = project inventory c.request := by
    unfold project
    rw [resolved,c.unique]
  rw [same]
  exact c.analysis.valid

theorem Certificate.excludesMissing (c : Certificate src q) (p : Profile)
    (absent : c.declaration.entry ∉ visibleTableFunctions p c.request.path) :
    candidates p c.request ≠ [c.declaration.entry] := by
  intro eq
  have h : c.declaration.entry ∈ candidates p c.request := by rw [eq]; simp
  exact absent (List.mem_filter.mp h).1

def check? (src : String) (q : Advanced.Query) : Option (Certificate src q) := do
  if compact : IndexContract.Lookup.compact src then
    match empty : decodeCatalogJson src with
    | .ok [] =>
      match site : request? q with
      | some req =>
        match unique : candidates inventory req with
        | [f] =>
          let some decl := declarations.attach.find? (fun d => d.val.entry == f) | none
          if eq : f = decl.val.entry then
            let _ ← (RenderContract.inspectQuery q).toOption
            let checked ← (Descriptor.check (project inventory req) [] [] q 1024).toOption
            return ⟨compact,empty,req,site,decl.val,decl.property,eq ▸ unique,checked⟩
          none
        | _ => none
      | none => none
    | _ => none
  none

private def resultJson : TableFunctionResult → Json
  | .record => Json.mkObj [("kind","record")]
  | .scalar t _ => Json.mkObj [("kind","scalar"),("type",toJson t.toSql)]
  | .composite fields => Json.mkObj [("kind","composite"),("columns",toJson (fields.map fun c =>
      Json.mkObj [("name",toJson c.name),("type",toJson c.type.base.toSql)]))]

def Certificate.json (c : Certificate src q) : Json :=
  let f := c.declaration.entry
  let binding := Json.mkObj [("schema",toJson f.schema),("name",toJson f.name),
    ("exposeUnqualified",toJson f.exposeUnqualified),("inputs",toJson (f.inputs.map DataType.toSql)),
    ("result",resultJson f.result)]
  Json.mkObj [("kind","select-range-projection"),("status","valid"),("path",toJson c.request.path),
    ("origin",toJson c.declaration.origin),("returnsSet",toJson c.declaration.returnsSet),
    ("requiredCatalog","tableFunctions"),("binding",binding),("conditions",toJson conditions)]

end SQLean.SelectContract.RangeProjection
