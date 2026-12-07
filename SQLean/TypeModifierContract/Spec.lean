import SQLean.ConversionContract.Spec
import SQLean.NominalContract.Spec
import SQLean.DDLContract.Spec

namespace SQLean.TypeModifierContract
open Advanced SelectContract
abbrev Issue := ConversionContract.LookupIssue
abbrev Result := ConversionContract.Lookup

def profileName := "sqlean-pg16-type-modifiers-v0.1"

private def builtin (name : Name) : Option TypeName :=
  match name with
  | "numeric" => some .numeric | "bpchar" => some .char | "varchar" => some .varchar
  | "bit" => some .bit | "varbit" => some .varbit | "time" => some .time
  | "timetz" => some .timeTZ | "timestamp" => some .timestamp | "timestamptz" => some .timestampTZ
  | "interval" => some .interval | "date" => some .date | "text" => some .text
  | "json" => some .json | "jsonb" => some .jsonb | "bytea" => some .bytea
  | "uuid" => some .uuid | "name" => some .name | n => TypeName.catalogAlias? n

/-- Name resolution precedes typmodin. A declared enum has no modifier input
function. Certifying an absent name requires all consulted namespaces to be closed. -/
private def base (snapshot : Option NominalContract.Snapshot) (t : TypeName) : Result TypeName := do
  let .named ns n := t | return t
  let path := ns.map List.singleton |>.getD (snapshot.map (·.searchPath) |>.getD ["pg_catalog"])
  for schema in path do
    if schema == "pg_catalog" then
      if let some standard := builtin n then return standard
    if let some s := snapshot then
      if s.enums.any (·.id == ⟨schema,n⟩) then throw (.sql "42601")
      if s.otherTypes.contains ⟨schema,n⟩ then throw .outside
  if let some s := snapshot then
    if path.all s.closedNamespaces.contains then throw (.sql "42704")
  throw .outside

/-- A stock type's typmodin first receives literal or single-name inputs as
C strings and then parses its integer vector. Expression nodes are rejected. -/
private def inputInt (e : Advanced.Expr) : Result Int := do
  match e with
  | .literal (.int n) => return n
  | .unary .neg (.literal (.int n)) => return -(Int.ofNat n)
  | .literal (.text raw) | .column none raw none | .decimal raw =>
    let text := raw.trimAscii.toString
    if let some n := text.toInt? then return n
    if text.startsWith "+" then
      if let some n := (text.drop 1).toString.toNat? then return n
    if text.contains '_' || text.toLower.startsWith "0x" || text.toLower.startsWith "0b" ||
        text.toLower.startsWith "0o" then throw .outside
    throw (.sql "22P02")
  | .literal (.bool _) | .null | .binary .. | .call .. | .cast .. | .parameter .. | .column .. | .scalarQuery .. =>
    throw (.sql "42601")
  | _ => throw .outside

def declaration (snapshot : Option NominalContract.Snapshot) (t : ObjectTypeName)
    (args : List Advanced.Expr) : Result DataType := do
  let head ← base snapshot t.base.name
  let some (some ns,name) := ConversionContract.typeName head | throw .outside
  unless ns == "pg_catalog" do throw .outside
  if !["numeric","bpchar","varchar","bit","varbit","time","timetz","timestamp","timestamptz","interval"].contains name then
    throw (.sql "42601")
  let values ← args.mapM inputInt
  unless values.all (fun n => -2147483648 ≤ n && n ≤ 2147483647) do throw (.sql "22003")
  let canonical : DataType ← match head,values with
    | .numeric,[p] => do
      unless 1 ≤ p && p ≤ 1000 do throw (.sql "22023")
      pure ⟨.numeric,[p.toNat]⟩
    | .numeric,[p,s] => do
      unless 1 ≤ p && p ≤ 1000 && -1000 ≤ s && s ≤ 1000 do throw (.sql "22023")
      if s < 0 then pure ⟨.negativeScaleNumeric p.toNat s.natAbs,[]⟩ else pure ⟨.numeric,[p.toNat,s.toNat]⟩
    | .varchar,[n] | .char,[n] => do
      unless 1 ≤ n && n ≤ 10485760 do throw (.sql "22023")
      pure ⟨head,[n.toNat]⟩
    | .bit,[n] | .varbit,[n] => do
      unless 1 ≤ n && n ≤ 83886080 do throw (.sql "22023")
      pure ⟨head,[n.toNat]⟩
    | .time,[p] | .timeTZ,[p] | .timestamp,[p] | .timestampTZ,[p] | .interval,[p] => do
      unless 0 ≤ p do throw (.sql "22023")
      pure ⟨head,[min 6 p.toNat]⟩
    | _,_ => throw (.sql "22023")
  return {t with base := canonical}.lookupType

private def returning? : PgScalarForm → Option JsonReturning
  | .jsonConstruct (.array _ _ r) | .jsonConstruct (.object _ _ _ r) | .jsonArrayQuery _ r
  | .jsonAggregate (.array _ _ _ r) | .jsonAggregate (.object _ _ _ _ r) => r
  | _ => none

private def withReturning (form : PgScalarForm) (r : JsonReturning) : PgScalarForm := match form with
  | .jsonConstruct (.array fs n _) => .jsonConstruct (.array fs n r)
  | .jsonConstruct (.object fs n k _) => .jsonConstruct (.object fs n k r)
  | .jsonArrayQuery f _ => .jsonArrayQuery f r
  | .jsonAggregate (.array f o n _) => .jsonAggregate (.array f o n r)
  | .jsonAggregate (.object p f n k _) => .jsonAggregate (.object p f n k r)
  | other => other

private def modifiedProjection : Advanced.SelectItem → Bool
  | .expression (.pgScalar (.modifiedCast ..) _) _ => true
  | .expression (.pgScalar form _) _ => ((returning? form).bind (·.written)).isSome
  | _ => false

def appliesQuery (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s => s.items.any modifiedProjection || (match s.source with
      | some (.xmlTable spec ..) => spec.columns.any (fun c => c matches .modified ..)
      | _ => false)
  | _ => false

private def resolveReturning (snap : Option NominalContract.Snapshot) (form : PgScalarForm)
    (args : List Advanced.Expr) : Result Advanced.Expr := do
  let some r := returning? form | throw .outside
  let some (target,count) := r.written | throw .outside
  unless args.length == form.arity && count > 0 && count ≤ args.length do throw .outside
  let atModifier := args.length - count
  let inputs := args.take atModifier
  let type ← match declaration snap target (args.drop atModifier) with
    | .ok type => pure type
    | .error issue =>
      -- Input analysis can raise an earlier error for a column, query, or nonliteral value.
      unless (form matches .jsonConstruct _) && inputs.all (fun e => e matches .literal _ | .null) do throw .outside
      throw issue
  return .pgScalar (withReturning form {r with type, written := none}) inputs

private def xmlColumnTypes (snap : Option NominalContract.Snapshot) :
    List XmlTableColumn → List Advanced.Expr → Result (List XmlTableColumn × List Advanced.Expr)
  | [], [] => .ok ([],[])
  | [], _ => .error .outside
  | col :: cols, args => do
    unless col.arity ≤ args.length do throw .outside
    let (c, values) ← match col with
      | .modified n target count opts => do
        let t ← declaration snap target (args.take count)
        pure (XmlTableColumn.value n t opts, (args.take col.arity).drop count)
      | other => pure (other,args.take col.arity)
    let (cs,rest) ← xmlColumnTypes snap cols (args.drop col.arity)
    return (c :: cs, values ++ rest)

def query (snapshot : Option NominalContract.Snapshot) (q : Advanced.Query) : Result Advanced.Query := do
  let .select s := q.body | throw .outside
  unless q.ctes.isEmpty do throw .outside
  if let some (.xmlTable spec args alias names lateral) := s.source then
    -- The sole top-level range item has no preceding relation namespace.
    if spec.namespaces.isEmpty && (args.take 2 matches [.literal (.text _), .column none _ none]) then
      throw (.sql "42703")
    let n := spec.namespaces.length + 2
    let (cols,values) ← match xmlColumnTypes snapshot spec.columns (args.drop n) with
      | .ok pair => pure pair
      | .error issue =>
        -- The path and document are transformed before the first column type.
        unless spec.namespaces.isEmpty && spec.columns.length == 1 &&
          (args.take 2 matches [.literal (.text _), .pgScalar (.xml (.parse ..)) [.literal (.text _)]] ) do throw .outside
        throw issue
    return {q with body := .select {s with source := some (.xmlTable {spec with columns := cols}
      (args.take n ++ values) alias names lateral)}}
  unless s.source.isNone && s.whereClause.isNone && s.groupBy.isEmpty && s.having.isNone &&
      q.orderBy.isEmpty && !s.distinct && s.distinctOn.isEmpty && q.limit.isNone && q.offset.isNone &&
      q.locking.isEmpty do throw .outside
  let [.expression (.pgScalar form args) alias] := s.items | throw .outside
  let value ← match form,args with
    | .modifiedCast target count, arg :: modifiers => do
      unless count == modifiers.length do throw .outside
      let declared ← declaration snapshot target modifiers
      unless arg matches .null | .literal (.int _) | .literal (.bool _) | .decimal _ | .parameter _ do throw .outside
      pure (Advanced.Expr.cast arg declared)
    | _,_ => resolveReturning snapshot form args
  return {q with body := .select {s with items := [.expression value alias]}}

def appliesTable (c : CreateTable) := c.options.declarations.any (fun e => e matches .modifiedColumn ..)

def table (snapshot : Option NominalContract.Snapshot) (catalog : Catalog) (c : CreateTable) : Result CreateTable := do
  unless c.schema.isNone && c.options.origin == .ordinary && catalog.all (fun t => t.schema.isNone && t.exposeUnqualified) &&
      {c.options with declarations := []} == ({} : CreateTableOptions) do throw .outside
  let skip := c.ifNotExists && !(DDLContract.exposed catalog c.name).isEmpty
  let cols ← c.options.declarations.mapM fun
    | .column col [] => pure col
    | .modifiedColumn col target args [] => do
      let type ← if skip then pure col.type else declaration snapshot target args
      pure {col with type}
    | _ => throw .outside
  return {c with columns := cols, options := {}}

structure QueryCertificate (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv)
    (snap : Option NominalContract.Snapshot) (q : Advanced.Query) where
  normalized : Advanced.Query
  soundCatalog : ∀ s ∈ snap, NominalContract.WellFormed s
  projection : query snap q = .ok normalized
  checked : SelectContract.Certificate p c ps normalized

structure TableCertificate (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv)
    (snap : Option NominalContract.Snapshot) (t : CreateTable) where
  normalized : CreateTable
  soundCatalog : ∀ s ∈ snap, NominalContract.WellFormed s
  projection : table snap c t = .ok normalized
  checked : DDLContract.Certificate p c ps (.createTable normalized)

theorem no_query_of_modifier_error (h : query snap q = .error e) :
    ¬ Nonempty (QueryCertificate p c ps snap q) := by
  rintro ⟨cert⟩
  have eq := cert.projection
  rw [h] at eq
  contradiction

theorem no_table_of_modifier_error (h : table snap c t = .error e) :
    ¬ Nonempty (TableCertificate p c ps snap t) := by
  rintro ⟨cert⟩
  have eq := cert.projection
  rw [h] at eq
  contradiction

end SQLean.TypeModifierContract
