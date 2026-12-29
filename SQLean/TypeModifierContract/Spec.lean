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
private def inputText (e : Advanced.Expr) : Result String := do
  match e with
  | .literal (.int n) => return toString n
  | .unary .neg (.literal (.int n)) => return "-" ++ toString n
  | .literal (.text raw) | .column none raw none | .decimal raw => return raw
  | .literal (.bool _) | .null | .binary .. | .call .. | .cast .. | .parameter ..
  | .column .. | .scalarQuery .. | .setToDefault => throw (.sql "42601")
  | _ => throw .outside

/-- typenameTypeMod builds the entire cstring vector before invoking the
input procedure. Then each int32 conversion, including its range check,
precedes the next argument. -/
def integerArguments (args : List Advanced.Expr) : Result (List Int) := do
  let words ← args.mapM inputText
  words.mapM fun raw => (LiteralInput.integerValue raw 32).mapError .sql

def declaration (snapshot : Option NominalContract.Snapshot) (t : ObjectTypeName)
    (args : List Advanced.Expr) : Result DataType := do
  let head ← base snapshot t.base.name
  let some (some ns,name) := ConversionContract.typeName head | throw .outside
  unless ns == "pg_catalog" do throw .outside
  if !["numeric","bpchar","varchar","bit","varbit","time","timetz","timestamp","timestamptz","interval"].contains name then
    throw (.sql "42601")
  let values ← integerArguments args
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
  | .expression (.pgScalar (.modifiedCast ..) _) _
  | .expression (.pgScalar (.modifiedTreat ..) _) _
  | .expression (.pgScalar (.xml (.modifiedSerialize ..)) _) _ => true
  | .expression (.pgScalar form _) _ => ((returning? form).bind (·.written)).isSome
  | _ => false

def appliesQuery (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s => s.items.any modifiedProjection || (match s.source with
      | some (.xmlTable spec ..) => spec.columns.any (fun c => c matches .modified ..)
      | some (.functionTable spec _) => spec.hasModifiers
      | _ => false)
  | _ => false

/-- SETOF is part of Typename even where the surrounding operation
uses only a scalar or array OID. Resolve any written modifiers first. -/
private def writtenDeclaration (snapshot : Option NominalContract.Snapshot)
    (t : ObjectTypeName) (args : List Advanced.Expr) : Result DataType := do
  unless args.isEmpty do return ← declaration snapshot t args
  unless t.setOf && !(t.base.name matches .named ..) &&
      decide (DataTypeWellFormed t.lookupType) do throw .outside
  return t.lookupType

private def resolveReturning (snap : Option NominalContract.Snapshot) (form : PgScalarForm)
    (args : List Advanced.Expr) : Result Advanced.Expr := do
  let some r := returning? form | throw .outside
  let some (target,count) := r.written | throw .outside
  unless args.length == form.arity && count ≤ args.length do throw .outside
  let atModifier := args.length - count
  let inputs := args.take atModifier
  let type ← match writtenDeclaration snap target (args.drop atModifier) with
    | .ok type => pure type
    | .error issue =>
      -- Input analysis can raise an earlier error for a column, query, or nonliteral value.
      unless (form matches .jsonConstruct _) && inputs.all (fun e => e matches .literal _ | .null) do throw .outside
      throw issue
  if target.setOf then
    unless (form matches .jsonConstruct _) && inputs.all (fun e => e matches .literal _ | .null) do throw .outside
    throw (.sql "0A000")
  return .pgScalar (withReturning form {r with type, written := none}) inputs

private def xmlColumnTypes (snap : Option NominalContract.Snapshot) :
    List XmlTableColumn → List Advanced.Expr → Result (List XmlTableColumn × List Advanced.Expr)
  | [], [] => .ok ([],[])
  | [], _ => .error .outside
  | col :: cols, args => do
    unless col.arity ≤ args.length do throw .outside
    let (c, values) ← match col with
      | .modified n target count opts => do
        if target.setOf then throw (.sql "42P16")
        let t ← declaration snap target (args.take count)
        pure (XmlTableColumn.value n t opts, (args.take col.arity).drop count)
      | other => pure (other,args.take col.arity)
    let (cs,rest) ← xmlColumnTypes snap cols (args.drop col.arity)
    return (c :: cs, values ++ rest)

private def resultTypes (snap : Option NominalContract.Snapshot) :
    List FunctionResultColumn → List Advanced.Expr → Result (List FunctionResultColumn)
  | [], [] => .ok []
  | [], _ => .error .outside
  | col :: rest, args => do
    unless col.modifierCount ≤ args.length do throw .outside
    let normalized ← if col.modifierCount == 0 then pure col else do
      if col.type.setOf then throw (.sql "42P16")
      let t ← declaration snap col.type (args.take col.modifierCount)
      pure {col with type := ⟨t,false,false,[]⟩, modifierCount := 0}
    return normalized :: (← resultTypes snap rest (args.drop col.modifierCount))

/-- The built-in record functions coerce an unknown literal to their single
JSON or JSONB argument before looking at the output descriptor. -/
private def recordCall (p : Profile) (call : Advanced.Expr) : Option Advanced.Expr := do
  let .call path [arg] := call | none
  let name ← path.getLast?
  guard (path == [name] || path == ["pg_catalog",name])
  guard (!p.tableFunctions.any (fun f => f.name == name &&
    (if path.length == 1 then f.exposeUnqualified else f.schema == "pg_catalog")))
  let input : TypeName ← match name with
    | "json_to_record" | "json_to_recordset" => some .json
    | "jsonb_to_record" | "jsonb_to_recordset" => some .jsonb
    | _ => none
  let literal ← match arg with
    | .cast value t => do guard (t == ⟨input,[]⟩); pure value
    | value => pure value
  guard (literal matches .literal (.text _) | .null)
  let target : DataType := ⟨input,[]⟩
  guard (decide (OrdinaryCast literal target))
  return .call path [.cast literal target]

private def functionSource (p : Profile) (snap : Option NominalContract.Snapshot)
    (spec : FunctionTable) (args : List Advanced.Expr) : Result Advanced.From := do
  let some (members,outer) := spec.operands args | throw .outside
  let calls := members.map (fun (call,_) => (recordCall p call).getD call)
  let descriptors := (members.zip spec.descriptors).mapM fun ((_,mods),cols) => resultTypes snap cols mods
  let normalized := do
    let inner ← descriptors
    let finalCols ← resultTypes snap spec.outerDescriptor outer
    return Advanced.From.functionTable {spec with descriptors := inner,outerDescriptor := finalCols} calls
  match normalized with
  | .ok source => return source
  | .error issue =>
    -- A conflicting descriptor, invalid call or earlier column can fail
    -- before typmodin. Only claim the SQLSTATE when their order is known.
    let [(call,_)] := members | throw .outside
    unless (recordCall p call).isSome && (spec.descriptors.flatten ++ spec.outerDescriptor).length == 1 &&
        (spec.outerDescriptor.isEmpty || !spec.ordinality) do throw .outside
    throw issue

def query (snapshot : Option NominalContract.Snapshot) (q : Advanced.Query) (p : Profile := {}) :
    Result Advanced.Query := do
  let .select s := q.body | throw .outside
  unless q.ctes.isEmpty do throw .outside
  if let some (.functionTable spec args) := s.source then
    let source ← functionSource p snapshot spec args
    return {q with body := .select {s with source := some source}}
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
    | .modifiedTreat target count, arg :: modifiers => do
      unless count == modifiers.length && count > 0 do throw .outside
      -- gram.y lowers TREAT directly to a pg_catalog call on the last
      -- component of the name. Neither bounds nor typmodin participate.
      let head ← match target.base.name with
        | .named _ n => do
          let some t := builtin n | throw .outside
          pure t
        | t => pure t
      pure (Advanced.Expr.pgScalar (.treat ⟨⟨head,[]⟩,false,false,[]⟩) [arg])
    | .xml (.modifiedSerialize doc target count indent), arg :: modifiers => do
      unless count == modifiers.length && count > 0 && !target.setOf && !target.arrayKeyword &&
          target.bounds.isEmpty do throw .outside
      let t ← match declaration snapshot target modifiers with
        | .ok t => pure t
        | .error issue =>
          unless arg matches .pgScalar (.xml (.parse ..)) [.literal (.text _)] | .null do throw .outside
          throw issue
      pure (Advanced.Expr.pgScalar (.xml (.serialize doc t indent)) [arg])
    | .modifiedCast target count, arg :: modifiers => do
      unless count == modifiers.length do throw .outside
      let declared ← writtenDeclaration snapshot target modifiers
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
      let type ← if skip then pure col.type else writtenDeclaration snapshot target args
      if !skip && target.setOf then
        unless c.options.declarations.length == 1 && (DDLContract.exposed catalog c.name).isEmpty do throw .outside
        throw (.sql "42P16")
      pure {col with type}
    | _ => throw .outside
  return {c with columns := cols, options := {}}

structure QueryCertificate (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv)
    (snap : Option NominalContract.Snapshot) (q : Advanced.Query) where
  normalized : Advanced.Query
  soundCatalog : ∀ s ∈ snap, NominalContract.WellFormed s
  projection : query snap q p = .ok normalized
  checked : SelectContract.Certificate p c ps normalized

structure TableCertificate (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv)
    (snap : Option NominalContract.Snapshot) (t : CreateTable) where
  normalized : CreateTable
  soundCatalog : ∀ s ∈ snap, NominalContract.WellFormed s
  projection : table snap c t = .ok normalized
  checked : DDLContract.Certificate p c ps (.createTable normalized)

theorem no_query_of_modifier_error (h : query snap q p = .error e) :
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

/-- A bare DEFAULT has no text representation in a PostgreSQL modifier
vector. Resolution can fail even earlier, so this excludes success
without fixing which diagnostic a catalog supplies. -/
theorem default_no_declaration (snapshot : Option NominalContract.Snapshot)
    (t : ObjectTypeName) (rest : List Advanced.Expr) (out : DataType) :
    declaration snapshot t (.setToDefault :: rest) ≠ .ok out := by
  intro success
  have malformed : (.setToDefault :: rest).mapM inputText = .error (.sql "42601") := by
    rw [List.mapM_cons]; rfl
  simp only [declaration,integerArguments,malformed,bind,Except.bind] at success
  repeat' first | contradiction | split at success | cases success

end SQLean.TypeModifierContract
