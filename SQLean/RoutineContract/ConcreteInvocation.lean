import SQLean.RoutineContract.SearchPath

/-! Resolve an explicitly supplied caller against the unique target in a
complete user registry. The declaration does not supply a call, argument types or a
record descriptor. Qualification changes only the selected routine path.
The ordinary argument and body checkers consume the resulting request. -/
namespace SQLean.RoutineContract.ConcreteInvocation
open Advanced NamedArguments
open Lean (Json toJson)

def namespaceOf (r : Routine) := r.schema.getD "public"

private def context (source : String) (registry : Json) : Json :=
  Json.mkObj [("tables",.arr #[]),("routineNamedCall",toJson source),("routineRegistry",registry)]

/-- Include every name, not just the target call. Decoding preserves
quoted case and PostgreSQL identifier clipping. Treating other token
spellings as names can only narrow the extension. -/
private def tokens? (sql : String) : Option (List Name) := do
  let scanned ← (PostgresGrammar.lex sql).toOption
  return scanned.pieces.map fun p => p.value?.getD p.token.lexeme.toLower

/-- The AS literal is a separate token stream. Include the header
(default arguments), the declaration and the caller. Do not enlarge
the registry when the declaration cannot round-trip. -/
def reserved? (r : Routine) (caller : String) : Option (List Name) := do
  let declaration := renderPostgres (.routine r)
  guard ((Advanced.parse declaration).toOption == some (.routine r))
  let literal ← PostgresGrammar.quotedRoutineLiteral? declaration
  let body ← tokens? literal
  -- Dynamic SQL may refer to names absent from these lexical streams.
  guard (!body.contains "execute")
  return (← tokens? caller) ++ (← tokens? declaration) ++ body

def extra (names : List Name) (other : Routine) :=
  headerSupported other && other.schema.any (fun n => !n.startsWith "pg_" && n != "information_schema") &&
    !InitialCatalog.routineNames.contains other.name && !InitialCatalog.catalogNames.contains other.name &&
    !names.contains other.name

/-- No other entry can supply an implicit stock name or a referenced
user name. This is a lookup rule, not validation of the unrelated bodies.
Retain an independent fast path for the already supported singleton. -/
def separate (r : Routine) (source : String) (definitions : List Routine) : Bool :=
  if definitions.length = 1 then true else
    decide (definitions.map (·.name)).Nodup && (reserved? r source).any fun names =>
      definitions.all fun x => x.name == r.name || extra names x

def matching (r : Routine) (reg : CallContract.Registry) :=
  reg.definitions.filter fun x => x.name == r.name

/-- A stock homonym cannot participate in lookup of an explicitly
qualified user call. Check the *written* paths before qualification,
and exclude any other use of that name in the arguments or SQL body.
This does not justify accepting an unqualified stock overload. -/
def explicitlyQualified (r : Routine) (source : String) : Bool := Id.run do
  unless r.body.sql?.isSome && r.defaults.isEmpty do return false
  let .ok tree := Advanced.parse source | return false
  let some q := rangeQuery? tree | return false
  let .select s := q.body | return false
  unless !s.items.isEmpty do return false
  let qualified : Advanced.Expr → Bool
    | .call path _ | .namedCall path _ | .pgScalar (.quantifiedCall .variadic path _ []) _ =>
      path == [namespaceOf r,r.name]
    | _ => false
  let some names := tokens? source | return false
  match s.source with
  | none =>
    unless tree == .query {body := .select {items := s.items}} do return false
    unless s.items.all (fun
        | .expression e _ => qualified e
        | _ => false) && names.count r.name == s.items.length do return false
  | some (.derived ..) =>
    let [.expression e _] := s.items | return false
    unless qualified e && names.count r.name == 1 && (ValuesArguments.table? tree).isSome &&
        (command? r tree).isSome do return false
  | some (.rangeFunction e ..) | some (.functionTable _ [e]) =>
    -- A qualified FROM item may have query clauses. Check the entire
    -- clause grammar before allowing a stock homonym at this site.
    unless qualified e && names.count r.name == 1 &&
        ((declaredRange? r tree).isSome || (recordRange? r tree).isSome) do return false
  | _ => return false
  let some text := PostgresGrammar.quotedRoutineLiteral? (renderPostgres (.routine r)) | return false
  let some body := tokens? text | return false
  return !body.contains r.name

/-- There is one user namespace in addition to the stock pg_catalog,
which PostgreSQL may search implicitly. Other path orders need a different
account of shadowing. The installed entry includes the actual body. -/
structure Installation (r : Routine) (doc : Json) (source : String) where
  supplied : Json
  exactContext : (doc == context source supplied) = true
  registry : CallContract.Registry
  decoded : CallContract.decodeRegistry doc.compress = .ok (some registry)
  path : registry.searchPath = [namespaceOf r] ∨ registry.searchPath = ["pg_catalog",namespaceOf r]
  installed : Routine
  only : matching r registry = [installed]
  separated : separate r source registry.definitions = true
  schema : installed.schema = some (namespaceOf r)
  sameName : installed.name = r.name
  sameDefinition : (installed == {r with schema := some (namespaceOf r)}) = true
  noType : r.name ∉ InitialCatalog.catalogNames
  unambiguous : r.name ∉ InitialCatalog.routineNames ∨ explicitlyQualified r source = true

def installation? (r : Routine) (doc : Json) (source : String) :
    Option (Installation r doc source) := do
  let ns := namespaceOf r
  guard (exactIdentifier r.name && exactIdentifier ns && !ns.startsWith "pg_" &&
    ns != "information_schema" && hasPolySignature r)
  let supplied ← (doc.getObjVal? "routineRegistry").toOption
  if exact : (doc == context source supplied) = true then
    match decoded : CallContract.decodeRegistry doc.compress with
    | .ok (some reg) =>
      guard (reg.dropConditions.isNone)
      match only : matching r reg with
      | [installed] =>
        if fit : separate r source reg.definitions = true ∧
            (reg.searchPath = [ns] ∨ reg.searchPath = ["pg_catalog",ns]) ∧
            installed.schema = some ns ∧ installed.name = r.name ∧
            (installed == {r with schema := some ns}) = true ∧
            r.name ∉ InitialCatalog.catalogNames ∧
            (r.name ∉ InitialCatalog.routineNames ∨ explicitlyQualified r source = true) then
          let ⟨disjoint,path,schema,name,same,noType,unambiguous⟩ := fit
          return ⟨supplied,exact,reg,decoded,path,installed,only,disjoint,schema,name,same,noType,unambiguous⟩
        none
      | _ => none
    | _ => none
  none

private def application? (ns name : Name) (e : Advanced.Expr) : Option Advanced.Expr := do
  let fits := fun path => path == [name] || path == [ns,name]
  match e with
  | .call p args =>
    guard (fits p)
    return .call [ns,name] args
  | .namedCall p args =>
    guard (fits p)
    return .namedCall [ns,name] args
  | .pgScalar (.quantifiedCall .variadic p labels []) args =>
    guard (fits p)
    return .pgScalar (.quantifiedCall .variadic [ns,name] labels []) args
  | _ => none

/-- Keep the entire caller, including argument order, named arguments,
record descriptors, qualifiers, projection and all query clauses. -/
def qualify? (r : Routine) (stmt : Advanced.Statement) : Option Advanced.Statement := do
  let ns := namespaceOf r
  let apply := application? ns r.name
  match stmt with
  | .procedureCall cmd =>
    guard (cmd.name == r.name && cmd.schema.all (· == ns))
    return .procedureCall {cmd with schema := some ns}
  | .query outer =>
    let q ← rangeQuery? stmt
    let .select s := q.body | none
    let resolved ← match s.source with
      | some (.rangeFunction e a cols lateral ord) => do
        let f ← apply e
        pure {s with source := some (.rangeFunction f a cols lateral ord)}
      | some (.functionTable spec [e]) => do
        let f ← apply e
        pure {s with source := some (.functionTable spec [f])}
      | none | some (.derived ..) => do
        guard (s.source.isNone || (ValuesArguments.table? stmt).isSome)
        let [.expression e label] := s.items | none
        let f ← apply e
        pure {s with items := [.expression f label]}
      | _ => none
    let bound := {q with body := .select resolved}
    if outer.body matches .fetchWithTies _ then
      return .query {outer with body := .fetchWithTies bound}
    return .query bound
  | _ => none

structure Witness (doc : Json) (source : String) (request : Request r sql)
    extends Installation r doc source where
  original : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  written : Advanced.Statement
  parsed : Advanced.parse source = .ok written
  qualified : Advanced.Statement
  resolved : qualify? r written = some qualified
  roundTrip : (request.tree == qualified) = true
  picked : request.cmd.name = r.name
  selected : request.cmd.schema = some (namespaceOf r)

/-- The whole registry is filtered by the parsed target name before
checking schemas. No lookup order between disjoint names is needed. -/
private theorem restrict (r : Routine) (reg : CallContract.Registry) (cmd : ProcedureCall)
    (name : cmd.name = r.name) :
    CallContract.visibleNamed reg cmd = (matching r reg).filter fun x =>
      x.schema.any (cmd.schema.map List.singleton |>.getD reg.searchPath).contains := by
  simp [CallContract.visibleNamed,matching,name,List.filter_filter,Bool.and_comm]

theorem Installation.unreferenced (i : Installation r doc source)
    (many : i.registry.definitions.length ≠ 1)
    (h : x ∈ i.registry.definitions) (distinct : x.name ≠ r.name) :
    ∃ ns, reserved? r source = some ns ∧ x.name ∉ ns := by
  have proof := i.separated
  simp only [separate, ite_eq_right many, Bool.and_eq_true_iff, Option.any_eq_true, List.all_eq_true] at proof
  obtain ⟨_,names,read,ok⟩ := proof
  have safe := ok x h
  simp only [Bool.or_eq_true,beq_iff_eq,distinct,false_or] at safe
  unfold extra at safe
  have absent := Bool.and_eq_true_iff.mp safe |>.2
  simp at absent
  exact ⟨names,read,absent⟩

theorem Installation.visible (i : Installation r doc source) (cmd : ProcedureCall)
    (picked : cmd.name = r.name) (selected : cmd.schema = some (namespaceOf r)) :
    CallContract.visibleNamed i.registry cmd = [i.installed] := by
  rw [restrict r _ cmd picked,i.only]
  simp [selected,i.schema,List.singleton]

/-- Qualification preserves the complete candidate set before any
overload matching, defaulting or variadic packing. -/
theorem Witness.visible {r : Routine} {q : Request r sql} (w : Witness doc source q) :
    CallContract.visibleNamed w.registry {q.cmd with schema := none} = [w.installed] ∧
    CallContract.visibleNamed w.registry q.cmd = [w.installed] := by
  rw [restrict r _ {q.cmd with schema := none} w.picked,restrict r _ q.cmd w.picked,w.only]
  rcases w.path with h | h <;> simp [List.singleton,h,w.schema,w.selected]

theorem Witness.unique {r : Routine} {q : Request r sql} {p : Request r other}
    (a : Witness doc source q) (b : Witness doc source p) : a.installed = b.installed := by
  have reg := Option.some.inj (Except.ok.inj (a.decoded.symm.trans b.decoded))
  have one := a.only
  rw [reg,b.only] at one
  exact (List.cons.inj one).1.symm

structure Selection (r : Routine) (doc : Json) (source : String) where
  routed : String
  base : SearchPath.Selection r doc routed
  witness : Option (Witness doc source base.request)
  retained : witness.isNone → source = routed

def select? (r : Routine) (doc : Json) (source : String) : Option (Selection r doc source) := do
  if let some prior := SearchPath.select? r doc source then
    return ⟨source,prior,none,fun _ => rfl⟩
  let installed ← installation? r doc source
  let original ← (PostgresGrammar.parse source).toOption
  if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok written =>
      match resolved : qualify? r written with
      | some qualified =>
        let sql := renderPostgres qualified
        let request ← request? r sql
        if fit : (request.tree == qualified) = true ∧ request.cmd.name = r.name ∧
            request.cmd.schema = some (namespaceOf r) then
          let w : Witness doc source request :=
            ⟨installed,original,raw,written,parsed,qualified,resolved,fit.1,fit.2.1,fit.2.2⟩
          let base : SearchPath.Selection r doc sql := ⟨sql,request,none,fun _ => rfl⟩
          return ⟨sql,base,some w,by simp⟩
        none
      | _ => none
    | _ => none
  none

def Installation.fields {r : Routine} (w : Installation r doc source) (routed : String) :
    List (String × Json) :=
    let rest := (w.registry.definitions.filter (·.name != r.name)).map (·.name)
    let others := if rest.isEmpty then [] else [("otherRoutineNames",toJson rest)]
    [
    ("routineLookup",Json.mkObj [("searchPath",toJson ["pg_catalog",namespaceOf r]),
      ("schema",toJson w.installed.schema),("name",toJson w.installed.name),
      ("qualifiedCall",toJson routed)]),
    ("concreteInvocation",Json.mkObj ([("suppliedPath",toJson w.registry.searchPath),
      ("caller",toJson source),("candidateCount",toJson (matching r w.registry).length)] ++ others))]

def Selection.fields {r : Routine} (s : Selection r doc source) : List (String × Json) :=
  s.base.fields ++ s.witness.toList.flatMap fun w => w.toInstallation.fields s.routed

def Selection.conditions (s : Selection r doc source) : List String :=
  s.base.conditions ++ if s.witness.any (fun w => w.registry.definitions.length > 1) then
    ["The supplied routineRegistry is complete for installed user routines. There is one candidate at the called name. Other entries have disjoint, unreferenced names. PostgreSQL 16.15 searches the stock pg_catalog first. Execution privileges are available and no additional types, casts, operators, relations or temporary objects affect the call."]
  else if s.witness.isSome then
    ["The supplied routineRegistry contains the sole user routine, installed in its visible schema with execution privileges. PostgreSQL 16.15 searches the stock pg_catalog first. No additional types, casts, operators, relations or temporary objects affect the call."]
  else []

end SQLean.RoutineContract.ConcreteInvocation
