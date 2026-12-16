import SQLean.InitialCatalog.FunctionInventory
import SQLean.InitialCatalog.Operators
import SQLean.InitialCatalog.SchemaChildren
import SQLean.RoutinePropertyContract.Json

/-!
Stock PostgreSQL 16.15 object lookup, in utility execution order. These
rules apply only to an independent statement on a fresh catalog. They
distinguish the failure of a prerequisite lookup from the successful
update of a pinned pg_proc row. No application object IDs are allocated.
-/
namespace SQLean.InitialCatalog.ObjectAlterations
open Advanced

def profileName := "sqlean-pg16-initial-object-alterations-v0.1"

def conditions := [
  "The UTF8 database is postgres. The bootstrap superuser sqlean_test owns the stock routines and can create schemas. The default search path is in effect.",
  "The stock pg_proc overloads, kinds, argument OIDs, strictness and other recorded attributes, pg_operator keys and access methods match PostgreSQL 16.15. No concurrent changes, hooks or event triggers."]

inductive Issue where
  | database | schema | method | notIndex | relation | aggregate | operator | option
  | stateType | ambiguous | extension | procedure | duplicate
  deriving Repr, BEq

def Issue.code : Issue → String
  | .database => "0A000"
  | .schema => "3F000"
  | .method | .extension => "42704"
  | .notIndex => "55000"
  | .relation => "42P01"
  | .aggregate | .operator | .procedure => "42883"
  | .option => "42601"
  | .stateType => "42P13"
  | .ambiguous => "42725"
  | .duplicate => "42P07"

def Issue.detail : Issue → String
  | .database => "Cross-database object references are not implemented"
  | .schema => "The target schema does not exist"
  | .method => "The requested index access method does not exist"
  | .notIndex => "A table access method cannot serve as an index access method"
  | .relation => "The referenced relation does not exist"
  | .aggregate => "No aggregate has the specified direct and ordered input types"
  | .operator => "No operator has this exact operand signature"
  | .option => "The operator attribute is unknown or cannot be altered"
  | .stateType => "An aggregate transition data type must be specified"
  | .ambiguous => "An omitted signature leaves more than one matching routine"
  | .extension => "The requested extension is not installed"
  | .procedure => "There is no visible procedure with this name"
  | .duplicate => "The schema already contains a relation with this name"

/-- A complete projection *by name* for the selected unique stock
functions. The positional signature inventory is a separate guard: its
uniqueness at an arity alone does not imply uniqueness by name. -/
structure Stock where
  name : Name
  oid : Nat
  args : List Nat
  result : Nat
  volatility : String
  parallel : String
  deriving Repr, BEq

def stock : List Stock := [
  ⟨"current_database",861,[],19,"stable","safe"⟩,
  ⟨"quote_ident",1282,[25],25,"immutable","safe"⟩,
  ⟨"now",1299,[],1184,"stable","safe"⟩,
  ⟨"current_schema",1402,[],19,"stable","unsafe"⟩,
  ⟨"pg_backend_pid",2026,[],23,"stable","restricted"⟩,
  ⟨"left",3060,[25,23],25,"immutable","safe"⟩,
  ⟨"right",3061,[25,23],25,"immutable","safe"⟩]

def Stock.address (r : Stock) : AlterObjectContract.Object :=
  ⟨.function,r.oid,"pg_catalog",r.name,roleSchema.currentUser,none,
    r.args.map (fun oid => if oid == 25 then "text" else "integer")⟩

def Stock.attributes (r : Stock) : RoutinePropertyContract.Attributes :=
  ⟨r.oid,false,r.volatility,true,false,false,r.parallel,1,0,none,none,[]⟩

def Stock.confirmed (r : Stock) : Bool :=
  r.oid < 12000 && r.args.all (fun oid => oid == 23 || oid == 25) &&
  ((FunctionInventory.signatures.filter (·.name == r.name)) ==
    [⟨r.name,r.oid,r.args,0,false,r.result,false,[]⟩])

/-- This is a projection for lookup and the STRICT rule. The ordinary
application object certificate requires OIDs at least 16384 and is not
asserted for the pinned pg_catalog rows. -/
def addresses : AlterObjectContract.State :=
  ⟨"postgres",roleSchema.currentUser,true,[roleSchema.currentUser],["pg_catalog","public"],
    ["pg_catalog","public"],["pg_catalog","public"],["pg_catalog","public"],["plpgsql"],
    stock.map Stock.address,[]⟩

def attributes : RoutinePropertyContract.State := ⟨stock.map Stock.attributes,[],[]⟩

def resolve (k : DroppedRoutineKind) (f : ConversionFunction) : Option Stock := do
  guard (f.schema.all (· == "pg_catalog"))
  let [r] := stock.filter (·.name == f.name) | none
  let ref := AlterIdentity.routine k f
  guard (r.confirmed && AlterObjectContract.signatureOK ref &&
    AlterObjectContract.locationOK addresses ref &&
    AlterObjectContract.candidates addresses ref == [r.address] &&
    AlterObjectContract.rightKind ref r.address && AlterObjectContract.owns addresses r.address &&
    attributes.attributes.find? (·.oid == r.oid) == some r.attributes)
  return r

/-- Any two surviving function overloads suffice to refute a lookup
with its signature omitted. An explicit empty parameter list is distinct
from an omitted one. -/
def competing : Name → List Nat
  | "like" => [1569,1571,2007]
  | "overlaps" => [1271,1304,1305,1306,1307,1308,1309,1310,1311,2041,2042,2043,2044]
  | _ => []

def ambiguous (k : DroppedRoutineKind) (fnref : ConversionFunction) : Bool :=
  k != .procedure && fnref.schema.all (· == "pg_catalog") && fnref.arguments.isNone &&
    (competing fnref.name).eraseDups.length > 1

structure Change where
  name : Name
  inputTypeOids : List Nat
  resultTypeOid : Nat
  before : RoutinePropertyContract.Attributes
  after : RoutinePropertyContract.Attributes
  deriving Lean.ToJson

inductive Outcome where
  | updated (change : Change)
  | rejected (issue : Issue)

inductive RoutineDecision : Advanced.Statement → Outcome → Prop where
  | strict (resolved : resolve k fnref = some row)
      (properties : RoutinePropertyContract.Properties addresses attributes row.attributes [.strict b] after) :
      RoutineDecision (.routineProperties ⟨k,fnref,[.strict b]⟩)
        (.updated ⟨row.name,row.args,row.result,row.attributes,after⟩)
  | overloaded (several : ambiguous k fnref = true) :
      RoutineDecision (.routineProperties ⟨k,fnref,[.strict b]⟩) (.rejected .ambiguous)
  | dependsAmbiguous (several : ambiguous k fnref = true) :
      RoutineDecision (.alterObject ⟨.routine k fnref,.extensionDependency remove ext⟩) (.rejected .ambiguous)
  | dependsMissing (resolved : resolve k fnref = some row)
      (missing : TableNamespace.idOK ext && !addresses.extensions.contains ext) :
      RoutineDecision (.alterObject ⟨.routine k fnref,.extensionDependency remove ext⟩) (.rejected .extension)
  | noProcedure {fnref : ConversionFunction} (visible : fnref.schema.all (· == "pg_catalog") && fnref.arguments.isNone &&
        TableNamespace.idOK fnref.name) :
      RoutineDecision (.alterObject ⟨.routine .procedure fnref,.extensionDependency remove ext⟩)
        (.rejected .procedure)

def routine? : (s : Advanced.Statement) → Option {r // RoutineDecision s r}
  | .routineProperties ⟨k,fnref,[.strict _]⟩ => do
    if several : ambiguous k fnref then return ⟨_,.overloaded several⟩
    match h : resolve k fnref with
    | some _ => return ⟨_,.strict h (.cons .strict .nil)⟩
    | none => none
  | .alterObject ⟨.routine k fnref,.extensionDependency _ ext⟩ => do
    if several : ambiguous k fnref then return ⟨_,.dependsAmbiguous several⟩
    match hk : k with
    | .procedure =>
      if visible : fnref.schema.all (· == "pg_catalog") && fnref.arguments.isNone && TableNamespace.idOK fnref.name then
        return ⟨_,hk.symm ▸ RoutineDecision.noProcedure visible⟩
      none
    | _ =>
      match h : resolve k fnref with
      | some _ =>
        if missing : TableNamespace.idOK ext && !addresses.extensions.contains ext then
          return ⟨_,.dependsMissing h missing⟩
        none
      | none => none
  | _ => none

/-- The prerequisite for DROP OPERATOR CLASS/FAMILY is the access
method, even when the target name is qualified with a different database.
CREATE OPERATOR FAMILY resolves the destination first. -/
inductive Request where
  | namespace (path : List Name)
  | composite (path : List Name)
  | method (name : Name)
  | source (name : Name)
  | owner (signature : RoutineTarget)
  | estimator (symbol : Name) (left : Option Nat) (right : Nat) (settings : List EstimatorSetting)
  | transition (options : List DefinitionOption)

private def address (r : ConstraintRef) := r.database.toList ++ r.schema.toList ++ [r.name]

def basicType (t : DataType) :=
  t.modifiers.isEmpty && match t.name with
    | .int | .smallInt | .bigInt | .text | .bool => true
    | .named none n => ["int2","int4","int8","bool"].contains n
    | _ => false

def roleRef : SchemaRole → Bool
  | .currentRole | .currentUser | .sessionUser => true
  | _ => false

/-- LookupFuncWithArgs receives one pg_proc input signature. ORDER BY
divides direct and aggregated arguments without changing input order. -/
def ownerSignature (a : AggregateIdentity DataType) : Option RoutineTarget := do
  let args := a.direct ++ a.ordered.getD []
  guard (args.length ≤ 100 && args.all basicType && a.ref.schema.all (· == "public"))
  let typed := args.map fun t => RoutineTargetArg.mk none .unspecified (.named ⟨t,false,false,[]⟩)
  return ⟨a.ref.schema.toList ++ [a.ref.name],some typed,[]⟩

private def integerOid (t : DataType) : Option Nat := do
  guard t.modifiers.isEmpty
  match t.name with
  | .smallInt => return 21
  | .int => return 23
  | .bigInt => return 20
  | _ => none

def request : Advanced.Statement → Option Request
  | .refreshCollation r => some (.namespace (address r))
  | .enumDDL ⟨ns,n,.add _ _ none,db⟩ => some (.namespace (db.toList ++ ns.toList ++ [n]))
  | .statistics (.alter path false n) => do
    guard (n ≥ 0 && n ≤ 10000)
    return .namespace path
  | .textSearch (.dictionary target changes) => do
    guard (!changes.isEmpty && changes.all (fun (k,v) => TableNamespace.idOK k && v == .omitted))
    return .namespace (address target)
  | .handlerDDL (.conversion _ target _ _ fn) => do
    guard (fn.database.isNone && fn.schema.isNone && TableNamespace.idOK fn.name)
    return .namespace (address target)
  | .writtenDomain ⟨path,.create (.named base) []⟩ => do
    guard (basicType base.base && !base.setOf && base.bounds.isEmpty)
    return .namespace path
  | .writtenOpFamily ⟨path,_,.createFamily⟩ => some (.namespace path)
  | .writtenOpFamily ⟨path,m,.drop _ false _⟩ => do
    guard (path.length ≤ 3 && !path.isEmpty && path.all TableNamespace.idOK)
    if Operators.methods.contains m then return .namespace path
    return .method m
  | .structuredType (.alterComposite path edits) => do
    guard (!edits.isEmpty && edits.all fun e =>
      match e.edit with | .drop n _ => TableNamespace.idOK n | _ => false)
    return .composite path
  | .statistics (.createSources path _ [] elements [.relation rel none [] none]) => do
    guard (path.length ≤ 1 && path.all TableNamespace.idOK &&
      rel.schema.isNone && rel.database.isNone && !elements.isEmpty &&
      elements.all (fun | .column n => TableNamespace.idOK n | _ => false))
    return .source rel.name
  | .objectOwner ⟨.aggregate a,who⟩ => do
    guard (roleRef who)
    return .owner (← ownerSignature a)
  | .operatorObject (.alter op settings) => do
    guard (op.ref.schema.all (· == "pg_catalog") && !settings.isEmpty &&
      op.ref.name != "!=" && TableNamespace.idOK op.ref.name)
    return .estimator op.ref.name (← op.left.mapM integerOid) (← integerOid (← op.right)) settings
  | .callableDefinition (.aggregate _ [n] (.arguments [] none) opts) => do
    guard (TableNamespace.idOK n && !opts.isEmpty)
    return .transition opts
  | _ => none

def foreignAddress : List Name → Bool
  | [db,ns,n] => db != "postgres" && [db,ns,n].all TableNamespace.idOK
  | _ => false

def absentSchema : List Name → Bool
  | [ns,n] => [ns,n].all TableNamespace.idOK && unknownSchema ns
  | _ => false

/-- Exact integer operand keys in pg_operator. A matching unary key is
required before diagnosing its ALTER options. A unary candidate cannot
satisfy a binary lookup of the same spelling. -/
def presentIntegerOperator (op : Name) (left : Option Nat) (right : Nat) : Bool :=
  match left with
  | none => ["+","-","@","~"].contains op
  | some oid => Operators.integerOperators.contains op &&
    (if ["#","%","&","|"].contains op then oid == right
     else if ["<<",">>"].contains op then right == 23 else true)

def unrecognized (opts : List EstimatorSetting) : Bool :=
  match opts with
  | [⟨n,none⟩] => TableNamespace.idOK n && n != "restrict" && n != "join"
  | _ => false

/-- PostgreSQL 16 aggregatecmds.c warns about unknown options, then
checks for stype before sfunc, argument resolution, or registration.
Legacy aliases belong to the recognized set too. -/
def ignoredAttribute (o : DefinitionOption) : Bool :=
  o.value.isNone && TableNamespace.idOK o.name &&
    !["sfunc","sfunc1","finalfunc","combinefunc","serialfunc","deserialfunc","msfunc",
      "minvfunc","mfinalfunc","finalfunc_extra","mfinalfunc_extra","finalfunc_modify",
      "mfinalfunc_modify","sortop","basetype","hypothetical","stype","stype1","sspace",
      "mstype","msspace","initcond","initcond1","minitcond","parallel"].contains o.name

inductive Blocked : Request → Issue → Prop where
  | foreign (cross : foreignAddress path = true) : Blocked (.namespace path) .database
  | compositeForeign (cross : foreignAddress path = true) : Blocked (.composite path) .database
  | compositeMissing (unknown : absentSchema path = true) : Blocked (.composite path) .schema
  | tableMethod : Blocked (.method "heap") .notIndex
  | absentMethod (unknown : TableNamespace.idOK n && n != "heap" && !Operators.methods.contains n) :
      Blocked (.method n) .method
  | absentSource (unknown : TableNamespace.idOK n && !relationNames.contains n) :
      Blocked (.source n) .relation
  | absentAggregate (failed : RoutineLookup.missing signature = .ok ()) : Blocked (.owner signature) .aggregate
  | absentOperator (missing : presentIntegerOperator n l r = false) : Blocked (.estimator n l r opts) .operator
  | alterOption (known : presentIntegerOperator n l r = true) (bad : unrecognized opts = true) :
      Blocked (.estimator n l r opts) .option
  | transitionType (ignored : List.all opts ignoredAttribute = true) : Blocked (.transition opts) .stateType

def blocked? : (q : Request) → Option {i // Blocked q i}
  | .namespace path => do
    if h : foreignAddress path then return ⟨_,.foreign h⟩
    none
  | .composite path => do
    if h : foreignAddress path then return ⟨_,.compositeForeign h⟩
    if h : absentSchema path then return ⟨_,.compositeMissing h⟩
    none
  | .method n => do
    if h : n = "heap" then return ⟨_,h.symm ▸ Blocked.tableMethod⟩
    if h : TableNamespace.idOK n && n != "heap" && !Operators.methods.contains n then
      return ⟨_,.absentMethod h⟩
    none
  | .source n => do
    if h : TableNamespace.idOK n && !relationNames.contains n then return ⟨_,.absentSource h⟩
    none
  | .owner signature =>
    match h : RoutineLookup.missing signature with
    | .ok () => some ⟨_,.absentAggregate h⟩
    | .error _ => none
  | .estimator n l r opts => do
    match h : presentIntegerOperator n l r with
    | false => return ⟨_,.absentOperator h⟩
    | true =>
      if bad : unrecognized opts then return ⟨_,.alterOption h bad⟩
      none
  | .transition opts => do
    if h : opts.all ignoredAttribute then return ⟨_,.transitionType h⟩
    none

def namedHeader : CreateSchema := ⟨false,.named roleSchema.currentUser none⟩

def authorizedChild (cmd : CreateSchema) (es : List SchemaElement) : Bool :=
  !cmd.ifNotExists && (SchemaElementContract.actionError cmd es).isNone &&
  (match cmd.target with | .authorization who => roleRef who | _ => false) &&
  (es matches [.sequence _,.sequence _] | [.index _] | [.trigger _] | [.grant _])

/-- An implicit schema name is the resolved owner's name. Check both
headers and their complete namespace results before reusing the existing
named-schema child judgment. A failed child never commits this header. -/
inductive SchemaFailure (cmd : CreateSchema) (es : List SchemaElement) : Issue → Prop where
  | same (shape : authorizedChild cmd es = true)
      (header : SchemaContract.Certificate (some roleSchema) cmd)
      (named : SchemaContract.Certificate (some roleSchema) namedHeader)
      (created : header.created = true) (sameOwner : header.requestedOwner = named.requestedOwner)
      (sameNamespaces : header.after = named.after)
      (failure : SchemaChildren.Refutation namedHeader es) (state : failure.code = issue.code) :
      SchemaFailure cmd es issue

def schema? (cmd : CreateSchema) (es : List SchemaElement) : Option {i // SchemaFailure cmd es i} := do
  if shape : authorizedChild cmd es then
    let .ok header := SchemaContract.check (some roleSchema) cmd 1024 | none
    let .ok named := SchemaContract.check (some roleSchema) namedHeader 1024 | none
    if created : header.created = true then
      if owner : header.requestedOwner = named.requestedOwner then
        if same : header.after = named.after then
          let child ← SchemaChildren.refute? namedHeader es
          if err : child.code = Issue.relation.code then
            return ⟨.relation,.same shape header named created owner same child err⟩
          if err : child.code = Issue.duplicate.code then
            return ⟨.duplicate,.same shape header named created owner same child err⟩
  none

inductive Decision : Advanced.Statement → Outcome → Prop where
  | routine (resolved : RoutineDecision stmt r) : Decision stmt r
  | prerequisite (shape : request stmt = some step) (failed : Blocked step issue) :
      Decision stmt (.rejected issue)
  | children (failed : SchemaFailure cmd es issue) :
      Decision (.schemaElements cmd es) (.rejected issue)

/-- No positive branch can change any logical pg_proc attribute except
proisstrict. In particular the OID, support dependency and configuration
are preserved, including when STRICT was already in force. -/
theorem Decision.onlyStrict (h : Decision stmt (.updated change)) :
    change.before.strict = true ∧ {change.after with strict := true} = change.before := by
  cases h with
  | routine checked =>
    cases checked with
    | strict _ edits =>
      cases edits with
      | cons prop tail =>
        cases prop
        cases tail
        exact ⟨rfl,rfl⟩

def decide? (s : Advanced.Statement) : Option {r // Decision s r} := do
  if let some x := routine? s then return ⟨_,.routine x.property⟩
  match shape : request s with
  | some step =>
    let issue ← blocked? step
    return ⟨_,.prerequisite shape issue.property⟩
  | none =>
    match h : s with
    | .schemaElements cmd es =>
      let issue ← schema? cmd es
      return ⟨_,h.symm ▸ Decision.children issue.property⟩
    | _ => none

end SQLean.InitialCatalog.ObjectAlterations
