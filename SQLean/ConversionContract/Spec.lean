import SQLean.AdvancedSyntax

namespace SQLean.ConversionContract
open Advanced

def profileName := "sqlean-pg16-conversion-ddl-v0.1"

structure TypeEntry where
  oid : Nat
  schema : Name
  name : Name
  kind : String
  owned : Bool
  usage : Bool
  defined : Bool
  pinned : Bool
  arrayOid : Option Nat
  isArray : Bool
  length : Int
  byValue : Bool
  alignment : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure Proc where
  oid : Nat
  schema : Name
  name : Name
  args : List Nat
  result : Nat
  kind : String
  setResult : Bool
  volatility : String
  owned : Bool
  executable : Bool
  pinned : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Language where
  name : Name
  oid : Nat
  usage : Bool
  pinned : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Dependency where
  catalog : String
  oid : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure CastRow where
  source : Nat
  target : Nat
  method : String
  context : String
  function : Option Nat
  dependencies : List Dependency
  pinned : Bool
  extension : Bool
  dependents : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Transform where
  type : Nat
  language : Nat
  fromSql : Option Nat
  toSql : Option Nat
  dependencies : List Dependency
  pinned : Bool
  extension : Bool
  dependents : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One observed, live pg_attribute row and the visibility of its relation. -/
structure TypeAnchor where
  schema : Name
  relation : Name
  column : Name
  typeOid : Nat
  visible : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure IdentityScope where
  database : Name
  anchors : List TypeAnchor
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  superuser : Bool
  searchPath : List Name
  usableSchemas : List Name
  closedTypes : List Name
  closedFunctions : List Name
  types : List TypeEntry
  functions : List Proc
  languages : List Language
  casts : List CastRow
  transforms : List Transform
  identityScope? : Option IdentityScope := none
  deriving Repr, BEq, DecidableEq, Inhabited

def nameOk (n : Name) := !n.isEmpty && n.utf8ByteSize ≤ 63 && !n.contains (Char.ofNat 0)
def oidOk (n : Nat) := n > 0 && n < 4294967296

def legal (s : State) := Id.run do
  let typeIds := s.types.map (·.oid)
  let procIds := s.functions.map (·.oid)
  let langs := s.languages.map (·.oid)
  let depOk := fun (d : Dependency) => ["pg_type","pg_proc","pg_language","pg_cast"].contains d.catalog && oidOk d.oid
  let anchorsOk := s.identityScope?.all fun scope =>
    nameOk scope.database && (scope.anchors.map (fun a => (a.schema,a.relation,a.column))).Nodup &&
      scope.anchors.all (fun a => nameOk a.schema && nameOk a.relation && nameOk a.column && typeIds.contains a.typeOid &&
        (!a.visible || s.searchPath.contains a.schema) &&
        scope.anchors.all (fun b => a.relation != b.relation ||
          (if a.schema == b.schema then a.visible == b.visible else !(a.visible && b.visible))))
  return anchorsOk && s.searchPath.head? == some "pg_catalog" && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
    (s.usableSchemas ++ s.closedTypes ++ s.closedFunctions).all nameOk && typeIds.Nodup && procIds.Nodup && langs.Nodup &&
    (s.types.map (fun t => (t.schema,t.name))).Nodup && s.types.all (fun t => oidOk t.oid && nameOk t.name && nameOk t.schema &&
      ["b","p","c","d","e","r","m"].contains t.kind && ["c","s","i","d"].contains t.alignment && t.arrayOid.all oidOk) &&
    (s.functions.map (fun f => (f.schema,f.name,f.args))).Nodup && s.functions.all
      (fun f => oidOk f.oid && nameOk f.name && nameOk f.schema && ["f","p","w","a"].contains f.kind &&
        ["s","i","v"].contains f.volatility && f.args.all oidOk && oidOk f.result) &&
    (s.languages.map (·.name)).Nodup && s.languages.all (fun l => nameOk l.name && oidOk l.oid) &&
    (s.casts.map (fun c => (c.source,c.target))).Nodup && s.casts.all (fun c => typeIds.contains c.source &&
      typeIds.contains c.target && ["f","b","i"].contains c.method && ["e","a","i"].contains c.context &&
      c.function.isSome == (c.method == "f") && c.function.all oidOk && c.dependencies.all depOk) &&
    (s.transforms.map (fun c => (c.type,c.language))).Nodup && s.transforms.all (fun c => typeIds.contains c.type &&
      langs.contains c.language && (c.fromSql.isSome || c.toSql.isSome) && c.fromSql.all oidOk && c.toSql.all oidOk &&
      c.dependencies.all depOk)

def typeName : TypeName → Option (Option Name × Name)
  | .named ns n => some (ns,n)
  | .int => built "int4" | .bigInt => built "int8" | .smallInt => built "int2" | .text => built "text"
  | .varchar => built "varchar" | .char => built "bpchar" | .bool => built "bool" | .real => built "float4"
  | .doublePrecision => built "float8" | .numeric | .negativeScaleNumeric .. => built "numeric" | .date => built "date" | .time => built "time"
  | .timeTZ => built "timetz" | .timestamp => built "timestamp" | .timestampTZ => built "timestamptz"
  | .interval => built "interval" | .uuid => built "uuid" | .json => built "json" | .jsonb => built "jsonb"
  | .bytea => built "bytea" | .name => built "name" | .bit => built "bit" | .varbit => built "varbit"
  | .intervalRange _ | .array _ | .declaredArray .. => none
where built (n : Name) : Option (Option Name × Name) := some (some "pg_catalog",n)

def bindType (s : State) (t : DataType) : Option TypeEntry := do
  guard t.modifiers.isEmpty
  let (ns,n) ← typeName t.name.scalarBase
  guard (s.closedTypes.contains n && ns.all s.usableSchemas.contains)
  let base ← (ns.map List.singleton |>.getD s.searchPath).findSome? fun schema =>
    s.types.find? (fun ty => ty.schema == schema && ty.name == n)
  guard base.defined
  if !t.name.isArray then return base
  let oid ← base.arrayOid
  let row ← s.types.find? (·.oid == oid)
  guard (row.defined && row.isArray)
  return row

/-- A negative lookup needs an observed complete, accessible name domain. A missing
array row, an undefined shell or an unsupported modifier supplies no absence evidence. -/
def missingType (s : State) (t : DataType) := Id.run do
  unless t.modifiers.isEmpty && !t.name.isArray do return false
  let some (ns,n) := typeName t.name | return false
  let path := ns.map List.singleton |>.getD s.searchPath
  return s.closedTypes.contains n && path.all s.usableSchemas.contains &&
    !s.types.any (fun row => row.name == n && path.contains row.schema)

def classified (s : State) (t : DataType) := (bindType s t).isSome || missingType s t

def bindFunction (s : State) (f : ConversionFunction) : Option Proc := do
  guard (s.closedFunctions.contains f.name && f.schema.all s.usableSchemas.contains)
  let args ← f.arguments
  let ids ← args.mapM fun t => (bindType s t).map (·.oid)
  (f.schema.map List.singleton |>.getD s.searchPath).findSome? fun schema =>
    s.functions.find? (fun p => p.name == f.name && p.schema == schema && p.args == ids)

inductive LookupIssue where
  | outside
  | sql (state : String)
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Lookup (α : Type) := Except LookupIssue α

private def lookupWithin (b : Bool) : Lookup Unit := unless b do throw .outside
private def lookupRequire (b : Bool) (state : String) : Lookup Unit := unless b do throw (.sql state)

private def modifierInt : Advanced.Expr → Lookup Int
  | .literal (.int n) => pure n
  | .unary .neg (.literal (.int n)) => pure (-(n : Int))
  | .literal (.text t) | .column none t none => do
    let trimmed := t.trimAscii.toString
    if let some i := trimmed.toInt? then return i
    -- PostgreSQL also accepts base-prefixed and underscored integer input.
    if trimmed.toList.any Char.isDigit then throw .outside
    throw (.sql "22P02")
  | .binary .. => throw (.sql "42601")
  | _ => throw .outside

def modifierExprs (type : DataType) : List Advanced.Expr :=
  type.modifierValues.map fun n =>
    if n < 0 then .unary .neg (.literal (.int n.natAbs)) else .literal (.int n.toNat)

def checkTypeModifiers (schema : Option Name) (name kind : String) (items : List Advanced.Expr) : Lookup Unit := do
  if items.isEmpty then return
  if kind == "e" then throw (.sql "42601")
  lookupWithin (schema == some "pg_catalog")
  let stock := ["numeric","bpchar","varchar","bit","varbit","time","timetz","timestamp","timestamptz","interval"]
  unless stock.contains name do throw .outside
  let ns ← items.mapM modifierInt
  lookupWithin (ns.all (fun n => -2147483648 ≤ n && n ≤ 2147483647))
  match name, ns with
  | "numeric", [p] => lookupRequire (1 ≤ p && p ≤ 1000) "22023"
  | "numeric", [p,scale] => lookupRequire (1 ≤ p && p ≤ 1000 && -1000 ≤ scale && scale ≤ 1000) "22023"
  | "bpchar",[n] | "varchar",[n] => lookupRequire (1 ≤ n && n ≤ 10485760) "22023"
  | "bit",[n] | "varbit",[n] => lookupRequire (1 ≤ n && n ≤ 83886080) "22023"
  | "time",[n] | "timetz",[n] | "timestamp",[n] | "timestamptz",[n] => lookupRequire (0 ≤ n) "22023"
  | "interval",[p] => lookupRequire (0 ≤ p) "22023"
  | "numeric", _ => throw (.sql "22023")
  | _,_ => throw .outside

private def currentDatabase (s : State) (name : Name) : Lookup Unit := do
  let some scope := s.identityScope? | throw .outside
  lookupRequire (name == scope.database) "0A000"

/-- The caller can supply positive row-type evidence without asserting that its
entire pg_class and pg_attribute inventories are closed. -/
private def anchoredType (s : State) (path : List Name) : Lookup TypeEntry := do
  let some scope := s.identityScope? | throw .outside
  let (ns,rel,col) ← match path with
    | [rel,col] => pure (none,rel,col)
    | [ns,rel,col] => pure (some ns,rel,col)
    | [db,ns,rel,col] => do currentDatabase s db; pure (some ns,rel,col)
    | _ => throw .outside
  lookupWithin (ns.all s.usableSchemas.contains)
  let some a := scope.anchors.find? (fun a => a.relation == rel && a.column == col &&
    (ns.map (· == a.schema)).getD a.visible) | throw .outside
  let some t := s.types.find? (·.oid == a.typeOid) | throw .outside
  lookupWithin t.defined
  return t

private def typeReference (checkDatabase : Name → Lookup Unit) :
    RoutineTargetType → Lookup (ObjectTypeName × List Advanced.Expr)
  | .named t => pure (t, modifierExprs t.base)
  | .modified t mods [] => pure (t,mods)
  | .modified t mods [db] => do checkDatabase db; pure (t,mods)
  | .modified .. => throw (.sql "42601")
  | .columnType .. => throw .outside

/-- Resolve COMMENT, ALTER EXTENSION and SECURITY LABEL type addresses using
their own pg_type inventories. Only the element owns the typmod input function.
A valid modifier never changes the selected scalar or array OID. -/
def addressType (database : Name) (bind : DataType → Option α)
    (identity : α → Option Name × Name × String) (written : RoutineTargetType) : Lookup α := do
  let (ref,mods) ← typeReference (fun db => lookupRequire (db == database) "0A000") written
  let ty := ref.lookupType
  let base := ty.name.scalarBase
  let plain := if base matches .intervalRange _ then TypeName.interval else base
  let some scalar := bind ⟨plain,[]⟩ | throw .outside
  let (schema,name,kind) := identity scalar
  if name == "interval" && !mods.isEmpty then
    lookupWithin (base == .interval || (base matches .intervalRange _))
  checkTypeModifiers schema name kind mods
  if !ty.name.isArray then return scalar
  let some array := bind ⟨.array plain,[]⟩ | throw .outside
  return array

/-- A written Typename identifies the element OID or its one registered array
OID. SETOF and declared dimensions do not change that identity. PostgreSQL
still evaluates type modifiers during lookup. -/
def resolveType (s : State) (written : RoutineTargetType) : Lookup TypeEntry := do
  if let .columnType _ path := written then return ← anchoredType s path
  let (ref,mods) ← typeReference (currentDatabase s) written
  let ty := ref.lookupType
  let base := ty.name.scalarBase
  let plain := if base matches .intervalRange _ then TypeName.interval else base
  let ty0 : DataType := ⟨plain,[]⟩
  let some scalar := bindType s ty0
    | if missingType s ty0 then throw (.sql "42704") else throw .outside
  if scalar.name == "interval" && !mods.isEmpty then
    lookupWithin (base == .interval || (base matches .intervalRange _))
  checkTypeModifiers (some scalar.schema) scalar.name scalar.kind mods
  if !ty.name.isArray then return scalar
  let some oid := scalar.arrayOid | throw (.sql "42704")
  let some ar := s.types.find? (·.oid == oid) | throw .outside
  lookupWithin (ar.defined && ar.isArray)
  return ar

def typeMissing (s : State) (t : RoutineTargetType) :=
  match resolveType s t with | .error (.sql "42704") => true | _ => false

def typeClassified (s : State) (t : RoutineTargetType) := (resolveType s t).isOk || typeMissing s t

/-- Bare function identities require a unique visible input signature.
OUT arguments are absent from pg_proc.proargtypes. Names and input modes do
not affect identity lookup in CREATE CAST and CREATE TRANSFORM. -/
def resolveFunction (s : State) (f : RoutineTarget) : Lookup Proc := do
  lookupRequire f.indirection.isEmpty "42601"
  let (ns,n) ← match f.path with
    | [n] => pure (none,n)
    | [ns,n] => pure (some ns,n)
    | [db,ns,n] => do currentDatabase s db; pure (some ns,n)
    | _ => throw .outside
  lookupWithin (s.closedFunctions.contains n && ns.all s.usableSchemas.contains)
  let path := ns.map List.singleton |>.getD s.searchPath
  lookupWithin (ns.isSome || !path.any (·.startsWith "pg_temp_"))
  let visible := path.flatMap fun schema => s.functions.filter fun p => p.schema == schema && p.name == n
  if let some written := f.arguments then
    let input := written.filter (·.mode != .output)
    lookupRequire (input.length ≤ 100) "54023"
    let args ← input.mapM fun a => return (← resolveType s a.type).oid
    let some p := visible.find? (·.args == args) | throw (.sql "42883")
    lookupRequire (p.kind != "p") "42809"
    return p
  let unshadowed := visible.foldl (fun (rows : List Proc) p =>
    if rows.any (·.args == p.args) then rows else rows ++ [p]) []
  match unshadowed.filter (·.kind != "p") with
  | [] => throw (.sql "42883")
  | [p] => return p
  | _ => throw (.sql "42725")

def contextCode : CastContext → String
  | .explicit => "e" | .assignment => "a" | .implicit => "i"

def binaryCompatible (a b : TypeEntry) := a.length == b.length && a.byValue == b.byValue && a.alignment == b.alignment &&
  !a.isArray && !b.isArray && !["c","d","e"].contains a.kind && !["c","d","e"].contains b.kind

def exactCastFunction (a b : TypeEntry) (p : Proc) := p.kind == "f" && !p.setResult && p.result == b.oid &&
  (p.args == [a.oid] || p.args == [a.oid,23] || p.args == [a.oid,23,16])

inductive MethodValid (s : State) (a b : TypeEntry) : CastMethod → String → Option Proc → Prop where
  | inout (different : a.oid ≠ b.oid) : MethodValid s a b .inout "i" none
  | binary (admin : s.superuser = true) (layout : binaryCompatible a b = true)
      (different : a.oid ≠ b.oid) : MethodValid s a b .binary "b" none
  | function (resolve : resolveFunction s f = .ok p) (signature : exactCastFunction a b p = true)
      (lengthCast : a.oid ≠ b.oid ∨ p.args.length ≥ 2) : MethodValid s a b (.function f) "f" (some p)

def dep (cl : String) (oid : Nat) (pinned : Bool) : List Dependency := if pinned then [] else [⟨cl,oid⟩]
def procDep (p : Option Proc) := p.toList.flatMap fun f => dep "pg_proc" f.oid f.pinned

def newCast (a b : TypeEntry) (method : String) (ctx : CastContext) (f : Option Proc) : CastRow :=
  ⟨a.oid,b.oid,method,contextCode ctx,f.map (·.oid),
    (dep "pg_type" a.oid a.pinned ++ dep "pg_type" b.oid b.pinned ++ procDep f).eraseDups,false,false,false⟩

def castEntry (s : State) (a b : TypeEntry) := s.casts.find? (fun c => c.source == a.oid && c.target == b.oid)
def transformEntry (s : State) (t : TypeEntry) (l : Language) := s.transforms.find? (fun c => c.type == t.oid && c.language == l.oid)
def languageEntry (s : State) (n : Name) := s.languages.find? (·.name == n)

def transformFn (s : State) (ret : Nat) (f : Option RoutineTarget) (result : Option Proc) : Bool :=
  match f,result with
  | none,none => true
  | some ref,some p => (resolveFunction s ref).toOption == some p && p.owned && p.executable && p.args == [2281] &&
    p.result == ret && p.volatility != "v" && p.kind == "f" && !p.setResult
  | _,_ => false

def putTransform (s : State) (t : TypeEntry) (l : Language) (fr toFn : Option Proc) : State := Id.run do
  let prev := transformEntry s t l
  let ds := (dep "pg_type" t.oid t.pinned ++ dep "pg_language" l.oid l.pinned ++ procDep fr ++ procDep toFn).eraseDups
  let row : Transform := ⟨t.oid,l.oid,fr.map (·.oid),toFn.map (·.oid),ds,false,false,prev.any (·.dependents)⟩
  if prev.isSome then return {s with transforms := s.transforms.map fun o => if some o == prev then row else o}
  return {s with transforms := s.transforms ++ [row]}

def malformedRoutine : ConversionDDL → Bool
  | .createCast _ _ (.function f) _ => !f.indirection.isEmpty
  | .createTransform _ _ _ f g => (f.toList ++ g.toList).any fun r => !r.indirection.isEmpty
  | _ => false

inductive Transition (s : State) : ConversionDDL → State → Prop where
  | createCast (syntaxOK : malformedRoutine (.createCast source target m ctx) = false)
      (src : resolveType s source = .ok a) (dst : resolveType s target = .ok b)
      (owner : a.owned || b.owned) (usage : a.usage && b.usage) (types : a.kind != "p" && b.kind != "p")
      (fresh : castEntry s a b = none) (method : MethodValid s a b m kind f) :
      Transition s (.createCast source target m ctx) {s with casts := s.casts ++ [newCast a b kind ctx f]}
  | dropCast (src : resolveType s source = .ok a) (dst : resolveType s target = .ok b) (found : castEntry s a b = some c)
      (owner : a.owned || b.owned) (clear : !(c.pinned || c.extension || c.dependents)) :
      Transition s (.dropCast g source target cas) {s with casts := s.casts.erase c}
  | absentCast (src : resolveType s source = .ok a) (dst : resolveType s target = .ok b) (fresh : castEntry s a b = none) :
      Transition s (.dropCast true source target cas) s
  | missingTypeCast (known : typeClassified s source && typeClassified s target)
      (absent : typeMissing s source || typeMissing s target) : Transition s (.dropCast true source target cas) s
  | missingTransformName (known : typeClassified s ty) (absent : typeMissing s ty || (languageEntry s n).isNone) :
      Transition s (.dropTransform true ty n cas) s
  | createTransform (syntaxOK : malformedRoutine (.createTransform replace ty n fr toFn) = false)
      (src : resolveType s ty = .ok t) (lang : languageEntry s n = some l)
      (rights : t.owned && t.usage && l.usage) (kind : t.kind != "p" && t.kind != "d")
      (available : (transformEntry s t l).all (fun x => replace && !x.extension && !x.pinned))
      (arms : fr.isSome || toFn.isSome)
      (fromHandler : transformFn s 2281 fr f = true) (toHandler : transformFn s t.oid toFn g = true) :
      Transition s (.createTransform replace ty n fr toFn) (putTransform s t l f g)
  | dropTransform (src : resolveType s ty = .ok t) (lang : languageEntry s n = some l)
      (found : transformEntry s t l = some row) (owner : t.owned = true) (clear : !(row.pinned || row.extension || row.dependents)) :
      Transition s (.dropTransform g ty n cas) {s with transforms := s.transforms.erase row}
  | absentTransform (src : resolveType s ty = .ok t) (lang : languageEntry s n = some l) (fresh : transformEntry s t l = none) :
      Transition s (.dropTransform true ty n cas) s

/-- A source-bound identity failure rules out every certified successor. -/
inductive IdentityRefuted (s : State) : ConversionDDL → String → Prop where
  | syntaxError (failed : malformedRoutine cmd = true) : IdentityRefuted s cmd "42601"
  | castSource (failed : resolveType s a = .error (.sql code)) :
      IdentityRefuted s (.createCast a b method ctx) code
  | castTarget (failed : resolveType s b = .error (.sql code)) :
      IdentityRefuted s (.createCast a b method ctx) code
  | handler (failed : resolveFunction s f = .error (.sql code)) :
      IdentityRefuted s (.createCast a b (.function f) ctx) code
  | fromHandler (failed : resolveFunction s f = .error (.sql code)) :
      IdentityRefuted s (.createTransform replace t lang (some f) toFn) code
  | toHandler (failed : resolveFunction s f = .error (.sql code)) :
      IdentityRefuted s (.createTransform replace t lang fr (some f)) code
  | transformType (failed : resolveType s t = .error (.sql code)) :
      IdentityRefuted s (.createTransform replace t lang f g) code
  | language (failed : languageEntry s lang = none) :
      IdentityRefuted s (.createTransform replace t lang f g) "42704"
  | sameInout (source : resolveType s a = .ok x) (target : resolveType s b = .ok x) :
      IdentityRefuted s (.createCast a b .inout ctx) "42P17"
  | sameBinary (source : resolveType s a = .ok x) (target : resolveType s b = .ok x) :
      IdentityRefuted s (.createCast a b .binary ctx) "42P17"

  | dropSource (err : resolveType s a = .error (.sql code)) :
      IdentityRefuted s (.dropCast false a b cascade) code
  | dropTarget (err : resolveType s b = .error (.sql code)) :
      IdentityRefuted s (.dropCast false a b cascade) code
  | missingCast (src : resolveType s a = .ok x) (dst : resolveType s b = .ok y)
      (absent : castEntry s x y = none) : IdentityRefuted s (.dropCast false a b cascade) "42704"
  | pinnedCast (src : resolveType s a = .ok x) (dst : resolveType s b = .ok y)
      (registered : castEntry s x y = some row) (pinned : row.pinned = true) :
      IdentityRefuted s (.dropCast false a b cascade) "2BP01"
  | dropTransformType (err : resolveType s t = .error (.sql code)) :
      IdentityRefuted s (.dropTransform false t lang cascade) code
  | dropLanguage (missing : languageEntry s lang = none) :
      IdentityRefuted s (.dropTransform false t lang cascade) "42704"
  | missingTransform (type : resolveType s t = .ok x) (language : languageEntry s lang = some l)
      (absent : transformEntry s x l = none) : IdentityRefuted s (.dropTransform false t lang cascade) "42704"

private theorem failedHandler (err : resolveFunction s f = .error (.sql code)) :
    transformFn s oid (some f) result = false := by
  cases result <;> simp [transformFn,err,Except.toOption]

theorem IdentityRefuted.excludes (h : IdentityRefuted s cmd code) : ¬ Transition s cmd after := by
  intro step
  cases h with
  | syntaxError failed =>
    cases step <;> first
      | (expose_names; exact Bool.noConfusion (syntaxOK.symm.trans failed))
      | (change false = true at failed; cases failed)
  | castSource failed => cases step <;> simp_all
  | castTarget failed => cases step <;> simp_all
  | transformType failed => cases step <;> simp_all
  | language failed => cases step <;> simp_all
  | handler failed =>
    cases step with
    | createCast _ _ _ _ _ _ _ how => cases how <;> simp_all
  | fromHandler failed =>
    cases step with
    | createTransform _ _ _ _ _ _ _ hf _ => rw [failedHandler failed] at hf; contradiction
  | toHandler failed =>
    cases step with
    | createTransform _ _ _ _ _ _ _ _ hg => rw [failedHandler failed] at hg; contradiction
  | sameInout ha hb =>
    cases step with
    | createCast _ _ _ _ _ _ _ how => cases how <;> simp_all
  | sameBinary ha hb =>
    cases step with
    | createCast _ _ _ _ _ _ _ how => cases how <;> simp_all

  | dropSource err => cases step <;> simp_all
  | dropTarget err => cases step <;> simp_all
  | missingCast ht hu missing => cases step <;> simp_all
  | pinnedCast ht hu registered pinned => cases step <;> simp_all
  | dropTransformType err => cases step <;> simp_all
  | dropLanguage missing => cases step <;> simp_all
  | missingTransform ht hl missing => cases step <;> simp_all

structure Certificate (inventory : Option State) (cmd : ConversionDDL) where
  before : State
  supplied : inventory = some before
  input : legal before = true
  after : State
  step : Transition before cmd after
  output : legal after = true

end SQLean.ConversionContract
