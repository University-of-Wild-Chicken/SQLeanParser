import SQLean.TypeDefinitionContract.Spec
import SQLean.SelectContract.Spec

namespace SQLean.WrittenDomainContract
open Advanced
abbrev TypeId := TypeDefinitionContract.Id

def profileName := "sqlean-pg16-domain-definitions-v0.1"

/-- A pg_type entry and its registered implicit array. Collation names retain
their namespace even when they equal the default collation of the database. -/
structure CatalogType where
  id : TypeId
  kind : String
  array : Option TypeId
  collation : Option TypeId
  usable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure ExpressionCheck where
  name : Name
  expression : String
  validated : Bool
  dropClear : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Entry where
  id : TypeId
  owner : Name
  base : TypeId
  modifier : Int
  dimensions : Nat
  collation : Option TypeId
  defaultValue : Option String
  notNull : Bool
  constraints : List TypeDefinitionContract.Constraint
  expressionChecks : List ExpressionCheck
  /-- All stored values, including columns of recursively dependent domains.
  Missing data excludes transitions requiring a scan. -/
  values : Option (List (Option Int))
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  database : Name
  actor : Name
  superuser : Bool
  ownedRoles : List Name
  schemas : List Name
  usableSchemas : List Name
  createSchemas : List Name
  creationSchema : Option Name
  searchPath : List Name
  closedNames : List Name
  temporarySchema : Option Name
  /-- Complete visible routine inventories for the listed base names. -/
  closedRoutines : List Name
  routines : List TypeId
  /-- Stock pg_catalog scalar operators and casts, with no competing visible overloads. -/
  stockScalars : Bool
  types : List CatalogType
  collations : List TypeId
  domains : List Entry
  deriving Repr, BEq, DecidableEq, Inhabited

def legal (s : State) : Bool :=
  let ids := s.types.map (·.id)
  let sane := fun (i : TypeId) => s.schemas.contains i.schema && DDLContract.exactName i.name
  DDLContract.exactName s.database && DDLContract.exactName s.actor && s.schemas.Nodup &&
    s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
    s.usableSchemas.all s.schemas.contains && s.createSchemas.all s.schemas.contains &&
    s.creationSchema.all s.schemas.contains && ids.Nodup && ids.all sane &&
    s.collations.Nodup && s.collations.all sane && s.closedNames.all DDLContract.exactName &&
    s.types.all (fun t => t.array.all (fun a => ids.contains a && a.schema == t.id.schema) &&
      t.collation.all s.collations.contains) &&
    s.temporarySchema.all s.schemas.contains && s.routines.all sane &&
    (s.domains.map (·.id)).Nodup && s.domains.all (fun d =>
      s.types.any (fun t => t.id == d.id && t.kind == "d" && t.collation == d.collation) &&
      ids.contains d.base && ((d.constraints.map (·.name)) ++ (d.expressionChecks.map (·.name))).Nodup && DDLContract.exactName d.owner)

inductive Issue where
  | rejected (sqlstate : String)
  | uncovered (obligation : String)
  deriving Repr, BEq, DecidableEq
abbrev Evaluation (α : Type) := Except Issue α

private def err {α} (state : String) : Evaluation α := .error (.rejected state)
private def pending {α} (obligation : String) : Evaluation α := .error (.uncovered obligation)

private def actualSchema (s : State) (n : Name) : Evaluation Name :=
  if n == "pg_temp" then
    match s.temporarySchema with
    | some ns => pure ns
    | none => pending "temporary schema initialization"
  else pure n

private def qualified (s : State) (path : List Name) : Evaluation (Option Name × Name) := do
  match path with
  | [n] => return (none,n)
  | [ns,n] => return (some (← actualSchema s ns),n)
  | [db,ns,n] => if db == s.database then return (some (← actualSchema s ns),n) else err "0A000"
  | _ => err "42601"

private def requireSchema (s : State) (ns : Name) : Evaluation Unit := do
  unless s.schemas.contains ns do err "3F000"
  unless s.usableSchemas.contains ns do err "42501"

private def lookup (s : State) (ns : Option Name) (n : Name) : Evaluation CatalogType := do
  if let some x := ns then requireSchema s x
  unless s.closedNames.contains n do pending "type name inventory"
  let path := ns.map List.singleton |>.getD s.searchPath
  let some t := path.findSome? (fun x => s.types.find? (·.id == ⟨x,n⟩)) | err "42704"
  return t

private def arrayShape : TypeName → TypeName × Nat
  | .array t => let (el,n) := arrayShape t; (el,n+1)
  | .declaredArray t _ bs => let (el,n) := arrayShape t; (el,n+max 1 bs.length)
  | t => (t,0)

def readModifier (n : TypeName) (ms : List Nat) : Evaluation Int := do
  match n,ms with
  | .bit,[] | .char,[] => return if n == .char then 5 else 1
  | .intervalRange _,_ => pending "interval field mask"
  | .negativeScaleNumeric p m,[] =>
    if 0 < p && p ≤ 1000 && 0 < m && m ≤ 1000 then return (65536*p+(2048-m)+4 : Nat)
    else err "22023"
  | _,[] => return -1
  | .varchar,[m] | .char,[m] =>
    if 0 < m && m ≤ 10485760 then return (m+4 : Nat) else err "22023"
  | .bit,[m] | .varbit,[m] =>
    if 0 < m && m ≤ 83886080 then return m else err "22023"
  | .time,[m] | .timeTZ,[m] | .timestamp,[m] | .timestampTZ,[m] => return min m 6
  | .interval,[m] => return 2147418112 + min m 6
  | .numeric,[p] => if 0 < p && p ≤ 1000 then return 65536*p+4 else err "22023"
  | .numeric,[p,scale] =>
    if 0 < p && p ≤ 1000 && scale ≤ 1000 then return 65536*p+scale+4 else err "22023"
  | _,_ => pending "type modifier input function"

private def baseType (s : State) (written : RoutineTargetType) : Evaluation (CatalogType × Int × Nat) := do
  let .named t := written | pending "anchored type or expression modifiers"
  let (element,innerDimensions) := arrayShape t.base.name
  let ns := match element with | .named schema _ => schema | _ => some "pg_catalog"
  let raw ← lookup s ns (SelectContract.typeNameLabel element)
  let dims := innerDimensions + max t.bounds.length (if t.arrayKeyword then 1 else 0)
  let base ← if dims == 0 then pure raw else do
    let some a := raw.array | err "42704"
    lookup s (some a.schema) a.name
  unless ["b","c","r","m","e","d"].contains base.kind do pending "pseudo or shell base type"
  unless base.usable do err "42501"
  if base.kind == "d" then pending "nested domain defaults and nullability"
  return (base,← readModifier element t.base.modifiers,dims)

private def integerField (d : Entry) : TypeDefinitionContract.FieldType := ⟨d.base.name,-1,none⟩
private def isInteger (d : Entry) := d.base.schema == "pg_catalog" && (TypeDefinitionContract.rank (integerField d)).isSome

private def integerExpr : Advanced.Expr → Option Int
  | .literal (.int n) => some (.ofNat n)
  | .unary .neg (.literal (.int n)) => some (-Int.ofNat n)
  | .unary .pos (.literal (.int n)) => some (.ofNat n)
  | _ => none

private def scalarDefault (d : Entry) (e : Advanced.Expr) : Evaluation (Option String) := do
  if e == .setToDefault then err "42601"
  if e == .null then return none
  if isInteger d then
    if let some n := integerExpr e then
      if TypeDefinitionContract.fits (integerField d) n then return some (toString n)
      -- Integer casts on typed constants can remain as unevaluated expressions.
      pending "integer narrowing expression"
    match e with
    | .literal (.text s) =>
      if let some n := s.toInt? then
        unless s == toString n do pending "noncanonical integer input"
        if TypeDefinitionContract.fits (integerField d) n then return some (toString n) else err "22003"
      else pending "integer input conversion"
    | .literal (.bool _) => err "42804"
    | _ => pending "domain default expression"
  if d.base == ⟨"pg_catalog","text"⟩ then
    if let some n := integerExpr e then return some (toString n)
  pending "domain default expression"

/-- The scalar transformer records the expression deparsed by PostgreSQL after
type resolution. Boolean disjunctions keep their operands until deparsing since
PostgreSQL flattens adjacent OR nodes. -/
private structure Scalar where
  type : String
  sql : String
  disjuncts : List String := []

private def typeSql (t : String) := match t with
  | "int4" => "integer" | "float8" => "double precision" | other => other

private def coerce (e : Scalar) (target : String) : Evaluation Scalar := do
  if e.type == target then return e
  if e.type == "unknown" && target == "text" then return ⟨target,e.sql ++ "::text",[]⟩
  if (e.type == "int4" && target == "float8") || (e.type == "float8" && target == "int4") ||
      (e.type == "varchar" && target == "text") then
    return ⟨target,"(" ++ e.sql ++ ")::" ++ typeSql target,[]⟩
  pending "domain expression coercion"

private def compareOp : BinOp → Option String
  | .lt => some "<" | .le => some "<=" | .gt => some ">" | .ge => some ">="
  | .eq => some "=" | .ne => some "<>" | _ => none

private def combine (op : BinOp) (a b : Scalar) : Evaluation Scalar := do
  if op == .or && a.type == "bool" && b.type == "bool" then
    let parts := (if a.disjuncts.isEmpty then [a.sql] else a.disjuncts) ++
      (if b.disjuncts.isEmpty then [b.sql] else b.disjuncts)
    return ⟨"bool","(" ++ String.intercalate " OR " parts ++ ")",parts⟩
  let target ← if [a.type,b.type].all (["int4","float8"].contains ·) then
      pure (if a.type == "float8" || b.type == "float8" then "float8" else "int4")
    else if [a.type,b.type].all (["text","varchar","unknown"].contains ·) then pure "text"
    else pending "domain operator types"
  let a ← coerce a target
  let b ← coerce b target
  let (token,result) ← match compareOp op with
    | some token => pure (token,"bool")
    | none =>
      unless target != "text" do pending "domain operator"
      let token ← match op with
        | .add => pure "+" | .sub => pure "-" | .mul => pure "*" | .div => pure "/"
        | _ => pending "domain operator"
      pure (token,target)
  return ⟨result,"(" ++ a.sql ++ " " ++ token ++ " " ++ b.sql ++ ")",[]⟩

private def scalar (s : State) (d : Entry) (allowValue : Bool) : Nat → Advanced.Expr → Evaluation Scalar
  | 0,_ => pending "domain expression recursion budget"
  | _+1,.setToDefault => err "42601"
  | _+1,.null => return ⟨"unknown","NULL",[]⟩
  | _+1,.literal (.int n) =>
    if n < 2147483648 then pure ⟨"int4",toString n,[]⟩ else pending "wide domain integer constant"
  | _+1,.literal (.text t) =>
    if t.contains '\\' then pending "escaped text deparsing" else pure ⟨"unknown","'" ++ t.replace "'" "''" ++ "'",[]⟩
  | _+1,.column none "value" none => do
    unless allowValue && d.base.schema == "pg_catalog" do pending "domain VALUE resolution"
    return ⟨d.base.name,"VALUE",[]⟩
  | fuel+1,.binary op a b => do combine op (← scalar s d allowValue fuel a) (← scalar s d allowValue fuel b)
  | fuel+1,.concat a b => do
    let _ ← scalar s d allowValue fuel a
    let _ ← scalar s d allowValue fuel b
    pending "concatenation coercion"
  | fuel+1,.cast a t => do
    let v ← scalar s d allowValue fuel a
    unless t.modifiers.isEmpty do pending "cast modifiers"
    match t.name with
    | .int | .doublePrecision | .text => coerce v (SelectContract.typeNameLabel t.name)
    | _ => pending "domain cast target"

  | fuel+1,.subscript a [.index i] => do
    let a ← scalar s d allowValue fuel a
    let i ← scalar s d allowValue fuel i
    if a.type == "_int4" && i.type == "int4" then return ⟨"int4","(" ++ a.sql ++ ")[" ++ i.sql ++ "]",[]⟩
    pending "subscript transformation"
  | fuel+1,.call [name] args => do
    let _ ← args.mapM (scalar s d allowValue fuel)
    unless s.closedRoutines.contains name do pending "closed routine inventory"
    let visible := s.routines.filter fun r => r.name == name && s.searchPath.contains r.schema
    if name == "random" && args.isEmpty && visible == [⟨"pg_catalog","random"⟩] then
      return ⟨"float8","random()",[]⟩
    if visible.isEmpty && s.closedNames.contains name && !(s.types.any fun t => t.id.name == name && s.searchPath.contains t.id.schema) then
      err "42883"
    pending "domain function overload"
  | _,_ => pending "domain scalar form"

private def defaultValue (s : State) (d : Entry) (e : Advanced.Expr) : Evaluation (Option String) := do
  if d.base == ⟨"pg_catalog","oid"⟩ then
    if let .literal (.text t) := e then
      if let some n := t.toNat? then
        if n < 4294967296 && t == toString n then return some ("'" ++ t ++ "'::oid")
  match scalarDefault d e with
  | .ok v => return v
  | .error (.rejected c) => err c
  | .error (.uncovered _) =>
    unless s.stockScalars do pending "stock scalar signatures"
    let v ← scalar s d false 1024 e
    unless d.base.schema == "pg_catalog" do pending "domain default target coercion"
    let coerced ← coerce v d.base.name
    return some coerced.sql

private def predicate (e : Advanced.Expr) : Option DomainPredicate := do
  let value : Advanced.Expr := .column none "value"
  match e with
  | .isNull x neg => if x == value then return .isNull neg else none
  | .binary op x y =>
    guard (x == value)
    let n ← integerExpr y
    let cmp ← [ComparisonOp.eq,.ne,.lt,.le,.gt,.ge].find? (·.toBinOp == op)
    return .compare cmp n
  | _ => none

/-- Only descend through nodes whose argument transformation checks the child
before overload, collation or operation resolution. -/
private def startsWithDefault (fuel : Nat) (e : Advanced.Expr) : Bool := match fuel,e with
  | _+1,.setToDefault => true
  | n+1,.binary _ a _ | n+1,.regex a _ _ _ | n+1,.unary _ a | n+1,.cast a _ | n+1,.collate a _ =>
    startsWithDefault n a
  | _,_ => false

private def checkName (d : Entry) : Evaluation Name := do
  let root := d.id.name ++ "_check"
  let names := d.constraints.map (·.name) ++ d.expressionChecks.map (·.name)
  let some name := (List.range (names.length+1)).map (fun i => root ++ (if i == 0 then "" else toString i))
      |>.find? (!names.contains ·) | pending "generated constraint name"
  unless name.utf8ByteSize ≤ 63 do pending "clipped constraint name"
  return name

private def addCheck (d : Entry) (label : Option Name) (p : DomainPredicate) (skip : Bool) : Evaluation Entry := do
  unless isInteger d && TypeDefinitionContract.boundedTest p do pending "domain CHECK operator resolution"
  let n ← match label with | some n => pure n | none => checkName d
  if d.constraints.any (·.name == n) || d.expressionChecks.any (·.name == n) then err "42710"
  unless skip do
    let some cells := d.values | pending "complete dependent-domain value scan"
    unless cells.all (TypeDefinitionContract.accepts p) do err "23514"
  return {d with constraints := d.constraints ++ [⟨n,p,!skip,true⟩]}

private def applyClause (s : State) (d : Entry) (c : WrittenDomainClause) (create : Bool) : Evaluation Entry := do
  let .rule r := c | err "42601"
  match r.clause with
  | .identity .. | .generated .. => err "XX000"
  | .key .. | .exclude .. | .references .. => err "42601"
  | .keyAttributes => err "0A000"
  | .check e =>
    if create && r.attributes.contains .noInherit then err "42P17"
    if r.attributes.contains (.deferrable true) || r.attributes.contains (.initiallyDeferred true) then err "0A000"
    if startsWithDefault 1024 e then err "42601"
    match e with
    | .decimal _ | .literal (.int _) => err "42804"
    | _ =>
      let skip := r.attributes.contains .notValid
      if let some p := predicate e then
        if isInteger d then return ← addCheck d r.name p skip
      unless s.stockScalars do pending "stock scalar signatures"
      let v ← scalar s d true 1024 e
      unless v.type == "bool" do pending "domain CHECK boolean coercion"
      let name ← match r.name with | some n => pure n | none => checkName d
      if d.constraints.any (·.name == name) || d.expressionChecks.any (·.name == name) then err "42710"
      unless skip || d.values == some [] do pending "domain expression value scan"
      return {d with expressionChecks := d.expressionChecks ++ [⟨name,v.sql,!skip,true⟩]}
  | .nullable b => return {d with notNull := !b}
  | .defaultValue v => return {d with defaultValue := ← defaultValue s d v}
  | .collate path =>
    let (ns,n) ← qualified s path
    if let some x := ns then requireSchema s x
    let path := ns.map List.singleton |>.getD s.searchPath
    let some id := path.map (fun x => TypeDefinitionContract.Id.mk x n) |>.find? s.collations.contains | err "42704"
    unless d.collation.isSome do err "42804"
    return {d with collation := some id}
  | _ => pending "domain constraint"

private def atom : DomainDefault → Advanced.Expr
  | .null => .null
  | .integer n => if n < 0 then .unary .neg (.literal (.int n.natAbs)) else .literal (.int n.natAbs)
  | .quoted s => .literal (.text s)

private def clauseOf : DomainClause → WrittenDomainClause
  | .defaultValue v => .rule ⟨none,.defaultValue (atom v),[]⟩
  | .nullability b => .rule ⟨none,.nullable (!b),[]⟩
  | .check n p =>
    let v : Advanced.Expr := .column none "value"
    let e := match p with | .isNull b => Advanced.Expr.isNull v b | .compare op i => .binary op.toBinOp v (atom (.integer i))
    .rule ⟨some n,.check e,[]⟩

def ofTypeDefinition (d : TypeDefinition) : Option WrittenDomain := do
  let path := d.schema.toList ++ [d.name]
  match d.action with
  | .createDomain t cs => return ⟨path,.create (.named ⟨t,false,false,[]⟩) (cs.map clauseOf)⟩
  | .alterDomain a => return ⟨path,.alter a⟩
  | _ => none

private def alter (s : State) (d : Entry) : DomainAlter → Evaluation Entry
  | .defaultValue none => return {d with defaultValue := none}
  | .defaultValue (some v) => do return {d with defaultValue := ← defaultValue s d (atom v)}
  | .nullability b => do
    if b && !d.notNull then
      let some cells := d.values | pending "complete dependent-domain value scan"
      unless cells.all Option.isSome do err "23502"
    return {d with notNull := b}
  | .addCheck n p skip => addCheck d n p skip
  | .validate n => do
    if let some e := d.expressionChecks.find? (·.name == n) then
      unless e.validated || d.values == some [] do pending "domain expression value scan"
      return {d with expressionChecks := d.expressionChecks.map fun x => if x.name == n then {x with validated := true} else x}
    let some c := d.constraints.find? (·.name == n) | err "42704"
    unless c.validated do
      let some cells := d.values | pending "complete dependent-domain value scan"
      unless cells.all (TypeDefinitionContract.accepts c.predicate) do err "23514"
    return {d with constraints := d.constraints.map fun x => if x.name == n then {x with validated := true} else x}
  | .dropCheck n guarded _ => do
    if let some e := d.expressionChecks.find? (·.name == n) then
      unless e.dropClear do pending "constraint dependents"
      return {d with expressionChecks := d.expressionChecks.filter (·.name != n)}
    if let some c := d.constraints.find? (·.name == n) then
      unless c.dropClear do pending "constraint dependents"
    else unless guarded do err "42704"
    return {d with constraints := d.constraints.filter (·.name != n)}

private def createDomain (s : State) (ns : Option Name) (n : Name) (t : RoutineTargetType)
    (clauses : List WrittenDomainClause) : Evaluation State := do
  let some schema := ns <|> s.creationSchema | err "3F000"
  unless s.schemas.contains schema do err "3F000"
  unless s.createSchemas.contains schema do err "42501"
  unless s.closedNames.contains n do pending "type name inventory"
  let id : TypeId := ⟨schema,n⟩
  if s.types.any (·.id == id) then
    if s.types.any (·.array == some id) then pending "moving the existing implicit array type"
    err "42710"
  let (base,modifier,dimensions) ← baseType s t
  let mut d : Entry := ⟨id,s.actor,base.id,modifier,dimensions,base.collation,none,false,[],[],some []⟩
  let mut nullability : Option Bool := none
  let mut defaultSeen := false
  let mut collateSeen := false
  for c in clauses do
    if let .rule r := c then
      match r.clause with
      | .defaultValue _ => if defaultSeen then err "42601" else defaultSeen := true
      | .nullable b => if nullability.any (· != b) then err "42601" else nullability := some b
      | .collate _ => if collateSeen then err "42601" else collateSeen := true
      | _ => pure ()
    d ← applyClause s d c true
  let a := TypeDefinitionContract.arrayId id
  unless s.closedNames.contains a.name && a.name.utf8ByteSize ≤ 63 && !s.types.any (·.id == a) do pending "implicit array name"
  return {s with
    domains := s.domains ++ [d]
    types := s.types ++ [⟨id,"d",some a,d.collation,true⟩,⟨a,"b",none,d.collation,true⟩]}

def evaluate (s : State) (cmd : WrittenDomain) : Evaluation State := do
  if let some code := ConstraintActions.domain cmd then err code
  unless legal s do pending "consistent catalog"
  let (ns,n) ← qualified s cmd.path
  if let .create t cs := cmd.edit then return ← createDomain s ns n t cs
  let t ← lookup s ns n
  unless t.kind == "d" do err "42809"
  let some d := s.domains.find? (·.id == t.id) | pending "domain metadata"
  unless s.superuser || s.actor == d.owner || s.ownedRoles.contains d.owner do err "42501"
  let next : Entry ← match cmd.edit with
    | .alter a => alter s d a
    | .setDefault e => do pure {d with defaultValue := ← defaultValue s d e}
    | .add c => applyClause s d c false
    | .create .. => pending "creation in alter branch"
  return {s with domains := s.domains.map fun old => if old.id == d.id then next else old}

def Transition (s : State) (cmd : WrittenDomain) (after : State) : Prop :=
  legal s = true ∧ evaluate s cmd = .ok after ∧ legal after = true

structure Certificate (s : State) (cmd : WrittenDomain) where
  after : State
  valid : Transition s cmd after

theorem noSuccessor {s cmd code} (h : evaluate s cmd = .error (.rejected code)) :
    ¬ ∃ after, Transition s cmd after := by
  rintro ⟨r,_,success,_⟩
  rw [h] at success
  contradiction

theorem noSuccessor_of_action (h : ConstraintActions.domain cmd = some code) :
    ¬ ∃ after, Transition s cmd after := by
  apply noSuccessor (code := code)
  unfold evaluate
  rw [h]
  rfl

end SQLean.WrittenDomainContract
