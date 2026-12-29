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

/-- PostgreSQL labels a negative constant or a non-int4 constant when
deparsing it. A quoted input literal instead acquires the target type. -/
private def integerConstant (n : Int) (typ : String) : String :=
  if typ == "int4" && n ≥ 0 then toString n
  else
    let label := match typ with
      | "int2" => "smallint" | "int4" => "integer" | _ => "bigint"
    "'" ++ toString n ++ "'::" ++ label

private def integerSource (n : Int) : Evaluation (Option String) := do
  if TypeDefinitionContract.fits ⟨"int4",-1,none⟩ n then return some (integerConstant n "int4")
  if TypeDefinitionContract.fits ⟨"int8",-1,none⟩ n then return some (integerConstant n "int8")
  pending "numeric literal deparsing"

private def scalarDefault (d : Entry) (e : Advanced.Expr) : Evaluation (Option String) := do
  if e == .setToDefault then err "42601"
  if e == .null then return none
  -- For canonical positive decimals within precision and at exactly
  -- the declared scale, no rounding or display normalization is needed.
  if d.base == ⟨"pg_catalog","numeric"⟩ && d.modifier ≥ 4 then
    if let .literal (.text s) := e then
      if let [w,f] := s.splitOn "." then
        let packed := (d.modifier - 4).toNat
        let prec := packed / 65536
        let scale := packed % 65536
        if !w.isEmpty && !w.startsWith "0" && !f.isEmpty && w.toList.all Char.isDigit &&
            f.toList.all Char.isDigit && f.length == scale && w.length + scale ≤ prec then return some s
  if isInteger d then
    if let some n := integerExpr e then
      if TypeDefinitionContract.fits (integerField d) n then return ← integerSource n
      -- Integer casts on typed constants can remain as unevaluated expressions.
      pending "integer narrowing expression"
    match e with
    | .literal (.text s) =>
      if let some n := s.toInt? then
        unless s == toString n do pending "noncanonical integer input"
        if TypeDefinitionContract.fits (integerField d) n then return some (integerConstant n d.base.name) else err "22003"
      else pending "integer input conversion"
    | .literal (.bool _) => err "42804"
    | _ => pending "domain default expression"
  if d.base == ⟨"pg_catalog","text"⟩ then
    if let some n := integerExpr e then return ← integerSource n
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

/-- PostgreSQL resolves a cast target before transforming its argument.
A named cast therefore needs its own closed name even if the argument is
an illegal DEFAULT. Array targets additionally require the registered
implicit array of the resolved element type. -/
private def castTarget (s : State) (t : DataType) : Evaluation Unit := do
  let (base,dims) := arrayShape t.name
  let resolved ← match base with
    | .named ns n => some <$> lookup s ns n
    | .negativeScaleNumeric .. | .intervalRange .. => pending "domain cast target shape"
    | _ => if dims == 0 then pure none
           else some <$> lookup s (some "pg_catalog") (SelectContract.typeNameLabel base)
  if let some row := resolved then
    unless ["b","c","d","e","m","r"].contains row.kind do
      pending "domain cast target kind"
    if dims > 0 then
      let some array := row.array | err "42704"
      let _ ← lookup s (some array.schema) array.name
      pure ()
  unless t.modifiers.isEmpty do pending "domain cast target modifiers"

/-- A declaration can fail on its target or a cast before one of these
catalog-independent errors is encountered. -/
inductive Obstacle where
  | key | generated | attributes | inheritance
  | defaultMarker | subquery | defaultColumn | missingColumn
  deriving BEq, DecidableEq

def Obstacle.state : Obstacle → String
  | .key | .defaultMarker => "42601"
  | .generated => "XX000"
  | .inheritance => "42P17"
  | .attributes | .subquery | .defaultColumn => "0A000"
  | .missingColumn => "42703"

structure Preparation where
  input : Option Advanced.Expr
  obstacle : Option Obstacle

private def unknownCheckColumn : Advanced.Expr → Bool
  -- timezone(zone, value) resolves its first SQL argument first.
  | .pgScalar .atTimeZone [_,.column none zone none]
  | .unary .not (.column none zone none) =>
    DDLContract.exactName zone && zone.toLower != "value"
  | _ => false

/-- Extract the first input independently of the results of resolving
casts. The actual cast checks remain ordered before this test in inspect. -/
def inputPlan (isCheck : Bool) (e : Advanced.Expr) : Preparation :=
  let issue := match DDLContract.firstInput (fun _ => .ok ()) () 1024 e with
    | .ok .defaultMarker => some Obstacle.defaultMarker
    | .ok .sublink => some .subquery
    | .ok (.column ..) =>
      if !isCheck then some .defaultColumn
      else if unknownCheckColumn e then some .missingColumn
      else if let .pgScalar .atTimeZone [.column none n none,.column none "value" none] := e then
        if DDLContract.exactName n && n.toLower != "value" then some .missingColumn else none
      else none
    | _ => none
  ⟨some e,issue⟩

def clausePlan (create : Bool) (c : WrittenDomainClause) : Preparation := Id.run do
  let .rule r := c | return ⟨none,some .key⟩
  match r.clause with
  | .identity .. | .generated .. => return ⟨none,some .generated⟩
  | .key .. | .exclude .. | .references .. => return ⟨none,some .key⟩
  | .keyAttributes => return ⟨none,some .attributes⟩
  | .check e =>
    if create && r.attributes.contains .noInherit then return ⟨none,some .inheritance⟩
    if r.attributes.any (fun a => match a with
      | .deferrable _ | .initiallyDeferred _ => true
      | _ => false) then return ⟨none,some .attributes⟩
    return inputPlan true e
  | .defaultValue e => return inputPlan false e
  | _ => return ⟨none,none⟩

private def inspect (s : State) (p : Preparation) : Evaluation Unit := do
  let _ ← p.input.mapM (DDLContract.firstInput (castTarget s) (.uncovered "domain expression recursion budget") 1024)
  match p.obstacle with
  | some reason => err reason.state
  | none => pure ()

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
  | _+1,.isNull (.column none "value" none) neg => do
    unless allowValue && d.base.schema == "pg_catalog" &&
      s.types.any (fun t => t.id == d.base && t.kind == "b") do pending "domain VALUE null test"
    return ⟨"bool",if neg then "(VALUE IS NOT NULL)" else "(VALUE IS NULL)",[]⟩
  | fuel+1,.binary .and a@(.isNull ..) b@(.isNull ..) => do
    let x ← scalar s d allowValue fuel a
    let y ← scalar s d allowValue fuel b
    return ⟨"bool","(" ++ x.sql ++ " AND " ++ y.sql ++ ")",[]⟩
  | fuel+1,.isNull e@(.subscript (.column none "value" none) [.index (.literal (.int _))]) negated => do
    let x ← scalar s d allowValue fuel e
    unless x.type == "int4" do pending "domain subscript element"
    return ⟨"bool","(" ++ x.sql ++ (if negated then " IS NOT NULL)" else " IS NULL)"),[]⟩
  | _+1,.regex (.column none "value" none) (.literal (.text pattern)) false false => do
    -- Regex evaluation is deferred until checking a value. Preserve the
    -- decoded pattern under standard_conforming_strings, including backslashes.
    unless allowValue && d.base == ⟨"pg_catalog","text"⟩ && !pattern.toList.contains '\u0000' do
      pending "domain regular expression operands"
    return ⟨"bool","(VALUE ~ '" ++ pattern.replace "'" "''" ++ "'::text)",[]⟩
  | fuel+1,.binary op a b => do combine op (← scalar s d allowValue fuel a) (← scalar s d allowValue fuel b)
  | fuel+1,.concat a b => do
    let _ ← scalar s d allowValue fuel a
    let _ ← scalar s d allowValue fuel b
    pending "concatenation coercion"
  | fuel+1,.cast a t => do
    castTarget s t
    let v ← scalar s d allowValue fuel a
    match t.name with
    | .int | .doublePrecision | .text => coerce v (SelectContract.typeNameLabel t.name)
    | _ => pending "domain cast target"

  | fuel+1,.fieldSelect sub@(.subscript (.column none "value" none) [.index (.literal (.int _))]) _ => do
    let _ ← scalar s d allowValue fuel sub
    pending "domain array element field"
  | _+1,.fieldSelect (.column none "value" none) field => do
    -- Composite notation can also denote a visible single-argument
    -- function. A non-composite base alone cannot refute that lookup.
    if allowValue && d.base == ⟨"pg_catalog","int4"⟩ &&
        s.closedRoutines.contains field && !s.routines.any (·.name == field) then err "42809"
    pending "domain field or functional projection"
  | fuel+1,.subscript a [.index i] => do
    if allowValue && d.base == ⟨"pg_catalog","int4"⟩ && a == .column none "value" none &&
        (i matches .literal (.int _)) then err "42804"
    let a ← scalar s d allowValue fuel a
    let i ← scalar s d allowValue fuel i
    if a.type == "_int4" && i.type == "int4" then return ⟨"int4","(" ++ a.sql ++ ")[" ++ i.sql ++ "]",[]⟩
    pending "subscript transformation"
  | fuel+1,.call [name] args => do
    let values ← args.mapM (scalar s d allowValue fuel)
    unless s.closedRoutines.contains name do pending "closed routine inventory"
    let visible := s.routines.filter fun r => r.name == name && s.searchPath.contains r.schema
    if visible == [⟨"pg_catalog",name⟩] then
      if name == "area" && args == [.column none "value" none] &&
          d.base == ⟨"pg_catalog","box"⟩ then return ⟨"float8","area(VALUE)",[]⟩
      -- pg_catalog.cardinality(anyarray) returns int4 for an int4[] VALUE.
      -- Exclude an earlier type-name coercion or a shadowing overload.
      if s.stockScalars && name == "cardinality" && args == [.column none "value" none] &&
          d.base == ⟨"pg_catalog","_int4"⟩ && s.closedNames.contains name &&
          d.id.name != name && !s.types.any (fun t => t.id.name == name && s.searchPath.contains t.id.schema) then
        return ⟨"int4","cardinality(VALUE)",[]⟩
      if name == "random" && args.isEmpty then return ⟨"float8","random()",[]⟩
      if let [.column none "value" none, .literal (.int dim)] := args then
        if name == "array_length" && values.map Scalar.type == ["_int4","int4"] then
          return ⟨"int4","array_length(VALUE, " ++ toString dim ++ ")",[]⟩
      if name == "upper" && args == [.column none "value" none] &&
          ["int4range","int4multirange"].contains d.base.name then
        return ⟨"int4","upper(VALUE)",[]⟩
    if visible.isEmpty && s.closedNames.contains name && !(s.types.any fun t => t.id.name == name && s.searchPath.contains t.id.schema) then
      err "42883"
    pending "domain function overload"
  | _,_ => pending "domain scalar form"

/-- Canonical, non-exponential numeric literals preserve scale in typdefault.
Bounds keep all inputs within PostgreSQL's unconstrained numeric range. -/
private def fixedDecimal : Advanced.Expr → Option String
  | .decimal s => do
    let [w,f] := s.splitOn "." | none
    guard (s.length ≤ 128 && !w.isEmpty && (w == "0" || !w.startsWith "0") &&
      !f.isEmpty && w.toList.all Char.isDigit && f.toList.all Char.isDigit)
    return s
  | _ => none

/-- The numeric deparser adds a type label to integral output. Shift
the decimal point arithmetically, retaining all remaining scale digits. -/
private def scientificDecimal (raw : String) : Option String := do
  guard (raw.length ≤ 128)
  let [m,e] := raw.toLower.splitOn "e" | none
  let negative := e.startsWith "-"
  let exp ← (if negative then e.dropPrefix "-" else e.dropPrefix "+").toString.toNat?
  guard (exp ≤ 128)
  let (whole,frac) ← match m.splitOn "." with
    | [a,b] => some (a,b)
    | [a] => some (a,"")
    | _ => none
  guard (!whole.isEmpty && (whole ++ frac).toList.all Char.isDigit)
  -- A negative exponent moves digits from the integer part into the
  -- fraction. Pad on the left and preserve the entire resulting scale.
  if negative && exp > 0 then
    let cut := whole.length - exp
    let head ← ("0" ++ (whole.take cut).toString).toNat?
    let padding := String.ofList (List.replicate (exp - whole.length) '0')
    return toString head ++ "." ++ padding ++ (whole.drop cut).toString ++ frac
  let digits := whole ++ (frac.take exp).toString ++ String.ofList (List.replicate (exp - frac.length) '0')
  let n ← digits.toNat?
  if exp ≥ frac.length then return "'" ++ toString n ++ "'::numeric"
  return toString n ++ "." ++ (frac.drop exp).toString

/-- Numeric to integer is an assignment coercion, hidden by the deparser.
The catalog stores the typed tree without evaluating arithmetic. Explicit
casts remain visible. A comparison returns bool, which lacks an assignment
cast to integer. Regex and complement have no numeric operator. -/
private def numericAssignment (e : Advanced.Expr) : Option (Except String String) := do
  match e with
  | .decimal raw => return .ok (← fixedDecimal e <|> scientificDecimal raw)
  | .binary op x (.collate y path) =>
    -- transformCollateClause rejects a noncollatable argument before
    -- resolving the collation, even when its schema is absent.
    guard ((compareOp op).isSome && !path.isEmpty && path.length ≤ 2 && path.all DDLContract.exactName)
    let _ ← fixedDecimal x
    let _ ← fixedDecimal y
    return .error "42804"
  | .unary .pos x => return .ok ("(+ " ++ (← fixedDecimal x) ++ ")")
  | .unary .neg x =>
    let s ← fixedDecimal x
    if s.toList.all (fun c => c == '0' || c == '.') then return .ok s
    return .ok ("'-" ++ s ++ "'::numeric")
  | .cast x ⟨.int,[]⟩ => return .ok ("(" ++ (← fixedDecimal x) ++ ")::integer")
  | .binary op x y =>
    let a ← fixedDecimal x
    let b ← fixedDecimal y
    if (compareOp op).isSome then return .error "42804"
    let symbol ← match op with
      | .add => some "+" | .sub => some "-" | .mul => some "*" | .div => some "/"
      | .mod => some "%" | _ => none
    return .ok ("(" ++ a ++ " " ++ symbol ++ " " ++ b ++ ")")
  | .pgScalar .exponent [x,y] =>
    return .ok ("(" ++ (← fixedDecimal x) ++ " ^ " ++ (← fixedDecimal y) ++ ")")
  | .pgScalar .complement [x] => let _ ← fixedDecimal x; return .error "42883"
  | .regex x y _ _ =>
    let _ ← fixedDecimal x
    let _ ← fixedDecimal y
    return .error "42883"
  | .distinctFrom x y _ =>
    let _ ← fixedDecimal x
    let _ ← fixedDecimal y
    return .error "42804"
  | .pgScalar (.document _) [x] => let _ ← fixedDecimal x; return .error "42804"
  | _ => none

/-- The sign of a fixed-scale input is absent at zero. The fractional
digits are significant even when they are all zero. -/
private def numericText (negative : Bool) (whole : Nat) (frac : String) : String :=
  let sign := negative && !(whole == 0 && frac.toList.all (· == '0'))
  let magnitude := toString whole ++ (if frac.isEmpty then "" else "." ++ frac)
  if sign then "'-" ++ magnitude ++ "'::numeric"
  else if frac.isEmpty then "'" ++ magnitude ++ "'::numeric"
  else magnitude

private theorem numeric_zero_scale (frac : String) (digits : frac.toList.all (· == '0') = true)
    (present : frac.isEmpty = false) (negative : Bool) :
    numericText negative 0 frac = "0." ++ frac := by
  simp [numericText, digits, present]
  <;> rfl

private def quotedNumeric (raw : String) : Option String := do
  guard (raw.length ≤ 128)
  let neg := raw.startsWith "-"
  let magnitude := (if neg then raw.dropPrefix "-" else raw.dropPrefix "+").toString
  let (w,f) ← match magnitude.splitOn "." with
    | [w] => some (w,"")
    | [w,f] => some (w,f)
    | _ => none
  guard (!(w ++ f).isEmpty && (w ++ f).toList.all Char.isDigit)
  return numericText neg (← ("0" ++ w).toNat?) f

/-- A DEFAULT expression is transformed at definition time. The outer
assignment cast to numeric(p,s) is hidden in the catalog display and its
precision check happens when the expression is evaluated. -/
private def numericDefault (e : Advanced.Expr) : Option String := do
  match e with
  | .literal (.text t) => quotedNumeric t
  | .decimal _ | .unary .pos (.decimal _) | .unary .neg (.decimal _) =>
    let .ok sql ← numericAssignment e | none
    return sql
  | _ =>
    let (positive,x) := match e with
      | .unary .pos x => (true,x)
      | x => (false,x)
    if let .unary .pos _ := x then none
    let n ← integerExpr x
    let sql ← match integerSource n with
      | .ok (some sql) => some sql
      | _ => do
        guard (n.natAbs < 10 ^ 128)
        pure (numericText (n < 0) n.natAbs "")
    return if positive then "(+ " ++ sql ++ ")" else sql

private def checkedDefault (s : State) (d : Entry) (e : Advanced.Expr) : Evaluation (Option String) := do
  if s.stockScalars && d.base == ⟨"pg_catalog","text"⟩ then
    if let .collate (.literal (.text t)) p := e then
      let (ns,n) ← qualified s p
      unless ["C","POSIX"].contains n && ns.all (· == "pg_catalog") do pending "domain default collation"
      let path := ns.map List.singleton |>.getD s.searchPath
      let id := path.map (fun x => TypeDefinitionContract.Id.mk x n) |>.find? s.collations.contains
      unless id == some ⟨"pg_catalog",n⟩ && !t.contains (Char.ofNat 0) && !t.contains (Char.ofNat 92) do
        pending "domain default collation resolution"
      return some ("('" ++ t.replace "'" "''" ++ "'::text COLLATE \"" ++ n ++ "\")")
  if s.stockScalars && d.base == ⟨"pg_catalog","numeric"⟩ then
    if let some sql := numericDefault e then return some sql
  if let .unary .pos (.literal (.int n)) := e then
    if isInteger d || d.base == ⟨"pg_catalog","text"⟩ then
      unless s.stockScalars do pending "unary plus signature"
      let some sql ← integerSource n | pending "unary plus input"
      return some ("(+ " ++ sql ++ ")")
  if s.stockScalars && isInteger d then
    if let some assigned := numericAssignment e then
      match assigned with
      | .ok sql => return some sql
      | .error code => err code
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
    -- pg_get_expr hides the outer assignment coercion. Explicit casts
    -- and the inner argument coercions remain visible.
    return some (if v.type == "unknown" then coerced.sql else v.sql)

private def defaultValue (s : State) (d : Entry) (e : Advanced.Expr) : Evaluation (Option String) := do
  inspect s (inputPlan false e)
  checkedDefault s d e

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

private def checkedClause (s : State) (d : Entry) (c : WrittenDomainClause) : Evaluation Entry := do
  let .rule r := c | err "42601"
  match r.clause with
  | .check e =>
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
  | .defaultValue v => return {d with defaultValue := ← checkedDefault s d v}
  | .collate path =>
    let (ns,n) ← qualified s path
    if let some x := ns then requireSchema s x
    let path := ns.map List.singleton |>.getD s.searchPath
    let some id := path.map (fun x => TypeDefinitionContract.Id.mk x n) |>.find? s.collations.contains | err "42704"
    unless d.collation.isSome do err "42804"
    return {d with collation := some id}
  | _ => pending "domain constraint"

def namedCheck? (c : WrittenDomainClause) : Option Name := do
  let .rule r := c | none
  let .check _ := r.clause | none
  r.name

private def rejectDuplicate (d : Entry) (c : WrittenDomainClause) (plan : Preparation) : Evaluation Unit := do
  if plan.input.isSome then
    if let some name := namedCheck? c then
      if d.constraints.any (·.name == name) || d.expressionChecks.any (·.name == name) then err "42710"

private def applyClause (s : State) (d : Entry) (c : WrittenDomainClause) (create : Bool) : Evaluation Entry := do
  let p := clausePlan create c
  -- The explicit constraint name is claimed before transforming the
  -- predicate. Unsupported constraint kinds never reach the name lookup.
  rejectDuplicate d c p
  inspect s p
  checkedClause s d c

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

private def establish (s : State) (ns : Option Name) (n : Name) (t : RoutineTargetType) :
    Evaluation Entry := do
  let some schema := ns <|> s.creationSchema | err "3F000"
  unless s.schemas.contains schema do err "3F000"
  unless s.createSchemas.contains schema do err "42501"
  unless s.closedNames.contains n do pending "type name inventory"
  let id : TypeId := ⟨schema,n⟩
  if s.types.any (·.id == id) then
    if s.types.any (·.array == some id) then pending "moving the existing implicit array type"
    err "42710"
  let (base,modifier,dimensions) ← baseType s t
  return ⟨id,s.actor,base.id,modifier,dimensions,base.collation,none,false,[],[],some []⟩

/-- Collation is resolved before the default, and CHECK expressions
are transformed last regardless of their position in the definition. -/
def orderedClauses (clauses : List WrittenDomainClause) : List WrittenDomainClause :=
  let isCheck := fun c : WrittenDomainClause => match c with
    | .rule r => (r.clause matches .check _)
    | _ => false
  let isCollation := fun c : WrittenDomainClause => match c with
    | .rule r => (r.clause matches .collate _)
    | _ => false
  let declarations := clauses.filter fun c => !isCheck c && !isCollation c
  clauses.filter isCollation ++ declarations ++ clauses.filter isCheck

private structure Draft where
  value : Entry
  nullability : Option Bool := none
  defaultSeen : Bool := false
  collateSeen : Bool := false

private def recordClause (draft : Draft) (c : WrittenDomainClause) : Evaluation Draft := do
  if let .rule r := c then
    match r.clause with
    | .defaultValue _ =>
      if draft.defaultSeen then err "42601"
      return {draft with defaultSeen := true}
    | .nullable b =>
      if draft.nullability.any (· != b) then err "42601"
      return {draft with nullability := some b}
    | .collate _ =>
      if draft.collateSeen then err "42601"
      return {draft with collateSeen := true}
    | _ => pure ()
  return draft

private def advance (s : State) (draft : Draft) (c : WrittenDomainClause) : Evaluation Draft := do
  let next ← recordClause draft c
  let value ← applyClause s draft.value c true
  return {next with value}

private def register (s : State) (d : Entry) : Evaluation State := do
  let a := TypeDefinitionContract.arrayId d.id
  unless s.closedNames.contains a.name && a.name.utf8ByteSize ≤ 63 && !s.types.any (·.id == a) do pending "implicit array name"
  return {s with
    domains := s.domains ++ [d]
    types := s.types ++ [⟨d.id,"d",some a,d.collation,true⟩,⟨a,"b",none,d.collation,true⟩]}

private def resolveDomain (s : State) (ns : Option Name) (n : Name) : Evaluation Entry := do
  let t ← lookup s ns n
  unless t.kind == "d" do err "42809"
  let some d := s.domains.find? (·.id == t.id) | pending "domain metadata"
  unless s.superuser || s.actor == d.owner || s.ownedRoles.contains d.owner do err "42501"
  return d

private def changeEntry (s : State) (d : Entry) : WrittenDomainEdit → Evaluation Entry
  | .alter a => alter s d a
  | .setDefault e => do pure {d with defaultValue := ← defaultValue s d e}
  | .add c => applyClause s d c false
  | .create .. => pending "creation in alter branch"

private def editDomain (s : State) (ns : Option Name) (n : Name) (edit : WrittenDomainEdit) :
    Evaluation State := do
  match edit with
  | .create base clauses =>
    let d ← establish s ns n base
    let next ← (orderedClauses clauses).foldlM (advance s) {value := d}
    register s next.value
  | _ =>
    let d ← resolveDomain s ns n
    let next ← changeEntry s d edit
    return {s with domains := s.domains.map fun old => if old.id == d.id then next else old}

private def bindTarget (s : State) (cmd : WrittenDomain) : Evaluation (Option Name × Name) := do
  if let some code := ConstraintActions.domain cmd then err code
  unless legal s do pending "consistent catalog"
  qualified s cmd.path

def evaluate (s : State) (cmd : WrittenDomain) : Evaluation State := do
  let target ← bindTarget s cmd
  editDomain s target.1 target.2 cmd.edit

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
  unfold evaluate bindTarget
  rw [h]
  rfl


/-- Every committed domain transition has passed all declaration tests.
This property quantifies over the catalog and does not fix the first
error when an earlier target, cast, or constraint lookup can fail. -/
def obstruction : WrittenDomainEdit → Option Obstacle
  | .create _ clauses => (orderedClauses clauses).findSome? fun c => (clausePlan true c).obstacle
  | .setDefault e => (inputPlan false e).obstacle
  | .add c => (clausePlan false c).obstacle
  | .alter _ => none

private theorem before {α β : Type} {x : Evaluation α} {k : α → Evaluation β} {r : β}
    (ok : (x >>= k) = .ok r) : ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | ok a => exact ⟨a,rfl,ok⟩
  | error => cases ok

private theorem inspect_clear {s p u} (ok : inspect s p = .ok u) : p.obstacle = none := by
  obtain ⟨_,_,step⟩ := before ok
  cases h : p.obstacle with
  | none => rfl
  | some why => rw [h] at step; cases step

private theorem applied_clear {s d c create next}
    (ok : applyClause s d c create = .ok next) : (clausePlan create c).obstacle = none := by
  obtain ⟨_,_,step⟩ := before ok
  obtain ⟨_,check,_⟩ := before step
  exact inspect_clear check

private theorem draft_clear {s beforeDraft afterDraft} {cs : List WrittenDomainClause}
    (ok : cs.foldlM (advance s) beforeDraft = .ok afterDraft) :
    (cs.findSome? fun c => (clausePlan true c).obstacle) = none := by
  induction cs generalizing beforeDraft with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨_,step,rest⟩ := before ok
    obtain ⟨_,_,step⟩ := before step
    obtain ⟨_,applied,_⟩ := before step
    simp only [List.findSome?,applied_clear applied,ih rest]

private theorem changed_clear {s d edit next} (ok : changeEntry s d edit = .ok next) :
    obstruction edit = none := by
  cases edit with
  | create => cases ok
  | alter => rfl
  | add => exact applied_clear ok
  | setDefault =>
    obtain ⟨_,cooked,_⟩ := before ok
    obtain ⟨_,check,_⟩ := before cooked
    exact inspect_clear check

private theorem edited_clear {s ns n edit next} (ok : editDomain s ns n edit = .ok next) :
    obstruction edit = none := by
  unfold editDomain at ok
  split at ok
  · obtain ⟨_,_,step⟩ := before ok
    obtain ⟨_,draft,_⟩ := before step
    exact draft_clear draft
  · obtain ⟨_,_,step⟩ := before ok
    obtain ⟨_,changed,_⟩ := before step
    exact changed_clear changed

theorem Transition.clear {s cmd after} (h : Transition s cmd after) :
    obstruction cmd.edit = none := by
  obtain ⟨_,_,step⟩ := before h.2.1
  exact edited_clear step

theorem noSuccessor_of_obstruction {cmd : WrittenDomain} {why}
    (blocked : obstruction cmd.edit = some why) (s : State) :
    ¬ ∃ after, Transition s cmd after := by
  rintro ⟨_,ok⟩
  rw [ok.clear] at blocked
  cases blocked

end SQLean.WrittenDomainContract
