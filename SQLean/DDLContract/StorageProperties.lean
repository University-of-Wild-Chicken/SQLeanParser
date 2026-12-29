import SQLean.DDLContract.SchemaCreateSpec
import SQLean.SequenceContract.Parameters

namespace SQLean.DDLContract.TableStorage
open Advanced SelectContract TableNamespace

/-- Numbered attributes and stock operator/function identities are recorded in prefix order.
Positive attribute numbers denote plain partition keys. Zero denotes a stored expression. -/
structure PartitionKey where
  attnum : Nat
  expression : List String
  operatorClass : Name
  collation : Option Name
  deriving BEq, Repr, Inhabited

structure AttributeSetting where
  column : Name
  storage : Option Name := none
  compression : Option Name := none
  generated : List String := []
  identity : Option Name := none
  deriving BEq, Repr, Inhabited

/-- Creation-time sequence settings. The restart point can differ from
START. No observation of a later nextval is implied. -/
structure SequenceSettings where
  first : Int
  cache : Int
  cycle : Bool
  persistence : Name
  deriving BEq, Repr, Inhabited

structure OwnedSequence where
  name : Name
  column : Name
  dependency : Name
  type : Name
  start : Int
  increment : Int
  min : Int
  max : Int
  settings? : Option SequenceSettings := none
  deriving BEq, Repr, Inhabited

structure ConstraintIndex where
  /-- pg_index.indkey includes the non-key columns and preserves repetitions. -/
  attributes : List Nat
  keyCount : Nat
  nullsNotDistinct : Bool
  options : List String
  deriving BEq, Repr, Inhabited

structure ForeignKeyDetails where
  target : ObjectName
  referencedColumns : List Name
  referencedIndex : Name
  matchType : String
  updateAction : String
  deleteAction : String
  deleteColumns : List Nat
  deriving BEq, Repr, Inhabited

structure StoredConstraint where
  name : Name
  kind : Name
  deferrable : Bool
  deferred : Bool
  noInherit : Bool
  definition : List String
  index : Option ConstraintIndex := none
  foreignKey : Option ForeignKeyDetails := none
  deriving BEq, Repr, Inhabited

structure Bound where
  kind : Name
  lowerLimit : Option Int := none
  upperLimit : Option Int := none
  values : List (Option Int) := []
  deriving BEq, Repr, Inhabited

private def intDatum : Advanced.Expr → Option Int
  | .literal (.int n) => if n ≤ 2147483647 then some (Int.ofNat n) else none
  | .unary .neg (.literal (.int n)) => if n ≤ 2147483648 then some (-(Int.ofNat n)) else none
  | _ => none

def toBound (method : Name) (clause : TablePartitionBound) : Option Bound := do
  match clause with
  | .fallback => return {kind:="default"}
  | .list es =>
    guard (method == "list" && !es.isEmpty)
    let vals ← es.mapM fun e => match e with | .null => some none | x => some <$> intDatum x
    return {kind:="list",values:=vals.eraseDups}
  | .range [first] [last] =>
    guard (method == "range")
    let lo ← match first with | .minimum => some none | .value e => some <$> intDatum e | _ => none
    let hi ← match last with | .maximum => some none | .value e => some <$> intDatum e | _ => none
    return {kind:="range",lowerLimit:=lo,upperLimit:=hi}
  | _ => none

private def before (lo hi : Option Int) : Bool := match lo,hi with | some l,some h => l < h | _,_ => true

def Bound.nonempty (b : Bound) : Bool := b.kind != "range" || before b.lowerLimit b.upperLimit

def Bound.overlaps (a b : Bound) : Bool :=
  if a.kind == "default" || b.kind == "default" then a.kind == b.kind
  else if a.kind == "list" && b.kind == "list" then a.values.any b.values.contains
  else if a.kind == "range" && b.kind == "range" then before a.lowerLimit b.upperLimit && before b.lowerLimit a.upperLimit
  else true

structure Properties where
  bound : Option Bound := none
  partition : Option (Name × List PartitionKey) := none
  attributes : List AttributeSetting := []
  constraints : List StoredConstraint := []
  sequences : List OwnedSequence := []
  options : List String := []
  toastOptions : Option (List String) := none
  deriving BEq, Repr, Inhabited

def columnIndex (cols : List Column) (n : Name) : Option (Nat × Column) := do
  let (c,i) ← cols.zipIdx.find? fun (c,_) => c.name == n
  return (i+1,c)

private def binaryIntOp : BinOp → Option Name
  | .add => some "+" | .sub => some "-" | .mul => some "*" | .div => some "/" | .mod => some "%" | _ => none

private def foldInt4 (op : BinOp) (l r : Int) : Option Int := do
  let n ← match op with
    | .add => some (l + r) | .sub => some (l - r) | .mul => some (l * r)
    | .div => if r == 0 then none else some (l.tdiv r)
    | .mod => if r == 0 then none else some (l.tmod r)
    | _ => none
  guard (-2147483648 ≤ n && n ≤ 2147483647)
  return n

/-- pg_attrdef stores the unplanned expression. PostgreSQL also plans a
copy to check immutability. Separating the input references and the fold
preserves the earlier generated-column error even when a different subtree
contains a division by zero. A variable operand does not fold to a value. -/
private structure Arithmetic where
  terms : List String
  generatedReference : Bool
  folded : Except String (Option Int)

private def arithmetic (cols : List Column) (unavailable : List Name) :
    Advanced.Expr → Option Arithmetic
  | .column none n none => do
    let (i,c) ← columnIndex cols n
    guard (c.type == ⟨.int,[]⟩)
    return ⟨["var",toString i], unavailable.contains n, .ok none⟩
  | .binary op l r => do
    let fn ← binaryIntOp op
    let a ← arithmetic cols unavailable l
    let b ← arithmetic cols unavailable r
    let folded : Except String (Option Int) := do
      let lv ← a.folded
      let rv ← b.folded
      let (some x,some y) := (lv,rv) | return none
      if y == 0 && (op == .div || op == .mod) then throw "22012"
      let some value := foldInt4 op x y | throw "22003"
      return some value
    return ⟨["int4",fn] ++ a.terms ++ b.terms,a.generatedReference || b.generatedReference,folded⟩
  | value => do
    let n ← intDatum value
    return ⟨["int",toString n],false,.ok (some n)⟩

private def storedInt4 (cols : List Column) (unavailable : List Name)
    (expr : Advanced.Expr) : Option (List String × Option Int) := do
  let result ← arithmetic cols unavailable expr
  guard (!result.generatedReference)
  return (result.terms, ← result.folded.toOption)

/-- Only a complete arithmetic binding can justify a planning error. -/
def generatedFailure (c : CreateTable) : Option String := do
  let decls := c.options.declarations
  guard (!decls.isEmpty && c.options == {declarations:=decls} && c.constraints.isEmpty &&
    (c.columns.map Column.name).Nodup && c.columns.all (fun x => x.type == ⟨.int,[]⟩ &&
      userColumn x.name && x.defaultValue.isNone && !x.primaryKey && !x.unique && x.nullable.isNone))
  let mut expressions := []
  let mut cols := []
  for decl in decls do
    let .column col rules := decl | none
    cols := col :: cols
    if rules.isEmpty then continue
    let [⟨none,.generated e true,[]⟩] := rules | none
    expressions := (col.name,e) :: expressions
  guard (cols.reverse == c.columns)
  let unavailable := expressions.map Prod.fst
  for (_,e) in expressions.reverse do
    let result ← arithmetic c.columns unavailable e
    if result.generatedReference then return "42P17"
    if let .error code := result.folded then return code
  none

def generatedInt4 (cols : List Column) (generated : List Name) (expr : Advanced.Expr) : Option (List String) :=
  if expr == .null then some ["int4-null"] else Prod.fst <$> storedInt4 cols generated expr

/-- Attribute references in generation expressions always resolve against
the complete table. Even a later generated column cannot be an input. -/
private def inputAttnum (cols : List Column) (generated : List Name) (name : Name)
    (ty : TypeName) : Option String := do
  let (attnum,col) ← columnIndex cols name
  guard (!generated.contains name && col.type == ⟨ty,[]⟩)
  return toString attnum

def generatedExpression (cols : List Column) (generated : List Name) (dest : DataType)
    (expr : Advanced.Expr) (defaultCollation : Bool) : Option (List String) := do
  guard dest.modifiers.isEmpty
  match dest.name,expr with
  | .int,.nullIf (.column none n none) value =>
    let input ← inputAttnum cols generated n .int
    let constant ← intDatum value
    return ["nullif-int4","var",input,"int",toString constant]
  | .int,.binary .add (.column none n none) (.call fn [.column none m none]) =>
    guard (defaultCollation && (fn == ["length"] || fn == ["pg_catalog","length"]))
    let input ← inputAttnum cols generated n .int
    let attnum ← inputAttnum cols generated m .text
    return ["int4","+","var",input,"length",attnum]
  | .int,.binary op (.cast (.column none n none) ⟨.int,[]⟩) value =>
    guard defaultCollation
    let fn ← binaryIntOp op
    let input ← inputAttnum cols generated n .text
    let constant ← intDatum value
    return ["int4",fn,"text-to-int4","var",input,"int",toString constant]
  | .int,_ => generatedInt4 cols generated expr
  | .bigInt,.binary .mul (.column none n none) value =>
    let input ← inputAttnum cols generated n .bigInt
    let constant ← intDatum value
    return ["int84","*","var",input,"int",toString constant]
  | .varchar,.column none n none =>
    guard defaultCollation
    let input ← inputAttnum cols generated n .varchar
    return ["var",input]
  | .text,.concat (.concat (.column none n none) (.literal (.text sep))) (.column none m none) =>
    guard (defaultCollation && !sep.toList.contains '\u0000')
    let left ← inputAttnum cols generated n .text
    let right ← inputAttnum cols generated m .text
    return ["text-concat","text-concat","var",left,"text",sep,"var",right]
  | _,_ => none

private def keyOf (target : ObjectName) (cols : List Column) (e : Advanced.Expr) : Option PartitionKey := do
  if let .column none n none := e then
    let (i,c) ← columnIndex cols n
    let (cl,co) ← match c.type.name with
      | .int => some ("int4_ops",none) | .bigInt => some ("int8_ops",none)
      | .date => some ("date_ops",none) | .text => some ("text_ops",some "default") | _ => none
    return ⟨i,[],cl,co⟩
  if let .cast (.row fields) ⟨.named schema name,[]⟩ := e then
    guard (name == target.2 && schema.all (· == target.1) && cols.all (·.type == ⟨.int,[]⟩))
    guard (fields == cols.map (fun c => .column none c.name none))
    return ⟨0,["selfrow"] ++ (List.range cols.length).map (fun i => toString (i+1)),"record_ops",none⟩
  let (term,coll) := match e with | .collate v [c] => (v,some c) | v => (v,none)
  if let .call names [.column none n none,.literal (.int offset)] := term then
    guard (names == ["substr"] || names == ["pg_catalog","substr"])
    let (i,c) ← columnIndex cols n
    guard (c.type == ⟨.text,[]⟩ && offset ≤ 2147483647 && coll.all (fun name => ["C","POSIX"].contains name))
    return ⟨0,["substr",toString i,toString offset],"text_ops",some (coll.getD "default")⟩
  guard coll.isNone
  let (path,_) ← storedInt4 cols [] term
  guard (path.contains "var")
  return ⟨0,path,"int4_ops",none⟩

/-- Immutable stock expressions on one attribute with default input collation.
The caller has excluded shadowing of built-in functions and type names.
Each tag selects one signature, with the source attnum and literal arguments. -/
private def immutableKey (cols : List Column) (expr : Advanced.Expr) : Option PartitionKey := do
  if let .unary .not (.column none n none) := expr then
    let (i,c) ← columnIndex cols n
    guard (c.type == ⟨.bool,[]⟩)
    return ⟨0,["not",toString i],"bool_ops",none⟩
  let .call path (.column none n none :: args) := expr | none
  let name ← match path with | [name] | ["pg_catalog",name] => some name | _ => none
  let (i,c) ← columnIndex cols n
  if name == "abs" && args.isEmpty && c.type == ⟨.int,[]⟩ then
    return ⟨0,["abs",toString i],"int4_ops",none⟩
  guard (c.type == ⟨.text,[]⟩)
  if name == "length" && args.isEmpty then
    return ⟨0,["length",toString i],"int4_ops",none⟩
  let values ← match name,args with
    | "lower",[] => some []
    | "ltrim",[.literal (.text s)] => do
      guard (!s.toList.contains '\u0000')
      pure [s]
    | "substr",[.literal (.int start),.literal (.int len)] => do
      guard (start ≤ 2147483647 && len ≤ 2147483647)
      pure [toString start,toString len]
    | _,_ => none
  return ⟨0,[name,toString i] ++ values,"text_ops",some "default"⟩

/-- Additional default partition classes for ordinary, uncollated declarations.
RANGE and LIST use btree classes. HASH needs a distinct hash class, so
bit strings do not qualify there. VARCHAR uses the binary-compatible text
class, and arrays are limited to elements with matching comparison support. -/
private def stockColumnKey (cols : List Column) (method : Name) (k : WrittenPartitionKey) :
    Option PartitionKey := do
  guard (k.collation.isNone && k.opclass.isNone)
  let .column none n none := k.expr | none
  let (i,c) ← columnIndex cols n
  let op ← match c.type.name with
    | .smallInt => some "int2_ops" | .bool => some "bool_ops"
    | .named (some "pg_catalog") "int4range" | .named (some "pg_catalog") "tsrange" => some "range_ops"
    | .named (some "pg_catalog") "money" => if method == "hash" then none else some "money_ops"
    | .real => some "float4_ops" | .doublePrecision => some "float8_ops"
    | .numeric | .negativeScaleNumeric .. => some "numeric_ops"
    | .char => some "bpchar_ops" | .varchar => some "text_ops"
    | .time => some "time_ops" | .timeTZ => some "timetz_ops"
    | .timestamp => some "timestamp_ops" | .timestampTZ => some "timestamptz_ops"
    | .interval | .intervalRange _ => some "interval_ops"
    | .bytea => some "bytea_ops" | .uuid => some "uuid_ops" | .jsonb => some "jsonb_ops"
    | .bit => if method == "hash" then none else some "bit_ops"
    | .varbit => if method == "hash" then none else some "varbit_ops"
    | .array .int | .array .text => some "array_ops"
    | _ => none
  let coll := if c.type.name matches .char | .varchar | .array .text then some "default" else none
  return ⟨i,[],op,coll⟩

/-- Qualified stock classes can be selected directly. An unqualified class also
needs pg_catalog first among the visible namespaces. Collations have a separate
no-shadowing condition in the storage inventory. -/
def partitionKeys (target : ObjectName) (cols : List Column) (method : Name) (catalogFirst : Bool)
    (written : List WrittenPartitionKey) (plain := false) : Option (List PartitionKey) := do
  guard (!written.isEmpty && written.length ≤ 32 && (method == "range" || method == "hash" || method == "list" && written.length == 1))
  written.mapM fun key => do
    -- A bare key must name an attribute. A parenthesized expression may
    -- instead refer to the newly-created whole row (attno 0).
    let whole : Bool := match key.term with
      | .expression (.column none name none) => plain && name == target.2 &&
          !cols.any (·.name == name) && !cols.isEmpty && cols.all (·.type == ⟨.int,[]⟩)
      | _ => false
    let varcharClass : Bool := match key.term with
      | .column name => method != "hash" && key.collation.isNone && key.opclass.any
          (fun path => path == ["varchar_ops"] || path == ["pg_catalog","varchar_ops"]) &&
          (columnIndex cols name).any (·.2.type.name == .varchar)
      | _ => false
    let base ← if whole then some (PartitionKey.mk 0 ["var","0"] "record_ops" none)
      else keyOf target cols key.expr <|> (if plain then
        stockColumnKey cols method (if varcharClass then {key with opclass := none} else key) <|>
          immutableKey cols key.expr else none)
    let cl ← key.opclass.mapM fun path => do
      let n ← match path with
        | ["pg_catalog",n] => pure n
        | [n] => do guard catalogFirst; pure n
        | _ => none
      guard (n == base.operatorClass || varcharClass ||
        (method != "hash" && n == "text_pattern_ops" && base.operatorClass == "text_ops"))
      return n
    let coll ← key.collation.mapM fun path => do
      let n ← match path with | ["pg_catalog",n] | [n] => some n | _ => none
      guard (base.collation.isSome && ["C","POSIX","default"].contains n)
      return n
    return {base with operatorClass := cl.getD base.operatorClass, collation := coll <|> base.collation}

def forbiddenSubquery : Advanced.Expr → Bool
  | .scalarQuery .. | .inQuery .. | .exists .. | .quantifiedQuery .. | .arrayQuery .. => true
  | .pattern l r _ | .binary _ l r => forbiddenSubquery l || forbiddenSubquery r
  | .cast e _ | .collate e _ => forbiddenSubquery e
  | _ => false

def serialType (t : DataType) : Option (TypeName × SequenceType) :=
  match t with
  | ⟨.named none "serial",[]⟩ | ⟨.named none "serial4",[]⟩ => some (.int,.integer)
  | ⟨.named none "smallserial",[]⟩ | ⟨.named none "serial2",[]⟩ => some (.smallInt,.smallint)
  | ⟨.named none "bigserial",[]⟩ | ⟨.named none "serial8",[]⟩ => some (.bigInt,.bigint)
  | _ => none

def sequenceFor (s : TableNamespace.State) (target : ObjectName) (col : Column) (kind : SequenceType)
    (dependency : Name) (opts : List SequenceOption) : Option OwnedSequence := do
  let n := target.2 ++ "_" ++ col.name ++ "_seq"
  guard (exactName n && !s.relations.contains (target.1,n) && n != target.2)
  guard ((opts.map SequenceContract.optionKey).Nodup && opts.all (fun | .start _ | .increment _ => true | _ => false))
  let p := SequenceContract.parameters none (.asType kind :: opts)
  guard p.legal
  return ⟨n,col.name,dependency,kind.sql,p.start,p.increment,p.min,p.max,none⟩

/-- Identity supplies the sequence type and the internal dependency itself.
Explicit owners other than NONE would require a separate relation lookup. -/
def identityParameter? : IdentityOption → Option SequenceOption
  | .start n => some (.start n)
  | .increment n => some (.increment n)
  | .cycle b => some (.cycle b)
  | .minimum n => some (.minimum n)
  | .maximum n => some (.maximum n)
  | .restart n => some (.restart n)
  | .cache n => some (.cache n)
  | .logged b => some (.logged b)
  | .sequenceName ns => some (.sequenceName ns)
  | .ownedBy ["none"] => some (.owned none)
  | _ => none

def identityParameters (kind : SequenceType) (opts : List SequenceOption) :=
  SequenceContract.parameters none (.asType kind :: opts)

private def identityName (target : ObjectName) (col : Column) (opts : List SequenceOption) : Option Name :=
  match opts.findSome? (fun | .sequenceName ns => some ns | _ => none) with
  | none => some (target.2 ++ "_" ++ col.name ++ "_seq")
  | some [n] => some n
  | some [ns,n] => if ns == target.1 then some n else none
  | _ => none

def identitySequence (s : TableNamespace.State) (target : ObjectName) (col : Column)
    (kind : SequenceType) (table : TablePersistence) (written : List IdentityOption) :
    Option OwnedSequence := do
  let opts ← written.mapM identityParameter?
  guard (opts.map SequenceContract.optionKey).Nodup
  let name ← identityName target col opts
  guard (exactName name && !s.relations.contains (target.1,name) && name != target.2)
  let flag := opts.findSome? (fun | .logged b => some b | _ => none)
  guard (table != .temporary || flag.isNone)
  let persistence := if table == .temporary then "t" else
    if flag.getD (table == .permanent) then "p" else "u"
  let p := identityParameters kind opts
  guard p.legal
  let settings := if p.last != p.start || p.cache != 1 || p.cycle || flag.isSome then
      some (SequenceSettings.mk p.last p.cache p.cycle persistence)
    else none
  return ⟨name,col.name,"i",kind.sql,p.start,p.increment,p.min,p.max,settings⟩

theorem identitySequence_parameters
    (ok : identitySequence s target col kind table written = some seq) :
    ∃ opts, written.mapM identityParameter? = some opts ∧
      (opts.map SequenceContract.optionKey).Nodup ∧
      (identityParameters kind opts).legal = true ∧
      seq.column = col.name ∧ seq.dependency = "i" ∧
      seq.start = (identityParameters kind opts).start ∧
      seq.increment = (identityParameters kind opts).increment ∧
      seq.min = (identityParameters kind opts).min ∧
      seq.max = (identityParameters kind opts).max := by
  simp only [identitySequence, bind, guard, pure, Option.bind_eq_some_iff] at ok
  rcases ok with ⟨opts,h,_,keys,_,_,_,_,_,_,_,valid,eq⟩
  cases eq
  split at keys <;> try contradiction
  split at valid <;> try contradiction
  exact ⟨opts,h,by assumption,by assumption,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A finite catalog of fixed, non-pseudo base and range types used without type modifiers. -/
def plainNominals := ["char","oid","tid","macaddr","inet","cidr","int4range","pg_lsn","box","circle",
  "xid","xml","bpchar","macaddr8","money","tsrange"]

def resolveColumn (ns : TableNamespace.State) (col : Column) : Option Column := do
  if let ⟨.named schema n,[]⟩ := col.type then
    if let some builtin := TypeName.catalogAlias? n then
      let path := schema.map List.singleton |>.getD ns.searchPath
      guard (path.find? (fun sc => ns.types.contains (sc,n)) == some "pg_catalog")
      return {col with type := ⟨builtin,[]⟩}
    if plainNominals.contains n then
      let hit := (schema.map List.singleton |>.getD ns.searchPath).find? (fun sc => ns.types.contains (sc,n))
      guard (hit == some "pg_catalog")
      return {col with type := ⟨.named (some "pg_catalog") n,[]⟩}
  guard (concreteType col.type).isSome
  return col

def sequenceRef (e : Advanced.Expr) : Option Name := do
  let .call names [arg] := e | none
  guard (names == ["nextval"] || names == ["pg_catalog","nextval"])
  let n ← match arg with
    | .literal (.text n) | .cast (.literal (.text n)) ⟨.named none "regclass",[]⟩ => some n
    | _ => none
  guard (!n.isEmpty && (n.toList.head?.any Char.isLower || n.startsWith "_") &&
    n.toList.all (fun c => c.isLower || c.isDigit || c == '_') && exactName n)
  return n

def timing (attrs : List AssertionAttribute) : Option (Bool × Bool) := do
  let deferrable := attrs.filterMap fun | .deferrable x => some x | _ => none
  let deferred := attrs.filterMap fun | .initiallyDeferred x => some x | _ => none
  guard (deferrable.length ≤ 1 && deferred.length ≤ 1 && deferrable.length + deferred.length == attrs.length)
  let de := deferred.headD false
  let df := deferrable.headD de
  guard (!de || df)
  return (df,de)

private def integerPoint (literal : String) : Option (Int × Int) := do
  guard (literal.startsWith "(" && literal.endsWith ")")
  let [a,b] := ((literal.drop 1).dropEnd 1).toString.splitOn "," | none
  let x ← a.toInt?
  let y ← b.toInt?
  guard (x.natAbs ≤ 1000000 && y.natAbs ≤ 1000000)
  return (x,y)

private def circleType (t : DataType) := t == ⟨.named (some "pg_catalog") "circle",[]⟩

/-- Resolve stock B-tree equality and GiST overlap and range equality operators. -/
private def excludeSignature (cols : List Column) (method : Name) (terms : List (Advanced.Expr × Name))
    (predicate : Option Advanced.Expr) : Option (List Name × List String) := do
  guard (!terms.isEmpty && terms.length ≤ 32)
  let mut keyNames := []
  let mut termsOut := []
  for (term,op) in terms do
    let (n,key) ← match term with
      | .column none n none => do
        let (i,c) ← columnIndex cols n
        guard ((method == "btree" && op == "=" && c.type == ⟨.int,[]⟩) ||
          (method == "gist" && op == "&&" && (circleType c.type ||
            c.type == ⟨.named (some "pg_catalog") "box",[]⟩)) ||
          (method == "gist" && ["&&","="].contains op &&
            [DataType.mk (.named (some "pg_catalog") "int4range") [],
             DataType.mk (.named (some "pg_catalog") "tsrange") []].contains c.type))
        pure (n,["var",toString i,op])
      | .cast (.column none n none) ⟨.named sc "circle",[]⟩ => do
        guard (method == "gist" && op == "&&" && sc.all (· == "pg_catalog"))
        let (i,c) ← columnIndex cols n
        guard (c.type == ⟨.text,[]⟩)
        pure (n,["circle",toString i,op])
      | _ => none
    keyNames := keyNames ++ [n]
    termsOut := termsOut ++ key
  let mut output := [method] ++ termsOut
  if let some p := predicate then
    let .binary .ne (.call f [.column none col none]) (.literal (.text literal)) := p | none
    guard (f == ["circle_center"] || f == ["pg_catalog","circle_center"])
    let (i,c) ← columnIndex cols col
    guard (circleType c.type)
    let (x,y) ← integerPoint literal
    output := output ++ ["center-ne",toString i,toString x,toString y]
  return (keyNames,output)

/-- PostgreSQL's stock int4 comparison operators after parse analysis.
A one-element IN list with an integer constant has the same OpExpr as equality.
The surrounding storage judgment checks the unshadowed built-in namespace. -/
private def checkColumn (cols : List Column) (expr : Advanced.Expr) : Option (Name × List String) := do
  let boolean := fun (name : Name) (nodes : List String) => do
    let (i,c) ← columnIndex cols name
    guard (c.type == ⟨.bool,[]⟩)
    return (name,nodes ++ ["var",toString i])
  if let .column none n none := expr then return ← boolean n []
  if let .unary .not (.column none n none) := expr then return ← boolean n ["not"]
  if let .pgScalar (.booleanTest expected negated) [.column none n none] := expr then
    let value := expected.map toString |>.getD "unknown"
    return ← boolean n [if negated then "is-not" else "is",value]
  if let .isNull (.column none name none) negated := expr then
    let (attnum,c) ← columnIndex cols name
    guard ([TypeName.int,.text,.bool].contains c.type.name && c.type.modifiers.isEmpty)
    return (name,["null-test",if negated then "not-null" else "null",toString attnum])
  let (op,left,right) ← match expr with
    | .binary op left right => some (op,left,right)
    | .inList arg [value] => some (.eq,arg,value)
    | _ => none
  let oid ← match op with
    | .eq => some "96" | .ne => some "518" | .lt => some "97" | .le => some "523"
    | .gt => some "521" | .ge => some "525" | _ => none
  let (name,value,columnFirst) ← match left,right with
    | .column none name none, value => some (name,value,true)
    | value, .column none name none => some (name,value,false)
    | _,_ => none
  let (attnum,col) ← columnIndex cols name
  guard (col.type == ⟨.int,[]⟩)
  let literal ← intDatum value
  let var := ["var",toString attnum]
  let constant := ["int",toString literal]
  return (name,["int4-compare",oid] ++ (if columnFirst then var ++ constant else constant ++ var))

private def arraySize (cols : List Column) (e : Advanced.Expr) : Option (Name × List String) := do
  let .call f [.column none n none] := e | none
  guard (f == ["cardinality"] || f == ["pg_catalog","cardinality"])
  let (i,col) ← columnIndex cols n
  guard (col.type == ⟨.array .text,[]⟩ || col.type == ⟨.array .int,[]⟩)
  return (n,["cardinality",toString i])

/-- ISO dates with a four-digit positive year are independent of DateStyle. -/
def isoDate (s : String) : Bool :=
  match s.splitOn "-" with
  | [y,m,d] => y.length == 4 && y != "0000" && m.length == 2 && d.length == 2 &&
      (y ++ m ++ d).toList.all Char.isDigit && LiteralInput.classify .date s == .accepted
  | _ => false

/-- A small decimal with a fractional digit fits numeric and float8 exactly
within their exponent ranges. The original decimal is retained for storage. -/
def boundedDecimal (s : String) : Bool :=
  match s.splitOn "." with
  | [a,b] => s.length ≤ 18 && !a.isEmpty && (a == "0" || !a.startsWith "0") &&
      !b.isEmpty && (a ++ b).toList.all Char.isDigit
  | _ => false

/-- Stock pg_operator identities by operand signature. Integer literals are
int4, including the right operand in an int8/int4 comparison. -/
private def checkLeaf (cols : List Column) (defaultCollation : Bool)
    (e : Advanced.Expr) : Option (List Name × List String) := do
  if let some (n,definition) := checkColumn cols e then return ([n],definition)
  let .binary op left right := e | none
  let (int4,int84,textOp) ← match op with
    | .eq => some ("96","416","98") | .ne => some ("518","417","531")
    | .lt => some ("97","418","664") | .le => some ("523","420","665")
    | .gt => some ("521","419","666") | .ge => some ("525","430","667")
    | _ => none
  if let some (n,a) := arraySize cols left then
    guard defaultCollation
    let (m,b) ← arraySize cols right
    return ([n,m],["int4-compare",int4] ++ a ++ b)
  if let .call f [.column none n none] := left then
    let length ← match f with
      | [name] | ["pg_catalog",name] => some name
      | _ => none
    guard (defaultCollation && (length == "length" || length == "char_length"))
    let (i,c) ← columnIndex cols n
    guard (c.type == ⟨.text,[]⟩)
    let v ← intDatum right
    return ([n],["int4-compare",int4,length,toString i,"int",toString v])
  let .column none n none := left | none
  let (i,c) ← columnIndex cols n
  if c.type == ⟨.date,[]⟩ then
    let .cast (.literal (.text s)) ⟨.date,[]⟩ := right | none
    guard (isoDate s)
    let oid ← match op with
      | .eq => some "1093" | .ne => some "1094" | .lt => some "1095"
      | .le => some "1096" | .gt => some "1097" | .ge => some "1098" | _ => none
    return ([n],["date-compare",oid,"var",toString i,"date",s])
  if c.type == ⟨.doublePrecision,[]⟩ then
    let .decimal s := right | none
    guard (boundedDecimal s)
    let oid ← match op with
      | .eq => some "670" | .ne => some "671" | .lt => some "672"
      | .le => some "673" | .gt => some "674" | .ge => some "675" | _ => none
    return ([n],["float8-compare",oid,"var",toString i,"numeric-to-float8",s])
  if c.type == ⟨.bigInt,[]⟩ then
    let v ← intDatum right
    return ([n],["int84-compare",int84,"var",toString i,"int",toString v])
  let .literal (.text s) := right | none
  guard (defaultCollation && c.type == ⟨.text,[]⟩ && !s.toList.contains '\u0000')
  return ([n],["text-compare",textOp,"var",toString i,"text",s])

/-- The grammar joins AND or OR onto a matching left BoolExpr.
Mixed and nested right operands keep their own node boundaries. -/
private def booleanTerms (op : BinOp) : Advanced.Expr → List Advanced.Expr
  | e@(.binary kind a b) => if op == kind then booleanTerms op a ++ [b] else [e]
  | e => [e]

private def checkCondition (cols : List Column) (defaultCollation : Bool)
    (e : Advanced.Expr) : Option (List Name × List String) := do
  if let .unary .not (.binary .and (.column none n none)
      (.binary .eq (.cast (.cast (.column none "tableoid" none)
        ⟨.named schema "regclass",[]⟩) ⟨.text,[]⟩) (.literal (.text t)))) := e then
    let (attnum,c) ← columnIndex cols n
    guard (defaultCollation && schema.all (· == "pg_catalog") && c.type == ⟨.bool,[]⟩ &&
      !t.toList.contains '\u0000')
    return ([n,"tableoid"],["not","and","2","var",toString attnum,"text-compare","98",
      "oid-regclass-text","-6","text",t])
  let op : BinOp := if e matches .binary .or .. then .or else .and
  let terms ← (booleanTerms op e).mapM (checkLeaf cols defaultCollation)
  let names := (terms.flatMap Prod.fst).eraseDups
  let header := if terms.length == 1 then [] else [if op == .or then "or" else "and",toString terms.length]
  return (names,header ++ terms.flatMap Prod.snd)

def structuralConstraint (s : TableNamespace.State) (target : ObjectName) (cols : List Column)
    (onColumn : Option Name) (r : TableRule) (allocated : List Name) (defaultCollation : Bool) :
    Option (StoredConstraint × Bool) := do
  let (fallback,kind,df,de,inh,defn,extraIndex) ← match r.clause with
    | .check (.literal (.bool value)) => do
      guard (onColumn.isNone && r.attributes.Nodup && r.attributes.all (fun a => a == .noInherit || a == .notValid))
      pure (target.2 ++ "_check","c",false,false,r.attributes.contains .noInherit,["bool",toString value],false)
    | .check condition => do
      guard (r.attributes.Nodup && r.attributes.all (fun a => a == .noInherit || a == .notValid))
      let (referenced,definition) ← checkCondition cols defaultCollation condition
      -- Allocation across a nonempty namespace needs the existing constraint names.
      guard (r.name.isSome || !(s.types ++ s.relations).any (·.1 == target.1))
      -- Column CHECK may mention a different column. The actual referenced
      -- attributes determine both conkey and the optional name component.
      let suffix := match referenced with | [n] => "_" ++ n | _ => ""
      let base := target.2 ++ suffix ++ "_check"
      let candidates := base :: (List.range allocated.length).map (fun i => base ++ toString (i+1))
      let label ← candidates.find? (!allocated.contains ·)
      pure (label,"c",false,false,
        r.attributes.contains .noInherit,definition,false)
    | .keyAttributes => do
      let n ← onColumn
      let (_,c) ← columnIndex cols n
      guard (r.name.isNone && c.unique && !c.primaryKey)
      let (df,de) ← timing r.attributes
      pure (target.2 ++ "_" ++ n ++ "_key","u",df,de,true,[n],false)
    | .exclude am terms pred index => do
      guard (index.options.isEmpty && index.tablespace.isNone && index.includes.Nodup &&
        terms.length + index.includes.length ≤ 32 && onColumn.isNone)
      let (df,de) ← timing r.attributes
      let normalized ← terms.mapM fun (k,op) => do
        guard (k.collation.isNone && k.opclass.isNone && k.parameters.isEmpty && k.descending.isNone && k.nullsFirst.isNone)
        guard (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"])
        let e := match k.term with | .column n => Advanced.Expr.column none n none | .expression e => e
        pure (e,op.symbol)
      let (names,defn) ← excludeSignature cols (am.getD "btree") normalized pred
      -- Unlike a UNIQUE or PRIMARY KEY constraint, EXCLUDE permits
      -- the same column as both a key and payload. Restrict overlap to
      -- a plain single GiST range key, with no predicate or expression.
      if index.includes.any names.contains then
        let [(.column none n none,_)] := normalized | none
        let (_,col) ← columnIndex cols n
        guard (am == some "gist" && pred.isNone && index.includes == [n] &&
          col.type == ⟨.named (some "pg_catalog") "int4range",[]⟩)
      let attrs ← index.includes.mapM fun n => (columnIndex cols n).map (fun a => toString a.1)
      let details := if attrs.isEmpty then defn else defn ++ ["include"] ++ attrs
      let labels := SchemaCreate.indexColumnLabels (names ++ index.includes)
      pure (String.intercalate "_" (target.2 :: labels ++ ["excl"]),"x",df,de,true,details,true)
    | _ => none
  let name := r.name.getD fallback
  guard (exactName name && (kind == "c" || !s.relations.contains (target.1,name)))
  return (⟨name,kind,df,de,inh,defn,none,none⟩,extraIndex)

end SQLean.DDLContract.TableStorage
