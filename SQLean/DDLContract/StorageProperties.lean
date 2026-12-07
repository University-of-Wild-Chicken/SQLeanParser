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

structure OwnedSequence where
  name : Name
  column : Name
  dependency : Name
  type : Name
  start : Int
  increment : Int
  min : Int
  max : Int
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

/-- pg_attrdef stores the unplanned expression. PostgreSQL also plans a copy
when checking immutability, so every constant arithmetic subtree must fold
without overflow or division by zero before we can certify creation. -/
private def storedInt4 (cols : List Column) (unavailable : List Name) :
    Advanced.Expr → Option (List String × Option Int)
  | .column none n none => do
    let (i,c) ← columnIndex cols n
    guard (!unavailable.contains n && c.type == ⟨.int,[]⟩)
    return (["var",toString i],none)
  | .binary op l r => do
    let fn ← binaryIntOp op
    let (left,lv) ← storedInt4 cols unavailable l
    let (right,rv) ← storedInt4 cols unavailable r
    let folded ← match lv,rv with
      | some x, some y => some <$> foldInt4 op x y
      | _,_ => some none
    return (["int4",fn] ++ left ++ right,folded)
  | value => do
    let n ← intDatum value
    return (["int",toString n],some n)

def generatedInt4 (cols : List Column) (generated : List Name) (expr : Advanced.Expr) : Option (List String) :=
  if expr == .null then some ["int4-null"] else Prod.fst <$> storedInt4 cols generated expr

private def keyOf (target : ObjectName) (cols : List Column) (e : Advanced.Expr) : Option PartitionKey := do
  if let .column none n none := e then
    let (i,c) ← columnIndex cols n
    let (cl,co) ← match c.type.name with
      | .int => some ("int4_ops",none) | .text => some ("text_ops",some "default") | _ => none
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

/-- Qualified stock classes can be selected directly. An unqualified class also
needs pg_catalog first among the visible namespaces. Collations have a separate
no-shadowing condition in the storage inventory. -/
def partitionKeys (target : ObjectName) (cols : List Column) (method : Name) (catalogFirst : Bool)
    (written : List WrittenPartitionKey) : Option (List PartitionKey) := do
  guard (!written.isEmpty && written.length ≤ 32 && (method == "range" || method == "hash" || method == "list" && written.length == 1))
  written.mapM fun key => do
    let base ← keyOf target cols key.expr
    let cl ← key.opclass.mapM fun path => do
      let n ← match path with
        | ["pg_catalog",n] => pure n
        | [n] => do guard catalogFirst; pure n
        | _ => none
      guard (n == base.operatorClass || (method != "hash" && n == "text_pattern_ops" && base.operatorClass == "text_ops"))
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
  return ⟨n,col.name,dependency,kind.sql,p.start,p.increment,p.min,p.max⟩

/-- A finite catalog of fixed, non-pseudo base and range types used without type modifiers. -/
def plainNominals := ["char","oid","tid","macaddr","inet","cidr","int4range","pg_lsn","box","circle"]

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

/-- Resolve exclusion operators under the stock B-tree integer and GiST circle operator classes. -/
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
          (method == "gist" && op == "&&" && circleType c.type))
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

def structuralConstraint (s : TableNamespace.State) (target : ObjectName) (cols : List Column)
    (onColumn : Option Name) (r : TableRule) : Option (StoredConstraint × Bool) := do
  let (fallback,kind,df,de,inh,defn,extraIndex) ← match r.clause with
    | .check (.literal (.bool value)) => do
      guard (onColumn.isNone && r.attributes.Nodup && r.attributes.all (fun a => a == .noInherit || a == .notValid))
      pure (target.2 ++ "_check","c",false,false,r.attributes.contains .noInherit,["bool",toString value],false)
    | .check condition => do
      guard (r.attributes.Nodup && r.attributes.all (fun a => a == .noInherit || a == .notValid))
      let (referenced,definition) ← checkColumn cols condition
      guard (onColumn.all (· == referenced))
      -- Allocation across a nonempty namespace needs the existing constraint names.
      guard (r.name.isSome || !(s.types ++ s.relations).any (·.1 == target.1))
      pure (target.2 ++ "_" ++ referenced ++ "_check","c",false,false,
        r.attributes.contains .noInherit,definition,false)
    | .keyAttributes => do
      let n ← onColumn
      let (_,c) ← columnIndex cols n
      guard (r.name.isNone && c.unique && !c.primaryKey)
      let (df,de) ← timing r.attributes
      pure (target.2 ++ "_" ++ n ++ "_key","u",df,de,true,[n],false)
    | .exclude am terms pred index => do
      guard (index == {})
      guard onColumn.isNone
      let (df,de) ← timing r.attributes
      let normalized ← terms.mapM fun (k,op) => do
        guard (k.collation.isNone && k.opclass.isNone && k.parameters.isEmpty && k.descending.isNone && k.nullsFirst.isNone)
        guard (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"])
        let e := match k.term with | .column n => Advanced.Expr.column none n none | .expression e => e
        pure (e,op.symbol)
      let (names,defn) ← excludeSignature cols (am.getD "btree") normalized pred
      pure (String.intercalate "_" (target.2 :: names ++ ["excl"]),"x",df,de,true,defn,true)
    | _ => none
  let name := r.name.getD fallback
  guard (exactName name && (kind == "c" || !s.relations.contains (target.1,name)))
  return (⟨name,kind,df,de,inh,defn,none,none⟩,extraIndex)

end SQLean.DDLContract.TableStorage
