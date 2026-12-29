import SQLean.InitialCatalog.StockCalls

/-! Session functions in closed projections and catalog predicates.
Compose the result of each stock function lookup with the independently
checked descriptors of closed child queries. No session value is read or
assumed constant. In particular, a well-typed Boolean need not be true. -/
namespace SQLean.InitialCatalog.SessionQueries
open Advanced SelectContract

def profileName := "sqlean-pg16-session-query-v0.1"

def conditions := StockCalls.conditions ++ [
  "The outer SELECT has no input relations. Child queries use the initial stock pg_catalog descriptors with no correlated rows or parameters.",
  "Output types, names and collations describe static analysis. Search paths, settings, privileges, query values and scalar subquery cardinality remain external."]

private abbrev Check := Except (Option String)
private def outside : Check α := .error none
private def need (b : Bool) : Check Unit := unless b do throw none

/-- Native array identity matters even when name and text admit the
same input. A name array inherits the C collation of its element. -/
def descriptor : Nat → Option ScalarType
  | 1000 => some (.array .bool)
  | 1003 => some (.array .name)
  | n => FunctionInventory.scalar n

theorem names_descriptor :
    (descriptor 1003).map (fun t => (t,t.defaultCollation)) = some (.array .name,some .c) := rfl

/-- Limit negative arity judgments to fixed stock signatures. A failed
attempt to infer a valid call's inputs does not imply absence. -/
private def arities (name : Name) : List Nat :=
  match name with
  | "pg_my_temp_schema" | "current_database" => [0]
  | "current_schemas" => [1]
  | "current_setting" => [1,2]
  | "has_table_privilege" | "has_database_privilege" | "has_schema_privilege" | "pg_has_role" => [2,3]
  | _ => []

private def simple : Advanced.Expr → Bool
  | .literal (.text s) => !s.contains (Char.ofNat 0)
  | .literal (.int n) => 0 ≤ n && n ≤ 2147483647
  | .literal (.bool _) | .null | .contextValue .currentUser => true
  | _ => false

private def lookup (path : List Name) (args : List Advanced.Expr) : Check Nat := do
  let some name := builtinName path | outside
  let ns := arities name
  need (!ns.isEmpty && args.length ≤ 100 && args.all simple)
  if !ns.contains args.length then throw (some "42883")
  -- No implicit int4-to-bool coercion exists at function lookup.
  if name == "current_schemas" && (args matches [.literal (.int _)]) then throw (some "42883")
  let q : Advanced.Query := { body := .select {items := [.expression (.call path args) none]} }
  match StockCalls.evaluate q with
  | some (.ok [(_,oid)]) => return oid
  | some (.error state) => throw (some state)
  | _ => outside

private def subquery (q : Advanced.Query) : Check (List OutputColumn) := do
  if let some cols := SystemRelations.check? q then return cols
  let some result := CatalogSelect.evaluate q <|> (CatalogSelect.extended? q).map (·.result) | outside
  result.mapError some

private def scalar : ScalarType → Option Nat
  | .bool => some 16
  | .name => some 19
  | .int64 => some 20
  | .int32 => some 23
  | .text => some 25
  | .catalogAtom .oid => some 26
  | .array .name => some 1003
  | _ => none

/-- Unknown strings retain their unknown identity until operator
selection. In particular no unknown literal is assumed to be a valid
number, OID or array input. -/
def comparison (op : BinOp) (x y : Nat) : Bool :=
  [BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op &&
    (([19,25,705].contains x && [19,25,705].contains y) ||
     ([20,23].contains x && [20,23].contains y) ||
     (x == y && [16,26,1003].contains x) ||
     (x == 26 && y == 23) || (x == 23 && y == 26))

def operands (op : BinOp) (x y : Nat) : Bool :=
  if op == .and || op == .or then x == 16 && y == 16 else comparison op x y

private def constant : Advanced.Expr → Option Nat
  | .literal (.text s) => if s.contains (Char.ofNat 0) then none else some 705
  | .null => some 705
  | .literal (.bool _) => some 16
  | .literal (.int n) => if 0 ≤ n && n ≤ 2147483647 then some 23 else none
  | .contextValue .currentUser => some 19
  | .cast (.literal (.text s)) ⟨.name,[]⟩ =>
    if !s.contains (Char.ofNat 0) then some 19 else none
  | .cast (.array xs) ⟨.array .name,[]⟩ =>
    if !xs.isEmpty && xs.all (fun | .literal (.text s) => !s.contains (Char.ofNat 0)
                                    | .null => true | _ => false) then some 1003 else none
  | _ => none

/-- A nested call retains the argument's type and its expression
collation. An undecorated string or NULL stays unknown until the
selected signature requires a conversion. -/
structure Argument where
  oid : Nat
  coll : Option CollationId
  literal : Option String := none

private def leaf (e : Advanced.Expr) : Check Argument := do
  let some oid := constant e | outside
  let text := match e with
    | .literal (.text s) => some s
    | _ => none
  return ⟨oid,(descriptor oid).bind (·.defaultCollation),text⟩

/-- pg_collation_for takes the pseudo-type "any", not anyelement.
Its text result inherits the implicit input collation where available.
An argument with no collation can still pass Parse. Calling the
function on such a value can raise an error at execution. -/
def textResult (arg : Argument) : Argument :=
  ⟨25,some (arg.coll.getD .databaseDefault),none⟩

theorem textResult_inherits (arg : Argument) (h : arg.coll = some c) :
    (textResult arg).coll = some c := by simp [textResult,h]

theorem textResult_default (arg : Argument) (h : arg.coll = none) :
    (textResult arg).coll = some .databaseDefault := by simp [textResult,h]

/-- Two fixed signatures omitted from the scalar inventory. The
remaining stock overloads are checked by name and exact arity there. -/
private def nestedRows : List FunctionInventory.Signature :=
  [⟨"pg_collation_for",3162,[2276],0,false,25,false,[]⟩,
   ⟨"current_schemas",1403,[16],0,false,1003,false,[]⟩] ++ FunctionInventory.signatures

private def nestedFunction (name : Name) :=
  ["pg_collation_for","current_setting","current_schemas","current_database","pg_my_temp_schema"].contains name

private def compatible (arg : Argument) (target : Nat) : Bool :=
  target == 2276 || arg.oid == 705 || arg.oid == target || (target == 25 && arg.oid == 19)

private def applyNested (name : Name) (args : List Argument) : Check Argument := do
  let candidates := nestedRows.filter fun r => r.name == name && r.inputs.length == args.length
  if candidates.isEmpty then throw (some "42883")
  let [f] := candidates | outside
  need (f.defaults == 0 && !f.variadicText && !f.returnsSet && f.outputs.isEmpty)
  let work := args.zip f.inputs
  unless work.all (fun (arg,t) => compatible arg t) do throw (some "42883")
  -- Input conversion follows overload selection. An incompatible
  -- first argument wins over an invalid Boolean literal in the second.
  for (arg,t) in work do
    if t == 16 then
      if let some raw := arg.literal then
        unless LiteralInput.boolean raw do throw (some "22P02")
  if f.result == 25 then
    let a :: _ := args | outside
    return textResult a
  let some t := descriptor f.result | outside
  return ⟨f.result,t.defaultCollation,none⟩

/-- Analyze argument expressions from left to right before selecting
the parent's signature. Non-session operators, parameters and names
from other schemas cannot supply an implicit session argument. -/
private def tree : Nat → Advanced.Expr → Check Argument
  | 0,_ => outside
  | k+1,.call path args => do
    let some name := builtinName path | outside
    need (nestedFunction name && args.length ≤ 100)
    applyNested name (← args.mapM (tree k))
  | _+1,e => leaf e

/-- The parent lookup used exactly one analyzed value for each
argument in its original position. -/
theorem tree_application
    (h : tree (k+1) (.call path args) = .ok result) :
    ∃ name values, builtinName path = some name ∧ nestedFunction name = true ∧
      args.mapM (tree k) = .ok values ∧ applyNested name values = .ok result := by
  cases b : builtinName path with
  | none => simp [tree,b,outside] at h
  | some name =>
    cases g : nestedFunction name && args.length ≤ 100 with
    | false => simp [tree,b,need,g] at h; contradiction
    | true =>
      cases a : args.mapM (tree k) with
      | error err => simp [tree,b,need,g,a] at h; contradiction
      | ok values =>
        exact ⟨name,values,rfl,(Bool.and_eq_true _ _).mp g |>.1,rfl,
          by simp [tree,b,need,g,a] at h; exact h⟩

/-- The closure rules do not flatten a target list into an unordered set
of types. Every call and child descriptor belongs to the expression in
its original position. -/
inductive Typed : Advanced.Expr → Nat → Prop where
  | atom (ok : constant e = some oid) : Typed e oid
  | call (ok : lookup path args = .ok oid) : Typed (.call path args) oid
  | nested (ok : tree 64 (.call path args) = .ok value) : Typed (.call path args) value.oid
  | child (ok : subquery q = .ok [col]) (result : scalar col.type.base = some oid) :
      Typed (.scalarQuery q) oid
  | existsQuery (ok : subquery q = .ok cols) : Typed (.exists q) 16
  | negation (ok : Typed e 16) : Typed (.unary .not e) 16
  | nullTest (ok : Typed e oid) (known : oid ≠ 705) : Typed (.isNull e flag) 16
  | binary (lhs : Typed a x) (rhs : Typed b y) (ok : operands op x y = true) :
      Typed (.binary op a b) 16

private def inferWith (nested : Bool) : Nat → (e : Advanced.Expr) → Check {oid // Typed e oid}
  | 0,_ => outside
  | _+1,.call path args => do
    match h : lookup path args with
    | .ok oid => return ⟨oid,.call h⟩
    | .error (some code) => throw (some code)
    | .error none =>
      need nested
      match valid : tree 64 (.call path args) with
      | .ok value => return ⟨value.oid,.nested valid⟩
      | .error err => throw err
  | _+1,.scalarQuery q => do
    match h : subquery q with
    | .ok [col] =>
      match r : scalar col.type.base with
      | some oid => return ⟨oid,.child h r⟩
      | none => outside
    | .ok _ => throw (some "42601")
    | .error err => throw err
  | _+1,.exists q => do
    match h : subquery q with
    | .ok _ => return ⟨16,.existsQuery h⟩
    | .error err => throw err
  | k+1,.unary .not a => do
    let ⟨x,h⟩ ← inferWith nested k a
    if good : x = 16 then return ⟨16,.negation (good ▸ h)⟩
    outside
  | k+1,.isNull a _ => do
    let ⟨x,h⟩ ← inferWith nested k a
    if good : x ≠ 705 then return ⟨16,.nullTest h good⟩
    outside
  | k+1,.binary op a b => do
    let ⟨x,left⟩ ← inferWith nested k a
    if op == .and || op == .or then need (x == 16)
    let ⟨y,right⟩ ← inferWith nested k b
    if good : operands op x y = true then return ⟨16,.binary left right good⟩
    outside
  | _+1,expr => do
    match h : constant expr with
    | some oid => return ⟨oid,.atom h⟩
    | none => outside

def infer := inferWith true

def outputOid (n : Nat) := if n == 705 then 25 else n

structure Field (item : Advanced.SelectItem) where
  expression : Advanced.Expr
  label : Option Name
  source : item = .expression expression label
  input : Nat
  typed : Typed expression input
  type : ScalarType
  resolved : descriptor (outputOid input) = some type

private def project (nested : Bool) (item : Advanced.SelectItem) : Check (Field item) := do
  match h : item with
  | .expression e label =>
    need (label.all TableNamespace.idOK && (label.isSome || !labelNeedsSubquery e))
    let ⟨oid,ok⟩ ← inferWith nested 64 e
    match r : descriptor (outputOid oid) with
    | some t => return ⟨e,label,h,oid,ok,t,r⟩
    | none => outside
  | _ => outside

/-- The collation is a property of the expression. A scalar sublink
inherits its sole column's collation. A name argument coerced to text
for current_setting retains C across enclosing calls, even though
text defaults to the database collation. -/
private def outputCollation (e : Advanced.Expr) (t : ScalarType) : Option CollationId :=
  match e with
  | .scalarQuery q =>
    match subquery q with
    | .ok [col] => col.collation
    | _ => none
  | .call path _ =>
    if (builtinName path).any (["current_setting","pg_collation_for"].contains ·) then
      match tree 64 e with
      | .ok arg => arg.coll
      | .error _ => t.defaultCollation
    else t.defaultCollation
  | _ => t.defaultCollation

def Field.column (f : Field item) : OutputColumn :=
  ⟨outputName f.expression f.label,⟨f.type,true⟩,outputCollation f.expression f.type⟩

inductive Projection : List Advanced.SelectItem → List (OutputColumn × Nat) → Prop where
  | nil : Projection [] []
  | cons (first : Field item) (rest : Projection items cols) :
      Projection (item::items) ((first.column,outputOid first.input)::cols)

private def columns (nested : Bool) : (items : List Advanced.SelectItem) →
    Check {cols // Projection items cols}
  | [] => .ok ⟨[],.nil⟩
  | i :: is => do
    let first ← project nested i
    let ⟨_,rest⟩ ← columns nested is
    return ⟨_,.cons first rest⟩

private def session (nested : Bool) : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | _+1,.call path _ => (builtinName path).any fun n => !(arities n).isEmpty || (nested && n == "pg_collation_for")
  | k+1,.binary _ x y => session nested k x || session nested k y
  | k+1,.unary _ x | k+1,.isNull x _ => session nested k x
  | _,_ => false

theorem Projection.arity (checked : Projection items fields) : fields.length = items.length := by
  induction checked with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def Predicate : Option Advanced.Expr → Prop
  | none => True
  | some e => Typed e 16

private def predicate (nested : Bool) : (w : Option Advanced.Expr) → Check (PLift (Predicate w))
  | none => .ok ⟨trivial⟩
  | some e => do
    let ⟨t,h⟩ ← inferWith nested 64 e
    if ok : t = 16 then return ⟨show Typed e 16 from ok ▸ h⟩
    outside

/-- PostgreSQL's SQL92 interpretation of integer sort keys addresses the
already transformed target list. No assumption about column names or
uniqueness of their labels is necessary. -/
def ordinal (cols : List (OutputColumn × Nat)) (order : Advanced.OrderBy) : Check Unit := do
  need (order.direction matches .basic _)
  let .literal (.int n) := order.expr | outside
  need (n ≤ 2147483647)
  if n == 0 then throw (some "42P10")
  let some (_,oid) := cols[n-1]? | throw (some "42P10")
  need ([16,19,20,23,25,26,1003].contains oid)

def page : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

private def suffixCheck (cols : List (OutputColumn × Nat)) (sort : List Advanced.OrderBy)
    (limit offset : Option Advanced.Expr) : Check Unit := do
  sort.forM (ordinal cols)
  need (limit.all page && offset.all page)

/-- A successful judgment accounts for the exact outer query and every
output, including duplicate labels. The WHERE clause, if present, must be
a Boolean in this same row-free scope. -/
inductive Valid : Advanced.Query → List (OutputColumn × Nat) → Prop where
  | select (targets : Projection items cols) (filter : Predicate w)
      (suffix : suffixCheck cols sort lim off = .ok ()) :
      Valid ⟨.select {items := items,whereClause := w},[],false,sort,lim,off,[],offsetFirst⟩ cols

private def evaluateWith (nested : Bool) (q : Advanced.Query) : Check {cols // Valid q cols} := do
  match h : q with
  | ⟨.select ⟨items,none,w,[],none,false,[]⟩,[],false,sort,lim,off,[],_⟩ =>
    need (!items.isEmpty && items.length ≤ 1664 && items.any fun
      | .expression e _ => session nested 64 e | _ => false)
    let ⟨cols,targets⟩ ← columns nested items
    let ⟨filter⟩ ← predicate nested w
    match suffix : suffixCheck cols sort lim off with
    | .ok () => return ⟨cols,h.symm ▸ Valid.select targets filter suffix⟩
    | .error issue => throw issue
  | _ => outside

/-- Preserve earlier decisions including error order on statements with
parameters. Numbered inputs have a separate inference contract. -/
private def evaluate (q : Advanced.Query) : Check {cols // Valid q cols} :=
  match evaluateWith false q with
  | .error none =>
    if (Advanced.queryParameters 1024 q).isEmpty then evaluateWith true q else outside
  | result => result

structure Certificate (q : Advanced.Query) where
  result : Except String {cols // Valid q cols}
  checked : evaluate q = result.mapError some

theorem Certificate.exclusive {q : Advanced.Query} {cols : {xs // Valid q xs}} (a b : Certificate q)
    (refusal : a.result = .error state) (acceptance : b.result = .ok cols) : False := by
  have same := a.checked.symm.trans b.checked
  rw [refusal,acceptance] at same
  contradiction

def check? (reason : String) (q : Advanced.Query) : Option (Certificate q) := do
  guard (reason == "function_signature")
  match h : evaluate q with
  | .ok output => return ⟨.ok output,h⟩
  | .error (some state) => return ⟨.error state,h⟩
  | .error none => none

end SQLean.InitialCatalog.SessionQueries
