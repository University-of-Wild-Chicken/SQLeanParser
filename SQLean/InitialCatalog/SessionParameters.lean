import SQLean.InitialCatalog.SessionArrays

/-! Numbered inputs of row-free PostgreSQL session and array queries.

Parse transforms each argument before choosing a function overload. A parameter
node retains the type it had at transformation, even if a later occurrence
has since fixed that slot. Coercing two formerly unknown occurrences to
different types is distinct from failing lookup with an already known type.
Unconstrained SELECT targets are resolved to text after LIMIT and OFFSET. -/
namespace SQLean.InitialCatalog.SessionParameters
open Advanced SelectContract SessionArrays

def profileName := "sqlean-pg16-session-parameters-v0.1"

def conditions := CatalogSelect.conditions ++ [
  "PostgreSQL 16.15 extended Parse and Describe over a closed SELECT with unshadowed pg_catalog session functions, stock casts and operators.",
  "Numbered parameters are positional. Parse infers types outside the supplied prefix. Bind values, session settings, permissions and execution outcomes remain external."]

private def oid : ScalarType → Option Nat
  | .bool => some 16
  | .name => some 19
  | .int64 => some 20
  | .int32 => some 23
  | .text => some 25
  | .catalogAtom .oid => some 26
  | .array .bool => some 1000
  | .array .name => some 1003
  | .array .int32 => some 1007
  | .array .text => some 1009
  | .array .int64 => some 1016
  | .array (.catalogAtom .oid) => some 1028
  | _ => none

private def declared (t : Advanced.DataType) : Option Nat := do
  guard t.modifiers.isEmpty
  -- This profile fixes pg_catalog before all application schemas.
  -- Elsewhere an unqualified "oid" needs a type-name lookup.
  match t.name with
  | .named none "oid" | .named (some "pg_catalog") "oid" => return 26
  | .array (.named none "oid") | .array (.named (some "pg_catalog") "oid") => return 1028
  | _ => oid (← concreteType t)

private structure State where
  assigned : List (Nat × Nat)
  unresolved : List Nat := []

private abbrev Check := StateT State (Except (Option String))
private def outside : Check α := throw none
private def reject (state : String) : Check α := throw (some state)
private def need (test : Bool) : Check Unit := unless test do outside

private structure Value where
  typeOid : Nat
  slot : Option Nat := none
  literal : Option String := none
  coll : Option CollationId := none

private def known (n : Nat) : Value :=
  {typeOid := n, coll := (SessionQueries.descriptor n).bind (·.defaultCollation)}

private def parameter (i : Nat) : Check Value := do
  if i == 0 then reject "42P02"
  need (i ≤ 65535)
  match (← get).assigned.lookup i with
  | some n => return known n
  | none => return {typeOid := 705,slot := some i}

private def coerceUnknown (v : Value) (target : Nat) : Check Unit := do
  if v.typeOid != 705 then return
  if let some i := v.slot then
    match (← get).assigned.lookup i with
    | some n => if n != target then reject "42P08"
    | none => modify fun s => {s with assigned := (i,target)::s.assigned}
  if let some text := v.literal then
    if target == 19 || target == 25 then return
    need ([16,20,23,26].contains target || (fromArray target).isSome)
    let some t := SessionQueries.descriptor target | outside
    match LiteralInput.classify t text with
    | .accepted => return
    | .refused code => reject code
    | .outside => outside

private def implicitScalar (n target : Nat) : Bool :=
  n == 705 || n == target || ([19,25].contains n && [19,25].contains target) ||
  (n == 23 && target == 20) || (target == 26 && [20,23].contains n)

private def implicitCast (n target : Nat) : Bool :=
  match fromArray n, fromArray target with
  | some a,some b => implicitScalar a.element b.element
  | _,_ => implicitScalar n target

private def expect (v : Value) (target : Nat) : Check Unit := do
  -- OFFSET and LIMIT use assignment coercion to int8. The OID-to-int8
  -- cast is admissible there but cannot select an int8 function overload.
  unless implicitCast v.typeOid target || (target == 20 && v.typeOid == 26) do reject "42804"
  coerceUnknown v target

/-- Only the stock scalar types in this rule participate. An explicit
cast to or from a string can use I/O, and an array cast can convert its
elements. A cast's result type does not overwrite a known parameter. -/
private def scalarCast (x y : Nat) :=
  x == y || [19,25].contains x || [19,25].contains y ||
  ([20,23,26].contains x && [20,23,26].contains y) ||
  (x == 16 && y == 23) || (x == 23 && y == 16)

private def explicitCast (v : Value) (target : Nat) : Check Value := do
  let x := v.typeOid
  let admissible := match fromArray x,fromArray target with
    | some a,some b => scalarCast a.element b.element
    | _,_ => scalarCast x target
  unless x == 705 || admissible do reject "42846"
  coerceUnknown v target
  let r := known target
  return {r with coll := r.coll.map fun d => v.coll.getD d}

/-- Unconstrained ARRAY elements are transformed before the common type
is selected. A completely unknown list resolves to text. With a direct
array cast, each element instead sees the declared element type. -/
private def inferElements (values : List Value) : Check Kind := do
  if values.isEmpty then reject "42P18"
  let mut selected := none
  for v in values do
    if v.typeOid != 705 then
      let some k := fromElement v.typeOid | outside
      match selected with
      | none => selected := some k
      | some x =>
        let some next := common x k | reject "42804"
        selected := some next
  return selected.getD .text

/-- Array values share a category, even if their element types have
different categories. Prefer a one-way coercion and check each actual
conversion in source order after selecting the candidate. -/
private def inferSubarrays (values : List Value) : Check Kind := do
  let mut selected := none
  for v in values do
    if v.typeOid != 705 then
      let some k := fromArray v.typeOid | reject "42804"
      match selected with
      | none => selected := some k
      | some (a : Kind) =>
        if implicitCast a.array k.array && !implicitCast k.array a.array then
          selected := some k
  let some k := selected | outside
  return k

private def construct (values : List Value) (target : Option Kind) : Check Value := do
  let multidimensional := values.any fun v => (fromArray v.typeOid).isSome
  let kind ← match target with
    | some k => pure k
    | none => if multidimensional then inferSubarrays values else inferElements values
  let element := if multidimensional then kind.array else kind.element
  let converted ← values.mapM fun v => do
    if target.isNone && !implicitCast v.typeOid element then reject "42846"
    explicitCast v element
  let array := known kind.array
  -- A non-default implicit collation dominates default inputs. No
  -- explicit COLLATE expression enters this rule.
  let colls := converted.filterMap (·.coll)
  let coll := if colls.contains .c then some CollationId.c else colls.head? <|> array.coll
  return {array with coll}

/-- All nine stock anyarray operators require one concrete identity.
Use the same rule for equality, ordering, containment and overlap. -/
private def arrayOperator (x y : Value) : Check Value := do
  need ((fromArray x.typeOid).isSome || (fromArray y.typeOid).isSome)
  let some witness := matchInputs x.typeOid y.typeOid | reject "42883"
  coerceUnknown x witness.kind.array
  coerceUnknown y witness.kind.array
  return known 16

/-- With no array anchor, the supported scalar types have no inclusion
or overlap overload. An unknown container leaves both range and
multirange inclusion viable. Overlap is ambiguous only with two unknowns. -/
private def collectionOperator (x y : Value) (containedBy : Option Bool) : Check Value := do
  if (fromArray x.typeOid).isSome || (fromArray y.typeOid).isSome then
    return ← arrayOperator x y
  need ([x,y].all fun v => v.typeOid == 705 || (fromElement v.typeOid).isSome)
  let ambiguous := match containedBy with
    | some false => x.typeOid == 705
    | some true => y.typeOid == 705
    | none => x.typeOid == 705 && y.typeOid == 705
  reject (if ambiguous then "42725" else "42883")

private def privilege (n : Name) := ["has_schema_privilege","has_table_privilege",
  "has_database_privilege","pg_has_role"].contains n

private def supported (n : Name) : Bool :=
  ["current_database","current_schemas","pg_my_temp_schema","current_setting","pg_collation_for"].contains n ||
    privilege n

/-- For an unknown user or object PostgreSQL selects the string category.
A concrete integer can instead use the OID overload. -/
private def objectType (v : Value) (str : Nat) : Nat :=
  if [20,23,26].contains v.typeOid then 26 else str

private def signature (n : Name) (args : List Value) : Check (List Nat × Nat) := do
  if privilege n then
    let str := if n == "pg_has_role" then 19 else 25
    match args with
    | [obj,_] => return ([objectType obj str,25],16)
    | [who,obj,_] => return ([objectType who 19,objectType obj str,25],16)
    | _ => reject "42883"
  match n,args with
  | "current_database",[] => return ([],19)
  | "pg_my_temp_schema",[] => return ([],26)
  | "current_setting",[_] => return ([25],25)
  | "current_setting",[_,_] => return ([25,16],25)
  | "current_schemas",[_] => return ([16],1003)
  | _,_ => reject "42883"

private def applyCall (path : List Name) (args : List Value) : Check Value := do
  let some n := builtinName path | outside
  need (supported n && args.length ≤ 100)
  if n == "pg_collation_for" then
    let [v] := args | reject "42883"
    -- pg_collation_for accepts "any" without constraining an unknown
    -- parameter. An unknown occurrence must survive the final slot check.
    if let some i := v.slot then modify fun s => {s with unresolved := i :: s.unresolved}
    return {known 25 with coll := v.coll <|> some .databaseDefault}
  let (targets,result) ← signature n args
  let work := args.zip targets
  unless work.all (fun (v,t) => implicitCast v.typeOid t) do reject "42883"
  for (v,t) in work do coerceUnknown v t
  if n == "current_setting" && args.head?.any (·.coll == some .c) then
    return {known result with coll := some .c}
  return known result

private def compare (op : BinOp) (a b : Value) : Check Value := do
  need ([BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op)
  let x := a.typeOid
  let y := b.typeOid
  if (fromArray x).isSome || (fromArray y).isSome then return ← arrayOperator a b
  let left := if x == 705 then (if y == 705 then 25 else y) else x
  let right := if y == 705 then left else y
  unless SessionQueries.comparison op left right ||
      (left == 26 && right == 20) || (left == 20 && right == 26) do
    reject "42883"
  coerceUnknown a left
  coerceUnknown b right
  return known 16

/-- For ANY and ALL the right argument is an array, but overload
resolution uses its element. In particular, the two unknown inputs of
`$1 = ANY($2)` select text equality and constrain $2 to text[]. A known
array on the left has no corresponding array-of-arrays type in pg_type. -/
private def quantified (op : ComparisonOp) (left right : Value) : Check Value := do
  if right.typeOid == 705 then
    if (fromArray left.typeOid).isSome then reject "42704"
    let scalar := if left.typeOid == 705 then 25 else left.typeOid
    let some kind := fromElement scalar | outside
    let result ← compare op.toBinOp left (known kind.element)
    coerceUnknown right kind.array
    return result
  let some kind := fromArray right.typeOid | reject "42809"
  compare op.toBinOp left (known kind.element)

private def expr : Nat → Advanced.Expr → Check Value
  | 0,_ => outside
  | k+1,.call path args => do
    need (args.length ≤ 100)
    applyCall path (← args.mapM (expr k))
  | _+1,.parameter (.numbered i) => parameter i
  | k+1,.array xs => do construct (← xs.mapM (expr k)) none
  | k+1,.cast (.array xs) t => do
    let some target := declared t | outside
    let some kind := fromArray target
      | explicitCast (← construct (← xs.mapM (expr k)) none) target
    -- An explicit constructor type reaches each direct subconstructor
    -- before its unknown elements can default to text. Explicitly cast
    -- children and ordinary expressions keep their own transformation.
    let values ← xs.mapM fun x =>
      expr k (match x with | .array _ => .cast x t | _ => x)
    construct values (some kind)
  | k+1,.cast x t => do
    let some target := declared t | outside
    explicitCast (← expr k x) target
  | k+1,.quantifiedComparison op _ x y => do
    let left ← expr k x
    quantified op left (← expr k y)
  | k+1,.containment x y rev => do
    let left ← expr k x
    collectionOperator left (← expr k y) (some rev)
  | k+1,.overlap x y => do
    let left ← expr k x
    collectionOperator left (← expr k y) none
  | k+1,.pgScalar .collationFor [arg] => do
    applyCall ["pg_collation_for"] [← expr k arg]
  | _+1,.literal (.int n) => do
    need (n ≤ 2147483647)
    return known 23
  | _+1,.literal (.bool _) => pure (known 16)
  | _+1,.contextValue .currentUser => pure (known 19)
  | _+1,.literal (.text s) => do
    need (!s.contains (Char.ofNat 0))
    return {typeOid := 705,literal := some s}
  | _+1,.null => pure (known 705)
  | k+1,.unary .not x => do
    expect (← expr k x) 16
    return known 16
  | k+1,.isNull x _ => do
    let v ← expr k x
    if let some i := v.slot then modify fun s => {s with unresolved := i :: s.unresolved}
    return known 16
  | k+1,.binary op x y => do
    let a ← expr k x
    if op == .and || op == .or then
      expect a 16
      expect (← expr k y) 16
      return known 16
    compare op a (← expr k y)
  | _,_ => outside

private def hasAnchor (includeSession : Bool) : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | k+1,.call path args =>
    (includeSession && (builtinName path).any supported) || args.any (hasAnchor includeSession k)
  | k+1,.pgScalar .collationFor [arg] => includeSession || hasAnchor includeSession k arg
  | _+1,.array _ | _+1,.quantifiedComparison .. | _+1,.containment .. | _+1,.overlap .. => true
  | k+1,.cast a t => ((declared t).bind fromArray).isSome || hasAnchor includeSession k a
  | k+1,.unary _ a | k+1,.isNull a _ => hasAnchor includeSession k a
  | k+1,.binary _ a b => hasAnchor includeSession k a || hasAnchor includeSession k b
  | _,_ => false

/-- A supported anchor may occur solely outside the target list. This
scan leaves every parameter unassigned until its expression is reached
in transformation order. With no parameters, plain session calls retain
their original rule. -/
def anchored (includeSession : Bool) (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  let contains := hasAnchor includeSession 64
  let projected := s.items.any fun
    | .expression e _ => contains e
    | _ => false
  return projected || s.whereClause.any contains || q.orderBy.any (fun o => contains o.expr) ||
    q.offset.any contains || q.limit.any contains

structure Output where
  column : OutputColumn
  typeOid : Nat
  identity : SessionQueries.descriptor typeOid = some column.type.base

private def project (e : Name × Value) : Check Output := do
  let (label,v) := e
  coerceUnknown v 25
  let resolved := if v.typeOid == 705 then known 25 else v
  match h : SessionQueries.descriptor resolved.typeOid with
  | none => outside
  | some t => return ⟨⟨label,⟨t,true⟩,resolved.coll⟩,resolved.typeOid,h⟩

private def order (cols : List (Name × Value)) (o : Advanced.OrderBy) : Check Unit := do
  need (o.direction matches .basic _)
  match o.expr with
  | .literal (.int n) =>
    need (n ≤ 2147483647)
    if n == 0 || n > cols.length then reject "42P10"
    if let some (_,v) := cols[n-1]? then coerceUnknown v 25
  | .literal _ | .null => reject "42601"
  | e => coerceUnknown (← expr 64 e) 25

/-- A referenced oid or oid[] slot supplies a stock type identity even
in a bare projection. Unused declarations cannot select this rule. -/
def usesOid (initial indices : List Nat) : Bool :=
  indices.any fun i => i > 0 && initial[i-1]?.any fun n => n == 26 || n == 1028

private def analyze (q : Advanced.Query) (declaredOid : Bool) : Check (List Output) := do
  let ⟨.select ⟨items,none,w,[],none,false,[]⟩,[],false,sort,lim,off,[],_⟩ := q | outside
  need (!items.isEmpty && items.length ≤ 1664 && (declaredOid || anchored true q))
  let cols ← items.mapM fun item => do
    let .expression e label := item | outside
    need (label.all TableNamespace.idOK)
    return (outputName e label,← expr 64 e)
  if let some x := w then expect (← expr 64 x) 16
  sort.forM (order cols)
  for x in off.toList ++ lim.toList do expect (← expr 64 x) 20
  let result ← cols.mapM project
  let s ← get
  if s.unresolved.any (fun i => (s.assigned.lookup i).isSome) then reject "42P08"
  return result

def Covers (indices : List Nat) (types : List Nat) : Prop :=
  ∀ i ∈ indices, 0 < i ∧ i ≤ types.length

structure Description (initial indices : List Nat) where
  fields : List Output
  types : List Nat
  complete : Covers indices types
  preserved : types.take initial.length = initial

private def assignment (initial : List Nat) :=
  initial.zipIdx.map (fun (t,i) => (i+1,t))

private def run (q : Advanced.Query) (initial indices : List Nat) :
    Except (Option String) (Description initial indices) := do
  let (cols,state) ← (analyze q (usesOid initial indices)).run {assigned := assignment initial}
  let width := indices.foldl max initial.length
  let some types := (List.range width).mapM (fun i => state.assigned.lookup (i+1))
    | throw (some "42P18")
  if ok : ∀ i ∈ indices, 0 < i ∧ i ≤ types.length then
    if keep : types.take initial.length = initial then
      return ⟨cols,types,ok,keep⟩
  throw none

private def slots (q : Advanced.Query) : Option (List Nat) := do
  let xs ← (Advanced.queryParameters 1024 q).mapM fun
    | .numbered n => some n
    | _ => none
  guard ((!xs.isEmpty || anchored false q) && xs.all (· ≤ 65535))
  return xs

structure Certificate (q : Advanced.Query) (bindings : SelectContract.ParameterEnv) where
  initial : List Nat
  indices : List Nat
  result : Except String (Description initial indices)
  input : bindings.mapM (fun p => declared p.type) = some initial
  numbered : slots q = some indices
  checked : run q initial indices = result.mapError some

theorem Certificate.exclusive (a b : Certificate q bindings) {desc : Description b.initial b.indices} (bad : a.result = .error state)
    (good : b.result = .ok desc) : False := by
  cases a with | mk ai ax ar ah an ac =>
    cases b with | mk bi bx br bh bn bc =>
      cases Option.some.inj (ah.symm.trans bh)
      cases Option.some.inj (an.symm.trans bn)
      change ar = .error state at bad
      change br = .ok desc at good
      rw [bad] at ac
      rw [good] at bc
      have := ac.symm.trans bc
      contradiction

def check? (q : Advanced.Query) (bindings : SelectContract.ParameterEnv) : Option (Certificate q bindings) := do
  guard (bindings.zipIdx.all (fun (b,i) => b.index == i+1))
  match e : bindings.mapM (fun p => declared p.type), h : slots q with
  | some initial,some indices =>
    match r : run q initial indices with
    | .ok desc => return ⟨initial,indices,.ok desc,e,h,r⟩
    | .error (some code) => return ⟨initial,indices,.error code,e,h,r⟩
    | .error none => none
  | _,_ => none

end SQLean.InitialCatalog.SessionParameters
