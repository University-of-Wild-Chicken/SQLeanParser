import SQLean.AggregateProjection

/-! Additional stock aggregate overloads and grouped scalar contexts. The
judgment is for analysis and result descriptors. Neither volatile input
evaluation, aggregate execution nor final expression evaluation is assumed. -/
namespace SQLean.AggregateAnalysis
open Advanced SelectContract

def profileName := "sqlean-pg16-aggregate-analysis-v0.1"

inductive Result where
  | projected (output : List OutputColumn)
  | rejected (sqlstate : String)
  deriving Repr

def single (label : Name) (t : ScalarType) (nullable := true) : Result :=
  .projected [⟨label,⟨t,nullable⟩,t.defaultCollation⟩]

/-- A direct, nonaggregate argument has independently checked scalar
typing and collation, not merely a surface type annotation. -/
inductive Argument (s : SelectContract.Scope) (e : Advanced.Expr) : ExprType → Prop where
  | checked (typed : ExprValid [] s e t []) (collated : ExprCollationValid .basicV37 [] s e t d) :
      Argument s e t

def argument? (s : SelectContract.Scope) (e : Advanced.Expr) : Option {t // Argument s e t} := do
  let .ok c := checkCompleteExpr 1024 .basicV37 [] s e | none
  if h : c.uses = [] then return ⟨_,.checked (h ▸ c.valid) c.collationValid⟩
  none

def catalogInput (t : ScalarType) : Bool :=
  match t.arrayElement with
  | .catalogAtom a => [.int2vector,.oidvector,.macaddr,.macaddr8,.pgLsn,.inet,
      .money,.regtype,.internalChar].contains a
  | _ => false

/-- pg_proc min/max(anyarray) preserve the concrete array OID. The vector
types have array I/O but distinct OIDs. OID aliases and internal char
instead use the implicit casts to oid and text respectively. -/
def catalogResult (name : Name) (ty : ExprType) : Option Result := do
  let some t := ty | none
  let a := t.base
  guard (catalogInput a)
  match name with
  | "min" | "max" =>
    match a with
    | .catalogAtom .internalChar => return single name .text
    | .catalogAtom .regtype => return single name (.catalogAtom .oid)
    | .catalogAtom .macaddr | .catalogAtom .macaddr8 => return .rejected "42883"
    | _ => return single name a
  | "sum" =>
    if a == .catalogAtom .money then return single name a
    return .rejected "42883"
  | "range_agg" | "avg" => return .rejected "42883"
  | _ => none

def literalArg : Advanced.Expr → Bool
  | .cast (.literal _) _ | .cast .null _ | .literal _ | .null => true
  | _ => false

def catalogCall (e : Advanced.Expr) : Option (Name × Advanced.Expr) := do
  let (n,a) ← match e with
    | .aggregate f a false => some (AggregateContract.name f,a)
    | .call ns [a] => do guard (builtinName ns == some "range_agg"); pure ("range_agg",a)
    | _ => none
  guard (literalArg a || (match a with | .array es => es.all literalArg | _ => false))
  return (n,a)

/-- An unknown hypothetical value is coerced to the ordering key. Limit
extra negative decisions to short tokens with known behavior in the
fresh, C-locale catalog. Single-letter type names do not exist there. -/
def hypotheticalLiteral (key : ScalarType) (s : String) : Option Result := do
  let rank := single "rank" .int64 false
  match LiteralInput.classify key s with
  | .accepted => return rank
  | .refused code => return .rejected code
  | .outside =>
    let letter := s.length == 1 && s.toList.all Char.isAlpha
    match key with
    | .date =>
      guard (s.isEmpty || letter || (s.length == 1 && s.toNat?.isSome))
      if s == "0" then return .rejected "22008"
      return .rejected "22007"
    | .catalogAtom .regtype =>
      if s.isEmpty then return .rejected "42601"
      if letter then return .rejected "42704"
      guard (s.toNat?.any (fun n => n ≤ 4294967295))
      return rank
    | .catalogAtom .money =>
      if s.isEmpty then return rank
      guard letter
      return .rejected "22P02"
    | .catalogAtom .int2vector =>
      guard letter
      return .rejected "22P02"
    | _ => none

/-- parse_func.c unifies each direct argument and its sort key with
select_common_type. For these numeric-category pairs with no implicit
path, coerce_type itself reports XX000. A category conflict is 42804. -/
def hypotheticalResult (direct : Advanced.Expr) (a b : ExprType) : Option Result := do
  let some sort := b | none
  let key := sort.base.unmodified
  guard ([.int32,.doublePrecision,.text,.varchar [],.date,.catalogAtom .money,
    .catalogAtom .int2vector,.catalogAtom .regtype].contains key)
  let rank := single "rank" .int64 false
  if let .literal (.text s) := direct then return ← hypotheticalLiteral key s
  if direct == .null then return rank
  let some arg := a | none
  let v := arg.base.unmodified
  guard ([.int32,.int64,.doublePrecision,.varchar [],.text].contains v)
  if key.isString && v.isString then return rank
  if key.isString || v.isString || key == .date || key == .catalogAtom .int2vector then
    return .rejected "42804"
  if key == .catalogAtom .money || (key == .catalogAtom .regtype && v == .doublePrecision) then
    return .rejected "XX000"
  return rank

def rankCall (e : Advanced.Expr) : Option (Advanced.Expr × Advanced.Expr) := do
  let .pgScalar (.withinGroup [o]) [.call ns [a],b] := e | none
  guard (builtinName ns == some "rank" && o.direction.stock && literalArg a && (b matches .column ..))
  return (a,b)

inductive Special (s : SelectContract.Scope) (e : Advanced.Expr) : Result → Prop where
  | catalog (form : catalogCall e = some (n,a)) (input : Argument s a t)
      (chosen : catalogResult n t = some r) : Special s e r
  | rank (form : rankCall e = some (a,b)) (direct : Argument s a t) (sorted : Argument s b u)
      (chosen : hypotheticalResult a t u = some r) : Special s e r

def special? (s : SelectContract.Scope) (e : Advanced.Expr) : Option {r // Special s e r} := do
  match h : catalogCall e with
  | some (n,a) =>
    let x ← argument? s a
    match sig : catalogResult n x.val with
    | some r => return ⟨r,.catalog h x.property sig⟩
    | none => none
  | none =>
    match f : rankCall e with
    | some (a,b) =>
      let x ← argument? s a
      let y ← argument? s b
      match sig : hypotheticalResult a x.val y.val with
      | some r => return ⟨r,.rank f x.property y.property sig⟩
      | none => none
    | none => none

/-- Keep local operands separate from direct arguments of ordered-set
aggregates. In this fragment only a constant fraction is direct. -/
def localValue (e : Advanced.Expr) : Bool :=
  match e with
  | .countAll | .aggregate _ (.column ..) _ => true
  | .call ns [.column ..] => (builtinName ns).any (["array_agg","any_value","json_agg","jsonb_agg"].contains ·)
  | .call ns [.column ..,.literal (.text _)] => builtinName ns == some "string_agg"
  | .pgScalar (.jsonAggregate (.array ..)) [.column ..] => true
  | .pgScalar (.withinGroup [_]) [.call ns [a],.column ..] =>
    (a matches .decimal _ | .literal (.int _)) &&
      (builtinName ns).any (["percentile_disc","percentile_cont"].contains ·)
  | _ => false

def truthCall (e : Advanced.Expr) : Option (Name × Advanced.Expr) := do
  let .call ns [a] := e | none
  let n ← builtinName ns
  guard (["bool_or","bool_and","every"].contains n)
  guard (a matches .column .. | .binary _ (.column ..) (.literal (.int _)))
  return (n,a)

inductive Value (s : SelectContract.Scope) (e : Advanced.Expr) : OutputColumn → Prop where
  | standard (shape : localValue e = true)
      (typed : AggregateContract.ValueValid .basicV37 [] [] s [] e c []) : Value s e c
  | truth (shape : truthCall e = some (n,a)) (typed : Argument s a (some t))
      (boolean : t.base = .bool) : Value s e ⟨n,⟨.bool,true⟩,none⟩

def value? (s : SelectContract.Scope) (e : Advanced.Expr) : Option {c // Value s e c} := do
  if h : localValue e then
    let .ok ⟨c,us,p⟩ := AggregateContract.checkValue .basicV37 [] [] s [] 1024 e | none
    if u : us = [] then return ⟨c,.standard h (u ▸ p)⟩
    none
  match shape : truthCall e with
  | none => none
  | some (_,a) =>
    let ⟨some t,typed⟩ ← argument? s a | none
    if b : t.base = .bool then return ⟨_,.truth shape typed b⟩
    none

/-- The free scalar part is evaluated against the original scope, never a
synthetic table with the same name as a user column. A matching whole key
covers the expression. Otherwise its free variables must be grouped. -/
def plain : Advanced.Expr → Bool
  | .column _ _ none | .binary _ (.column _ _ none) (.literal (.int _)) => true
  | _ => false

/-- Both expressions were resolved in the same single-relation scope.
A successful qualified and unqualified lookup of one name therefore
identify the same input attribute. Never strip qualifiers before lookup. -/
def canonicalInput : Advanced.Expr → Advanced.Expr
  | .column _ n none => .column none n none
  | .binary op (.column _ n none) i => .binary op (.column none n none) i
  | e => e

def covered (keys : List Advanced.Expr) (e : Advanced.Expr) : Bool :=
  let binds := fun x => keys.any (fun k => canonicalInput k == canonicalInput x)
  binds e || match e with
    | .column .. => false
    | .binary _ col _ => binds col
    | _ => true

inductive Context where
  | identity | addLeft | addRight | concatLeft | test | coalesceNull
  | stringify | upper | length | typeOf | collationFor | expand | joinArray
  | nestedSum | caseNull | jsonObject

structure Frame where
  kind : Context
  value : Advanced.Expr
  other : Advanced.Expr := .null

def decompose (e : Advanced.Expr) : Option Frame := do
  if localValue e || (truthCall e).isSome then return ⟨.identity,e,.null⟩
  match e with
  | .binary .add a b =>
    if plain a || (a matches .literal (.int _)) then return ⟨.addLeft,b,a⟩
    guard (plain b || (b matches .literal (.int _)))
    return ⟨.addRight,a,b⟩
  | .concat a b =>
    guard (plain a || (a matches .literal (.text _)))
    return ⟨.concatLeft,b,a⟩
  | .aggregate .sum a false => return ⟨.nestedSum,a,.null⟩
  | .isNull a _ => return ⟨.test,a,.null⟩
  | .coalesce [a,.null] => return ⟨.coalesceNull,a,.null⟩
  | .cast a ⟨.text,[]⟩ => return ⟨.stringify,a,.null⟩
  | .call ns [.cast a ⟨.text,[]⟩] =>
    guard (builtinName ns == some "upper")
    return ⟨.upper,a,.null⟩
  | .call ns [a] =>
    let kind ← match ← builtinName ns with
      | "length" => some Context.length
      | "pg_typeof" => some .typeOf
      | "pg_collation_for" => some .collationFor
      | "unnest" => some .expand
      | _ => none
    return ⟨kind,a,.null⟩
  | .call ns [a,.literal (.text _)] =>
    guard (builtinName ns == some "array_to_string")
    return ⟨.joinArray,a,.null⟩
  | .caseExpr none [(.isNull a _,.literal (.int i))] (some (.literal (.int j))) =>
    guard (foldedIntegerType i == .int32 && foldedIntegerType j == .int32)
    return ⟨.caseNull,a,.null⟩
  | .pgScalar (.jsonConstruct (.object [(_,.omitted)] none .omitted none))
      [.literal (.text _),a] => return ⟨.jsonObject,a,.null⟩
  | _ => none

/-- Explicit stock signature domain. A failed lookup outside the domain
does not establish an undefined-function diagnostic. Grouping and nesting
are checked after the involved signatures have been selected. -/
def post (f : Frame) (agg : OutputColumn) (other : ExprType) : Option Result := do
  let t := agg.type.base
  let n := agg.type.nullable
  guard ([.int32,.int64,.text,.json,.bool,.array .int32].contains t &&
    agg.collation == t.defaultCollation)
  let missing := Result.rejected "42883"
  match f.kind with
  | .identity => return .projected [agg]
  | .test => return single "?column?" .bool false
  | .coalesceNull => return single "coalesce" t n
  | .stringify => return single agg.name .text n
  | .upper => return single "upper" .text n
  | .caseNull => return single "case" .int32 false
  | .typeOf => return single "pg_typeof" (.catalogAtom .regtype) false
  | .jsonObject => return single "json_object" .json false
  | .collationFor => return single "pg_collation_for" .text
  | .length =>
    if t == .text then return single "length" .int32 n
    return missing
  | .expand =>
    if let .array a := t then return single "unnest" a
    return missing
  | .joinArray =>
    if t.isArray then return single "array_to_string" .text n
    return missing
  | .nestedSum =>
    if (AggregateContract.signature .sum t).isSome then return .rejected "42803"
    return missing
  | .addLeft | .addRight =>
    let some x := other | none
    guard (x.base == .int32 || x.base == .int64)
    if t == .int32 || t == .int64 then
      let ty := if x.base == .int64 || t == .int64 then ScalarType.int64 else .int32
      return single "?column?" ty (n || x.nullable)
    return missing
  | .concatLeft =>
    if let .literal (.text s) := f.other then
      if t.isArray then
        guard (s.toList.all Char.isAlpha)
        return .rejected "22P02"
      return single "?column?" .text n
    let some x := other | none
    guard (x.base == .text)
    if t.isArray then return missing
    return single "?column?" .text (n || x.nullable)

/-- Free variables occur only in the scalar argument of a wrapper or in
ordinary expressions. The special signatures have closed direct arguments
and consume their sort keys inside the aggregate. -/
inductive Target where
  | scalar (expr : Advanced.Expr)
  | special (expr : Advanced.Expr)
  | wrapped (frame : Frame)

def Target.coveredBy (keys : List Advanced.Expr) : Target → Bool
  | .scalar e => covered keys e
  | .special _ => true
  | .wrapped f => covered keys f.other

def projections (xs : List Advanced.Expr) := xs.map (fun x => Advanced.SelectItem.expression x none)

/-- These are closed exclusions from the stock pg_proc signatures,
rather than an inference from failure of the positive aggregate checker.
A missing inner overload preempts any surrounding scalar or group error. -/
def missingCall (e : Advanced.Expr) : Option (Name × Advanced.Expr) :=
  match e with
  | .aggregate f (.column q n ns) _ => some (AggregateContract.name f,.column q n ns)
  | _ => truthCall e

def absent (name : Name) (t : ScalarType) : Bool :=
  match name with
  | "min" | "max" => [.bool,.json].contains t
  | "sum" | "avg" => [.bool,.json,.text].contains t
  | "bool_and" | "bool_or" | "every" => [.int32,.int64,.text,.json].contains t
  | _ => false

inductive TargetValid (s : SelectContract.Scope) : Target → Result → Prop where
  | scalar (typed : ItemsValidCore NoSubqueries .basicV37 [] [] s (projections [e]) [c] []) :
      TargetValid s (.scalar e) (.projected [c])
  | special (checked : Special s e r) : TargetValid s (.special e) r
  | missing (written : missingCall f.value = some (n,a))
      (arg : Argument s a (some t)) (side : Argument s f.other u)
      (excluded : absent n t.base = true) : TargetValid s (.wrapped f) (.rejected "42883")
  | wrapped (aggregate : Value s f.value c) (side : Argument s f.other t)
      (selected : post f c t = some out) : TargetValid s (.wrapped f) out

def target? (s : SelectContract.Scope) : (target : Target) → Option {r // TargetValid s target r}
  | .scalar e => do
    let .ok ⟨[c],[],v⟩ := checkStoredItems 1024 .basicV37 s (projections [e]) | none
    return ⟨_,.scalar (c := c) v⟩
  | .special e => do
    let x ← special? s e
    return ⟨_,.special x.property⟩
  | .wrapped f => do
    let x ← argument? s f.other
    match written : missingCall f.value with
    | some (n,a) =>
      if let some ⟨some t,arg⟩ := argument? s a then
        if excl : absent n t.base then return ⟨_,.missing written arg x.property excl⟩
    | none => pure ()
    let v ← value? s f.value
    match pick : post f v.val x.val with
    | some _ => return ⟨_,.wrapped v.property x.property pick⟩
    | none => none

/-- Surface order governs error precedence. Each successful target is
renamed locally and contributes its descriptor at its original position. -/
def combine (label : Option Name) : Result → Result → Result
  | .rejected code,_ => .rejected code
  | _,.rejected code => .rejected code
  | .projected cs,.projected tail =>
    .projected (cs.map (fun c => {c with name := label.getD c.name}) ++ tail)

inductive Targets (s : SelectContract.Scope) : List (Target × Option Name) → Result → Prop where
  | nil : Targets s [] (.projected [])
  | cons (head : TargetValid s x r) (tail : Targets s xs rs) :
      Targets s ((x,label)::xs) (combine label r rs)

def targets? (s : SelectContract.Scope) :
    (xs : List (Target × Option Name)) → Option {r // Targets s xs r}
  | [] => some ⟨_,.nil⟩
  | (t,_) :: ts => do
    let head ← target? s t
    let tail ← targets? s ts
    return ⟨_,.cons head.property tail.property⟩

/-- Resolve ordinals against the original target list. Any ordinal
selecting an aggregate is illegal, even if the wrapped expression
has no free columns. Bare column names must bind in the input scope. -/
structure Plan where
  targets : List (Target × Option Name)
  keys : List Advanced.Expr
  aggregateKey : Bool

def targetOf : Advanced.SelectItem → Option (Target × Option Name)
  | .expression e alias => do
    guard (alias.all (fun n => !n.isEmpty && n.utf8ByteSize < 64))
    if plain e then return (.scalar e,alias)
    if (catalogCall e).isSome || (rankCall e).isSome then return (.special e,alias)
    return (.wrapped (← decompose e),alias)
  | _ => none

def plan (items : List Advanced.SelectItem) (groups : List Advanced.Expr) : Option Plan := do
  let targets ← items.mapM targetOf
  guard (targets.length ≤ 1664 && targets.any (fun t => !(t.1 matches .scalar _)))
  let mut bad := false
  let mut keys := []
  for g in groups do
    match sortSyntax g with
    | .integer p =>
      guard (p > 0)
      match (← targets[p.toNat-1]?).1 with
      | .scalar x => keys := x :: keys
      | _ => bad := true
    | .expression =>
      guard (plain g)
      keys := g :: keys
    | _ => none
  return ⟨targets,keys,bad⟩

def finish (p : Plan) : Result → Result
  | .rejected code => .rejected code
  | .projected out =>
    if p.aggregateKey || !p.targets.all (fun t => t.1.coveredBy p.keys) then
      .rejected "42803"
    else .projected out

inductive Grouped (s : SelectContract.Scope) (p : Plan) : Result → Prop where
  | derive (items : Targets s p.targets r)
      (grouping : ItemsValidCore NoSubqueries .basicV37 [] [] s (projections p.keys) ks [])
      (sortable : ks.all AggregateContract.sortable = true) :
      Grouped s p (finish p r)

/-- In particular, no successful derivation can expose an ungrouped input
or use the ordinal of an aggregate, and its descriptor was derived before
checking coverage. -/
theorem Grouped.projected (h : Grouped s p (.projected out)) :
    p.aggregateKey = false ∧ (∀ t ∈ p.targets, t.1.coveredBy p.keys = true) ∧
    Targets s p.targets (.projected out) := by
  generalize he : Result.projected out = r at h
  cases h with
  | @derive r _ typed _ _ =>
    rw [← he]
    cases r with
    | rejected => simp [finish] at he
    | projected cs =>
      simp only [finish] at he
      split at he
      · contradiction
      · rename_i ok
        simp at ok
        cases he
        exact ⟨ok.1,fun t => ok.2 t.1 t.2,typed⟩

def grouped? (s : SelectContract.Scope) (p : Plan) : Option {r // Grouped s p r} := do
  let targets ← targets? s p.targets
  let .ok k := checkStoredItems 1024 .basicV37 s (projections p.keys) | none
  if ku : k.uses = [] then
    if cmp : k.output.all AggregateContract.sortable then
      return ⟨_,.derive targets.property (ku ▸ k.valid) cmp⟩
  none

/-- VALUES has no primary-key functional dependencies or hidden input
columns. Restrict sources so that syntactic coverage of input
columns after resolution is sufficient for the grouping check. -/
def closedSource : Option Advanced.From → Bool
  | none => true
  | some (.derived ⟨.values rows,[],false,[],none,none,[],_⟩ _ _ false) =>
    rows.all fun row => row.all literalArg
  | _ => false

inductive Valid : Advanced.Statement → Result → Prop where
  | query (closed : closedSource src = true) (source : SourceValid .basicV37 [] [] [] src s [])
      (split : plan items groups = some p) (resolved : Grouped s p r) :
    Valid (.query ⟨.select ⟨items,src,none,groups,none,false,[]⟩,[],false,[],none,none,[],first⟩) r

def statement? : (stmt : Advanced.Statement) → Option {r // Valid stmt r}
  | .query ⟨.select ⟨items,src,none,groups,none,false,[]⟩,[],false,[],none,none,[],first⟩ => do
    let q : Advanced.Query := ⟨.select ⟨items,src,none,groups,none,false,[]⟩,[],false,[],none,none,[],first⟩
    let .ok _ := RenderContract.inspectQuery q | none
    if closed : closedSource src then
      let .ok source := checkSource 1024 .basicV37 [] [] [] src | none
      if noUses : source.uses = [] then
        match split : plan items groups with
        | some p =>
          let x ← grouped? source.scope p
          return ⟨_,.query closed (noUses ▸ source.valid) split x.property⟩
        | none => none
    none
  | _ => none

end SQLean.AggregateAnalysis
