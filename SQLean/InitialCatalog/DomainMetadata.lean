import SQLean.InitialCatalog.CatalogSelect

/-! Type metadata and a correlated scalar aggregate of constraints.
Sources are stock row descriptors. The aggregate argument must bind at
its own query level, while its filter can also see the parent range.
Operands are bound in order before consulting an operator's name. -/
namespace SQLean.InitialCatalog.DomainMetadata
open Advanced SelectContract

def profileName := "sqlean-pg16-domain-metadata-v0.1"
def conditions := CatalogSelect.conditions ++ [
  "Fresh PostgreSQL 16.15 database with pg_catalog visible before an empty public schema, no temporary objects, shadowing or extensions beyond plpgsql.",
  "Parse analysis of the supplied SQL without client substitution. The descriptor does not establish any constraint, domain, query result or successful execution."]

private abbrev Check := Except (Option String)
private def outside : Check α := .error none
private def need (b : Bool) : Check Unit := unless b do throw none
private def reject (code : String) : Check α := .error (some code)

structure Range where
  table : Name
  alias : Option Name
  fields : List PgCatalogContract.Field

def Range.key (r : Range) := r.alias.getD r.table

private def relation (expected : Name) : Advanced.From → Check Range
  | .table n a [] ns => do
    need (n == expected && ns.all (· == "pg_catalog") && a.all TableNamespace.idOK)
    let some d := SystemRelations.descriptors.find? (·.name == n) | outside
    return ⟨n,a,d.fields⟩
  | _ => outside

structure Variable where
  field : PgCatalogContract.Field
  inherited : Bool

/-- A qualifier which already denotes a local relation cannot see
through it to an equally named outer relation. Unqualified references,
in contrast, fall through when no local attribute matches. -/
private def resolve (here parent : List Range) (qualifier : Option Name) (n : Name)
    (ns : Option Name) : Check Variable := do
  need (TableNamespace.idOK n && qualifier.all TableNamespace.idOK &&
    ns.all (· == "pg_catalog") && (ns.isNone || qualifier.isSome))
  let visible := fun (r : Range) => qualifier.all (· == r.key) && (ns.isNone || r.alias.isNone)
  let candidates := fun (rs : List Range) =>
    (rs.filter visible).flatMap (fun r => r.fields.filter (·.name == n))
  let inherited := if qualifier.isSome then !here.any visible else (candidates here).isEmpty
  let rs := if inherited then parent else here
  match candidates rs with
  | [f] => return ⟨f,inherited⟩
  | _ :: _ :: _ => reject "42702"
  | [] =>
    if qualifier.isSome && !rs.any visible then reject "42P01"
    -- Physical system columns, whole-row references and functional
    -- notation require a separate lookup.
    need (!["ctid","xmin","xmax","cmin","cmax","tableoid"].contains n &&
      !(here ++ parent).any (·.key == n) &&
      (qualifier.isNone || (!routineNames.contains n && !catalogNames.contains n)))
    reject "42703"

private def atom (here parent : List Range) : Advanced.Expr → Check Nat
  | .column q n ns => do return (← resolve here parent q n ns).field.oid
  | .literal (.text s) => do need (!s.contains (Char.ofNat 0)); return 705
  | .literal (.bool _) => return 16
  | .literal (.int n) => do need (n ≤ 2147483647); return 23
  | .cast (.literal (.text s)) ⟨.named ns "regnamespace",[]⟩ => do
    need (ns.all (· == "pg_catalog") && TableNamespace.idOK s &&
      s.toList.head?.any (·.isLower) && s.toList.all (fun c => c.isLower || c.isDigit || c == '_'))
    if schemas.contains s then return 4089
    need (unknownSchema s)
    reject "3F000"
  | _ => outside

private def compatible (x y : Nat) :=
  (x == y && [16,18,19,23,25,26,4089].contains x) ||
  ([26,4089].contains x && [26,4089].contains y) ||
  (x == 705 && [18,19,25].contains y) || (y == 705 && [18,19,25].contains x)

private def predicate (here parent : List Range) : Nat → Advanced.Expr → Check Unit
  | 0,_ => outside
  | k+1,e => do
    let visit := predicate here parent k
    let bindArg := atom here parent
    match e with
    | .binary .and x y | .binary .or x y => visit x; visit y
    | .unary .not x => visit x
    | .binary .eq x y | .binary .ne x y =>
      let a ← bindArg x
      let b ← bindArg y
      need (compatible a b)
    | .pgScalar (.operatorCall op false) [x,y] =>
      need (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"])
      discard (bindArg x)
      discard (bindArg y)
      need (op.symbol.utf8ByteSize ≤ 63 && op.symbol != "!=" && !stockOperatorNames.contains op.symbol)
      reject "42883"
    | .isNull x _ => need ((← bindArg x) != 705)
    | _ => need ((← bindArg e) == 16)

private def ranges : Option Advanced.From → Check (List Range)
  | none => return []
  | some (.join .inner left right (.on onExpr)) => do
    let l ← relation "pg_type" left
    let r ← relation "pg_type" right
    if l.key == r.key then reject "42712"
    predicate [l,r] [] 32 onExpr
    return [l,r]
  | some f => do return [← relation "pg_type" f]

/-- The pg_get_constraintdef overloads produce text with default
collation. Its input must genuinely depend on a local column, otherwise
PostgreSQL may assign the aggregate to an outer GROUP BY level. -/
private def argument (here parent : List Range) (e : Advanced.Expr) : Check Unit := do
  let .call path args := e | outside
  need (builtinName path == some "pg_get_constraintdef")
  let .column q n ns :: rest := args | outside
  let v ← resolve here parent q n ns
  need (!v.inherited)
  let types := v.field.oid :: (← rest.mapM (atom here parent))
  need (types == [26] || types == [26,16])
  need (FunctionInventory.signatures.any fun f =>
    f.name == "pg_get_constraintdef" && f.inputs == types && f.result == 25 &&
      f.defaults == 0 && !f.variadicText && !f.returnsSet && f.outputs.isEmpty)

abbrev Field := OutputColumn × Nat

private def aggregate (outerRows : List Range) (q : Advanced.Query) (alias : Option Name) :
    Check Field := do
  let ⟨.select ⟨[.expression (.call path [arg]) innerAlias],some src,w,[],none,false,[]⟩,
       [],false,[],none,none,[],_⟩ := q | outside
  need (builtinName path == some "array_agg" && innerAlias.all TableNamespace.idOK)
  let r ← relation "pg_constraint" src
  argument [r] outerRows arg
  w.forM (predicate [r] outerRows 32)
  let name := alias.getD (innerAlias.getD "array_agg")
  return (⟨name,⟨.array .text,true⟩,some .databaseDefault⟩,1009)

/-- A scalar aggregate has a known collatable array result. The stock
pg_collation_for(any) call projects text. It can itself be compared to
an unknown string without looking up the runtime collation name. -/
private def metadata (rs : List Range) (e : Advanced.Expr) (alias : Option Name) :
    Check Field := do
  let (call,test) ← match e with
    | .binary .eq f (.literal (.text s)) | .binary .ne f (.literal (.text s)) => do
      need (!s.contains (Char.ofNat 0))
      pure (f,true)
    | f => pure (f,false)
  let .call path [.scalarQuery child] := call | outside
  need (builtinName path == some "pg_collation_for")
  let (col,oid) ← aggregate rs child none
  need (oid == 1009 && col.collation == some .databaseDefault)
  let name := outputName e alias
  if test then return (⟨name,⟨.bool,true⟩,none⟩,16)
  return (⟨name,⟨.text,true⟩,some .databaseDefault⟩,25)

private def project (rs : List Range) : Advanced.SelectItem → Check Field
  | .expression e alias => do
    need (alias.all TableNamespace.idOK)
    match e with
    | .column q n ns =>
      let f := (← resolve rs [] q n ns).field
      return (⟨alias.getD n,⟨f.base,f.nullable⟩,f.collation⟩,f.oid)
    | .scalarQuery q => aggregate rs q alias
    | _ => metadata rs e alias
  | _ => outside

inductive Projection (rs : List Range) : List Advanced.SelectItem → List Field → Prop where
  | nil : Projection rs [] []
  | cons (field : project rs item = .ok col) (tail : Projection rs items cols) :
      Projection rs (item :: items) (col :: cols)

theorem Projection.arity (checked : Projection rs items cols) : cols.length = items.length := by
  induction checked with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private def columns (rs : List Range) : (items : List Advanced.SelectItem) →
    Check {cols // Projection rs items cols}
  | [] => return ⟨[],.nil⟩
  | i :: tail => do
    match field : project rs i with
    | .ok _ =>
      let ⟨_,rest⟩ ← columns rs tail
      return ⟨_,.cons field rest⟩
    | .error issue => throw issue

inductive Valid : Advanced.Query → List Field → Prop where
  | select {w : Option Advanced.Expr} (bindings : ranges src = .ok rs)
      (targets : Projection rs items fields)
      (checked : w.forM (predicate rs [] 32) = .ok ()) :
      Valid ⟨.select {items := items,source := src,whereClause := w},
        [],false,[],none,none,[],offsetFirst⟩ fields

private def constraintProjection : Advanced.SelectItem → Bool
  | .expression (.scalarQuery q) _
  | .expression (.call _ [.scalarQuery q]) _
  | .expression (.binary _ (.call _ [.scalarQuery q]) _) _ => Id.run do
    let .select s := q.body | return false
    let [.expression (.call p [_]) _] := s.items | return false
    let some (.table "pg_constraint" _ [] ns) := s.source | return false
    return ns.all (· == "pg_catalog") && builtinName p == some "array_agg"
  | _ => false

private def evaluate (q : Advanced.Query) : Check {cols // Valid q cols} := do
  match shape : q with
  | ⟨.select ⟨items,src,w,[],none,false,[]⟩,[],false,[],none,none,[],_⟩ =>
    need (items.length ≤ 1664 && items.any constraintProjection)
    match bindings : ranges src with
    | .ok rs =>
      let ⟨cols,targets⟩ ← columns rs items
      match checked : w.forM (predicate rs [] 32) with
      | .ok () => return ⟨cols,shape.symm ▸ Valid.select bindings targets checked⟩
      | .error issue => throw issue
    | .error issue => throw issue
  | _ => outside

structure Certificate (q : Advanced.Query) where
  result : Except String {cols // Valid q cols}
  checked : evaluate q = result.mapError some

theorem Certificate.exclusive {q : Advanced.Query} {cols : {xs // Valid q xs}} (a b : Certificate q)
    (refusal : a.result = .error state) (acceptance : b.result = .ok cols) : False := by
  have same := a.checked.symm.trans b.checked
  rw [refusal,acceptance] at same
  contradiction

def check? (reason : String) (q : Advanced.Query) : Option (Certificate q) := do
  guard (reason == "system_catalog_snapshot")
  match h : evaluate q with
  | .ok output => return ⟨.ok output,h⟩
  | .error (some state) => return ⟨.error state,h⟩
  | .error none => none

end SQLean.InitialCatalog.DomainMetadata
