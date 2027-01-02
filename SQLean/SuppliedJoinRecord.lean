import SQLean.AggregateContract.Checker
import SQLean.SystemAttributeContract.Spec
import SQLean.SuppliedAbsentCall

/-! A nested join with an alias exposes a single anonymous row. Restrict
the enclosing join to kinds that preserve that row. PostgreSQL 16.15 can
raise an internal error when flattening a null-extended whole join row. -/
namespace SQLean.SuppliedJoinRecord
open Advanced SelectContract
open Lean (Json toJson)
open NominalContract (nameOK)

abbrev Q := Advanced.Query
abbrev E := Advanced.Expr
abbrev F := Advanced.From
abbrev S := SelectContract.Scope
abbrev Col := OutputColumn

def profileName := "sqlean-pg16-supplied-join-record-v0.1"

def conditions := [
  "The supplied table descriptors are complete for the selected ordinary relations. There are no hidden dropped attributes. Stock PostgreSQL 16.15 COUNT, integer comparisons and record ordering are unshadowed.",
  "Analysis determines the grouped key and COUNT types. Permissions, execution, group sizes and row values remain external."]

def input (schema : String) : Bool := Id.run do
  let .ok obj := (Json.parse schema).bind Json.getObj? | return false
  let some ts := obj.get? "tables" | return false
  let empty := Json.mkObj [("searchPath",toJson ["public"]),("definitions",.arr #[])]
  return SuppliedAbsentCall.definitionInput (Json.mkObj [("tables",ts)]).compress &&
    obj.toList.all fun (k,v) => k == "tables" || (k == "routineRegistry" && v == empty) ||
      (k == "rawModeVariables" && v == Json.arr #[])

private def ordinary : F → Bool
  | .table t a [] ns => nameOK t && a.all nameOK && ns.all (· == "public")
  | _ => false

private def operand : E → Bool
  | .column (some a) c none => nameOK a && nameOK c && (SystemAttributeContract.attribute? c).isNone
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

private def equality : E → Bool
  | .binary .eq x y => operand x && operand y && ((x matches .column ..) || (y matches .column ..))
  | _ => false

/-- INNER and RIGHT preserve the right join's record identity.
LEFT and FULL need separate evidence about the null-extended row. -/
def rightAlias? : F → Option Name
  | .join k left (.decorated (.join .inner a b (.on p)) (.alias name []) []) (.on q) => do
    guard ((k == .inner || k == .right) && ordinary left && ordinary a && ordinary b &&
      equality p && equality q && nameOK name && (SystemAttributeContract.attribute? name).isNone)
    return name
  | _ => none

def integral (col : Col) := col.type.base matches .smallInt | .int32 | .int64

def recordType : ExactType := ⟨.catalogAtom .anonymousRecord,false⟩

/-- Bare names first undergo ordinary column resolution. The explicit
star in COUNT(alias.*) names the whole range even under column shadowing. -/
inductive RowCount (ts : Catalog) (s : S) (name : Name) : E → Prop where
  | bare (binding : anonymousWholeRow s none name none = some recordType)
      (valid : AggregateContract.BareValid .basicV37 ts [] s []
      (.aggregate .count (.column none name none) false) AggregateContract.countColumn []) :
      RowCount ts s name (.column none name none)
  | star (signature : aggregateSignature .count recordType.base = some .int64) :
      RowCount ts s name (.pgScalar (.recordStar [name]) [])

private def rowCount? (ts : Catalog) (s : S) (name : Name) :
    (arg : E) → Option (PLift (RowCount ts s name arg))
  | .column none a none => do
    if same : a = name then
      if h : anonymousWholeRow s none name none = some recordType then
        have typed : ExprValidCore (QueryValid .basicV37 ts []) [] [] s
            (.column none name none) (some recordType) [] := .wholeRow h
        return ⟨by
          rw [same]
          exact .bare h (.arg (result := .int64) typed (.atom typed .wholeRow) rfl rfl)⟩
    none
  | .pgScalar (.recordStar [a]) [] => do
    if same : a = name then return ⟨by rw [same]; exact .star rfl⟩
    none
  | _ => none

inductive Usage where | counted | grouped

private def physical (s : S) (a : Name) : Bool :=
  match s.matchingRelations a with
  | [r] => r.origin.isBase
  | _ => false

/-- A qualified group key comes from the outer join's final scope,
including NULL extension of the left table in a RIGHT JOIN. The record
itself is present even when all of its constituent fields are NULL. -/
inductive Projection (ts : Catalog) (s : S) (name : Name) : E → E → Usage → Col → Prop where
  | counted (base : physical s a = true) (resolved : Resolves s (some a) n col none)
      (argument : RowCount ts s name arg) :
      Projection ts s name (.column (some a) n none) (.aggregate .count arg false) .counted col
  | grouped (resolved : anonymousWholeRow s none name none = some recordType)
      (countStar : AggregateContract.BareValid .basicV37 ts [] s [] .countAll AggregateContract.countColumn []) :
      Projection ts s name (.column none name none) .countAll .grouped ⟨name,recordType,none⟩

private def projection? (ts : Catalog) (s : S) (name : Name) : (key agg : E) →
    Option {p : Usage × Col // Projection ts s name key agg p.1 p.2}
  | .column (some a) n none, .aggregate .count arg false => do
    let [col] := (s.columns (some a)).filter (·.name == n) | none
    let argument ← rowCount? ts s name arg
    if h : physical s a = true ∧ Resolves s (some a) n col none then
      return ⟨(.counted,col),.counted h.1 h.2 argument.down⟩
    none
  | .column none n none, .countAll => do
    if same : n = name then
      if ok : anonymousWholeRow s none name none = some recordType then
        return ⟨(.grouped,⟨name,recordType,none⟩),by rw [same]; exact .grouped ok .star⟩
    none
  | _, _ => none

def output (column : Col) (label countLabel : Option Name) : List Col :=
  [{column with name := label.getD column.name},⟨countLabel.getD "count",⟨.int64,false⟩,none⟩]

structure Result where
  relation : Name
  usage : Usage
  fields : List Col
  columns : List Col

def Result.json (r : Result) (column : Col → Json) : Json :=
  Json.mkObj [("relation",toJson r.relation),("type","record"),("nullable",toJson false),
    ("use",toJson (match r.usage with | .counted => "count" | .grouped => "group")),
    ("fields",toJson (r.fields.map column))]

/-- SourceValid checks both ON clauses in their own namespaces before
the final group key is resolved. A join alias hides the child aliases.
The selected key and grouping expression have identical syntax. -/
inductive Grouped (ts : Catalog) : Q → Result → Prop where
  | select (alias : rightAlias? src = some n)
      (source : SourceValid .basicV37 ts [] [] (some src) s [])
      (binding : s.matchingRelations n = [⟨n,.derived,true,fields,false,true⟩])
      (plain : s.output.all integral = true)
      (comparable : fields ≠ [] ∧ fields.all AggregateContract.sortable = true)
      (projected : Projection ts s n key agg usage col)
      (labels : label.all nameOK = true ∧ countLabel.all nameOK = true ∧ countLabel.getD "count" ≠ n)
      (ordered : AggregateContract.OrdersValid .basicV37 ts [] s [] (output col label countLabel)
        [⟨.literal (.int 1),dir,nulls⟩] []) :
      Grouped ts ⟨.select ⟨[.expression key label,.expression agg countLabel],some src,none,[key],none,false,[]⟩,
        [],false,[⟨.literal (.int 1),dir,nulls⟩],none,none,[],false⟩
        ⟨n,usage,fields,output col label countLabel⟩

theorem Grouped.count_bigint (h : Grouped ts q r) :
    ∃ key name, r.columns = [key,⟨name,⟨.int64,false⟩,none⟩] := by
  cases h
  exact ⟨_,_,rfl⟩

structure Certificate (schema : String) (q : Q) where
  tables : Catalog
  supplied : input schema = true
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  ordinaryTables : SystemAttributeContract.ordinary tables = true
  environment : EnvironmentEvidence .basicV37 tables []
  result : Result
  proof : Grouped tables q result

private def derive? (ts : Catalog) (q : Q) : Option {r // Grouped ts q r} := do
  match shape : q with
  | ⟨.select ⟨[.expression key label,.expression agg countLabel],some src,none,[groupKey],none,false,[]⟩,
      [],false,[⟨.literal (.int 1),dir,nulls⟩],none,none,[],false⟩ =>
    let ⟨n,alias⟩ ← (rightAlias? src).attach
    let .ok bound := checkSource 1024 .basicV37 ts [] [] (some src) | none
    let [r] := bound.scope.matchingRelations n | none
    let p ← projection? ts bound.scope n key agg
    let cols := output p.val.2 label countLabel
    let .ok orders := AggregateContract.checkOrders .basicV37 ts [] bound.scope [] cols 1024
      [⟨.literal (.int 1),dir,nulls⟩] | none
    if same : groupKey = key then
      if labels : label.all nameOK = true ∧ countLabel.all nameOK = true ∧ countLabel.getD "count" ≠ n then
        if h : bound.uses = [] ∧ bound.scope.matchingRelations n = [⟨n,.derived,true,r.columns,false,true⟩] ∧
            bound.scope.output.all integral = true ∧ (r.columns ≠ [] ∧ r.columns.all AggregateContract.sortable = true) ∧
            orders.val = [] then
          return ⟨⟨n,p.val.1,r.columns,cols⟩,by
            obtain ⟨clean,binding,plain,comparable,sorted⟩ := h
            rw [shape,same]
            exact Grouped.select alias (clean ▸ bound.valid) binding plain comparable p.property labels
              (sorted ▸ orders.property)⟩
    none
  | _ => none

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  if supplied : input schema = true then
    match decoded : Advanced.decodeCatalogJson schema with
    | .ok ts =>
      if tables : SystemAttributeContract.ordinary ts = true then
        let env ← (checkEnvironment .basicV37 ts []).toOption
        let p ← derive? ts q
        return ⟨ts,supplied,decoded,tables,env.down,p.val,p.property⟩
      none
    | _ => none
  none

end SQLean.SuppliedJoinRecord
