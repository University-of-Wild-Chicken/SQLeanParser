import SQLean.DDLContract.SchemaCreateSpec

/-! Catalog-independent checks on a fresh CREATE TABLE. External name
resolution can fail sooner. No rule chooses the first server error. -/
namespace SQLean.DDLContract.DeclarationShape
open Advanced

/-- Two endpoints describe one partition key. A hash remainder identifies
one of the modulus buckets. Neither fact depends on the parent identity. -/
def rangeEndpoint : List PartitionDatum → Bool
  | [] => true
  | .value .null :: _ => false
  | .minimum :: rest => rest.all fun
    | .minimum | .value (.column none "minvalue" none) => true
    | _ => false
  | .maximum :: rest => rest.all fun
    | .maximum | .value (.column none "maxvalue" none) => true
    | _ => false
  | _ :: rest => rangeEndpoint rest

def compatibleBounds : TableOrigin → Bool
  | .partition _ (.hash modulus remainder) => remainder < modulus
  | .partition _ (.range lo hi) =>
    lo.length == hi.length && rangeEndpoint lo && rangeEndpoint hi &&
    !(lo.head? matches some .maximum) && !(hi.head? matches some .minimum)
  | _ => true

theorem hashBucket {p m r} :
    compatibleBounds (.partition p (.hash m r)) = true ↔ 0 < m ∧ r < m := by
  simp [compatibleBounds]
  omega

theorem sameArity {p lo hi}
    (valid : compatibleBounds (.partition p (.range lo hi)) = true) :
    lo.length = hi.length := by
  simp [compatibleBounds] at valid
  exact valid.1.1.1.1

/-- Fixed-size SQL scalar types cannot take a collation or a non-PLAIN
storage strategy. User-defined type names stay unresolved. -/
private def physical (col : Column) (r : TableRule) : Bool :=
  match r.clause with
  | .compression n =>
    (exactName n && !["pglz","lz4","default"].contains n) ||
      (fixed && ["pglz","lz4"].contains n)
  | .storage n => fixed && ["external","extended","main"].contains n
  | .collate _ => fixed
  | _ => false
where
  fixed := col.type.modifiers.isEmpty &&
    [.smallInt,.int,.bigInt,.bool,.real,.doublePrecision].contains col.type.name

def badStorage (c : CreateTable) : Bool :=
  (c.options.partitionBy.isSome && (c.options.storage.any (fun (k,_) => k == "fillfactor") ||
    c.options.writtenStorage.any (·.name == ["fillfactor"]))) ||
  c.options.declarations.any (fun
    | .column col rules => rules.any (physical col)
    | _ => false)

private def fields (ds : List CreateTableElement) : List Column := ds.filterMap fun
  | .column col _ | .modifiedColumn col .. => some col
  | _ => none

/-- Inheritance, LIKE and OF can introduce unwritten columns. In such
cases the distinction between a column and a whole row needs the catalog.
Also decline identifiers which may change under name truncation. -/
def localFields (c : CreateTable) : Bool :=
  let o := c.options
  o.origin == .ordinary && o.inherits.isEmpty && o.likeTable.isNone &&
    o.declarations.all (fun d => d matches .column .. | .modifiedColumn .. | .key _ | .rule _) &&
    (o.declarations.isEmpty || fields o.declarations == c.columns) &&
    exactName c.name && c.columns.all (fun col => userColumn col.name) &&
    decide (c.columns.map Column.name).Nodup

def generated (c : CreateTable) : List Name :=
  c.options.declarations.filterMap fun
    | .column col rs | .modifiedColumn col _ _ rs =>
      if rs.any (fun r => r.clause matches .generated ..) then some col.name else none
    | _ => none

inductive Site where | generation | partition | check
  deriving BEq

/-- A matching column hides the table's whole-row variable. With no
match, a reference to the target denotes all its fields. System columns
in expressions have a separate lookup step. -/
def badReference (c : CreateTable) (site : Site) (name : Name) : Bool :=
  exactName name && (
    if !userColumn name then name != "tableoid" || site == .partition
    else if (c.columns.map Column.name).contains name then
      site != .check && (generated c).contains name
    else if name != c.name then true
    else match site with
      | .generation => true
      | .partition => !(generated c).isEmpty
      | .check => false)

theorem generatedReference {c : CreateTable} {n : Name}
    (field : n ∈ c.columns.map Column.name) (legal : userColumn n = true)
    (computed : n ∈ generated c) :
    badReference c .generation n = true ∧ badReference c .partition n = true := by
  have exactN := (Bool.and_eq_true_iff.mp legal).1
  simp [badReference,legal,field,computed,exactN]
  decide

theorem wholePartition {c : CreateTable} (legal : userColumn c.name = true)
    (free : c.name ∉ c.columns.map Column.name) :
    badReference c .partition c.name = true ↔ generated c ≠ [] := by
  have exactN := (Bool.and_eq_true_iff.mp legal).1
  simp [badReference,legal,free,exactN]

/-- Follow only expressions whose arguments are analyzed in the current
row namespace. A one-argument call can be column projection, as in
a(t) for a table t with an attribute a. It need not consume the whole row. -/
private def badExpr (c : CreateTable) (site : Site) : Nat → Advanced.Expr → Bool
  | 0, _ => false
  | _+1, .column none n none => badReference c site n
  | _+1, .rowNumber _ | _+1, .pgScalar (.windowed _) _
  | _+1, .pgScalar (.appliedWindow _) _ => true
  | n+1, .binary _ a b | n+1, .concat a b | n+1, .distinctFrom a b
  | n+1, .pattern a b _ | n+1, .regex a b .. =>
    badExpr c site n a || badExpr c site n b
  | n+1, .unary _ a | n+1, .isNull a _ | n+1, .cast a _ | n+1, .collate a _ =>
    badExpr c site n a
  | n+1, .call [f] [a] =>
    userColumn f && !(c.columns.map Column.name).contains f && badExpr c site n a
  | _, _ => false

private def keyError (c : CreateTable) (k : WrittenPartitionKey) : Bool :=
  match k.term with
  | .column n =>
    -- Bare partition fields never fall back to a whole-row reference.
    exactName n && (!(c.columns.map Column.name).contains n || (generated c).contains n)
  | .expression e =>
    (e matches .literal _ | .null | .row _) || badExpr c .partition 64 e ||
      ((e matches .binary ..) && (c.columns.any (fun col => col.primaryKey || col.unique) ||
        !c.constraints.isEmpty))

private def ruleError (c : CreateTable) (r : TableRule) : Bool :=
  match r.clause with
  | .generated e _ => badExpr c .generation 64 e
  | .check e => badExpr c .check 64 e
  | _ => false

def badBinding (c : CreateTable) : Bool :=
  localFields c && (
    c.options.partitionBy.any (fun (_,keys) => keys.any (keyError c)) ||
    c.options.declarations.any fun
      | .column _ rs | .modifiedColumn _ _ _ rs => rs.any (ruleError c)
      | .rule r => ruleError c r
      | _ => false)

theorem bindingNeedsClosedFields (bad : badBinding c = true) : localFields c = true :=
  (Bool.and_eq_true_iff.mp bad).1

end SQLean.DDLContract.DeclarationShape
