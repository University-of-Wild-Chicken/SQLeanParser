import SQLean.SelectContract.Spec

namespace SQLean.CompositeContract
open Advanced SelectContract

/-- Plain, unconstrained pg_catalog.int4 and pg_catalog.text with its default collation. -/
inductive FieldKind where | int4 | text
  deriving Repr, BEq, DecidableEq, Inhabited

structure Field where
  name : Name
  kind : FieldKind
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Live, ordinary standalone composite attributes in attnum order. Visibility is
pg_type_is_visible for this exact identity. Schema usage is required for qualified access. -/
structure Entry where
  schema : Name
  name : Name
  visible : Bool
  schemaUsage : Bool
  fields : List Field
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Registry := List Entry

private def nameOK (s : Name) := !s.isEmpty && s.utf8ByteSize < 64 && !s.toList.contains '\u0000'

def wellFormed (rs : Registry) : Bool :=
  (rs.map fun r => (r.schema,r.name)).Nodup && ((rs.filter (·.visible)).map (·.name)).Nodup &&
    rs.all fun r => nameOK r.schema && nameOK r.name && (!r.visible || r.schemaUsage) &&
      !r.fields.isEmpty && (r.fields.map (·.name)).Nodup && r.fields.all (nameOK ·.name)

def resolve (rs : Registry) (schema : Option Name) (n : Name) : Option Entry :=
  rs.find? fun r => r.name == n && schema.elim r.visible (fun s => r.schema == s && r.schemaUsage)

/-- Unquoted PostgreSQL record input. The restricted alphabet excludes quoting,
escaping and nested parentheses. An empty field denotes SQL NULL. -/
def recordFields (raw : String) : Option (List String) := do
  guard (raw.startsWith "(" && raw.endsWith ")")
  let body := ((raw.drop 1).dropEnd 1).toString
  guard (!body.toList.any (fun c => ['"', '\\', '(', ')', '\u0000'].contains c))
  return body.splitOn ","

def FieldKind.accepts (kind : FieldKind) (s : String) : Bool :=
  s.isEmpty || match kind with
  | .text => true
  | .int4 =>
    let digits := if s.startsWith "-" then (s.drop 1).toString else s
    !digits.isEmpty && digits.toList.all Char.isDigit &&
      s.toInt?.any fun n => -2147483648 ≤ n && n ≤ 2147483647

def FieldKind.base : FieldKind → ScalarType
  | .int4 => .int32 | .text => .text

/-- Field selection depends on the bound composite, every record input function,
and the requested live attribute. -/
inductive FieldValid (catalog : Option Registry) : Advanced.Expr → ExactType → Prop where
  | literal (snapshot : catalog = some rs) (metadata : wellFormed rs = true)
      (binding : resolve rs schema n = some entry) (parsed : recordFields raw = some values)
      (arity : entry.fields.length = values.length)
      (inputs : (entry.fields.zip values).all (fun (f,s) => f.kind.accepts s) = true)
      (projection : (entry.fields.zip values).find? (fun pair => pair.1.name == fieldName) = some (f,s)) :
      FieldValid catalog (.fieldSelect (.cast (.literal (.text raw)) ⟨.named schema n,[]⟩) fieldName)
        ⟨f.kind.base,s.isEmpty⟩

/-- A scalar operand may come from the regular expression contract or the
registered record contract. Both cases retain the exact PostgreSQL scalar type. -/
inductive Operand (p : Profile) (tables : Catalog) (scope : SelectContract.Scope)
    (catalog : Option Registry) : Advanced.Expr → ExactType → Prop where
  | ordinary (typed : ExprValidCore (QueryValid p tables []) [] [] scope expr (some t) [])
      (collation : ExprCollationValidCore (QueryValid p tables []) p [] [] scope expr (some t) d) :
      Operand p tables scope catalog expr t
  | field (proof : FieldValid catalog expr t) : Operand p tables scope catalog expr t

def integerComparison (op : BinOp) (a b : ExactType) : Bool :=
  [BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op && [ScalarType.smallInt,.int32,.int64].contains a.base &&
    [ScalarType.smallInt,.int32,.int64].contains b.base

inductive Predicate (p : Profile) (tables : Catalog) (scope : SelectContract.Scope)
    (catalog : Option Registry) : Option Advanced.Expr → Prop where
  | ordinary (valid : PredicateValidCore (QueryValid p tables []) p [] [] scope e []) : Predicate p tables scope catalog e
  | compare (lhs : Operand p tables scope catalog a ta) (rhs : Operand p tables scope catalog b tb)
      (signature : integerComparison op ta tb = true) : Predicate p tables scope catalog (some (.binary op a b))
  | nullTest (field : FieldValid catalog e t) : Predicate p tables scope catalog (some (.isNull e negated))

end SQLean.CompositeContract
