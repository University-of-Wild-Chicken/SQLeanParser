import SQLean.DDLContract.Spec
import SQLean.InitialCatalog.Relations
import SQLean.InitialCatalog.Types
import SQLean.SelectContract.Checker

/-! Binary point construction on columns of one public table. The caller
supplies the checked environment and a stock routine namespace. -/
namespace SQLean.SuppliedPoint
open Advanced SelectContract

private def publicSource (tables : Catalog) (name : Name) (alias schema : Option Name) : Bool :=
  DDLContract.exactName name && alias.all DDLContract.exactName && schema.all (· == "public") &&
  !InitialCatalog.relationNames.contains name && !InitialCatalog.catalogNames.contains name &&
  match tables.filter (·.name == name) with
  | [t] => t.schema == some "public" && (schema.isSome || t.exposeUnqualified) &&
    t.columns.all (fun c => DDLContract.userColumn c.name)
  | _ => false

private def column (scope : SelectContract.Scope) : Advanced.Expr → Bool
  | .column owner name schema =>
    DDLContract.userColumn name && owner.all DDLContract.exactName && schema.all (· == "public") &&
      ((scope.columns owner schema).filter (·.name == name)).length == 1
  | _ => false

/-- The only stock binary overload is strict. Both arguments have known
column types, so overload selection must check their implicit conversions. -/
private def signature : FunctionOverload :=
  ⟨[.doublePrecision, .doublePrecision], .catalogAtom .point⟩

private def output (label : Option Name) (x y : ExactType) : OutputColumn :=
  ⟨label.getD "point", ⟨signature.output, x.nullable || y.nullable⟩, none⟩

inductive Valid (tables : Catalog) : Advanced.Query → List OutputColumn → Prop where
  | point (physical : publicSource tables name alias schema = true)
      (source : SourceValid .basicV37 tables [] [] (some (.table name alias [] schema)) scope [])
      (callee : builtinName path = some "point")
      (columns : (column scope x && column scope y) = true)
      (typed : ExprListValid [] scope [x,y] [some a,some b] [])
      (collations : ExprCollationListValid .basicV37 [] scope [x,y] [some a,some b] states)
      (resolved : resolveOverload [signature] [.known a,.known b] = some signature)
      (named : label.all DDLContract.exactName = true) :
      Valid tables {body := .select {
        items := [.expression (.call path [x,y]) label]
        source := some (.table name alias [] schema)}} [output label a b]

def valid? (tables : Catalog) (q : Advanced.Query) : Option {out // Valid tables q out} := do
  match shape : q with
  | ⟨.select ⟨[.expression (.call path [x,y]) label],some (.table name alias [] schema),
      none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if h : builtinName path = some "point" ∧ label.all DDLContract.exactName = true ∧
        publicSource tables name alias schema = true then
      let .ok s := checkSource 1024 .basicV37 tables [] [] (some (.table name alias [] schema)) | none
      if bound : s.uses = [] ∧ (column s.scope x && column s.scope y) = true then
        let .ok t := checkExprList 1024 [] s.scope [x,y] | none
        let .ok c := checkCollationList 1024 .basicV37 [] s.scope [x,y] | none
        match types : t.types with
        | [some a,some b] =>
          if ok : t.uses = [] ∧ c.types = [some a,some b] ∧
              resolveOverload [signature] [.known a,.known b] = some signature then
            return ⟨[output label a b],by
              rw [shape]
              exact .point h.2.2 (bound.1 ▸ s.valid) h.1 bound.2
                (types ▸ ok.1 ▸ t.valid) (ok.2.1 ▸ c.valid) ok.2.2 h.2.1⟩
          none
        | _ => none
      none
    none
  | _ => none

end SQLean.SuppliedPoint
