import SQLean.CTERowsContract.Spec

namespace SQLean.NotificationContract
open Advanced SelectContract

/-- The JSON object construction and explicit JSON-to-text cast retain the
argument parameters. Key and value conversion, null keys, message length and
delivery depend on runtime values. -/
inductive Payload (p : Profile) (ps : SelectContract.ParameterEnv) (scope : SelectContract.Scope) :
    Advanced.Expr → List Parameter → Prop where
  | jsonObject (fn : builtinName ids = some "json_build_object" ∨ builtinName ids = some "jsonb_build_object")
      (cast : target = (⟨.text,[]⟩ : DataType)) (pairs : args.length % 2 = 0 ∧ args.length ≤ 100)
      (typed : ExprListValidCore NoSubqueries ps [] scope args types uses)
      (collated : ExprCollationListValidCore NoSubqueries p ps [] scope args types ds)
      (compatible : (CollationDerivation.mergeList ds).isSome) :
      Payload p ps scope (.cast (.call ids args) target) uses

/-- The conditional result has PostgreSQL type void. DELETE USING reads this
CTE as a row source without ever addressing its void-valued attribute. -/
inductive Effect (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (env : CTEEnv) :
    Advanced.Query → List Parameter → Prop where
  | conditional {cond : Advanced.Expr} (src : SourceValid p t ps env source s su)
      (test : PredicateValidCore NoSubqueries p ps [] s (some cond) pu)
      (callee : builtinName ids = some "pg_notify")
      (channel : ExprValidCore NoSubqueries ps [] s ch (some ⟨.text,nullable⟩) cu)
      (collation : ExprCollationValidCore NoSubqueries p ps [] s ch (some ⟨.text,nullable⟩) cd)
      (data : Payload p ps s msg mu) :
      Effect p t ps env ⟨.select ⟨[.expression (.caseExpr none [(cond,.call ids [ch,msg])] none) none],source,none,[],none,false,[]⟩,
        [],false,[],none,none,[],first⟩ (pu ++ cu ++ mu ++ su)

inductive Valid (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (snap : Option NominalContract.Snapshot) :
    WithStatement → Prop where
  | discard (names : NominalContract.nameOK input && NominalContract.nameOK effectName && input != effectName)
      (query : QueryValid p t ps [] q out qu) (aliases : ColumnAliasesValid cols out)
      (notification : Effect p t ps [⟨input,renameOutput cols out,.ordinary⟩] effect eu)
      (target : SourceValid p t ps [] (some (.table n alias [] schema)) scope tu)
      (distinctNames : effectName ≠ alias.getD n) (notationOK : ParameterOrder (qu ++ eu ++ tu))
      (wf : WellFormedEnvironment t ps) (types : CTERowsContract.allowed snap t ps) (collations : CollationEnvironment p t) :
      Valid p t ps snap ⟨false,[⟨input,cols,m1,.query q⟩,⟨effectName,[],m2,.query effect⟩],
        .delete ⟨n,alias,none,[],schema,some (.table effectName none [] none)⟩⟩
end SQLean.NotificationContract
