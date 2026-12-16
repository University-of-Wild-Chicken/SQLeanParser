import SQLean.LateralContract.Checker
import SQLean.InitialCatalog.Query

/-! First-error contracts for initial-catalog FROM clauses. A failure of the
positive checker is never sufficient for a negative answer. A right child
may refute its parent only after its left sibling has a complete derivation.
Projection diagnostics are restricted to a single item so an earlier target
cannot mask the error. -/

namespace SQLean.LateralContract
open Advanced SelectContract
open CorrelatedContract (overlay agrees)

inductive Issue where
  | missingTable | missingFunction | duplicateAlias | aliasWidth
  | forbidden | localLimit | missingRange | missingField | ambiguous | emptyStar
  deriving Repr, BEq, DecidableEq

def Issue.sqlstate : Issue → String
  | .missingTable | .missingRange => "42P01"
  | .missingFunction => "42883"
  | .duplicateAlias => "42712"
  | .aliasWidth | .forbidden | .localLimit => "42P10"
  | .missingField => "42703"
  | .ambiguous => "42702"
  | .emptyStar => "42601"

def Issue.detail : Issue → String
  | .missingTable => "The referenced table does not exist in the initial PostgreSQL search path"
  | .missingFunction => "The initial PostgreSQL search path has no matching routine"
  | .duplicateAlias => "A visible relation name appears more than once"
  | .aliasWidth => "The column alias list exceeds the derived relation width"
  | .forbidden => "Only an INNER or LEFT join permits a lateral reference to its left operand"
  | .localLimit => "LIMIT and OFFSET may not use a row of this query level"
  | .missingRange => "The qualified name has no visible FROM entry"
  | .missingField => "The reference has no visible column or row-field function"
  | .ambiguous => "The nearest visible namespace contains several matching columns"
  | .emptyStar => "An unqualified wildcard needs a local FROM entry"

private def unknown (name : Name) : Bool :=
  normalized name && !InitialCatalog.routineNames.contains name && !InitialCatalog.catalogNames.contains name

private def simpleIssue (scope : SelectContract.Scope) (parents : Levels) (item : Advanced.SelectItem) :
    Option Issue := do
  let levels := scope :: parents
  let visible := overlay levels
  match item with
  | .all none none =>
    guard scope.relations.isEmpty
    return .emptyStar
  | .expression (.column q n none) _ =>
    guard (normalized n && q.all normalized && agrees levels q n none)
    if let some alias := q then
      if (visible.matchingRelations alias).isEmpty then return .missingRange
      guard ((visible.matchingRelations alias).length == 1)
    match (visible.columns q).filter (·.name == n) with
    | [] =>
      if q.isSome then
        guard (unknown n)
        -- errorMissingColumn scans range entries for spelling hints.
        -- A duplicate field in a hidden outer range can raise 42702
        -- before the qualified lookup would report 42703.
        if levels.any (fun s => s.relations.any fun r =>
            (r.columns.filter (·.name == n)).length > 1) then return .ambiguous
      else guard (visible.matchingRelations n).isEmpty
      return .missingField
    | [_] => none
    | _ => return .ambiguous
  | _ => none

/-- Follow only the first argument of an expression, or the first one
after a bare integer constant. A later name error cannot jump ahead of a
failed operand, cast or local lookup. -/
private def firstReference : Advanced.Expr → Option (Option Name × Name)
  | .column q n none => some (q,n)
  | .binary .and e _ | .binary .or e _ => firstReference e
  | .unary _ e | .isNull e _ | .binary _ (.literal (.int _)) e => firstReference e
  | .binary _ e _ => firstReference e
  | _ => none

private def forbiddenReference (lhs : SelectContract.Scope) (e : Advanced.Expr) : Bool :=
  match firstReference e with
  | some (some q,_) => (lhs.matchingRelations q).length == 1
  | some (none,n) => (lhs.output.filter (·.name == n)).length == 1
  | _ => false

private def forbiddenItem (lhs : SelectContract.Scope) : Advanced.SelectItem → Bool
  | .expression e _ => forbiddenReference lhs e
  | .all (some q) none => (lhs.matchingRelations q).length == 1
  | _ => false

/-- Only a direct forbidden reference, before any other expression that
might fail, is enough for this diagnostic. -/
private def forbidden (lhs : SelectContract.Scope) : Advanced.From → Bool
  | .derived q _ _ true | .derivedAnonymous q true =>
    match q with
    | ⟨.select ⟨item :: _,none,_,[],none,false,[]⟩,[],false,_,_,_,[],_⟩ => forbiddenItem lhs item
    | ⟨.values ((e :: _) :: _),[],false,[],none,none,[],false⟩ => forbiddenReference lhs e
    | _ => false
  | .rangeFunction (.call _ [e]) .. => forbiddenReference lhs e
  | .rangeFunction (.call _ [.literal (.int _), e]) .. => forbiddenReference lhs e
  | _ => false

private def columnIssue (scope : SelectContract.Scope) (parents : Levels) (item : Advanced.SelectItem) : Option Issue := do
  if let .expression e _ := item then
    let (q,n) ← firstReference e
    return ← simpleIssue scope parents (.expression (.column q n))
  simpleIssue scope parents item

/-- Check an isolated LIMIT/OFFSET after a constant projection. For a local
integer variable the coercion to INT8 exists, so the same-level variable is
the first error, independently of any shadowed outer binding. -/
private def pageIssue (scope : SelectContract.Scope) (parents : Levels) (items : List Advanced.SelectItem)
    (limit offset : Option Advanced.Expr) : Option Issue := do
  let [.expression (.literal (.int _)) _] := items | none
  let [.column q n none] := limit.toList ++ offset.toList | none
  if let some issue := simpleIssue scope parents (.expression (.column q n)) then return issue
  let [column] := (scope.columns q).filter (·.name == n) | none
  guard ([ScalarType.int32,.int64,.smallInt].contains column.type.base)
  return .localLimit

/-- A routine name absent from the initial catalog cannot reject a
call until every argument has a binding and type. A composite argument
could resolve as a field, so that case needs a separate descriptor. -/
inductive MissingFunction (levels : Levels) : Advanced.Expr → Prop where
  | call (absent : unknown n = true) (arity : args.length ≤ 100)
      (safe : args.all (scalar levels false 256) = true)
      (typed : ExprListValid [] (overlay levels) args types [])
      (collations : ExprCollationListValid .basicV37 [] (overlay levels) args types cs)
      (ordinary : types.all (fun t => !t.any (·.base == .catalogAtom .anonymousRecord)) = true) :
      MissingFunction levels (.call [n] args)

private def missingFunction (levels : Levels) : (e : Advanced.Expr) → Option (PLift (MissingFunction levels e))
  | .call [n] args => do
    if absent : unknown n = true then
      if arity : args.length ≤ 100 then
        if safe : args.all (scalar levels false 256) = true then
          let .ok typed := checkExprList 1024 [] (overlay levels) args | none
          let .ok cs := checkCollationList 1024 .basicV37 [] (overlay levels) args | none
          if clean : typed.uses = [] then
            if same : cs.types = typed.types then
              if ordinary : typed.types.all (fun t => !t.any (·.base == .catalogAtom .anonymousRecord)) = true then
                return ⟨.call absent arity safe (clean ▸ typed.valid) (same ▸ cs.valid) ordinary⟩
    none
  | _ => none

mutual
  inductive SourceError : Levels → SelectContract.Scope → Advanced.From → Issue → Prop where
    | missing (name : normalized n = true) (absent : InitialCatalog.relationNames.contains n = false) :
        SourceError parents preceding (.table n alias names none) .missingTable
    | function (missing : MissingFunction (preceding :: parents) e) :
        SourceError parents preceding (.rangeFunction e alias names lateral ord) .missingFunction
    | derived (child : QueryError (derivedLevels lateral preceding parents) q issue) :
        SourceError parents preceding (.derived q alias names lateral) issue
    | anonymous (child : QueryError (derivedLevels lateral preceding parents) q issue) :
        SourceError parents preceding (.derivedAnonymous q lateral) issue
    | aliases (child : Derivation 128 (derivedLevels lateral preceding parents) q output pending)
        (width : output.length < names.length) :
        SourceError parents preceding (.derived q alias names lateral) .aliasWidth
    | left (bad : SourceError parents preceding l issue) :
        SourceError parents preceding (.join kind l r qual) issue
    | right (left : Source (Derivation 128) parents preceding (some l) a)
        (visible : seesLeft kind = true)
        (bad : SourceError parents (rightScope kind preceding a) r issue) :
        SourceError parents preceding (.join kind l r qual) issue
    | prohibited (left : Source (Derivation 128) parents preceding (some l) a)
        (invisible : seesLeft kind = false) (disjoint : rightSafe kind preceding a parents = true)
        (used : forbidden a r = true) :
        SourceError parents preceding (.join kind l r qual) .forbidden
    | duplicate (left : Source (Derivation 128) parents preceding (some l) a)
        (visible : rightSafe kind preceding a parents = true)
        (right : Source (Derivation 128) parents (rightScope kind preceding a) (some r) b)
        (duplicate : ¬ JoinAliasesDistinct a b) :
        SourceError parents preceding (.join kind l r qual) .duplicateAlias

  inductive QueryError : Levels → Advanced.Query → Issue → Prop where
    | source (failure : SourceError parents .empty src issue) :
        QueryError parents ⟨.select ⟨items,some src,whereClause,groups,none,false,[]⟩,[],false,orders,limit,offset,[],first⟩ issue
    | target (valid : Source (Derivation 128) parents .empty src scope)
        (bad : MissingFunction (scope :: parents) e) :
        QueryError parents ⟨.select ⟨[.expression e alias],src,whereClause,groups,none,false,[]⟩,
          [],false,orders,limit,offset,[],first⟩ .missingFunction
    | filter (valid : Source (Derivation 128) parents .empty src scope)
        (star : wildcardBound scope none none = true)
        (bad : MissingFunction (scope :: parents) e) :
        QueryError parents ⟨.select ⟨[.all none none],src,some e,groups,none,false,[]⟩,
          [],false,orders,limit,offset,[],first⟩ .missingFunction
    | field (valid : Source (Derivation 128) parents .empty src scope)
        (missing : columnIssue scope parents item = some issue) :
        QueryError parents ⟨.select ⟨[item],src,whereClause,groups,none,false,[]⟩,[],false,orders,limit,offset,[],first⟩ issue
    | page (valid : Source (Derivation 128) parents .empty src scope)
        (missing : pageIssue scope parents items limit offset = some issue) :
        QueryError parents ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],limit,offset,[],first⟩ issue
    | scalarChild (valid : Source (Derivation 128) parents .empty src scope)
        (missing : QueryError (scope :: parents) child issue) :
        QueryError parents ⟨.select ⟨[.expression (.scalarQuery child) alias],src,whereClause,groups,none,false,[]⟩,
          [],false,orders,limit,offset,[],first⟩ issue
end

mutual
  private def sourceError (fuel : Nat) (parents : Levels) (preceding : SelectContract.Scope)
      (src : Advanced.From) : Option {issue // SourceError parents preceding src issue} :=
    match fuel with
    | 0 => none
    | k+1 => do
      match eq : src with
      | .table n _ _ none =>
        if name : normalized n = true then
          if absent : InitialCatalog.relationNames.contains n = false then
            return ⟨_,eq.symm ▸ SourceError.missing name absent⟩
        none
      | .rangeFunction e _ _ _ _ =>
        let missing ← missingFunction (preceding :: parents) e
        return ⟨_,eq.symm ▸ SourceError.function missing.down⟩
      | .derived q _ names lateral =>
        let levels := derivedLevels lateral preceding parents
        if let some failed := queryError k levels q then
          return ⟨_,eq.symm ▸ SourceError.derived failed.property⟩
        let .ok child := derive 128 levels q | none
        if width : child.output.length < names.length then
          return ⟨_,eq.symm ▸ SourceError.aliases child.valid width⟩
        none
      | .derivedAnonymous q lateral =>
        let child ← queryError k (derivedLevels lateral preceding parents) q
        return ⟨_,eq.symm ▸ SourceError.anonymous child.property⟩
      | .join kind l r _ =>
        if let some failed := sourceError k parents preceding l then
          return ⟨_,eq.symm ▸ SourceError.left failed.property⟩
        let .ok a := checkFrom (derive 128) parents 1024 preceding (some l) | none
        if allowed : rightSafe kind preceding a.val parents = true then
          let next := rightScope kind preceding a.val
          if visible : seesLeft kind = true then
            if let some failed := sourceError k parents next r then
              return ⟨_,eq.symm ▸ SourceError.right a.property visible failed.property⟩
          else if used : forbidden a.val r = true then
            return ⟨_,eq.symm ▸ SourceError.prohibited a.property (by simpa using visible) allowed used⟩
          let .ok b := checkFrom (derive 128) parents 1024 next (some r) | none
          if dup : ¬ JoinAliasesDistinct a.val b.val then
            return ⟨_,eq.symm ▸ SourceError.duplicate a.property allowed b.property dup⟩
        none
      | _ => none

  private def queryError (fuel : Nat) (parents : Levels)
      (q : Advanced.Query) : Option {issue // QueryError parents q issue} :=
    match fuel with
    | 0 => none
    | k+1 => do
      match eq : q with
      | ⟨.select ⟨items,src,whereClause,groups,none,false,[]⟩,[],false,orders,limit,offset,[],_⟩ =>
        match found : src with
        | some fromItem =>
          if let some failed := sourceError k parents .empty fromItem then
            return ⟨failed.val,by rw [eq,found]; exact .source failed.property⟩
        | none => pure ()
        let .ok scope := checkFrom (derive 128) parents 1024 .empty src | none
        if shape : whereClause = none ∧ groups = [] ∧ orders = [] then
          match page : pageIssue scope.val parents items limit offset with
          | some issue => return ⟨issue,by rw [eq,shape.1,shape.2.1,shape.2.2]; exact .page scope.property page⟩
          | none => pure ()
        match single : items with
        | [.expression (.scalarQuery child) _] =>
          let failed ← queryError k (scope.val :: parents) child
          return ⟨failed.val,by rw [eq,single]; exact .scalarChild scope.property failed.property⟩
        | [.expression (.call path args) _] =>
          let missing ← missingFunction (scope.val :: parents) (.call path args)
          return ⟨.missingFunction,by rw [eq,single]; exact .target scope.property missing.down⟩
        | [.all none none] =>
          if star : wildcardBound scope.val none none = true then
            match filter : whereClause with
            | some e =>
              let missing ← missingFunction (scope.val :: parents) e
              return ⟨.missingFunction,by rw [eq,single,filter]; exact .filter scope.property star missing.down⟩
            | none => none
          else
            match missing : columnIssue scope.val parents (.all none none) with
            | some issue => return ⟨issue,by rw [eq,single]; exact .field scope.property missing⟩
            | none => none
        | [item] =>
          match missing : columnIssue scope.val parents item with
          | some issue => return ⟨issue,by rw [eq,single]; exact .field scope.property missing⟩
          | none => none
        | _ => none
      | _ => none
end

inductive Result where
  | projected (output : List OutputColumn)
  | explained (output : List ExplainContract.PlanColumn)
  | rejected (error : Issue)

inductive StatementValid : Advanced.Statement → Result → Prop where
  | select (valid : Valid q output) : StatementValid (.query q) (.projected output)
  | explain (options : ExplainContract.OptionsValid opts) (valid : Valid q output) :
      StatementValid (.explain opts q) (.explained [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩])
  | invalid (bad : QueryError [] q error) : StatementValid (.query q) (.rejected error)
  | invalidExplain (options : ExplainContract.OptionsValid opts) (bad : QueryError [] q error) :
      StatementValid (.explain opts q) (.rejected error)

def statement? : (stmt : Advanced.Statement) → Option {result // StatementValid stmt result}
  | .query q => do
    if let some answer := check q then return ⟨_,.select answer.property⟩
    let failure ← queryError 128 [] q
    return ⟨_,.invalid failure.property⟩
  | .explain opts q => do
    if optsOK : ExplainContract.OptionsValid opts then
      if let some answer := check q then return ⟨_,.explain optsOK answer.property⟩
      let failure ← queryError 128 [] q
      return ⟨_,.invalidExplain optsOK failure.property⟩
    none
  | _ => none

end SQLean.LateralContract
