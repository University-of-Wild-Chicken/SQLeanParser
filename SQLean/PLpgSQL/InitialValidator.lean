import SQLean.PostgresScript
import SQLean.InitialCatalog.Creation

/-! Supplement the stock registration validator on integer control flow,
text COLLATE declarations and an inner DO. Deferred SQL names and possible
fallthrough are invocation questions. No function is invoked here. -/
namespace SQLean.PLpgSQL.InitialValidator
open Advanced

private def simple (n : Name) := TableNamespace.idOK n && n != "found" && n.toList.all Char.isAlpha

private def scalar : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | _+1,.literal (.int k) => k ≤ 2147483647
  | _+1,.column ns n none => ns.all simple && simple n
  | fuel+1,.binary op a b => [.add,.lt,.gt].contains op && scalar fuel a && scalar fuel b
  | _,_ => false

/-- Each labeled transfer has a lexical target. The original parser
checks the optional closing label against the opening label. -/
private def loops : Nat → List Name → List Name → PLProgram → Bool
  | 0,_,_,_ => false
  | _+1,_,_,.done => true
  | _+1,_,_,.returnValue e .done => scalar 16 e
  | k+1,ls,vs,.assign n e tail => vs.contains n && scalar 16 e && loops k ls vs tail
  | k+1,ls,vs,.transfer _ (some n) test tail =>
    ls.contains n && test.all (scalar 16) && loops k ls vs tail
  | k+1,ls,vs,.loopStmt l none b tail =>
    l.all simple && loops k (l.toList ++ ls) vs b && loops k ls vs tail
  | k+1,ls,vs,.forRange (some l) n _ lo hi step b tail =>
    simple l && simple n && scalar 16 lo && scalar 16 hi && step.all (scalar 16) &&
    loops k (l :: ls) (n :: vs) b && loops k ls vs tail
  | _,_,_,_ => false

private def cases : Nat → PLCaseArms → Bool
  -- An explicitly empty ELSE compiles like the other alternatives. On
  -- a miss it can fall through, whereas a missing ELSE raises 20000.
  | _+1,.missing | _+1,.elseArm .done => true
  | k+1,.whenArm xs (.returnValue (.literal (.int i)) .done) tail =>
    !xs.isEmpty && xs.all (fun | .literal (.int j) => j ≤ 2147483647 | _ => false) &&
      i ≤ 2147483647 && cases k tail
  | _,_ => false

private def textLocal (n : Name) (c : List Name) :=
  simple n && (c == ["POSIX"] || c == ["C"])

private def validates (r : Routine) (b : PLProgram) : Bool := Id.run do
  if r.arguments.isEmpty && r.result == .scalar ⟨.text,[]⟩ then
    match b with
    | .declared [.specified n ⟨⟨.text,[]⟩,false,false,[]⟩ (some c) false false none,
        .typeRef m [target] false false none (some c2)]
        (.returnValue (.pgScalar .collationFor [.column none x none]) .done) .done =>
      return textLocal n c && textLocal m c2 && n != m && n == target && m == x
    | .declared [.specified n ⟨⟨.text,[]⟩,false,false,[]⟩ (some c) false false none]
        (.returnSource q .done) .done =>
      let .select s := q.body | return false
      let some (.table t none [] none) := s.source | return false
      return textLocal n c && TableNamespace.idOK t &&
        q == {body := .select {source := s.source,items := [.expression (.pgScalar .collationFor [.column none n none]) none]}}
    | _ => return false
  if r.result == .voidFunction then
    return r.arguments.isEmpty && b == .transfer false (some r.name) none .done
  if r.result == .setOf ⟨.bigInt,[]⟩ then
    let .declared [.scalar ⟨n,⟨.bigInt,[]⟩,false,false,none⟩]
      (.forEach (some l) t 0 (.parameter (.numbered 1))
        (.transfer true (some label) (some cond) (.returnNext (.column none m none) .done)) .done []) .done := b | return false
    return simple n && simple l && l == label && t == n && m == n && scalar 16 cond &&
      r.arguments == [⟨none,⟨.array .int,[]⟩,.input⟩]
  unless r.result == .scalar ⟨.int,[]⟩ && r.arguments.length ≤ 1 &&
      r.arguments.all (fun a => a.mode == .input && a.type == ⟨.int,[]⟩ && a.name.any simple) do return false
  match b with
  | .caseStmt (some (.column none n none)) arms .done =>
    return r.arguments.any (·.name == some n) && cases 32 arms
  | .anonymous (.returnVoid .done) .done => return r.arguments.isEmpty
  | .loopStmt (some _) none _ .done => return loops 64 [] [] b
  | .declared [.scalar ⟨n,⟨.int,[]⟩,false,false,some (.literal (.int k))⟩] body .done =>
    return simple n && k ≤ 2147483647 && (body matches .loopStmt (some _) .. | .forRange (some _) ..) &&
      loops 64 [] [n] body
  | _ => return false

private def accepted (r : Routine) (text : String) : Prop :=
  ∃ b, Advanced.parsePLBlock text = .ok b ∧ (r.body == .plpgsql b) = true ∧ validates r b = true

private def verify (r : Routine) (text : String) :
    Except SelectContract.Failure (Option (PLift (accepted r text))) := do
  match parsed : Advanced.parsePLBlock text with
  | .error _ => return none
  | .ok b =>
    if same : r.body == .plpgsql b then
      if good : validates r b then return some ⟨⟨b,parsed,same,good⟩⟩
      if let .loopStmt none none (.transfer true (some n) none .done) .done := b then
        if r.arguments.isEmpty && r.result == .voidFunction && simple n && n != r.name then
          throw (SelectContract.invalid "postgresql.42601" "CONTINUE has no enclosing loop with that label")
    return none

def row? (source : String) (state : LanguageRoutineContract.State) :
    Option (Except SelectContract.Failure LanguageRoutineContract.ProcRow) := do
  let .ok (.routine r) := Advanced.parse source | none
  guard (TableNamespace.idOK r.name)
  guard (r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.properties.isEmpty)
  let d ← Advanced.quotedRoutineHeader? source
  guard (d.languages == ["plpgsql"] && d.defaults.isEmpty && state.checkFunctionBodies &&
    d.arguments == r.arguments && d.result == r.result)
  let text ← PostgresGrammar.quotedRoutineLiteral? source
  guard (d.source == some ⟨text,none⟩)
  return (LanguageRoutineContract.checkWithValidator (some state) d [] 1024
    (accepted r) (verify r)).map (·.certificate.row)

end SQLean.PLpgSQL.InitialValidator
