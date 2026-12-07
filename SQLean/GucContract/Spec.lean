import SQLean.GucSyntax
import SQLean.SelectContract.Profile

/-! A standalone autocommit statement acts on three stock USERSET PostgreSQL
16 Boolean GUCs. RESET restores the supplied effective reset value for the
session, which may differ from the compiled-in boot value. -/
namespace SQLean.GucContract
open Advanced

def profileName := "sqlean-pg16-guc-v0.1"

/-- SQLSTATE emitted by PostgreSQL's gram.y action, before session lookup. -/
def actionError : GucCommand → Option String
  | .special _ (.catalog _) => some "0A000"
  | .special _ (.timeZone (.interval _ _ (some (a,b)) _)) =>
    if ![ZoneIntervalField.hour,.minute].contains a || b.any (· != .minute) then some "42601" else none
  | _ => none

private def customPart (n : String) := match n.toList with
  | [] => false
  | first :: rest => (first.isAlpha || first == '_' || first.toNat >= 128) &&
    rest.all (fun c => c.isAlphanum || c == '_' || c == '$' || c.toNat >= 128)

def customName (n : String) := let parts := n.splitOn "."; parts.length > 1 && parts.all customPart

inductive Key where
  | seqscan | indexscan | hashjoin
  deriving Repr, BEq, DecidableEq, Inhabited

def Key.name : Key → String
  | .seqscan => "enable_seqscan" | .indexscan => "enable_indexscan" | .hashjoin => "enable_hashjoin"

def Names (source : String) (k : Key) : Prop :=
  source.toList.all (fun c => c.toNat < 128) = true ∧ source.toLower = k.name

instance (n k) : Decidable (Names n k) := by unfold Names; infer_instance

structure Values where
  seqscan : Bool := true
  indexscan : Bool := true
  hashjoin : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

def Values.get (v : Values) : Key → Bool
  | .seqscan => v.seqscan | .indexscan => v.indexscan | .hashjoin => v.hashjoin

def Values.put (v : Values) (k : Key) (b : Bool) : Values :=
  match k with
  | .seqscan => {v with seqscan := b}
  | .indexscan => {v with indexscan := b}
  | .hashjoin => {v with hashjoin := b}

structure State where
  autocommit : Bool := true
  current : Values := {}
  reset : Values := {}
  deriving Repr, BEq, DecidableEq, Inhabited

def accepts (value : String) (b : Bool) : Bool :=
  value.toList.all (fun c => c.toNat < 128) &&
  (if b then ["1", "on", "t", "tr", "tru", "true", "y", "ye", "yes"]
   else ["0", "of", "off", "f", "fa", "fal", "fals", "false", "n", "no"]).contains value.toLower

inductive Value (reset : Bool) : Option String → Bool → Prop where
  | literal (accepted : accepts s b = true) : Value reset (some s) b
  | defaultValue : Value reset none reset

/-- SHOW has one non-null TEXT column bearing the canonical GUC name and the
server's on/off spelling. SET and RESET have empty descriptors and no rows. -/
inductive Transition (s : State) : GucCommand → State → Option (String × String) → String → Prop where
  | showValue (alone : s.autocommit = true) (key : Names name k) :
      Transition s (.show name) s (some (k.name, if s.current.get k then "on" else "off")) "SHOW"
  | reset (alone : s.autocommit = true) (key : Names name k) :
      Transition s (.reset name) {s with current := s.current.put k (s.reset.get k)} none "RESET"
  | set (alone : s.autocommit = true) (scope : mode ≠ .localScope) (key : Names name k)
      (accepted : Value (s.reset.get k) input b) :
      Transition s (.set mode name input) {s with current := s.current.put k b} none "SET"
  | localScope (alone : s.autocommit = true) (key : Names name k)
      (accepted : Value (s.reset.get k) input b) :
      Transition s (.set .localScope name input) s none "SET"

structure Certificate (before : State) (cmd : GucCommand) where
  after : State
  result : Option (String × String)
  tag : String
  step : Transition before cmd after result tag

def Certificate.output (c : Certificate before cmd) : List SelectContract.OutputColumn :=
  c.result.toList.map fun pair => ⟨pair.1, ⟨.text, false⟩, some .databaseDefault⟩

end SQLean.GucContract
