import SQLean.AdvancedSyntax

/-! Static operands and command output of PostgreSQL 16 asynchronous notification,
CHECKPOINT and DISCARD statements. The profile assumes UTF-8, 8 KiB pages and
NAMEDATALEN = 64. Privilege checks, transaction context, session and physical
effects, and successful completion are external to the judgment. -/
namespace SQLean.UtilityContract
open Advanced

def profileName := "sqlean-pg16-utility-v0.1"

def ChannelValid (name : Name) : Prop :=
  name ≠ "" ∧ name.toList.contains '\u0000' = false ∧ name.utf8ByteSize < 64

def PayloadValid (payload : String) : Prop :=
  payload.toList.contains '\u0000' = false ∧ payload.utf8ByteSize < 8000

instance (name : Name) : Decidable (ChannelValid name) := by unfold ChannelValid; infer_instance
instance (value : String) : Decidable (PayloadValid value) := by unfold PayloadValid; infer_instance

inductive Valid : UtilityStatement → List SqlType → List Parameter → Prop where
  | listen (channel : ChannelValid name) : Valid (.listen name) [] []
  | unlisten (channel : ChannelValid name) : Valid (.unlisten (some name)) [] []
  | unlistenAll : Valid (.unlisten none) [] []
  | notify (channel : ChannelValid name) : Valid (.notify name none) [] []
  | notifyPayload (channel : ChannelValid name) (value : PayloadValid payload) :
      Valid (.notify name (some payload)) [] []
  | checkpoint : Valid .checkpoint [] []
  | discard (target : DiscardTarget) : Valid (.discard target) [] []

theorem empty_result_and_parameters (valid : Valid command output uses) :
    output = [] ∧ uses = [] := by cases valid <;> exact ⟨rfl, rfl⟩

end SQLean.UtilityContract
