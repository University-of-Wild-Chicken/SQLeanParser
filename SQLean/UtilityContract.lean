import SQLean.UtilityRules

namespace SQLean.UtilityContract
open Advanced

structure Certificate (command : UtilityStatement) : Type where
  valid : Valid command [] []

private def checkChannel (name : Name) : Except String (PLift (ChannelValid name)) :=
  if h : ChannelValid name then .ok ⟨h⟩ else .error "channel must contain 1 to 63 non-NUL UTF-8 bytes"

def check : (command : UtilityStatement) → Except String (Certificate command)
  | .listen name => do return ⟨.listen (← checkChannel name).down⟩
  | .unlisten (some name) => do return ⟨.unlisten (← checkChannel name).down⟩
  | .unlisten none => do return ⟨.unlistenAll⟩
  | .notify name none => do return ⟨.notify (← checkChannel name).down⟩
  | .notify name (some payload) => do
      let channel ← checkChannel name
      if h : PayloadValid payload then return ⟨.notifyPayload channel.down h⟩
      else throw "NOTIFY payload must contain fewer than 8000 UTF-8 bytes and no NUL"
  | .checkpoint => do return ⟨.checkpoint⟩
  | .discard target => do return ⟨.discard target⟩

theorem check_complete (valid : Valid command [] []) : ∃ cert, check command = .ok cert := by
  refine ⟨⟨valid⟩, ?_⟩
  cases valid <;> simp_all [check, checkChannel, pure, bind, Except.pure, Except.bind]

end SQLean.UtilityContract
