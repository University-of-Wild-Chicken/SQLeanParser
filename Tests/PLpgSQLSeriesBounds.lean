import SQLean.PLpgSQL.SeriesBounds

namespace SQLean.Tests.PLpgSQLSeriesBounds
open SQLean PLpgSQL PLpgSQL.StreamTransfer PLpgSQL.SeriesBounds
open Lean (Json toJson)

#guard first 8 2 == -8
#guard first 7 3 == -6
#guard first 7 11 == 0
#guard empty 7 3 (some (-7))
#guard !empty 7 3 (some (-6))
#guard empty 2147483647 2 (some (-2147483648))
#guard keys 7 3 (some 5) == [-6,-3,0,3]
#guard keys 8 2 (some 4) == keys 8 2 (some 5)
#guard span (-2147483648) 2147483647 == 4294967296

private def cols := fields [.text,.int32,.bool]
private def cs : List Candidate := [⟨.bytea,.text⟩,⟨.text,.text⟩]
private def seen : Observations := [("-8","v"),("-6",.null)]

#guard resolve cs matches .ok .text
#guard resolve [⟨.bytea,.text⟩] matches .error "42883"
#guard (Input.limit 7 3 cs (some (-7))).decide? cols matches some (.plan .emptySeries)
#guard (Input.limit 7 3 cs (some (-6))).decide? cols |>.isNone
#guard (Input.limit 8 2 cs (some 2147483647)).decide? [] matches some (.plan .receiver)
#guard (Input.observed 8 2 cs (-6) seen).decide? cols matches some (.observed [_,_])
#guard (Input.observed 8 2 cs (-6) seen.reverse).decide? cols |>.isNone
#guard (Input.observed 8 2 cs 2147483647 seen).decide? cols |>.isNone

example (result : StreamTransfer.Outcome) (n : Option Int)
    (supported : ∀ v ∈ seen, ScanTransfer.supports .text v.2 = true)
    (h : project cs cols (keys 8 2 n) seen = some result) :
    result = .ok (emit [-8,-6] seen) :=
  same_result (x := some (-6)) (by
    apply successful_iff.mpr
    exact ⟨.text,rfl,rfl,by decide +kernel,supported,rfl⟩) h

example (h : early? fits p 4096 = some (out,trace)) :
    Loop fits (indices (-2147483648) 4294967296) p out trace := by
  apply early_correct h
  · simp [indices]
  · simp [indices]

end SQLean.Tests.PLpgSQLSeriesBounds
