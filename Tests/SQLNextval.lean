import SQLean.RoutineContract.SQLNextval

namespace SQLean.Tests.SQLNextval
open RoutineContract.SQLNextval

private def num : Candidate := ⟨"alt",23,some .int32⟩
private def str : Candidate := ⟨"public",25,some .int64⟩
private def proc : Candidate := ⟨"alt",25,none⟩
private def var : Candidate := ⟨"alt",1043,some .bool⟩

private def fp : Candidate := ⟨"public",701,some .int32⟩
private def flag : Candidate := ⟨"public",16,some .int32⟩

#guard winner [fp,flag] == none
#guard winner [num,fp] == some fp
#guard winner [num,fp,flag,var] == some var
#guard winner [num] == none
#guard winner [num,var] == some var
#guard winner [var,num,str] == some str
#guard winner [num,proc,str] == some proc
#guard winner [var,str,proc] == some str

end SQLean.Tests.SQLNextval
