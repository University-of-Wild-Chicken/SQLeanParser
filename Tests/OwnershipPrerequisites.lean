import SQLean.ObjectPrerequisites

namespace SQLean.Tests.OwnershipPrerequisites
open Advanced ObjectOwnerContract

private def fractional : AlterOwner := ⟨.writtenLargeObject "1.25",.named "new_owner"⟩
private def overflow : AlterOwner := ⟨.largeObject 4294967296,.named "new_owner"⟩

-- The OID is impossible, but the named recipient might fail to resolve
-- first. The ordered check must not commit to an early error.
example : oidError fractional = none := rfl
#guard largeTargetError fractional.target == some "22P02"
example : ¬ Nonempty (Certificate s overflow) := excludesIdentifier (code := "22003") rfl
#guard (largeTargetError (.writtenLargeObject "4294967295")).isNone
example (r : ObjectPrerequisites.OwnerReport source cmd) (bad : r.oidFailure = some code) :
    ¬ Nonempty (Certificate s cmd) := r.excludes bad

end SQLean.Tests.OwnershipPrerequisites
