import SQLean.ObjectPrerequisites

namespace SQLean.Tests.ObjectPrerequisites
open Advanced CatalogObjectContract

private def base : RoutineTargetType := .named ⟨⟨.int,[]⟩,false,false,[]⟩
private def arrayRef : RoutineTargetType := .named ⟨⟨.int,[]⟩,false,false,[none]⟩
private def bounded : RoutineTargetType := .named ⟨⟨.int,[]⟩,true,true,[some 2]⟩

example : ¬ Nonempty (Certificate s (.comment (.typeName true arrayRef) none)) :=
  excludesArrayDomain rfl
example : ¬ Nonempty (Certificate s (.extensionMember "demo" true (.typeName true bounded))) :=
  excludesArrayDomain rfl
example (r : SQLean.ObjectPrerequisites.AddressReport source cmd) (bad : r.invalid = true) :
    ¬ Nonempty (Certificate s cmd) := r.excludes bad

-- The scalar name could have been reassigned to a domain. A TYPE
-- reference can also denote an implicit array without being a DOMAIN.
example : arrayDomain (.typeName true base) = false := rfl
example : arrayDomain (.typeName false arrayRef) = false := rfl
example : arrayDomain (.cast arrayRef base) = false := rfl

end SQLean.Tests.ObjectPrerequisites
