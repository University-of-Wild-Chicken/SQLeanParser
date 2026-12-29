import SQLean.PrivilegePrerequisites

namespace SQLean.Tests.ParameterPrivileges
open Advanced ExtendedPrivilegeContract

private def names : State := ⟨"root",["known"],[("alias","known")],[],[],[],[]⟩

private def lookup (s : State) (edit : PrivilegeEdit) (path : List Name) : String :=
  match parameterTarget s edit path with
  | .ok none => "skip"
  | .ok (some (.parameter n)) => n
  | .ok (some (.object ..)) | .error .outside => "outside"
  | .error (.sql code) => code

#guard lookup names (.grant false) ["missing"] == "42602"
#guard lookup names (.revoke false true) ["missing"] == "skip"
#guard lookup names (.grant true) ["ALIAS"] == "known"
#guard lookup names (.grant false) ["custom","part"] == "custom.part"
#guard lookup names (.grant false) ["custom",""] == "42602"
#guard lookup {names with parameterAcls := [⟨"missing",[]⟩]} (.revoke true false) ["missing"] == "missing"

private def actor (inherits : Bool) : ExtendedPrivilegeContract.Catalog :=
  let roles : List ObjectOwnerContract.Role :=
    [⟨"root",true,inherits,false,false,[],[]⟩,⟨"reader",false,true,true,false,[],[]⟩]
  let session : ObjectOwnerContract.State :=
    {database := "db", actor := "reader", sessionUser := "root", roles,
      searchPath := [], usableSchemas := [], objects := []}
  ⟨⟨session,[],[],[]⟩,[],none,[],[],[],[]⟩

private def existing (role : Option Name) : State :=
  {names with parameterAcls := [⟨"known",[⟨"root",role,"SET",false⟩]⟩]}

#guard lacksParameterRights names (actor false) "known"
#guard !lacksParameterRights names (actor true) "known"
#guard lacksParameterRights (existing (some "root")) (actor false) "known"
#guard !lacksParameterRights (existing (some "reader")) (actor false) "known"
#guard !lacksParameterRights (existing none) (actor false) "known"

example (failure : parameterTarget before edit path = .error (.sql code)) :
    ¬ Nonempty (Certificate (some before) (some catalog)
      ⟨edit,rights,.parameters (path :: rest),recipients,none⟩) := by
  rintro ⟨cert⟩
  exact first_parameter_excludes_certificate failure cert

end SQLean.Tests.ParameterPrivileges
