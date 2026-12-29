import SQLean.SchemaMoveContract.Relocation
import SQLean.AdvancedParser
import SQLean.AdvancedPretty

namespace SQLean.Tests.SchemaRelocation
open Advanced SchemaMoveContract Relocation

private def mode? (sql : String) : Option (RenameArgumentMode × Option Name) := do
  let st ← (Advanced.parse sql).toOption
  let cmd ← match st with
    | .schemaMove cmd => some cmd
    | .alterObject cmd => Partial.routine? cmd
    | _ => none
  let .catalog (.routine _ _ (some [arg]) none) := cmd.target | none
  guard ((Advanced.parse (Advanced.renderPostgres st)).toOption == some st)
  return (arg.mode,arg.name)

#guard ((Advanced.parse "ALTER ROUTINE a.f(integer) SET SCHEMA b").toOption matches some (.alterObject _))
#guard mode? "ALTER PROCEDURE f(integer) SET SCHEMA dst" == some (.unspecified,none)
#guard mode? "ALTER PROCEDURE f(IN integer) SET SCHEMA dst" == some (.input,none)
#guard mode? "ALTER ROUTINE f(n IN integer) SET SCHEMA dst" == some (.input,some "n")
#guard mode? "ALTER ROUTINE f(OUT n integer) SET SCHEMA dst" == some (.output,some "n")

example (r : Binding src cmd) (agree : r.Agrees s) (pos : Physical r s old)
    (denied : primary (Partial.facts r.catalog) r.o r.dst r.b.authorized = .error (.sql code)) :
    ¬ Nonempty (Certificate (some s) cmd) := excludes r agree pos denied

example (r : Binding src cmd) (agree : r.Agrees s) (pos : Physical r s old)
    (allowed : primary (Partial.facts r.catalog) r.o r.dst r.b.authorized = .ok ())
    (keys : admissible r.catalog r.b.address r.dst = true)
    (valid : legal s = true) (aligned : Aligned s) :
    ∃ c : Certificate (some s) cmd, c.after = relocate s r.dst.oid [r.b.address] := by
  obtain ⟨cert,_,_,_,after⟩ := certificate r agree pos allowed keys valid aligned
  exact ⟨cert,after⟩

end SQLean.Tests.SchemaRelocation
