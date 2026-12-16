import SQLean.CollationDefinitionContract.Checker
import SQLean.InitialCatalog.Collations

/-! Host facts for PostgreSQL 16.15 on the pinned Ubuntu image. These are
arguments to the collation transition, independent of the SQL target name,
determinism, duplicate handling and option order. Unobserved ICU keys,
tailoring rules and libc locales are left open. -/
namespace SQLean.InitialCatalog.HostLocales
open Advanced CollationDefinitionContract

private def icu (name : String) (canonical : String) (version := "153.121")
    (rules : Option String := none) : ProviderFact :=
  ⟨"i",none,none,some name,rules,some canonical,some version,true,none⟩

private def libc (n : String) (version error : Option String) : ProviderFact :=
  ⟨"c",some n,some n,none,none,none,version,true,error⟩

private def providers : List ProviderFact :=
  [icu "" "und", icu "und" "und", icu "en" "en",
   icu "unprobed" "unprobed", icu "unknown-host-locale" "unknown-Host-locale", icu "en-u-ks-level1" "en-u-ks-level1",
   icu "und-u-kf-upper" "und-u-kf-upper", icu "de@collation=phonebook" "de-u-co-phonebk" "153.121.44.8",
   icu "@colStrength=primary;colCaseLevel=yes" "und-u-kc-ks-level1",
   icu "@colStrength=secondary" "und-u-ks-level2", icu "@colBackwards=yes" "und-u-kb",
   icu "@colCaseFirst=lower" "und-u-kf-lower", icu "@colCaseFirst=upper" "und-u-kf-upper",
   icu "@colAlternate=shifted" "und-u-ka-shifted", icu "@colNumeric=yes" "und-u-kn",
   icu "nonsense-nowhere" "nonsense-nowhere",
   icu "@colStrength=primary;nonsense=yes" "@colStrength=primary;nonsense=yes",
   icu "" "und" "153.121" (some "&a < g"),
   {icu "" "und" with rules := some "!!wrong!!", loadError := some "XX000"},
   {icu "@colNumeric=lower" "und" with loadError := some "XX000"},
   libc "en_US.utf8" (some "2.39") none,
   libc "foo" none (some "22023"), libc "nonsense" none (some "22023")]

private def state (n : Name) : State :=
  let spaces := ["pg_catalog","public"]
  let root : Locale := ⟨"i",true,none,none,none,some "und",none,some "153.121"⟩
  ⟨⟨"postgres","sqlean_test",true,spaces,spaces,["public"],spaces,some "public"⟩,
   "UTF8",[n,"und-x-icu","en-x-icu"],
   [⟨12399,"pg_catalog","und-x-icu","sqlean_test",root⟩,
    ⟨12542,"pg_catalog","en-x-icu","sqlean_test",{root with icu := some "en"}⟩],providers,[16384]⟩

def evaluate (c : CreateCollation) : Option (Except String (Name × Locale)) := do
  let n ← match c.name with
    | [n] | ["public",n] => some n
    | _ => none
  guard (!collationNames.contains n)
  match c.source with
  | .copy [src] | .copy ["pg_catalog",src] => guard (["en-x-icu","und-x-icu"].contains src)
  | .options opts =>
    guard (opts.all fun o => ["locale","provider","deterministic","rules","version","lc_collate","lc_ctype"].contains o.name)
  | _ => none
  match CollationDefinitionContract.check (some (state n)) c 1024 with
  | .ok cert =>
    let row ← cert.after.rows.find? (·.schema == "public")
    return .ok (row.name,row.locale)
  | .error (.invalid e) =>
    guard (e.code.startsWith "postgresql.")
    return .error (e.code.drop 11).toString
  | _ => none

end SQLean.InitialCatalog.HostLocales
