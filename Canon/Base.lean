import Bible.Catalog

/-!
The English text uses Douay chapter and verse numbers. Membership in a name index
is an editorial association. A spelling, a group and a person are distinct targets.
-/
namespace Bible.Canon

inductive Key where
  | person (id : String) (value : Talmud.Person)
  | entry (value : Catalog.Entry)
  deriving DecidableEq, Repr

def Key.id : Key → String
  | .person s _ => s
  | .entry e => e.slug

end Bible.Canon
