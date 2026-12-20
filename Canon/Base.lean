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

/-- Direct subjects include the individual, people, place and other subject
entries. The general Lord/God title index and the spelling headings are lexical. -/
def Key.isSubject : Key → Bool
  | .person .. => true
  | .entry e => match e.kind with
    | .place | .people => true
    | .spelling => false
    | .other => decide (e.slug ≠ Catalog.lord.slug)

end Bible.Canon
