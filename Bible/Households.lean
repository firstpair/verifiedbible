import Bible.Catalog

namespace Bible.Households

/-! Tob.1.9 Tob.4.1 Tob.9.7 Tob.10.1 | tobias-elder tobias-younger | Can both occurrences of Tobias refer to one man in the father and son formula?
Assume fatherhood is irreflexive. The family relationship alone distinguishes the two bearers of the name, independently of how their identifiers are spelled. -/
theorem namesakes (father : Talmud.Person → Talmud.Person → Prop)
    (generation : ∀ p, ¬ father p p)
    (family : father Catalog.«tobias-elder» Catalog.«tobias-younger») :
    Catalog.«tobias-elder» ≠ Catalog.«tobias-younger» := by
  intro same
  rw [same] at family
  exact generation _ family

/-! Tob.1.9 Tob.7.2 Tob.7.8 Tob.7.15 | anna-tobias anna-raguel tobias-younger sara-raguel | How do the two mothers named Anna relate to the married couple?
Define the relationship through a child married to the other person. The two directions use the symmetry of marriage. -/
theorem mothers (mother married : Talmud.Person → Talmud.Person → Prop)
    (symmetricMarriage : ∀ a b, married a b → married b a)
    (first : mother Catalog.«anna-tobias» Catalog.«tobias-younger»)
    (second : mother Catalog.«anna-raguel» Catalog.«sara-raguel»)
    (wedding : married Catalog.«tobias-younger» Catalog.«sara-raguel») :
    (∃ child, mother Catalog.«anna-tobias» child ∧ married child Catalog.«sara-raguel») ∧
    (∃ child, mother Catalog.«anna-raguel» child ∧ married child Catalog.«tobias-younger») :=
  ⟨⟨_, first, wedding⟩, ⟨_, second, symmetricMarriage _ _ wedding⟩⟩

/-! Tob.8.23 Tob.9.1 Tob.9.3 Tob.9.4 Tob.9.5 Tob.9.6 | tobias-younger tobias-elder raphael raguel-tob gabelus-tob | Why does Tobias ask his companion to go to Rages?
Tobias must stay with Raguel. Among the two travelers, fulfilling the errand while keeping the promise therefore leaves the companion as the delegate. -/
theorem delegate (goes : Talmud.Person → Prop) (stays : ¬ goes Catalog.«tobias-younger»)
    (errand : goes Catalog.«tobias-younger» ∨ goes Catalog.raphael) :
    goes Catalog.raphael :=
  errand.resolve_left stays

/-! Tob.9.2 Tob.12.1 Tob.12.2 Tob.12.3 Tob.12.4 | tobias-elder tobias-younger raphael | Is the proposed half share a claim of full repayment?
Model the expressed inadequacy of a return by assuming that even the entire available sum falls short. Any proposed share no larger than that sum falls short too. -/
theorem repayment (available benefit : Nat) (short : available < benefit) :
    available / 2 < benefit := by omega

/-! Jdt.8.1 Jdt.8.9 Jdt.8.10 | judith-douay merari-judith idox-judith joseph-judith ozias-judith ozias-bethulia | Which Ozias belongs to Judith’s line?
Propagate the four stated parent links by transitivity. This establishes ancestry for the Ozias in the genealogy. No parent link to the city official is supplied. -/
theorem ancestry (ancestor : Talmud.Person → Talmud.Person → Prop)
    (chain : ∀ a b c, ancestor a b → ancestor b c → ancestor a c)
    (a : ancestor Catalog.«ozias-judith» Catalog.«joseph-judith»)
    (b : ancestor Catalog.«joseph-judith» Catalog.«idox-judith»)
    (c : ancestor Catalog.«idox-judith» Catalog.«merari-judith»)
    (d : ancestor Catalog.«merari-judith» Catalog.«judith-douay») :
    ancestor Catalog.«ozias-judith» Catalog.«judith-douay» :=
  chain _ _ _ a (chain _ _ _ b (chain _ _ _ c d))

/-! Sir.46.1 Sir.49.14 Sir.50.29 Sir.51.1 | joshua joshua-h3091j jesus-ben-sirach | Why distinguish three bearers of the name Jesus in Ecclesiasticus?
Use the three distinct patronymics and the premise that a bearer has a single patronymic in this comparison. The differences then force pairwise distinction. -/
theorem patronymics (parent : Talmud.Person → String)
    (successor : parent Catalog.joshua = "Nave")
    (priest : parent Catalog.«joshua-h3091j» = "Josedec")
    (sage : parent Catalog.«jesus-ben-sirach» = "Sirach") :
    Catalog.joshua ≠ Catalog.«joshua-h3091j» ∧
    Catalog.joshua ≠ Catalog.«jesus-ben-sirach» ∧
    Catalog.«joshua-h3091j» ≠ Catalog.«jesus-ben-sirach» := by
  have distinguish : ∀ a b, parent a ≠ parent b → a ≠ b :=
    fun _ _ different same => different (congrArg parent same)
  refine ⟨distinguish _ _ ?_, distinguish _ _ ?_, distinguish _ _ ?_⟩
  · rw [successor, priest]
    decide
  · rw [successor, sage]
    decide
  · rw [priest, sage]
    decide

end Bible.Households
