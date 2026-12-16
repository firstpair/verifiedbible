import Bible.Catalog

namespace Bible.Modin

/-! 1Ma.2.1 1Ma.2.2 1Ma.2.3 1Ma.13.54 1Ma.16.1 | john-mathathias mathathias-modin john-gaddis simon-thasi john-simon | How do the generations distinguish three men called John?
Assume that a child belongs to the generation after each parent. John the father of Mathathias, John Gaddis and Simon’s son John then occupy three different generations. -/
theorem threeJohns (generation : Talmud.Person → Nat)
    (priest : generation Catalog.«mathathias-modin» = generation Catalog.«john-mathathias» + 1)
    (first : generation Catalog.«john-gaddis» = generation Catalog.«mathathias-modin» + 1)
    (second : generation Catalog.«simon-thasi» = generation Catalog.«mathathias-modin» + 1)
    (heir : generation Catalog.«john-simon» = generation Catalog.«simon-thasi» + 1) :
    generation Catalog.«john-gaddis» = generation Catalog.«john-mathathias» + 2 ∧
    generation Catalog.«john-simon» = generation Catalog.«john-gaddis» + 1 := by
  omega

/-! 1Ma.2.3 1Ma.2.4 1Ma.16.2 1Ma.16.9 | machabeus simon-thasi judas-simon mathathias-modin | Could Simon’s son Judas be his brother Judas?
Suppose brothers in this genealogy share a generation and children follow their parents by one generation. The nephew and uncle cannot then be the same person. -/
theorem twoJudases (generation : Talmud.Person → Nat)
    (brothers : generation Catalog.machabeus = generation Catalog.«simon-thasi»)
    (child : generation Catalog.«judas-simon» = generation Catalog.«simon-thasi» + 1) :
    Catalog.machabeus ≠ Catalog.«judas-simon» := by
  intro same
  rw [same] at brothers
  omega

/-! 1Ma.2.2 1Ma.2.3 1Ma.2.4 1Ma.2.5 1Ma.13.27 1Ma.13.28 1Ma.13.29 1Ma.13.30 | simon-thasi modin-ma mathathias-modin | How many of the seven pyramids remain after counting the relatives listed?
The text names two parents and four brothers at the memorial with carved ships. Counting one pyramid for each leaves one unassigned. The arithmetic cannot tell us whom Simon intended it for. -/
theorem memorial (pyramids parents brothers : Nat)
    (built : pyramids = 7) (couple : parents = 2) (siblings : brothers = 4) :
    pyramids - (parents + brothers) = 1 ∧ parents + brothers < pyramids := by
  omega

/-! 2Ma.6.21 2Ma.6.22 2Ma.6.23 2Ma.6.24 2Ma.6.25 | eleazar-scribe | Why does Eleazar consider even a pretence dangerous?
He considers it possible that younger observers would take the appearance for a change of allegiance. One such possible misunderstanding defeats a guarantee that the pretence will mislead nobody. -/
theorem exampleToOthers {Outcome : Type} (pretence deceived : Outcome → Prop)
    (risk : ∃ o, pretence o ∧ deceived o) : ¬ ∀ o, pretence o → ¬ deceived o := by
  obtain ⟨o, apparent, mistaken⟩ := risk
  exact fun safe => safe o apparent mistaken

end Bible.Modin
