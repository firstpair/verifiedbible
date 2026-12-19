import Bible.Catalog
import Bible.Patmos

namespace Bible.ApocalypseBook

/-! Rev.10.1 Rev.10.2 Rev.10.5 Rev.10.8 | angel-sea-land | Which placement identifies the bearer of the open book when the voice speaks again?
The description puts the right foot of this angel on the sea and the left on the earth. The raised hand and the instruction to take the book refer back to that stance. Two distinct surfaces force the two foot placements to be different, and reversing the assignment would contradict the first one. -/
theorem feet (right left : Talmud.Person → String)
    (r : right Catalog.«angel-sea-land» = "sea")
    (l : left Catalog.«angel-sea-land» = "earth") :
    right Catalog.«angel-sea-land» ≠ left Catalog.«angel-sea-land» ∧ ¬ (right Catalog.«angel-sea-land» = "earth" ∧ left Catalog.«angel-sea-land» = "sea") := by
  constructor
  · exact Patmos.stance "sea" "earth" _ _ (by decide) r l
  · rw [r,l]
    decide

/-! Rev.10.2 Rev.10.3 Rev.10.4 Rev.1.11 | angel-sea-land | Which seven items must be left out of a written report of what was heard?
After the angel cries the seven thunders speak. The restriction on writing them down is more specific than the instruction to record what is seen. If all seven responses to this angel are sealed, none belongs in the portion eligible to be written. -/
theorem voices (answered : Talmud.Person → Nat → Prop)
    (heard withheld : Nat → Prop)
    (seven : ∀ i, i < 7 → answered Catalog.«angel-sea-land» i)
    (order : ∀ i, answered Catalog.«angel-sea-land» i → withheld i) :
    ¬ ∃ i, i < 7 ∧ heard i ∧ ¬ withheld i := by
  rintro ⟨i,b,h,w⟩
  exact (Patmos.thunders heard withheld i h).mp ⟨h,w⟩ (order i (seven i b))

/-! Rev.10.5 Rev.10.6 Rev.10.7 Rev.14.7 | angel-sea-land | Which item in the call to worship is absent from the angel's three-part list in the oath?
The angel on land and sea includes heaven in the oath. The later call also names springs. Comparing the two lists isolates this extra term, without implying that the creator of earth lacks authority over its waters. -/
theorem oath (recites : Talmud.Person → List String)
    (words : recites Catalog.«angel-sea-land» = ["heaven","earth","sea"]) :
    (["heaven","earth","sea","springs"].filter (fun s => !(recites Catalog.«angel-sea-land»).contains s)) = ["springs"] := by
  rw [words]
  decide

/-! Rev.10.6 Rev.10.7 Rev.11.15 | angel-sea-land | Which sound marks the promised completion in the angel's announcement?
The angel on sea and land points to the sounding of the seventh trumpet. The seventh sounding is then reported after the second woe. Relating the announced event to that sounding puts its completion after the sixth without converting the oath into a date. -/
theorem seventh (announces : Talmud.Person → Nat)
    (complete sixth seventh : Nat)
    (promise : announces Catalog.«angel-sea-land» = seventh)
    (finish : complete = announces Catalog.«angel-sea-land»)
    (order : sixth < seventh) : complete = seventh ∧ sixth < complete := by
  omega

/-! Rev.10.8 Rev.10.9 Rev.10.10 | john-patmos angel-sea-land | How can the taste of the same book answer both parts of the angel's prediction?
John requests the book from the angel and takes it. The sweet taste in his mouth and bitterness in his belly are reported at different stages. If taste is a function of the stage of eating this book, no one stage could bear both descriptions. -/
theorem taste (taste : Talmud.Person → Talmud.Person → Nat → String)
    (mouth belly : Nat)
    (sweet : taste Catalog.«john-patmos» Catalog.«angel-sea-land» mouth = "sweet")
    (bitter : taste Catalog.«john-patmos» Catalog.«angel-sea-land» belly = "bitter") :
    mouth ≠ belly ∧ taste Catalog.«john-patmos» Catalog.«angel-sea-land» mouth ≠ taste Catalog.«john-patmos» Catalog.«angel-sea-land» belly := by
  refine ⟨Patmos.book _ _ _ sweet bitter,?_⟩
  rw [sweet,bitter]
  decide

/-! Rev.10.9 Rev.10.10 Rev.10.11 | john-patmos angel-sea-land | Which audiences occur in the renewed charge to prophesy?
After John takes the book from the angel the account lists nations, peoples, tongues and kings. Tongues marks the presence of a language category and kings of a ruling group. The four designations need not describe four disjoint sets of hearers. -/
theorem charge (receives : Talmud.Person → Talmud.Person → Prop)
    (audience : Talmud.Person → List String)
    (book : receives Catalog.«john-patmos» Catalog.«angel-sea-land»)
    (commission : audience Catalog.«john-patmos» = ["nations","peoples","tongues","kings"]) :
    receives Catalog.«john-patmos» Catalog.«angel-sea-land» ∧ (audience Catalog.«john-patmos»).Nodup ∧ "kings" ∈ audience Catalog.«john-patmos» ∧ "tongues" ∈ audience Catalog.«john-patmos» := by
  refine ⟨book,?_⟩
  rw [commission]
  decide

end Bible.ApocalypseBook
