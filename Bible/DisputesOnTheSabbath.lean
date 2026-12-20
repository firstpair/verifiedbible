import Bible.Catalog

namespace Bible.DisputesOnTheSabbath

/-! Mat.12.1 Mat.12.2 Mat.12.5 Mat.12.8 Mrk.2.23 Mrk.2.24 Mrk.2.27 Mrk.2.28 Luk.6.1 Luk.6.2 Luk.6.5 | sabbath | What does the example of the priests show about a general inference from work to blame?
All three accounts describe the dispute over grain and the saying about lordship of the day. Mark states the purpose of the sabbath. Matthew adds the case of priests serving without guilt. One such case is enough to defeat an unrestricted rule from work to guilt. -/
theorem field (works guilty : Nat → Catalog.Entry → Prop)
    (temple : ∃ priest, works priest Catalog.sabbath ∧ ¬ guilty priest Catalog.sabbath) :
    ¬ ∀ p, works p Catalog.sabbath → guilty p Catalog.sabbath := by
  obtain ⟨p,service,clear⟩ := temple
  exact fun general => clear (general _ service)

/-! Mat.12.10 Mat.12.11 Mat.12.12 Mrk.3.2 Mrk.3.4 Luk.6.6 Luk.6.7 Luk.6.9 Luk.14.1 Luk.14.2 Luk.14.3 Luk.14.5 | sabbath man-dropsy | How does the example of an animal in a pit enter the question about healing?
Matthew uses a sheep and Luke an ass or ox. The question about doing good or saving life appears also in Mark. Taking rescue as permitted and the stated argument from the lesser to the greater gives permission for the case of the man with dropsy. -/
theorem pit (rescue : Catalog.Entry → Prop)
    (heal : Talmud.Person → Catalog.Entry → Prop)
    (animal : rescue Catalog.sabbath)
    (greater : rescue Catalog.sabbath → heal Catalog.«man-dropsy» Catalog.sabbath) :
    ¬ (∀ p, ¬ heal p Catalog.sabbath) := by
  exact fun ban => ban _ (greater animal)

/-! Luk.13.10 Luk.13.11 Luk.13.14 Luk.13.15 Luk.13.16 | sabbath daughter-of-abraham | Why does the permission to lead an animal to water matter to the release after eighteen years?
The objection proposes six other days. The reply begins with untying an animal on this day and argues for release of a daughter of Abraham. If that comparison is accepted, permitting one and denying the other is inconsistent. -/
theorem water (water : Catalog.Entry → Prop)
    (release : Talmud.Person → Catalog.Entry → Prop)
    (parallel : water Catalog.sabbath → release Catalog.«daughter-of-abraham» Catalog.sabbath) :
    ¬ (water Catalog.sabbath ∧ ¬ release Catalog.«daughter-of-abraham» Catalog.sabbath) := by
  exact fun h => h.2 (parallel h.1)

/-! Jhn.5.2 Jhn.5.8 Jhn.5.9 Jhn.5.10 Jhn.5.16 Jhn.5.18 Jhn.7.22 Jhn.7.23 | man-bethesda sabbath | Does permission to heal settle the objection about carrying the bed at the pool?
The man at the pool is told to take up the bed. The objection concerns carrying it. The later comparison raises healing the whole man and circumcision. Treating permission to heal and permission to carry as separate predicates admits the first without deciding the second. -/
theorem bed (heal : Talmud.Person → Catalog.Entry → Prop)
    (allowed : heal Catalog.«man-bethesda» Catalog.sabbath) :
    ∃ carry : Talmud.Person → Catalog.Entry → Prop, heal Catalog.«man-bethesda» Catalog.sabbath ∧ ¬ carry Catalog.«man-bethesda» Catalog.sabbath := by
  exact ⟨fun _ _ => False,allowed,id⟩

/-! Jhn.9.7 Jhn.9.14 Jhn.9.15 Jhn.9.16 | sabbath man-siloe | What premises give the disagreement after the man washes at Siloe?
One party takes a violation of the day to rule out an origin from God. The other questions how a sinner could do such signs. If the sign is taken to imply that origin and the day is taken to have been violated, the two judgments cannot both hold. -/
theorem clay (violated : Catalog.Entry → Prop)
    (sign : Talmud.Person → Prop)
    (fromGod : Prop)
    (day : violated Catalog.sabbath)
    (healed : sign Catalog.«man-siloe»)
    (first : violated Catalog.sabbath → ¬ fromGod) : ¬ (sign Catalog.«man-siloe» → fromGod) := by
  exact fun second => first day (second healed)

/-! Mrk.1.21 Mrk.6.2 Luk.4.16 Luk.4.31 Luk.13.10 Act.13.14 Act.13.27 Act.15.21 Act.18.4 | nazareth sabbath capernaum | Does a habit of teaching on the sabbath identify a single synagogue?
The reports include Nazareth, Capharnaum and another synagogue. Acts describes entering at Antioch, the weekly reading of the prophets and Moses, and later reasoning in Corinth. Two places are enough to prevent a unique location being inferred from the day alone. -/
theorem reading (gather : Catalog.Entry → Catalog.Entry → Prop)
    (first : gather Catalog.nazareth Catalog.sabbath)
    (second : gather Catalog.capernaum Catalog.sabbath) :
    ¬ ∃ place, ∀ p, gather p Catalog.sabbath → place = p := by
  rintro ⟨p,h⟩
  exact (by decide : Catalog.nazareth ≠ Catalog.capernaum) ((h _ first).symm.trans (h _ second))

/-! Mat.24.20 | sabbath | Does avoiding the sabbath suffice to meet both parts of the prayer about flight?
The prayer concerns both winter and the sabbath. Excluding one still leaves the possibility of the other. Avoiding both is equivalent to excluding the union of the two conditions. -/
theorem flight (during : Catalog.Entry → Prop)
    (winter : Prop) :
    ¬ (winter ∨ during Catalog.sabbath) ↔ ¬ winter ∧ ¬ during Catalog.sabbath := by
  exact not_or

/-! Act.13.42 Act.13.44 Act.17.2 | sabbath | How much time separates the first and last of three consecutive sabbath meetings?
The request for the next sabbath and its fulfillment illustrate a step of one week. The three meetings in Thessalonica would span two such gaps on the assumption that they were consecutive. That is fourteen elapsed days and fifteen dates counted inclusively. -/
theorem three (first second third : Catalog.Entry → Nat)
    (one : second Catalog.sabbath = first Catalog.sabbath + 7)
    (two : third Catalog.sabbath = second Catalog.sabbath + 7) :
    third Catalog.sabbath - first Catalog.sabbath = 14 ∧ third Catalog.sabbath + 1 - first Catalog.sabbath = 15 := by
  omega

end Bible.DisputesOnTheSabbath
