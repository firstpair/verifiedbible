import Bible.Catalog

namespace Bible.Springs

/-! Gen.21.14 Gen.21.15 Gen.21.16 Gen.21.17 Gen.21.18 Gen.21.19 | abraham hagar ishmael | Does an empty bottle establish that no water can be obtained?
Hagar exhausts the supply she carries. Once the well becomes visible and accessible, refilling is possible. The inference from an empty container to an exhausted source fails even without claiming when the well came into being. -/
theorem bottle (stored drawn : Nat) (spent : stored = 0) (well : 0 < drawn) :
    ¬ (stored = 0 → stored + drawn = 0) := by
  omega

/-! Gen.21.16 Gen.21.17 Gen.21.18 Gen.21.19 Gen.21.20 Gen.21.21 | hagar ishmael | How does the narrative answer Hagar’s fear?
Distinguish the feared death during this episode from the later promise about a nation. Under the assumption that growing up and marrying require surviving this episode, the sequel excludes that immediate death without establishing the full national promise. -/
theorem promise (death grown married : Prop) (necessary : grown ∧ married → ¬ death)
    (youth : grown) (wife : married) : ¬ death :=
  necessary ⟨youth, wife⟩

/-! Gen.24.14 Gen.24.15 Gen.24.16 Gen.24.17 Gen.24.18 Gen.24.19 Gen.24.20 Gen.24.21 | rebekah isaac abraham | Why does the appearance of a woman with a pitcher leave the servant waiting?
The proposed sign requires both an offer to the traveler and one for his camels. The appearance alone supplies neither answer. Once both offers are heard, the servant’s proposed test succeeds. This checks his criterion without assuming it identifies a unique person. -/
theorem sign (drink camels chosen : Talmud.Person → Prop)
    (test : ∀ p, drink p ∧ camels p → chosen p)
    (first : drink Catalog.rebekah) (second : camels Catalog.rebekah) :
    chosen Catalog.rebekah ∧ camels Catalog.rebekah :=
  ⟨test _ ⟨first, second⟩, second⟩

/-! Gen.32.25 Gen.32.26 Gen.32.27 Gen.32.28 Gen.32.29 Gen.32.30 Gen.32.31 | israel | Does Jacob’s survival at Phanuel imply that he left unharmed?
Jacob receives a blessing and names the place in gratitude for survival. The injury and subsequent limp distinguish preservation of life from absence of injury. -/
theorem ford (survived limps : Talmud.Person → Prop) (saved : survived Catalog.israel)
    (injury : limps Catalog.israel) : ¬ ∀ p, survived p → ¬ limps p :=
  fun rule => rule _ saved injury

/-! Gen.32.27 Gen.32.28 Gen.32.29 | israel | Did the exchange of questions result in two disclosed names?
Jacob answers and is renamed. Treat the reply to his own question as withholding the other name. A blessing can then be received without reciprocal disclosure. -/
theorem names (answered disclosed blessed : Prop) (jacob : answered) (reply : ¬ disclosed)
    (gift : blessed) : ¬ (answered ∧ blessed → disclosed) :=
  fun rule => reply (rule ⟨jacob, gift⟩)

/-! Exo.2.1 Exo.2.2 Exo.2.9 Exo.2.10 Exo.6.20 | moses jochebed | How can both women be described in relation to Moses?
The genealogy identifies Jochabed as his birth mother. The river account records adoption by Pharao’s daughter. Distinct women in these roles disprove an identification of the roles in every case. -/
theorem twoMothers (birth adopt : Talmud.Person → Talmud.Person) (princess : Talmud.Person)
    (kin : birth Catalog.moses = Catalog.jochebed) (raised : adopt Catalog.moses = princess)
    (apart : princess ≠ Catalog.jochebed) : ¬ ∀ p, birth p = adopt p :=
  fun rule => apart (raised.symm.trans ((rule _).symm.trans kin))

/-! Exo.15.23 Exo.15.24 Exo.15.25 | moses | What changes between the question at Mara and the answer?
The first observation concerns bitter water before the intervention. The later report concerns drinkable water afterward. If both observations describe the same source, its drinkability cannot be constant over that interval. -/
theorem bitter {Time : Type} (drinkable : Time → Prop) (before after : Time)
    (bitter : ¬ drinkable before) (sweet : drinkable after) :
    before ≠ after ∧ ¬ ∀ s t, drinkable s ↔ drinkable t :=
  ⟨fun e => bitter (e.symm ▸ sweet), fun rule => bitter ((rule after before).mp sweet)⟩

/-! Exo.15.26 | moses | Which conclusion follows if one of the specified afflictions occurs?
Treat the promise as conditional on hearing, right action and keeping the commands. Under that reading the occurrence of an affliction covered by the promise excludes their conjunction. It does not identify an individual failing or apply to arbitrary illness. -/
theorem promiseAtMara (hear act keep afflicted : Prop) (promise : hear ∧ act ∧ keep → ¬ afflicted)
    (event : afflicted) (listen : hear) : act → ¬ keep :=
  fun right obey => promise ⟨listen, right, obey⟩ event

/-! Num.20.7 Num.20.8 Num.20.9 Num.20.10 Num.20.11 Num.20.12 Num.20.13 | moses aaron | Does water coming forth prove that every instruction was followed?
The command includes taking the rod, gathering the people and speaking to the rock. Under the reading that addressing the people did not fulfill the last instruction, water can appear despite incomplete performance. -/
theorem rock (rod assembly address flow : Prop) (took : rod) (gathered : assembly)
    (reading : ¬ address) (result : flow) :
    rod ∧ assembly ∧ ¬ (flow → rod ∧ assembly ∧ address) :=
  ⟨took, gathered, fun rule => reading (rule result).2.2⟩

/-! 1Ki.17.2 1Ki.17.3 1Ki.17.4 1Ki.17.5 1Ki.17.6 1Ki.17.7 | elijah jordan | How long does the instruction to drink from the brook guarantee a supply?
The instruction is followed and the brook later dries. Treating the two reports as observations at different times rules out the stronger claim that drinking there once ensures continuing water. -/
theorem brook (water : Nat → Prop) (first later : Nat) (order : first < later)
    (drank : water first) (dry : ¬ water later) : water first ∧ ¬ ∀ t, first ≤ t → water t :=
  ⟨drank, fun always => dry (always later (Nat.le_of_lt order))⟩

/-! Isa.43.3 Isa.43.4 Isa.43.5 | isaiah | How does the speaker connect value and reassurance?
Read the giving of peoples as the consequence of love and the promise of presence as the ground of reassurance. Conjoining the consequences retains their separate grounds. -/
theorem value (loved present exchange courage : Prop) (gift : loved → exchange)
    (support : present → courage) : loved ∧ present → exchange ∧ courage :=
  fun words => ⟨gift words.1, support words.2⟩

/-! Isa.55.1 Isa.55.2 Isa.55.3 | isaiah david | Is money a necessary condition of this invitation?
The invitation addresses a person without money. Under the reading that hearing leads to life and covenant, an invited hearer without money is a counterexample to a payment requirement. -/
theorem invitation {Person : Type} (money hears lives covenant : Person → Prop)
    (offer : ∀ p, hears p → lives p ∧ covenant p) (listener : ∃ p, hears p ∧ ¬ money p) :
    ¬ ∀ p, lives p ∧ covenant p → money p := by
  obtain ⟨p, h, n⟩ := listener
  exact fun rule => n (rule p (offer p h))

/-! Ezk.47.2 Ezk.47.6 Ezk.47.7 Ezk.47.8 Ezk.47.9 Ezk.47.10 Ezk.47.11 | ezekiel | How can the vision promise life along the river and still contain salt marshes?
Apply the restoration statement only to waters in its stated domain. An unhealed marsh must be outside that domain. This distinguishes the places receiving that promise from every geographical point on the banks. -/
theorem banks {Place : Type} (receives restored : Place → Prop) (marsh : Place)
    (promise : ∀ p, receives p → restored p) (salt : ¬ restored marsh) :
    ¬ receives marsh ∧ ¬ ∀ p, receives p := by
  have outside : ¬ receives marsh := fun h => salt (promise marsh h)
  exact ⟨outside, fun all => outside (all marsh)⟩

/-! Tob.6.1 Tob.6.4 Tob.6.5 Tob.6.6 Tob.6.7 Tob.6.8 Tob.6.9 | tobias-younger raphael | Why keep parts of the fish before the journey continues?
The angel assigns purposes to reserved parts, and the narrative distinguishes these from the food carried on the road. Assuming the reserved portions and provisions are disjoint, the provisions alone cannot account for the whole fish. The account is analyzed as narrative. -/
theorem tigris (reserved food total : Nat) (kept : 0 < reserved) (parts : reserved + food ≤ total) :
    food < total ∧ reserved ≤ total - food := by
  omega

/-! Tob.6.7 Tob.6.9 Tob.11.13 | tobias-younger tobias-elder raphael | Which later episode corresponds to the stated purpose?
Link the item kept during the journey to the item later mentioned in the account of Tobias and his father. Identity transfers the earlier description to the later mention without establishing a general medical claim. -/
theorem recognize {Item : Type} (intended : Item → Prop) (kept later : Item)
    (identified : kept = later) (description : intended kept) : intended later :=
  identified ▸ description

/-! Jdt.12.7 Jdt.12.8 Jdt.12.9 | judith-douay | Does the evening meal come before or after the visit to the fountain?
Index the events on one timeline. The return from washing precedes the interval in the tent, which ends with the evening meal. Their order excludes a meal before the visit. -/
theorem evening (wash prayer meal : Nat) (returning : wash < prayer) (waited : prayer < meal) :
    ¬ meal ≤ wash := by
  omega

end Bible.Springs
