import Bible.Catalog

namespace Bible.RomansRemnant

/-! Rom.9.24 Rom.9.25 Rom.9.26 Hos.1.10 Hos.2.23 Hos.2.24 | hosea | What stays fixed when Hosea’s terms for the people change?
The sayings brought together by Paul change the designation of the people and speak of mercy to one formerly without it. Hosea explicitly places the declaration about sons in the same place as the former rejection. A change of title by itself need imply no change of place. -/
theorem reversal (fromProphet : Talmud.Person → Prop)
    (place : Nat → Nat)
    (calledPeople : Nat → Prop)
    (before afterTime : Nat)
    (source : fromProphet Catalog.hosea)
    (location : place before = place afterTime)
    (change : ¬ calledPeople before ∧ calledPeople afterTime) :
    fromProphet Catalog.hosea ∧ before ≠ afterTime ∧ ¬ (∀ x y, place x = place y → (calledPeople x ↔ calledPeople y)) := by
  exact ⟨source,fun eq => change.1 (eq.symm ▸ change.2),fun h => change.1 ((h _ _ location).2 change.2)⟩

/-! Rom.9.27 Rom.9.28 Isa.10.22 | isaiah israel | What can the sand of the sea tell us about the size of the remnant?
Paul cites Isaiah concerning Israel. Both passages combine abundance like sea sand with a remnant. Isaiah here speaks of conversion, Romans of salvation. Taking a remnant in the strict sense of a nonempty proper part permits different sizes at the same total. The small numbers in the proof are illustrations alone. -/
theorem sand (speaksOf : Talmud.Person → Talmud.Person → Prop)
    (word : speaksOf Catalog.isaiah Catalog.israel) :
    speaksOf Catalog.isaiah Catalog.israel ∧ ∃ total a b : Nat, 0 < a ∧ a < total ∧ 0 < b ∧ b < total ∧ a ≠ b := by
  exact ⟨word,3,1,2,by decide⟩

/-! Rom.9.27 Rom.9.28 Rom.9.29 Isa.1.9 | isaiah sodom gomorrah | Which direction of inference is available from Isaiah’s comparison with the cities?
If no seed had been left, the people would have resembled Sodom and Gomorrha. Ruling out resemblance to either one is enough to rule out the absence of seed. The converse, from surviving seed alone to every difference from both cities, would need a further premise. -/
theorem cities (cites : Talmud.Person → Prop)
    (seed : Prop)
    (likeCity : Catalog.Entry → Prop)
    (source : cites Catalog.isaiah)
    (warning : ¬ seed → likeCity Catalog.sodom ∧ likeCity Catalog.gomorrah) :
    cites Catalog.isaiah ∧ (¬ likeCity Catalog.sodom ∨ ¬ likeCity Catalog.gomorrah → seed) := by
  grind

/-! Rom.9.30 Rom.9.31 Rom.9.32 | gentile israel | Does pursuit alone account for the outcome Paul describes?
Paul presents Gentiles attaining justice by faith without pursuing it and Israel pursuing the law of justice without attaining the stated end. The two cases give opposite truth values for pursuit and attainment. Together they challenge both necessity and sufficiency of pursuit in isolation. -/
theorem pursuit (forPeople : Catalog.Entry → Prop × Prop)
    (forLine : Talmud.Person → Prop × Prop)
    (first : ¬ (forPeople Catalog.gentile).1 ∧ (forPeople Catalog.gentile).2)
    (second : (forLine Catalog.israel).1 ∧ ¬ (forLine Catalog.israel).2) :
    (¬ ((forPeople Catalog.gentile).2 → (forPeople Catalog.gentile).1)) ∧ ¬ ((forLine Catalog.israel).1 → (forLine Catalog.israel).2) := by
  grind

/-! Rom.9.32 Rom.9.33 Isa.8.14 Isa.28.16 | jerusalem | How can the same stone be linked to stumbling and to confidence?
Isaiah speaks of a stone of stumbling and of a foundation stone in Sion. Paul puts the images together, reporting stumbling and promising the believer freedom from confusion. Giving two people different responses to a stone at the same place is consistent with both assertions. -/
theorem stone (stoneAt : Catalog.Entry → Nat)
    (stumbles trusts confounded : Nat → Nat → Prop)
    (a b : Nat)
    (stumble : stumbles a (stoneAt Catalog.jerusalem))
    (faith : trusts b (stoneAt Catalog.jerusalem))
    (assurance : ∀ n s, trusts n s → ¬ confounded n s) :
    ∃ s, stumbles a s ∧ trusts b s ∧ ¬ confounded b s := by
  exact ⟨_,stumble,faith,assurance _ _ faith⟩

end Bible.RomansRemnant
