import Bible.Catalog

/-! Distinctive wording in Mark, Luke and John. The warning,
proposal and question are recorded with their respective force. -/
namespace Bible.Variants.Gospels
open Catalog

-- el.Mrk.6.11 ru.Mrk.6.11 | The warning compares the town with Sodom and Gomorrah.
theorem judgment (severity : Catalog.Entry → Nat) (town : Catalog.Entry) :
    (∃ city ∈ [sodom,gomorrah], severity city < severity town) ↔
      min (severity sodom) (severity gomorrah) < severity town := by
  constructor
  · rintro ⟨city,member,lt⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> omega
  · intro lt
    by_cases h : severity sodom < severity town
    · exact ⟨sodom, by simp, h⟩
    · exact ⟨gomorrah, by simp, by omega⟩

-- el.Mrk.11.1 ru.Mrk.11.1 | Bethphage and Bethany are two places on the approach to Jerusalem.
theorem villages (near : Catalog.Entry → Catalog.Entry → Prop)
    (approach : Catalog.Entry → Prop)
    (route : ∀ v ∈ [bethphage,bethany], near v «olives-mount» ∧ approach v)
    (toward : ∀ v, approach v → near v jerusalem) :
    ∃ a b, a ≠ b ∧ near a jerusalem ∧ near b jerusalem ∧
      near a «olives-mount» ∧ near b «olives-mount» := by
  have x := route bethphage (by simp)
  have y := route bethany (by simp)
  exact ⟨bethphage,bethany,by decide,toward _ x.2,toward _ y.2,x.1,y.1⟩

-- el.Mrk.13.14 ru.Mrk.13.14 | The warning to flee takes the sign spoken of by Daniel as its condition.
theorem warning (Sign : Type) (spokenOf : Talmud.Person → Sign)
    (seen : Sign → Prop) (sign : Sign)
    (resident : Catalog.Entry → Talmud.Person → Prop) (mustFlee : Talmud.Person → Prop)
    (prophecy : sign = spokenOf daniel)
    (instruction : seen sign → ∀ p, resident judea p → mustFlee p) :
    (∃ p, resident judea p ∧ ¬ mustFlee p) → ¬ seen (spokenOf daniel) := by
  rintro ⟨p,there,exempt⟩ condition
  exact exempt (instruction (prophecy.symm ▸ condition) p there)

-- el.Luk.9.54 ru.Luk.9.54 | Invoking Elijah as a precedent leaves the answer to the brothers’ question open.
theorem precedent :
    ∃ asks : Talmud.Person → Talmud.Person → Prop,
      ∃ grants : Talmud.Person → Prop,
        (∀ p ∈ [james,«john-g2491h»], asks p elijah) ∧
        ¬ grants james ∧ ¬ grants «john-g2491h» := by
  refine ⟨fun p model => p ∈ [james,«john-g2491h»] ∧ model = elijah,
    fun _ => False, fun _ h => ⟨h,rfl⟩, id, id⟩

-- el.Jhn.7.35 ru.Jhn.7.35 | A question about teaching the Greeks does not establish that the journey took place.
theorem dispersion :
    ∃ asked : Talmud.Person → Catalog.Entry → Prop,
      ∃ wentToTeach : Talmud.Person → Catalog.Entry → Prop,
        asked jesus «greeks-nt» ∧ ¬ wentToTeach jesus «greeks-nt» := by
  exact ⟨fun speaker audience => speaker = jesus ∧ audience = «greeks-nt»,
    fun _ _ => False, ⟨rfl,rfl⟩, id⟩

-- el.Jhn.12.20 ru.Jhn.12.20 | The Greeks who come to worship belong to the festival crowd.
theorem festival (Person : Type) (fromPeople : Person → Catalog.Entry → Prop)
    (ascends worships : Person → Prop)
    (visitors : ∃ p, fromPeople p «greeks-nt» ∧ ascends p ∧ worships p) :
    ¬ (∀ p, ascends p → worships p → ¬ fromPeople p «greeks-nt») := by
  obtain ⟨p,greek,up,prayer⟩ := visitors
  exact fun exclusion => exclusion p up prayer greek

end Bible.Variants.Gospels
