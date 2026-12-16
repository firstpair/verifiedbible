
namespace Bible.StormReadings

/-! Mat.7.24 Mat.7.25 Mat.7.26 Mat.7.27 Luk.6.46 Luk.6.47 Luk.6.48 Luk.6.49 | jesus | What distinguishes the two hearers when the flood comes?
Restrict the model to the two alternatives in the parable, both of whom hear and both of whose houses face the storm. Acting on the words gives a foundation on rock. Failure to act gives no such foundation. The two outcomes then make survival equivalent to acting, within this illustration. -/
theorem builders (acts rock stands : Prop) (wise : acts → rock) (foolish : ¬ acts → ¬ rock)
    (firm : rock → stands) (fall : ¬ rock → ¬ stands) : stands ↔ acts := by
  constructor
  · intro h
    by_cases doing : acts
    · exact doing
    · exact False.elim (fall (foolish doing) h)
  · exact fun h => firm (wise h)

/-! Mat.7.24 Mat.7.26 Luk.6.46 Luk.6.49 | jesus | Can listening alone explain the difference?
The two builders share the act of hearing and differ in their response. Any classification depending only on whether they heard would have to give both the same result. -/
theorem hearing {Person : Type} (hears acts : Person → Bool) (a b : Person)
    (both : hears a = hears b) (response : acts a ≠ acts b) :
    ¬ ∃ f : Bool → Bool, ∀ p, acts p = f (hears p) := by
  rintro ⟨f, classify⟩
  exact response ((classify a).trans ((congrArg f both).trans (classify b).symm))

/-! Mat.16.2 Mat.16.3 | jesus | Can redness alone determine the forecast in the two sayings?
Evening redness yields a fair forecast in the saying. A red and lowering morning sky yields a storm forecast. Any rule using only redness would receive the same input for these distinct predictions. This is about the logic of the quoted sayings. -/
theorem weather {Sky Forecast : Type} (red : Sky → Bool) (forecast : Sky → Forecast)
    (evening morning : Sky) (sunset : red evening = true) (dawn : red morning = true)
    (different : forecast evening ≠ forecast morning) :
    ¬ ∃ rule : Bool → Forecast, ∀ s, forecast s = rule (red s) := by
  rintro ⟨rule, predicts⟩
  apply different
  rw [predicts evening, predicts morning, sunset, dawn]

/-! Mat.18.6 | jesus | Does the comparison recommend either outcome?
The warning ranks the scandal of a little one as worse even than a disastrous loss. Model the disaster as already worse than an unharmed outcome. The ranking then places both below safety and gives no instruction to choose either. -/
theorem warning (harm disaster scandal : Nat) (baseline : harm < disaster) (worse : disaster < scandal) :
    harm < scandal ∧ ¬ disaster ≤ harm := by
  omega

/-! 1Ti.6.9 |  | Which direction does the warning about wealth take?
The verse begins with the determination to become rich and follows it through temptation to destructive desires. Applying the chain in reverse by contraposition requires denying its final consequence. The warning gives no converse that every loss comes from this motive. -/
theorem desire (aim temptation destructive ruin : Prop) (snare : aim → temptation)
    (desires : temptation → destructive) (drowning : destructive → ruin) : ¬ ruin → ¬ aim :=
  fun safe wish => safe (drowning (desires (snare wish)))

/-! Heb.12.18 Heb.12.19 Heb.12.22 | jerusalem | How does the contrast of the two mountains distinguish the destinations?
The address denies arrival at the mountain of whirlwind and affirms arrival at Sion. For the same audience in the same sense of arrival, these destinations cannot be identical. -/
theorem mountains {Place : Type} (arrived : Place → Prop) (storm zion : Place)
    (denied : ¬ arrived storm) (affirmed : arrived zion) : storm ≠ zion :=
  fun same => denied (same.symm ▸ affirmed)

/-! 2Pe.2.17 2Pe.2.18 2Pe.2.19 Jud.1.12 Jud.1.13 |  | Why compare the speakers to waterless springs and restless waves?
Peter’s example joins a promise of freedom with bondage to corruption. Jude also describes waterless clouds and waves. Given the distinction between bondage and freedom in the same respect, a speaker may promise what the speaker lacks. -/
theorem promises {Speaker : Type} (promises bound free : Speaker → Prop)
    (caseSeen : ∃ s, promises s ∧ bound s) (contrast : ∀ s, bound s → ¬ free s) :
    ¬ ∀ s, promises s → free s := by
  obtain ⟨s, offer, slave⟩ := caseSeen
  exact fun rule => contrast s slave (rule s offer)

/-! Rev.6.13 |  | Does comparing falling stars to falling figs identify the cause of both events?
Model the comparison as a shared observation of falling. A possible case with distinct causes and a common observed motion rules out unique identification of cause from motion alone. -/
theorem figs {Event Cause : Type} (falls : Event → Prop) (cause : Event → Cause)
    (figs stars : Event) (tree : falls figs) (sky : falls stars)
    (different : cause figs ≠ cause stars) : ¬ ∃ c, ∀ e, falls e → cause e = c := by
  rintro ⟨c, explains⟩
  exact different ((explains figs tree).trans (explains stars sky).symm)

end Bible.StormReadings
