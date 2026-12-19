import Bible.Catalog

namespace Bible.SirachCreation

/-! Sir.41.1 Sir.41.2 Sir.41.3 Sir.41.4 Sir.41.5 Sir.41.6 Sir.41.7 |  | How does a common sentence give rise to opposite responses?
A person secure in possessions finds the thought of death bitter, while a person weakened by need welcomes release. The appeal to remember predecessors and successors includes both. A sentence common to all cannot be used alone to predict the same response from every person. -/
theorem oneSentence (mortal welcomes : Nat → Prop)
    (allMen : ∀ p, mortal p)
    (secure : ∃ p, ¬ welcomes p)
    (weak : ∃ p, welcomes p) : ∃ a b, mortal a ∧ mortal b ∧ welcomes a ∧ ¬ welcomes b := by
  grind

/-! Sir.41.8 Sir.41.9 Sir.41.10 Sir.41.11 Sir.41.12 Sir.41.13 Sir.41.14 |  | How can children still complain of an inheritance after the property is gone?
The account distinguishes goods that perish from a reproach the children attribute to their father. A continuing effect of his acts is compatible with the disappearance of his property. The contrast then extends to the body and the name. -/
theorem inheritance (goods reproach : Nat → Prop)
    (lost : Nat)
    (vanishes : ¬ goods lost)
    (endures : ∀ t, lost ≤ t → reproach t) : ∃ t, reproach t ∧ ¬ goods t := by
  exact ⟨_,endures lost (Nat.le_refl _),vanishes⟩

/-! Sir.41.15 Sir.41.16 Sir.41.17 Sir.41.18 Sir.41.19 Sir.41.20 Sir.20.32 Sir.20.33 |  | What ranking is repeated when the author turns from preserving a name to the uses of shame?
The name is said to outlast a good life and many treasures. The image of hidden treasure then repeats a judgment about hiding wisdom or folly. In both occurrences concealing folly has priority. If that priority is strict, the blanket rule treating both concealments alike is excluded. -/
theorem concealment (hideFolly hideWisdom : Nat)
    (first : hideWisdom < hideFolly) : hideFolly ≠ hideWisdom ∧ ¬ hideFolly ≤ hideWisdom := by
  omega

/-! Sir.41.19 Sir.41.20 Sir.41.21 Sir.41.22 Sir.41.23 Sir.41.24 Sir.41.25 Sir.41.26 Sir.41.27 Sir.41.28 Sir.42.1 |  | Why can a refusal to speak be shameful in one case and commendable in another?
The long list assigns actions to settings, from lying before a ruler to reproach after a gift. Silence in response to a greeting is censured. The instruction over the chapter division requires keeping a confidence. A rule distinguishing the two is possible provided answering the greeting does not itself disclose the secret. -/
theorem reticence (greeting secret : Nat)
    (different : greeting ≠ secret) : ∃ utter : Nat → Prop, utter greeting ∧ ¬ utter secret := by
  exact ⟨(· = greeting),rfl,Ne.symm different⟩

/-! Sir.42.2 Sir.42.3 Sir.42.4 Sir.42.5 Sir.42.6 Sir.42.7 Sir.42.8 |  | Which error is exposed by combining written records with delivery by measure?
The passage treats the law, transactions, weights and accountability where many hands are involved. If two deliveries against the same written entry are both exact, their recorded counts and weights must agree. A discrepancy means at least one check failed. -/
theorem written (book first second : Nat × Nat)
    (conflict : first ≠ second) : first ≠ book ∨ second ≠ book := by
  grind

/-! Sir.42.9 Sir.42.10 Sir.42.11 Sir.42.12 Sir.42.13 Sir.42.14 |  | What does a father’s sleeplessness establish about the events he fears?
The speaker lists fears for a daughter at successive stages of her life, then adds judgments about women. The account initially reports anticipation of harm. Under a reading in which feared events are possible, their actual occurrence still requires separate evidence. -/
theorem anticipation (fears possible happens : Nat → Prop)
    (concern : ∀ e, fears e → possible e)
    (averted : ∃ e, fears e ∧ ¬ happens e) : ∃ e, possible e ∧ ¬ happens e := by
  grind

/-! Sir.42.15 Sir.42.16 Sir.42.17 Sir.42.18 Sir.42.19 Sir.42.20 Sir.42.21 Sir.42.22 Sir.42.23 |  | How does the small spark of human knowledge differ from the account of divine sight?
The speaker undertakes to declare what he has seen. The declaration about the deep and the heart includes every thought and word. The closing spark describes the observer’s limited knowledge. A single thing the observer has missed suffices to distinguish the two ranges. -/
theorem spark (known observed : Nat → Prop)
    (allWorks : ∀ a, known a)
    (limit : ∃ a, ¬ observed a) : known ≠ observed := by
  rintro e
  obtain ⟨a,n⟩ := limit
  exact n (e ▸ allWorks a)

/-! Sir.42.24 Sir.42.25 Sir.42.26 |  | What would it take to make a pairing of works free from omissions and repetitions?
The description of things set in pairs suggests a model in which each has a counterpart and the counterpart returns to the original. That extra assumption guarantees that no two different items can have the same counterpart and that every item appears as one. -/
theorem pairs (opposite : Nat → Nat)
    (paired : ∀ a, opposite (opposite a) = a) :
    Function.Injective opposite ∧ Function.Surjective opposite := by
  constructor
  · intro a b h
    exact (paired a).symm.trans ((congrArg opposite h).trans (paired b))
  · exact fun a => ⟨_,paired a⟩

/-! Sir.43.1 Sir.43.2 Sir.43.3 Sir.43.4 Sir.43.5 |  | How does the comparison with a furnace measure the heat of the sun?
The observer moves from sunrise to the difficulty of enduring noon. The furnace comparison is expressed as threefold. Reading the figure as a multiple of a positive base makes the added heat twice the base. It gives no absolute temperature. -/
theorem sun (furnace sun : Nat)
    (positive : 0 < furnace)
    (image : sun = 3 * furnace) : furnace < sun ∧ sun - furnace = 2 * furnace := by
  omega

/-! Sir.43.6 Sir.43.7 Sir.43.8 Sir.43.9 Sir.43.10 Sir.43.11 |  | Does change in the moon contradict the claim that the heavenly watchers keep their stations?
The moon marks month and festival by its changes. The stars are described as keeping watch. Distinguishing an assigned watch from the brightness seen on it allows two watches to be kept while the visible measure changes. -/
theorem watches (kept : Nat → Prop)
    (brightness : Nat → Nat)
    (regular : ∀ t, kept t)
    (change : ∃ a b, brightness a ≠ brightness b) :
    ¬ ∀ a b, kept a → kept b → brightness a = brightness b := by
  grind

/-! Sir.43.12 Sir.43.13 Sir.43.14 Sir.43.15 Sir.43.16 Sir.43.17 Sir.43.18 Sir.43.19 Sir.43.20 |  | What is repeated in the description of weather between rainbow and snow?
The circle of the rainbow is followed by clouds flying like birds, hail, wind and thunder. Snow is then compared to birds alighting and locusts descending. With the flight and the landing attached to distinct subjects, a bird comparison alone does not tell us which weather event is meant. -/
theorem twoBirds (likeBirds : Nat → Prop)
    (clouds snow : Nat)
    (different : clouds ≠ snow)
    (flight : likeBirds clouds)
    (landing : likeBirds snow) : ¬ ∃ event, ∀ x, likeBirds x → x = event := by
  grind

/-! Sir.43.21 Sir.43.22 Sir.43.23 Sir.43.24 Sir.43.25 |  | Why can the same water be described as covered with armour and then relieved by warmth?
Frost is scattered like salt and a north wind gives the water its crystal breastplate. Dew and cloud bring relief before the wind is stilled and the deep calmed. If the armoured state ends with relief, their ordered phases must occur at different times. -/
theorem ice (ice : Nat → Prop)
    (wind relief : Nat)
    (cold : ice wind)
    (warm : ¬ ice relief)
    (order : wind ≤ relief) : wind < relief := by
  have h : wind ≠ relief := by grind
  omega

/-! Sir.43.25 Sir.43.26 Sir.43.27 Sir.43.28 Sir.43.35 Sir.43.36 Sir.43.37 |  | What can listeners learn from sailors without having seen the whole sea?
Sailors tell of dangers and the many creatures of the deep. The listeners respond with wonder. The chapter later distinguishes the few works seen from the greater number hidden. Even one report learned from a sailor without personal observation separates testimony from direct sight. -/
theorem horizon (tells : Nat → Nat → Prop)
    (seen heard : Nat → Prop)
    (report : ∀ s a, tells s a → heard a)
    (sailor : ∃ s a, tells s a ∧ ¬ seen a) : ¬ ∀ a, heard a → seen a := by
  grind

/-! Sir.43.29 Sir.43.30 Sir.43.31 Sir.43.32 Sir.43.33 Sir.43.34 Sir.43.35 Sir.43.36 Sir.43.37 |  | How can the author require the utmost possible praise and still call it inadequate?
The speaker asks for all available strength while maintaining that even such praise falls short of the subject. If capacity is below the measure required for exhaustive praise, then every attainable effort, including the greatest, falls below it. -/
theorem strength (capacity adequate : Nat)
    (limit : capacity < adequate) :
    (∀ effort ≤ capacity, effort < adequate) ∧ ¬ ∃ effort, effort ≤ capacity ∧ adequate ≤ effort := by
  constructor
  · exact fun _ h => Nat.lt_of_le_of_lt h limit
  · rintro ⟨_,_,_⟩
    omega

end Bible.SirachCreation
