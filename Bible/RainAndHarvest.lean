namespace Bible.RainAndHarvest

/-! Deu.10.8 Deu.10.9 Deu.14.27 Deu.14.28 Deu.14.29 |  | Why single out the Levite at the gates?
The earlier account explains the lack of a territorial portion. The provision for the third year includes the Levite among those entitled to eat. The two passages distinguish land ownership from access to the harvest. -/
theorem portion {P : Type} (levite land eats : P → Prop) (l : P) (member : levite l)
    (assignment : ∀ p, levite p → ¬ land p) (provision : ∀ p, levite p → eats p) :
    eats l ∧ ¬ land l ∧ ¬ (∀ p, eats p → land p) := by
  have meal := provision l member
  have noLand := assignment l member
  exact ⟨meal,noLand,fun claim => noLand (claim l meal)⟩

/-! Deu.10.18 Deu.10.19 |  | What does the memory of Egypt add to the command about strangers?
The verse appeals to the hearers’ own experience as strangers. A rule transferring the care they received to those in the same position supplies the step from memory to obligation. -/
theorem strangers (onceStrangers : Prop) {P : Type} (stranger owedCare : P → Prop)
    (memory : onceStrangers) (rule : onceStrangers → ∀ p, stranger p → owedCare p) :
    ∀ p, stranger p → owedCare p :=
  rule memory

/-! Deu.11.1 Deu.11.13 Deu.11.14 Deu.11.15 |  | Why mention both seasons of rain?
The conditional promise names early and late rain. A model granting the early rain alone does not yet establish the pair that the promise specifies. -/
theorem seasons (obey early late : Prop) (promise : obey → early ∧ late) :
    (obey → late) ∧ (¬ late → ¬ obey) :=
  ⟨fun h => (promise h).2,fun lacking h => lacking (promise h).2⟩

/-! Deu.11.14 Deu.11.15 Deu.11.16 Deu.11.17 |  | Does the warning allow a diagnosis from a failed harvest alone?
The text warns that turning away can be followed by closed heavens and a failed harvest. A counterexample to the converse keeps the warning intact without inferring a person’s conduct from the weather. -/
theorem converse : ∃ turn rain harvest : Prop,
    (turn → ¬ rain ∧ ¬ harvest) ∧ ¬ rain ∧ ¬ harvest ∧ ¬ turn :=
  ⟨False,False,False,False.elim,id,id,id⟩

/-! Deu.11.22 Deu.11.23 Deu.11.31 Deu.11.32 |  | Does reaching the Jordan replace the obligations of the crossing?
The promise of possession has a stated condition of fidelity. The instruction to observe the judgments remains in force across the river. Granting both premises joins possession to continuing duty. -/
theorem crossing (faithful possess cross observe : Prop) (promise : faithful → possess)
    (instruction : cross → observe) (h : faithful ∧ cross) : possess ∧ observe :=
  ⟨promise h.1,instruction h.2⟩

/-! Deu.11.26 Deu.11.27 Deu.11.28 |  | Can the two stated conditions apply at once?
The blessing is attached to obedience. The warning describes disobedience together with turning aside. These conditions exclude one another even without assuming every failure to obey is a turn to other gods. -/
theorem alternatives (obey turn : Prop) :
    ¬ (obey ∧ (¬ obey ∧ turn)) :=
  fun h => h.2.1 h.1

/-! Deu.12.13 Deu.12.14 Deu.12.15 |  | Does permission to eat locally extend to every offering?
The text distinguishes an ordinary meal from an offering at a chosen place. A location may be available for the meal and still be outside the places allowed for the offering. -/
theorem place (localMeal chosen offering : Prop) (eat : localMeal)
    (restriction : offering → chosen) (elsewhere : ¬ chosen) :
    localMeal ∧ ¬ offering :=
  ⟨eat,fun h => elsewhere (restriction h)⟩

/-! Deu.12.30 Deu.12.31 |  | Why does an example of a custom fail as a rule for worship?
The warning anticipates a proposal to copy the practices of others. A single observed practice ruled out by the command refutes the inference that every precedent can be followed. -/
theorem precedent {A : Type} (observed permitted : A → Prop)
    (caseFound : ∃ x, observed x ∧ ¬ permitted x) :
    ¬ (∀ x, observed x → permitted x) := by
  obtain ⟨x,o,n⟩ := caseFound
  exact fun all => n (all x o)

/-! Deu.14.6 Deu.14.7 Deu.14.8 |  | Why are the two signs tested separately?
The examples include animals with one sign but without the other. Either sign by itself is insufficient for the two-part classification in this passage. -/
theorem signs {A : Type} (hoof cud : A → Prop)
    (first : ∃ x, hoof x ∧ ¬ cud x) (second : ∃ x, cud x ∧ ¬ hoof x) :
    (¬ ∀ x, hoof x → hoof x ∧ cud x) ∧ (¬ ∀ x, cud x → hoof x ∧ cud x) := by
  obtain ⟨x,h,n⟩ := first
  obtain ⟨y,c,m⟩ := second
  exact ⟨fun all => n (all x h).2,fun all => m (all y c).1⟩

/-! Deu.14.24 Deu.14.25 Deu.14.26 |  | What changes when the way is too long to carry the produce?
The passage permits conversion to money, transport and a purchase at the destination. Given that sequence, distance changes what is carried while preserving the possibility of a meal. -/
theorem distance (far convert carry purchase meal : Prop) (difficulty : far)
    (exchange : far → convert) (journey : convert → carry)
    (market : carry → purchase) (table : purchase → meal) :
    carry ∧ meal := by
  have moved := journey (exchange difficulty)
  exact ⟨moved,table (market moved)⟩

end Bible.RainAndHarvest
